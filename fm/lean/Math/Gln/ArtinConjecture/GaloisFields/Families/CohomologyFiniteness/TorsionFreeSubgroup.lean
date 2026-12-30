import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.LocalLevelFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CohomologyFiniteIndex
open ArtinGalois.Fam TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
variable {B : Base} (D : Datum B)

def RadiusCongruenceSubgroup (w : RamanujanSelberg.Pl D.K) (r : WithZero (Multiplicative ℤ)) (hr : r ≤ 1) : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) where
  carrier := {g | Bd Valued.v r (g.val - 1) ∧ Bd Valued.v r ((g⁻¹).val - 1)}
  one_mem' := by simp [Bd.zero]
  inv_mem' {g} hg := by
    show Bd Valued.v r ((g⁻¹).val - 1) ∧ Bd Valued.v r ((g⁻¹⁻¹).val - 1)
    rw [inv_inv]; exact ⟨hg.2, hg.1⟩
  mul_mem' {g h} hg hh := by
    have key : ∀ a b : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K),
        Bd Valued.v r (a - 1) → Bd Valued.v r (b - 1) → Bd Valued.v r (a * b - 1) := fun a b ha hb => by
      have e : a * b - 1 = a * (b - 1) + (a - 1) := by noncomm_ring
      have ha1 : Bd Valued.v 1 a := by
        have := (show Bd Valued.v 1 (a - 1) from fun i j => (ha i j).trans hr).add Bd.one
        simpa using this
      rw [e]
      exact (by simpa using ha1.mul hb : Bd Valued.v r (a * (b - 1))).add ha
    show Bd Valued.v r ((g * h).val - 1) ∧ Bd Valued.v r (((g * h)⁻¹).val - 1)
    rw [mul_inv_rev]
    exact ⟨key _ _ hg.1 hh.1, key _ _ hh.2 hg.2⟩

theorem isOpen_radiusCongruenceSubgroup (w : RamanujanSelberg.Pl D.K) (r : WithZero (Multiplicative ℤ)) (hr : r ≤ 1) (h0 : r ≠ 0) :
    IsOpen (RadiusCongruenceSubgroup D w r hr : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
  have hb : IsOpen {x : w.adicCompletion D.K | Valued.v x ≤ r} := by
    have := WeilDeligneTheory.F.open_le w (WithZero.log r)
    rwa [WithZero.exp_log h0] at this
  have hm : ∀ (f : GL (Fin D.N) (w.adicCompletion D.K) → Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)),
      Continuous f → IsOpen {g | Bd Valued.v r (f g)} := fun f hf => by
    simp only [Bd, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hb.preimage (hf.matrix_elem i j)
  exact (hm (fun g => g.val - 1) (Units.continuous_val.sub continuous_const)).inter
    (hm (fun g => (g⁻¹).val - 1) (Units.continuous_coe_inv.sub continuous_const))

theorem eq_one_of_pow_eq_one_of_mem_Kr (w : RamanujanSelberg.Pl D.K) (r : WithZero (Multiplicative ℤ)) (hr : r ≤ 1)
    (hl : ∀ l : ℕ, l.Prime → r < Valued.v (l : w.adicCompletion D.K))
    (g : GL (Fin D.N) (w.adicCompletion D.K)) (hg : g ∈ RadiusCongruenceSubgroup D w r hr) (k : ℕ) (hk : 0 < k) (h : g ^ k = 1) : g = 1 := by
  by_contra hne
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, h⟩
  obtain ⟨l, pl, hd⟩ := Nat.exists_prime_and_dvd (fun e => hne (orderOf_eq_one_iff.1 e) : orderOf g ≠ 1)
  have ho : orderOf (g ^ (orderOf g / l)) = l := orderOf_pow_orderOf_div hfin.orderOf_pos.ne' hd
  have h1 : (g ^ (orderOf g / l)) ^ l = 1 := (congrArg (fun t => (g ^ (orderOf g / l)) ^ t) ho.symm).trans (pow_orderOf_eq_one _)
  have h2 := congrArg Units.val h1
  have h3 : (g ^ (orderOf g / l)).val - 1 = 0 := by
    refine eq_zero_of_pow hr (pow_mem hg (orderOf g / l)).1 (hl l pl) ?_
    simpa [Units.val_pow_eq_pow_val] using h2
  have h4 : g ^ (orderOf g / l) = 1 := Units.ext (by simpa using sub_eq_zero.1 h3)
  rw [h4, orderOf_one] at ho
  exact pl.one_lt.ne ho

theorem continuous_atW (w : RamanujanSelberg.Pl D.K) : Continuous (atW D w) :=
  Continuous.units_map _ (continuous_matrix fun a b =>
    (ArtinGaloisProofs.LevelSubgroupCompactOpen.finiteAdeleRing_continuous_eval w).comp (continuous_id.matrix_elem a b))

theorem exists_sub (n cc : ℕ) (hcc : 1 ≤ cc) : ∃ V : Subgroup (LevelSubgroup D n cc),
    Finite (LevelSubgroup D n cc ⧸ V) ∧ HasTorsionFreeLocalFactor (V.map (LevelSubgroup D n cc).subtype) ∧
    IsOpen (V.map (LevelSubgroup D n cc).subtype : Set (FiniteAdelicGL₁₁ D)) ∧ IsCompact (V.map (LevelSubgroup D n cc).subtype : Set (FiniteAdelicGL₁₁ D)) := by
  obtain ⟨-, hO, hC⟩ := ArtinGalois.Fam.levelSubgroupOpenCompact_holds D n cc hcc
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 D.K)
  let w : RamanujanSelberg.Pl D.K := ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField D.K)⟩
  have : CharZero (w.adicCompletion D.K) :=
    charZero_of_injective_algebraMap (algebraMap D.K (w.adicCompletion D.K)).injective
  obtain ⟨j, hj⟩ := prime_bound (Valued.v : Valuation (w.adicCompletion D.K) _)
  have hr : WithZero.exp (-(j : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  let V : Subgroup (LevelSubgroup D n cc) := ((RadiusCongruenceSubgroup D w _ hr).comap (atW D w)).subgroupOf (LevelSubgroup D n cc)
  have hV : V.map (LevelSubgroup D n cc).subtype = (RadiusCongruenceSubgroup D w _ hr).comap (atW D w) ⊓ LevelSubgroup D n cc :=
    Subgroup.subgroupOf_map_subtype _ _
  have hop : IsOpen ((RadiusCongruenceSubgroup D w _ hr).comap (atW D w) : Set (FiniteAdelicGL₁₁ D)) :=
    (isOpen_radiusCongruenceSubgroup D w _ hr WithZero.exp_ne_zero).preimage (continuous_atW D w)
  refine ⟨V, ?_, ⟨w, fun u hu k hk e => ?_⟩, ?_, ?_⟩
  · have : CompactSpace (LevelSubgroup D n cc) := isCompact_iff_compactSpace.1 hC
    exact Subgroup.quotient_finite_of_isOpen V (hop.preimage continuous_subtype_val)
  · rw [hV] at hu
    exact eq_one_of_pow_eq_one_of_mem_Kr D w _ hr hj _ hu.1 k hk e
  · rw [hV]; exact hop.inter hO
  · rw [hV]; exact hC.inter_left (Subgroup.isClosed_of_isOpen _ hop)

end ArtinGaloisProofs.CohomologyFiniteIndex
