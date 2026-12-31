import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks

set_option autoImplicit false
open scoped Matrix

noncomputable section
namespace ArtinGaloisProofs.CorestrictionAverage
open DworkFamily.St (Fld AbsGaloisRat Gal Qb)

instance galQb : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb

lemma mem_Gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  simp [Gal, IntermediateField.mem_fixingSubgroup_iff]

lemma gal_open (E : Fld) [FiniteDimensional ℚ E] : IsOpen (Gal E : Set AbsGaloisRat) :=
  IntermediateField.fixingSubgroup_isOpen E

lemma open_field (U : Subgroup AbsGaloisRat) (hU : IsOpen (U : Set AbsGaloisRat)) :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ Gal E = U := by
  have hc : IsClosed (U : Set AbsGaloisRat) := U.isClosed_of_isOpen hU
  have h := InfiniteGalois.fixingSubgroup_fixedField (⟨U, hc⟩ : ClosedSubgroup AbsGaloisRat)
  refine ⟨IntermediateField.fixedField U, ?_, h⟩
  rw [← InfiniteGalois.isOpen_iff_finite]
  change IsOpen ((IntermediateField.fixedField U).fixingSubgroup : Set AbsGaloisRat)
  rw [h]; exact hU

lemma conj_open {U : Set AbsGaloisRat} (hU : IsOpen U) (g : AbsGaloisRat) : IsOpen {x : AbsGaloisRat | g * x * g⁻¹ ∈ U} :=
  hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)

lemma open_nhds_sub (U : Subgroup AbsGaloisRat) (V : Set AbsGaloisRat) (hV : IsOpen V) (h1 : (1 : AbsGaloisRat) ∈ V) (hVU : V ⊆ U) :
    IsOpen (U : Set AbsGaloisRat) :=
  Subgroup.isOpen_of_mem_nhds U (Filter.mem_of_superset (hV.mem_nhds h1) hVU)

lemma inv_fix {h : AbsGaloisRat} {z : Qb} (hz : h z = z) : h⁻¹ z = z := by
  calc h⁻¹ z = h⁻¹ (h z) := by rw [hz]
    _ = z := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

lemma exists_prim (l : ℕ) (hl : l.Prime) : ∃ ζ : Qb, IsPrimitiveRoot ζ l := by
  have : NeZero (l : Qb) := ⟨by exact_mod_cast hl.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic l Qb) (by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hl.pos).ne')
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).1 hz⟩

section N0
variable {l d : ℕ} (F : Fld) (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l))
  (hρ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1)
include hρ h1

lemma rho_inv {h : AbsGaloisRat} (hh : h ∈ Gal F) (e : ρ h = 1) : ρ h⁻¹ = 1 := by
  have := hρ h hh h⁻¹ ((Gal F).inv_mem hh)
  rwa [mul_inv_cancel, h1, e, one_mul, eq_comm] at this

def N1 : Subgroup AbsGaloisRat where
  carrier := {h | h ∈ Gal F ∧ ρ h = 1}
  mul_mem' := fun {a b} ha hb => ⟨(Gal F).mul_mem ha.1 hb.1, by rw [hρ a ha.1 b hb.1, ha.2, hb.2, mul_one]⟩
  one_mem' := ⟨(Gal F).one_mem, h1⟩
  inv_mem' := fun {a} ha => ⟨(Gal F).inv_mem ha.1, rho_inv F ρ hρ h1 ha.1 ha.2⟩

def N0 : Subgroup AbsGaloisRat where
  carrier := {h | h ∈ Gal F ∧ ρ h = 1 ∧ ∀ z : Qb, z ^ l = 1 → h z = z}
  mul_mem' := fun {a b} ha hb => ⟨(Gal F).mul_mem ha.1 hb.1, by rw [hρ a ha.1 b hb.1, ha.2.1, hb.2.1, mul_one],
    fun z hz => by rw [AlgEquiv.mul_apply, hb.2.2 z hz, ha.2.2 z hz]⟩
  one_mem' := ⟨(Gal F).one_mem, h1, fun _ _ => rfl⟩
  inv_mem' := fun {a} ha => ⟨(Gal F).inv_mem ha.1, rho_inv F ρ hρ h1 ha.1 ha.2.1, fun z hz => inv_fix (ha.2.2 z hz)⟩

lemma N0_le : N0 F ρ hρ h1 ≤ Gal F := fun _ h => h.1
lemma N0_le1 : N0 F ρ hρ h1 ≤ N1 F ρ hρ h1 := fun _ h => ⟨h.1, h.2.1⟩
lemma N1_le : N1 F ρ hρ h1 ≤ Gal F := fun _ h => h.1

lemma N0_normal : ∀ h ∈ Gal F, ∀ x ∈ N0 F ρ hρ h1, h * x * h⁻¹ ∈ N0 F ρ hρ h1 := by
  intro h hh x hx
  have hi := (Gal F).inv_mem hh
  refine ⟨(Gal F).mul_mem ((Gal F).mul_mem hh hx.1) hi, ?_, fun z hz => ?_⟩
  · rw [hρ _ ((Gal F).mul_mem hh hx.1) _ hi, hρ _ hh _ hx.1, hx.2.1, mul_one, ← hρ _ hh _ hi, mul_inv_cancel, h1]
  · have hz' : (h⁻¹ z) ^ l = 1 := by rw [← map_pow, hz, map_one]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx.2.2 _ hz', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

lemma N0_open (hl : 0 < l) (hF : FiniteDimensional ℚ F) {F1 : Fld} (hF1 : FiniteDimensional ℚ F1)
    (hr : ∀ h ∈ Gal F1 ⊓ Gal F, ρ h = 1) : IsOpen (N0 F ρ hρ h1 : Set AbsGaloisRat) := by
  classical
  let S := (Polynomial.nthRoots l (1 : Qb)).toFinset
  refine open_nhds_sub _ ((Gal F1 : Set AbsGaloisRat) ∩ (Gal F : Set AbsGaloisRat) ∩ ⋂ z ∈ S, (MulAction.stabilizer AbsGaloisRat z : Set AbsGaloisRat)) ?_ ?_ ?_
  · refine ((gal_open F1).inter (gal_open F)).inter (isOpen_biInter_finset fun z _ => ?_)
    exact stabilizer_isOpen_of_isIntegral z
  · simp only [Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe]
    exact ⟨⟨(Gal F1).one_mem, (Gal F).one_mem⟩, fun z _ => (MulAction.stabilizer AbsGaloisRat z).one_mem⟩
  · intro h hh
    simp only [Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hh
    refine ⟨hh.1.2, hr h ⟨hh.1.1, hh.1.2⟩, fun z hz => hh.2 z ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hl]; exact hz

end N0

section idx
variable {l d : ℕ} (F : Fld) (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l))
  (hρ : ∀ a ∈ Gal F, ∀ b ∈ Gal F, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1)
include hρ h1

lemma N1_index (hc : Nat.Coprime (Nat.card (ρ '' (Gal F : Set AbsGaloisRat))) l) :
    Nat.Coprime ((N1 F ρ hρ h1).relIndex (Gal F)) l := by
  let φ : Gal F →* (Matrix (Fin d) (Fin d) (ZMod l))ˣ :=
    { toFun := fun h => ⟨ρ h, ρ ((h⁻¹ : Gal F) : AbsGaloisRat), by rw [← hρ _ h.2 _ (h⁻¹).2]; simp [h1],
        by rw [← hρ _ (h⁻¹).2 _ h.2]; simp [h1]⟩
      map_one' := Units.ext (by simpa using h1)
      map_mul' := fun a b => Units.ext (by simp [hρ _ a.2 _ b.2]) }
  have hk : φ.ker = (N1 F ρ hρ h1).subgroupOf (Gal F) := by
    ext h; simp [φ, Subgroup.mem_subgroupOf, N1, Units.ext_iff, h.2]
  have hr : Nat.card φ.range = Nat.card (ρ '' (Gal F : Set AbsGaloisRat)) := by
    have hs : Units.val '' (φ.range : Set (Matrix (Fin d) (Fin d) (ZMod l))ˣ) = ρ '' (Gal F : Set AbsGaloisRat) := by
      ext M; constructor
      · rintro ⟨u, ⟨h, rfl⟩, rfl⟩; exact ⟨h, h.2, rfl⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨φ ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩, rfl⟩
    rw [← hs]; exact (Nat.card_image_of_injective Units.val_injective _).symm
  unfold Subgroup.relIndex
  rw [← hk, Subgroup.index_ker, hr]; exact hc

lemma N0_index (hl : l.Prime) : Nat.Coprime ((N0 F ρ hρ h1).relIndex (N1 F ρ hρ h1)) l := by
  obtain ⟨ζ, hζ⟩ := exists_prim l hl
  have : NeZero l := ⟨hl.ne_zero⟩
  have hst : (N0 F ρ hρ h1).subgroupOf (N1 F ρ hρ h1) = MulAction.stabilizer (N1 F ρ hρ h1) ζ := by
    ext h
    simp only [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
    constructor
    · intro hh; exact hh.2.2 ζ hζ.pow_eq_one
    · intro hh
      refine ⟨h.2.1, h.2.2, fun z hz => ?_⟩
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      rw [map_pow]; congr 1
  unfold Subgroup.relIndex
  rw [hst, MulAction.index_stabilizer]
  have hsub : MulAction.orbit (N1 F ρ hρ h1) ζ ⊆ ((primitiveRoots l Qb : Finset Qb) : Set Qb) := by
    rintro _ ⟨g, rfl⟩
    simp only [Finset.mem_coe, mem_primitiveRoots hl.pos]
    exact hζ.map_of_injective (g : AbsGaloisRat).injective
  have hle : (MulAction.orbit (N1 F ρ hρ h1) ζ).ncard ≤ l - 1 := by
    calc _ ≤ ((primitiveRoots l Qb : Finset Qb) : Set Qb).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = l - 1 := by rw [Set.ncard_coe_finset, hζ.card_primitiveRoots, Nat.totient_prime hl]
  have hpos : 0 < (MulAction.orbit (N1 F ρ hρ h1) ζ).ncard :=
    (Set.ncard_pos ((Finset.finite_toSet _).subset hsub)).2 ⟨ζ, MulAction.mem_orbit_self ζ⟩
  have := hl.two_le
  exact (Nat.coprime_of_lt_prime hpos.ne' (by omega) hl).symm

lemma N0_coprime (hl : l.Prime) (hc : Nat.Coprime (Nat.card (ρ '' (Gal F : Set AbsGaloisRat))) l) :
    Nat.Coprime ((N0 F ρ hρ h1).relIndex (Gal F)) l := by
  have e := Subgroup.relIndex_mul_relIndex _ _ _ (N0_le1 F ρ hρ h1) (N1_le F ρ hρ h1)
  rw [← e]
  exact Nat.Coprime.mul_left (N0_index F ρ hρ h1 hl) (N1_index F ρ hρ h1 hc)

end idx

end ArtinGaloisProofs.CorestrictionAverage
