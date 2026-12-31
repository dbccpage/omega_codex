import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.Statement
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.ExtremalVectorData
set_option autoImplicit false
open scoped Pointwise Topology
open NumberField
noncomputable section
namespace ArtinAllFieldsLemmas.HighestWeightLatticeDatum
open ArtinAllFieldsProofs.P3_11

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem entry_continuous (w : AdelicSymplecticBasics.Pl E) (i l : Fin N) :
    Continuous fun g : ArithmeticGroupCohomology.GLa E N => (ArithmeticGroupCohomology.localComponentGL w g).val i l :=
  (RestrictedProduct.continuous_eval w).comp
    ((continuous_apply_apply i l).comp (Units.continuous_val : Continuous (fun g : ArithmeticGroupCohomology.GLa E N => g.val)))

theorem exists_pt {J : Type} [Group J] {O K : Type} [CommRing O] [Field K] (ι : O →+* K) (hι : Function.Injective ι)
    (A : J →* GL (Fin N) K) (h : ∀ j i l, ∃ o, ι o = (A j).val i l) :
    ∃ φ : J →* GL (Fin N) O, ∀ j i l, ι ((φ j).val i l) = (A j).val i l := by
  choose o ho using h
  let ψ : J →* Matrix (Fin N) (Fin N) O :=
    { toFun := fun j => Matrix.of (o j)
      map_one' := by
        refine Matrix.map_injective hι (Matrix.ext fun i l => ?_)
        simp [ho, Matrix.one_apply, apply_ite ι]
      map_mul' := fun a b => by
        refine Matrix.map_injective hι (Matrix.ext fun i l => ?_)
        simp [ho, Matrix.mul_apply] }
  exact ⟨ψ.toHomUnits, fun j i l => ho j i l⟩

theorem main (hN : 0 < N) (p : ℕ) [Fact p.Prime] (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w)))
    {O : Type} [CommRing O] (ι : O →+* ℂ) (hι : Function.Injective ι) (k : (E →+* ℂ) → Fin N → ℤ) (hk : ∀ τ, StrictAnti (k τ))
    (ext : (E →+* ℂ) → Σ w : AdelicSymplecticBasics.Pl E, (AdelicSymplecticBasics.Fv E w →+* ℂ)) (hp : ∀ τ, (p : 𝓞 E) ∈ (ext τ).1.asIdeal)
    (hO : ∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers E, ∃ o : O, ι o = (ext τ).2 y) (b : ℕ)
    (Np T₁ J Jm : Subgroup (ArithmeticGroupCohomology.GLa E N)) (hT : T₁ ≤ J) (hJm : Jm ≤ J)
    (hNp : ∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) (hT₁ : ∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) (hJ : ∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g)
    (hJm' : ∀ g, g ∈ Jm ↔ GLIwahoriLevelData.IsLowerUnipotentCongruence p b g)
    (lam : T₁ →* Oˣ) (hlam : IntegralWeightHeckeData.BorelWeilMatchWeights ι lam k ext) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module O V) (σ : Representation O J V) (v : V) (ell : V →ₗ[O] O),
      Module.Free O V ∧ Module.Finite O V ∧ SchwartzLifting.IwahoriModuleHypotheses p Np J Jm T₁ σ hJm hT lam v ell := by
  classical
  let A : (E →+* ℂ) → (J →* GL (Fin N) ℂ) := fun τ =>
    (Matrix.GeneralLinearGroup.map (ext τ).2).comp ((ArithmeticGroupCohomology.localComponentGL (ext τ).1).comp J.subtype)
  have hA : ∀ τ j i l, (A τ j).val i l = (ext τ).2 ((ArithmeticGroupCohomology.localComponentGL (ext τ).1 (j : ArithmeticGroupCohomology.GLa E N)).val i l) := fun _ _ _ _ => rfl
  have hint : ∀ τ (j : J) i l, ∃ o, ι o = (A τ j).val i l := by
    intro τ j i l
    obtain ⟨y, hy, e⟩ := ((hJ _).1 j.2 (ext τ).1).1 (hp τ) i l
    obtain ⟨o, ho⟩ := hO τ y hy
    refine ⟨(if i = l then 1 else 0) + (p : O) ^ b * o, ?_⟩
    rw [hA, e]
    simp [ho, apply_ite ι, apply_ite (ext τ).2]
  choose φ hφ using fun τ => exists_pt ι hι (A τ) (hint τ)
  let e : (E →+* ℂ) → Fin N → ℤ := fun τ i => (Fin.rev i : ℤ) + k τ (Fin.rev i)
  have he : ∀ τ, Monotone (e τ) := by
    intro τ
    have hs : ∀ (d : ℕ) (i j : Fin N), (j : ℕ) = i + d → k τ j + d ≤ k τ i := by
      intro d
      induction d with
      | zero => intro i j h; rw [show j = i from Fin.ext h]; simp
      | succ d ih =>
        intro i j h
        have h2 := ih i ⟨(i : ℕ) + d, by omega⟩ rfl
        have h3 := hk τ (show (⟨(i : ℕ) + d, by omega⟩ : Fin N) < j by show (i : ℕ) + d < (j : ℕ); omega)
        omega
    intro i j hij
    have := hs ((j : ℕ) - (i : ℕ)) (Fin.rev j) (Fin.rev i) (by
      simp only [Fin.val_rev]; have : (i : ℕ) ≤ j := hij; omega)
    have hij' : (i : ℕ) ≤ j := hij
    simp only [e, Fin.val_rev] at this ⊢
    omega
  let Lo : Set J := {j | ∀ τ, φ τ j ∈ loT O N}
  let Up : Set J := {j | ∀ τ, φ τ j ∈ upT O N}
  let Cg : O → Set J := fun q => {j | ∀ τ, φ τ j ∈ congruentOneSet O N q}
  obtain ⟨V, i1, i2, σ, v, ell, hfree, hfin, hlv, hlo, hup, hcg⟩ :=
    Dat.prod (Lo := Lo) (Up := Up) (Cg := Cg) Finset.univ (fun τ => wt (e τ) ∘ φ τ) fun τ _ =>
      (P.of_monotone hN (e τ) (he τ)).comap (φ τ) (fun j h => h τ) (fun j h => h τ) (fun q j h => h τ)
  let χ : J → O := fun j => ∏ τ, wt (e τ) (φ τ j)
  replace hlo : ∀ g ∈ Lo, σ g v = χ g • v := hlo
  replace hup : ∀ g ∈ Up, ell ∘ₗ σ g = χ g • ell := hup
  have hone : ∀ j : J, (∀ τ i, (φ τ j).val i i = 1) → j ∈ Lo ∪ Up → χ j = 1 := by
    intro j hd htri
    refine Finset.prod_eq_one fun τ _ => ?_
    have htri' : φ τ j ∈ loT O N ∪ upT O N := htri.imp (fun h => h τ) (fun h => h τ)
    have : ∀ i, du (φ τ j) i = 1 := fun i => Units.ext (by rw [diagUnit_val₄ htri', hd τ i, Units.val_one])
    simp [wt, this]
  have hdiag : ∀ a : T₁, Subgroup.inclusion hT a ∈ Lo ∧ Subgroup.inclusion hT a ∈ Up := by
    intro a
    have h := fun τ => (((hT₁ _).1 a.2 (ext τ).1).1 (hp τ)).1
    constructor <;> intro τ i l hil <;> apply hι <;> rw [map_zero, hφ, hA]
    · exact (congrArg _ (h τ (ne_of_lt (show i < l from hil)))).trans (map_zero _)
    · exact (congrArg _ (h τ (ne_of_gt (show l < i from hil)))).trans (map_zero _)
  have hchar : ∀ a : T₁, χ (Subgroup.inclusion hT a)⁻¹ = ((lam a : Oˣ) : O) := by
    intro a
    rw [← map_inv]
    have h1 : ι (χ (Subgroup.inclusion hT a⁻¹)) * ι ((lam a⁻¹ : Oˣ) : O) = 1 := by
      rw [hlam a⁻¹]
      simp only [χ, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun τ _ => ?_
      have hd := (hdiag a⁻¹).2 τ
      have hu : ∀ i, ι (du (φ τ (Subgroup.inclusion hT a⁻¹)) i : O) =
          (ext τ).2 ((ArithmeticGroupCohomology.localComponentGL (ext τ).1 ((a⁻¹ : T₁) : ArithmeticGroupCohomology.GLa E N)).val i i) := fun i => by
        rw [diagUnit_val₄ (Or.inr hd), hφ]; rfl
      have hw : ι (wt (e τ) (φ τ (Subgroup.inclusion hT a⁻¹))) = ∏ i, ((Units.map (ι : O →* ℂ)
          (du (φ τ (Subgroup.inclusion hT a⁻¹)) i) : ℂˣ) : ℂ) ^ e τ i := by
        rw [wt, show ι ((∏ i, du (φ τ (Subgroup.inclusion hT a⁻¹)) i ^ e τ i : Oˣ) : O) =
          ((Units.map (ι : O →* ℂ) (∏ i, du (φ τ (Subgroup.inclusion hT a⁻¹)) i ^ e τ i) : ℂˣ) : ℂ) from rfl, map_prod,
          Units.coe_prod]
        simp only [map_zpow, Units.val_zpow_eq_zpow_val]
      rw [hw, ← Equiv.prod_comp Fin.revPerm (fun i => ((Units.map (ι : O →* ℂ)
          (du (φ τ (Subgroup.inclusion hT a⁻¹)) i) : ℂˣ) : ℂ) ^ e τ i), ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      simp only [Fin.revPerm_apply, e, Fin.rev_rev, ← hu]
      let x := ι (du (φ τ (Subgroup.inclusion hT a⁻¹)) (Fin.rev j) : O)
      show x ^ _ * x ^ _ = 1
      have hx : x ≠ 0 := (Units.map (ι : O →* ℂ) (du (φ τ (Subgroup.inclusion hT a⁻¹)) (Fin.rev j))).ne_zero
      rw [← zpow_add₀ hx]
      ring_nf
      simp
    apply hι
    have h2 : ι ((lam a⁻¹ : Oˣ) : O) * ι ((lam a : Oˣ) : O) = 1 := by
      rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
    calc ι (χ (Subgroup.inclusion hT a⁻¹))
        = ι (χ (Subgroup.inclusion hT a⁻¹)) * (ι ((lam a⁻¹ : Oˣ) : O) * ι ((lam a : Oˣ) : O)) := by rw [h2, mul_one]
      _ = ι ((lam a : Oˣ) : O) := by rw [← mul_assoc, h1, one_mul]
  refine ⟨V, i1, i2, σ, v, ell, hfree, hfin, ⟨fun n => ?_, fun a => ?_, fun j hj => ?_, hlv, fun a => ?_, fun a => ?_⟩⟩
  · let H : Subgroup J :=
      { carrier := {j : J | ∀ x : V, ∃ y : V, σ j x - x = ((p : O) ^ n) • y}
        one_mem' := fun x => ⟨0, by simp⟩
        mul_mem' := fun {a c} ha hc x => by
          obtain ⟨y, hy⟩ := hc x
          obtain ⟨z, hz⟩ := ha x
          refine ⟨σ a y + z, ?_⟩
          rw [smul_add, ← map_smul, ← hy, ← hz, map_mul, Module.End.mul_apply, map_sub]
          abel
        inv_mem' := fun {a} ha x => by
          obtain ⟨y, hy⟩ := ha x
          refine ⟨-(σ a⁻¹ y), ?_⟩
          rw [smul_neg, ← map_smul, ← hy, map_sub, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
            Module.End.one_apply]
          abel }
    let S : Set J := ⋂ τ : E →+* ℂ, ⋂ i : Fin N, ⋂ l : Fin N, {j : J |
      ((ArithmeticGroupCohomology.localComponentGL (ext τ).1 (j : ArithmeticGroupCohomology.GLa E N)).val i l - (if i = l then 1 else 0)) / (p : AdelicSymplecticBasics.Fv E (ext τ).1) ^ n ∈
        (ext τ).1.adicCompletionIntegers E}
    have hSo : IsOpen S := isOpen_iInter_of_finite fun τ => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
      (Valued.isOpen_valuationSubring _).preimage
        ((((entry_continuous _ i l).comp continuous_subtype_val).sub continuous_const).div_const _)
    have hS1 : (1 : J) ∈ S := by
      simp [S, Matrix.one_apply, zero_mem]
    have hsub : S ⊆ H := by
      intro j hj x
      refine hcg _ j (fun τ i l => ?_) x
      simp only [S, Set.mem_iInter, Set.mem_setOf_eq] at hj
      obtain ⟨o, ho⟩ := hO τ _ (hj τ i l)
      refine ⟨o, hι ?_⟩
      have hp0 : ((p : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      rw [map_sub, map_mul, hφ, hA, ho, map_div₀, map_pow, map_pow, map_natCast, map_natCast, mul_div_cancel₀ _ hp0, map_sub,
        Matrix.one_apply]
      split_ifs <;> simp
    exact Subgroup.isOpen_of_mem_nhds H (Filter.mem_of_superset (hSo.mem_nhds hS1) hsub)
  · have h := fun τ => ((hJm' _).1 a.2 (ext τ).1).1 (hp τ)
    have hl : Subgroup.inclusion hJm a ∈ Lo := fun τ i l hil => hι (by
      rw [map_zero, hφ, hA]; exact (congrArg _ ((h τ).1 i l hil)).trans (map_zero _))
    rw [hlo _ hl, show χ (Subgroup.inclusion hJm a) = 1 from hone _ (fun τ i => hι (by
      rw [map_one, hφ, hA]; exact (congrArg _ ((h τ).2.1 i)).trans (map_one _))) (Or.inl hl), one_smul]
  · have h := fun τ => ((hNp _).1 hj (ext τ).1).1 (hp τ)
    have hu : j ∈ Up := fun τ i l hil => hι (by
      rw [map_zero, hφ, hA]; exact (congrArg _ ((h τ).1 hil)).trans (map_zero _))
    rw [hup _ hu, show χ j = 1 from hone _ (fun τ i => hι (by
      rw [map_one, hφ, hA]; exact (congrArg _ ((h τ).2 i)).trans (map_one _))) (Or.inr hu), one_smul]
  · rw [← hchar a, ← map_inv]
    exact hlo _ (hdiag a⁻¹).1
  · rw [← hchar a, ← map_inv]
    exact hup _ (hdiag a⁻¹).2

end ArtinAllFieldsLemmas.HighestWeightLatticeDatum

theorem ArtinAllFieldsProofs.P3_11.existsHighestWeightLatticeDatum_holds : ArtinAllFieldsProofs.P3_11.ExistsHighestWeightLatticeDatum := by
  unfold ArtinAllFieldsProofs.P3_11.ExistsHighestWeightLatticeDatum
  intro _ E _ N hN p _ Kt _ O _ _ _ ι hι k hk ext hp _ hO
  exact ⟨0, fun b _ Np T₁ J Jm hT hJm h1 h2 h3 h4 lam hlam =>
    ArtinAllFieldsLemmas.HighestWeightLatticeDatum.main hN p Kt ι hι k hk ext hp hO b Np T₁ J Jm hT hJm h1 h2 h3 h4 lam hlam⟩
