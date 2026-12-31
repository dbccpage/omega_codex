import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.ComplexParameters
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Ql)
open ArtinGalois.Fam (PlaceLiesAbove Ind rs)
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

variable {p : ℕ} [Fact p.Prime]

def Fib {A B : Fld} (h : A ≤ B) (w : RamanujanSelberg.Pl B) (ι0 : A →+* Ql p) : Type :=
  {ι : B →+* Ql p // Ind ι w ∧ rs h ι = ι0}

theorem norm_embedding_integer_le_one₂ {A : Fld} [NumberField A] (ι : A →+* Ql p) (x : 𝓞 A) : ‖ι x‖ ≤ 1 :=
  ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.norm_int (x.isIntegral_coe.map ι.toIntAlgHom)

def indIdeal {A : Fld} [NumberField A] (ι : A →+* Ql p) : Ideal (𝓞 A) where
  carrier := {x | ‖ι x‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖ι ((a : A) + (b : A))‖ < 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show ‖ι ((c : A) * (x : A))‖ < 1
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_embedding_integer_le_one₂ ι c) (norm_nonneg _) hx

theorem indIdeal_prime {A : Fld} [NumberField A] (ι : A →+* Ql p) : (indIdeal ι).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : ‖ι ((1 : 𝓞 A) : A)‖ < 1 := (h ▸ Submodule.mem_top : (1 : 𝓞 A) ∈ indIdeal ι)
    simp at this
  · have hab' : ‖ι ((a : A) * (b : A))‖ < 1 := hab
    rw [map_mul, norm_mul] at hab'
    by_contra hc
    push Not at hc
    exact absurd hab' (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 hc.1) (not_lt.1 hc.2)))

theorem place_over_smul {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2)
    (hg : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; FiniteDimensional K1 K2 ∧ IsGalois K1 K2)
    {w : RamanujanSelberg.Pl K2} {ι0 : K1 →+* Ql p} (hu : Ind ι0 (letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; w.under (𝓞 K1))) :
    Nat.card (Fib h w ι0) = letI := (IntermediateField.inclusion h).toRingHom.toAlgebra;
      w.asIdeal.ramificationIdx (𝓞 K1) * w.asIdeal.inertiaDeg (𝓞 K1) := by
  let _ : Algebra K1 K2 := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : FiniteDimensional K1 K2 := hg.1
  have : IsGalois K1 K2 := hg.2
  let _ : Algebra K1 (Ql p) := ι0.toAlgebra
  let u := w.under (𝓞 K1)
  let ιx : K2 →ₐ[K1] Ql p := IsAlgClosed.lift
  have hQp := indIdeal_prime ιx.toRingHom
  have hQu : (indIdeal ιx.toRingHom).under (𝓞 K1) = u.asIdeal := by
    ext x
    rw [hu x]
    show ‖ιx (algebraMap K1 K2 (x : K1))‖ < 1 ↔ _
    rw [ιx.commutes]
    rfl
  have : (indIdeal ιx.toRingHom).LiesOver u.asIdeal := ⟨hQu.symm⟩
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have := w.isPrime
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup u.asIdeal (indIdeal ιx.toRingHom) w.asIdeal
    (K2 ≃ₐ[K1] K2)
  let ι1 : K2 →ₐ[K1] Ql p := ιx.comp (σ⁻¹ : K2 ≃ₐ[K1] K2).toAlgHom
  have hw : ∀ x : 𝓞 K2, x ∈ w.asIdeal ↔ ‖ι1 x‖ < 1 := fun x => by
    rw [← hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  let _ : Algebra K2 (Ql p) := ι1.toRingHom.toAlgebra
  have : IsScalarTower K1 K2 (Ql p) := IsScalarTower.of_algebraMap_eq fun a => (ι1.commutes a).symm
  let e : MulAction.stabilizer (K2 ≃ₐ[K1] K2) w.asIdeal → Fib h w ι0 := fun τ =>
    ⟨(ι1.comp τ.1.toAlgHom).toRingHom, fun x => by
      refine (Ideal.ext_iff.1 (MulAction.mem_stabilizer_iff.1 (inv_mem τ.2)) x).symm.trans ?_
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, hw]
      rfl, RingHom.ext fun a => (ι1.comp τ.1.toAlgHom).commutes a⟩
  have heb : Function.Bijective e := by
    refine ⟨fun τ τ' he => Subtype.ext (AlgEquiv.ext fun z => ι1.injective ?_), fun ι => ?_⟩
    · exact RingHom.congr_fun (congrArg Subtype.val he) z
    · let ι' : K2 →ₐ[K1] Ql p := { ι.1 with commutes' := fun a => RingHom.congr_fun ι.2.2 a }
      let τ : K2 ≃ₐ[K1] K2 := AlgEquiv.ofBijective _
        (Algebra.IsAlgebraic.algHom_bijective (ι'.restrictNormal' K2 : K2 →ₐ[K1] K2))
      have hτ : ∀ z, ι1 (τ z) = ι.1 z := fun z => AlgHom.restrictNormal_commutes ι' K2 z
      refine ⟨⟨τ, ?_⟩, Subtype.ext (RingHom.ext fun z => hτ z)⟩
      refine MulAction.mem_stabilizer_iff.2 (Ideal.ext fun x => ?_)
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ι.2.1, hw, ← hτ]
      show ‖ι1 (τ (τ⁻¹ (x : K2)))‖ < 1 ↔ _
      rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have := u.isMaximal
  rw [← Nat.card_congr (Equiv.ofBijective e heb),
    Ideal.card_stabilizer_eq (G := K2 ≃ₐ[K1] K2) u.asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx u.asIdeal w.asIdeal (K2 ≃ₐ[K1] K2),
    Ideal.inertiaDegIn_eq_inertiaDeg u.asIdeal w.asIdeal (K2 ≃ₐ[K1] K2)]

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
