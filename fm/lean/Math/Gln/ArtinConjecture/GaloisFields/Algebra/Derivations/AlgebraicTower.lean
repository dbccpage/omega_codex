import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.DualNumberLifts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.FrameExistenceUniqueness
open ArtinGalois.ReciprocityTheoremAssembly

theorem sigma_facts (hE : CompleteLocalExcellence) (hB : HatBasic) (hF : HatFinite) {p : ℕ} [Fact p.Prime] {O : Type}
    [CommRing O] [IsO p O] {m : ℕ} {T : Type} [CommRing T] [Algebra (MvPowerSeries (Fin m) O) T]
    (𝔓 : Ideal T) [𝔓.IsPrime] (hT : Cover O m T) :
    ∃ σ : Hat (und 𝔓 O m) →+* Hat 𝔓, IsHatMap (algebraMap _ T) (und 𝔓 O m) 𝔓 σ ∧
      (∀ σ', IsHatMap (algebraMap _ T) (und 𝔓 O m) 𝔓 σ' → σ' = σ) ∧ Function.Injective σ ∧ σ.Finite ∧
      IsDomain (Hat (und 𝔓 O m)) ∧ IsDomain (Hat 𝔓) ∧ Function.Injective (toHat (und 𝔓 O m)) := by
  have hTc := cnl_of_cover hB hF p O m T hT
  obtain ⟨hdom, hic, -, hfin, hinj⟩ := hT
  have hN : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing (MvPowerSeries (Fin m) O) T
  obtain ⟨σ, hσ, hσu⟩ := (hB T 𝔓).2.2.2.2.2 (MvPowerSeries (Fin m) O) (algebraMap _ T)
  obtain ⟨hdP, -⟩ := hE T hTc 𝔓
  have : IsIntegrallyClosed (MvPowerSeries (Fin m) O) := ArtinSoluble.CA.isIntegrallyClosed_mvPowerSeries _
  obtain ⟨hdQ, -⟩ := hE (MvPowerSeries (Fin m) O) (cnl_mvPowerSeries hB hF p O m) (und 𝔓 O m)
  have h := (hF (MvPowerSeries (Fin m) O) T (und 𝔓 O m)).1 𝔓 σ hσ
  exact ⟨σ, hσ, hσu, h.2.2.1 inferInstance inferInstance hdom hinj hdQ, h.1, hdQ, hdP,
    (hB (MvPowerSeries (Fin m) O) (und 𝔓 O m)).2.1 inferInstance⟩

theorem restrict {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (hφ : Function.Injective φ)
    (D : Derivation ℤ K K) (hpres : ∀ x ∈ φ.range, D x ∈ φ.range) :
    ∃ δ : A → A, (∀ a, φ (δ a) = D (φ a)) ∧ (∀ x y, δ (x + y) = δ x + δ y) ∧
      (∀ x y, δ (x * y) = x * δ y + δ x * y) := by
  choose δ hδ using fun a => hpres (φ a) ⟨a, rfl⟩
  refine ⟨δ, hδ, fun x y => hφ ?_, fun x y => hφ ?_⟩
  · rw [map_add, hδ, hδ, hδ, map_add, D.map_add]
  · rw [map_add, map_mul, map_mul, hδ, hδ, hδ, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem pderiv_mul {O : Type} [CommRing O] {m : ℕ} (i : Fin m) (x y : MvPowerSeries (Fin m) O) :
    CompatibilityTheory.MvPowerSeries.pderiv O i (x * y) = x * CompatibilityTheory.MvPowerSeries.pderiv O i y + CompatibilityTheory.MvPowerSeries.pderiv O i x * y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem charZero_frame {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsO p O] {m : ℕ} {A K : Type}
    [CommRing A] [Field K] (t : MvPowerSeries (Fin m) O →+* A) (ht : Function.Injective t) (φ : A →+* K)
    (hφ : Function.Injective φ) : CharZero K :=
  charZero_of_injective_ringHom (f := (φ.comp t).comp MvPowerSeries.C)
    ((hφ.comp ht).comp MvPowerSeries.C_injective)

theorem alg_tower {A P K : Type} [CommRing A] [CommRing P] [IsDomain P] [Field K] (σ : A →+* P)
    (hσ : σ.Finite) (e : P →+* K) (x : K) (hx : ∃ q : Polynomial P, q ≠ 0 ∧ q.eval₂ e x = 0) :
    let := (e.comp σ).toAlgebra; IsAlgebraic A x := by
  let := σ.toAlgebra
  let := e.toAlgebra
  let := (e.comp σ).toAlgebra
  have : IsScalarTower A P K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite A P := hσ
  have hx' : IsAlgebraic P x := by
    obtain ⟨q, hq, hqx⟩ := hx
    exact ⟨q, hq, by rw [Polynomial.aeval_def]; exact hqx⟩
  exact hx'.restrictScalars_of_isIntegral A

end ArtinGaloisProofs.FrameExistenceUniqueness
