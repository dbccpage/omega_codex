import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.EmbeddingsInducingPlace
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PlaceEmbeddingCount
open DworkFamily.St (Ql)

variable {p : ℕ} [Fact p.Prime]

lemma alg_cont {X Y : Type} [NontriviallyNormedField X] [CompleteSpace X] [Field Y] [TopologicalSpace Y]
    [IsTopologicalRing Y] [T2Space Y] (f : X →+* Y) (hf : Continuous f) (σ : X →+* Ql p) (hσ : Continuous σ)
    (hfd : letI := f.toAlgebra; FiniteDimensional X Y) (g : Y →+* Ql p) (hg : g.comp f = σ) : Continuous g := by
  letI := f.toAlgebra
  letI := σ.toAlgebra
  haveI : ContinuousSMul X Y := ⟨(hf.comp continuous_fst).mul continuous_snd⟩
  haveI : ContinuousSMul X (Ql p) := ⟨(hσ.comp continuous_fst).mul continuous_snd⟩
  let l : Y →ₗ[X] Ql p :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun c y => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
        exact congrArg (· * g y) (DFunLike.congr_fun hg c) }
  exact l.continuous_of_finiteDimensional

def fibEquiv {X Y : Type} [NontriviallyNormedField X] [CompleteSpace X] [Field Y] [TopologicalSpace Y]
    [IsTopologicalRing Y] [T2Space Y] (f : X →+* Y) (hf : Continuous f)
    (hfd : letI := f.toAlgebra; FiniteDimensional X Y) (σ : {σ : X →+* Ql p // Continuous σ}) :
    {τ : {τ : Y →+* Ql p // Continuous τ} // (⟨τ.1.comp f, τ.2.comp hf⟩ : {σ : X →+* Ql p // Continuous σ}) = σ} ≃
      (letI := f.toAlgebra; letI := σ.1.toAlgebra; Y →ₐ[X] Ql p) :=
  letI := f.toAlgebra
  letI := σ.1.toAlgebra
  { toFun := fun τ =>
      { τ.1.1 with
        commutes' := fun c => by
          have h := congrArg (fun s : {σ : X →+* Ql p // Continuous σ} => s.1 c) τ.2
          exact h }
    invFun := fun g => ⟨⟨g.toRingHom, alg_cont f hf σ.1 σ.2 hfd g.toRingHom (RingHom.ext fun c => g.commutes c)⟩,
      Subtype.ext (RingHom.ext fun c => g.commutes c)⟩
    left_inv := fun τ => by ext; rfl
    right_inv := fun g => by ext; rfl }

lemma card_fib {X Y : Type} [NontriviallyNormedField X] [CompleteSpace X] [CharZero X] [Field Y]
    [TopologicalSpace Y] [IsTopologicalRing Y] [T2Space Y] (f : X →+* Y) (hf : Continuous f)
    (hfd : letI := f.toAlgebra; FiniteDimensional X Y) [Finite {σ : X →+* Ql p // Continuous σ}] :
    Nat.card {τ : Y →+* Ql p // Continuous τ} =
      (letI := f.toAlgebra; Module.finrank X Y) * Nat.card {σ : X →+* Ql p // Continuous σ} := by
  letI := f.toAlgebra
  let R : {τ : Y →+* Ql p // Continuous τ} → {σ : X →+* Ql p // Continuous σ} := fun τ => ⟨τ.1.comp f, τ.2.comp hf⟩
  have hc : ∀ σ, Nat.card {τ // R τ = σ} = Module.finrank X Y := fun σ => by
    letI := σ.1.toAlgebra
    rw [Nat.card_congr (fibEquiv f hf hfd σ)]
    exact AlgHom.natCard_of_splits X Y (Ql p) (fun _ => IsAlgClosed.splits _)
  have hfin : ∀ σ, Finite {τ // R τ = σ} := fun σ => by
    letI := σ.1.toAlgebra
    exact Finite.of_equiv _ (fibEquiv f hf hfd σ).symm
  letI := Fintype.ofFinite {σ : X →+* Ql p // Continuous σ}
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv R), Nat.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  ring

end ArtinGaloisProofs.PlaceEmbeddingCount
