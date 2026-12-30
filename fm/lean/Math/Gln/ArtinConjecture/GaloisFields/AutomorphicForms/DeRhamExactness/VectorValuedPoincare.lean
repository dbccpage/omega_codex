import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.PoincareLemma
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamExactness
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

abbrev cL {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {k : ℕ} (L : V →ₗ[ℂ] W)
    (ω : Alt D V k) : Alt D W k := (LinearMap.compLeft L (RamanujanSelberg.G D.K D.N)).compAlternatingMap ω

theorem pairT_compLinear {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W) :
    ∀ (k : ℕ) (ω : Alt D V k) X x, chevalleyEilenbergPairTerm D k (cL D L ω) X x = L (chevalleyEilenbergPairTerm D k ω X x)
  | 0, _, _, _ => by simp [chevalleyEilenbergPairTerm]
  | k + 1, ω, X, x => by
    simp only [chevalleyEilenbergPairTerm, map_sum, apply_ite L, map_zero, map_smul]
    rfl

theorem pairT_add {V : Type} [AddCommGroup V] [Module ℂ V] :
    ∀ (k : ℕ) (ω ω' : Alt D V k) X x, chevalleyEilenbergPairTerm D k (ω + ω') X x = chevalleyEilenbergPairTerm D k ω X x + chevalleyEilenbergPairTerm D k ω' X x
  | 0, _, _, _, _ => by simp [chevalleyEilenbergPairTerm]
  | k + 1, ω, ω', X, x => by
    simp only [chevalleyEilenbergPairTerm, AlternatingMap.add_apply, Pi.add_apply, smul_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp

theorem chevalleyEilenbergValue_compLinear {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    (k : ℕ) (ω : Alt D V k) X (ℓ : Module.Dual ℂ W) x :
    diagonalChevalleyEilenbergValue D j (triv D W) k (cL D L ω) X ℓ x = diagonalChevalleyEilenbergValue D j (triv D V) k ω X (ℓ ∘ₗ L) x := by
  simp only [diagonalChevalleyEilenbergValue, pairT_compLinear, dRho, triv, MonoidHom.one_apply, Module.End.one_apply, LinearMap.coe_comp,
    Function.comp_apply]
  rfl

theorem compLinear_mem_forms {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (k : ℕ) (ω : Alt D V k) (hω : ω ∈ Om D j (triv D V) U k) :
    cL D L ω ∈ Om D j (triv D W) U k := by
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hk h hh X x => ?_⟩
  · simp [hω.1 X hX]
  · exact hω.2.1 X (ℓ ∘ₗ L) x
  · simp [hω.2.2.1 X u hu h x hh]
  · have := hω.2.2.2 κ hk h hh X x
    simp only [triv, MonoidHom.one_apply, Module.End.one_apply] at this ⊢
    simp [this]

theorem complexDeriv_fun_add_of_smooth (f g : RamanujanSelberg.G D.K D.N → ℂ) (hf : IsSmoothAtInfinity₂ D j f) (hg : IsSmoothAtInfinity₂ D j g) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => f y + g y) Z x = dC D j f Z x + dC D j g Z x := by
  have df : DifferentiableAt ℝ (fun Y' : RealLieAlgebraCoordinates D j => f (x * ex D j Y')) 0 :=
    ((hf x).differentiable (by simp)).differentiableAt
  have dg : DifferentiableAt ℝ (fun Y' : RealLieAlgebraCoordinates D j => g (x * ex D j Y')) 0 :=
    ((hg x).differentiable (by simp)).differentiableAt
  simp only [dC, rightDerivative₃]
  rw [fderiv_fun_add df dg]
  simp only [ContinuousLinearMap.add_apply]
  ring

theorem dRho_triv {V : Type} [AddCommGroup V] [Module ℂ V] (Z : ComplexLieAlgebraCoordinates D) (w : V) (ℓ : Module.Dual ℂ V) :
    dRho D (triv D V) Z w ℓ = 0 := by
  simp [dRho, triv]

theorem chevalleyEilenbergValue_triv_add {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D)) (k : ℕ) (ω ω' : Alt D V k)
    (hω : ω ∈ Om D j (triv D V) U k) (hω' : ω' ∈ Om D j (triv D V) U k) X (ℓ : Module.Dual ℂ V) x :
    diagonalChevalleyEilenbergValue D j (triv D V) k (ω + ω') X ℓ x = diagonalChevalleyEilenbergValue D j (triv D V) k ω X ℓ x + diagonalChevalleyEilenbergValue D j (triv D V) k ω' X ℓ x := by
  simp only [diagonalChevalleyEilenbergValue, dRho_triv, add_zero, pairT_add, map_add, AlternatingMap.add_apply, Pi.add_apply]
  have : ∀ i : Fin (k + 1), dC D j (fun y => ℓ (ω (Fin.removeNth i X) y) + ℓ (ω' (Fin.removeNth i X) y)) (X i) x =
      dC D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) x + dC D j (fun y => ℓ (ω' (Fin.removeNth i X) y)) (X i) x :=
    fun i => complexDeriv_fun_add_of_smooth D j _ _ (hω.2.1 _ ℓ) (hω'.2.1 _ ℓ) _ _
  simp only [this, mul_add, Finset.sum_add_distrib]
  ring

theorem chevalleyEilenbergValue_triv_zero {V : Type} [AddCommGroup V] [Module ℂ V] (k : ℕ) X (ℓ : Module.Dual ℂ V) x :
    diagonalChevalleyEilenbergValue D j (triv D V) k 0 X ℓ x = 0 := by
  have h := pairT_add D k (0 : Alt D V k) 0 X x
  simp only [add_zero] at h
  have h0 : chevalleyEilenbergPairTerm D k (0 : Alt D V k) X x = 0 := by
    have := congrArg (fun v => v - chevalleyEilenbergPairTerm D k (0 : Alt D V k) X x) h
    simpa using this.symm
  simp [diagonalChevalleyEilenbergValue, dRho_triv, h0, dC, rightDerivative₃]

theorem chevalleyEilenbergValue_triv_sum {V δ : Type} [AddCommGroup V] [Module ℂ V] [Fintype δ] (U : Subgroup (FiniteAdelicGL₁₁ D)) (k : ℕ)
    (ω : δ → Alt D V k) (h : ∀ q, ω q ∈ Om D j (triv D V) U k) X (ℓ : Module.Dual ℂ V) x :
    diagonalChevalleyEilenbergValue D j (triv D V) k (∑ q, ω q) X ℓ x = ∑ q, diagonalChevalleyEilenbergValue D j (triv D V) k (ω q) X ℓ x := by
  have key : ∀ s : Finset δ, (∑ q ∈ s, ω q) ∈ Om D j (triv D V) U k ∧
      diagonalChevalleyEilenbergValue D j (triv D V) k (∑ q ∈ s, ω q) X ℓ x = ∑ q ∈ s, diagonalChevalleyEilenbergValue D j (triv D V) k (ω q) X ℓ x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using (Om D j (triv D V) U k).zero_mem, by simpa using chevalleyEilenbergValue_triv_zero D j k X ℓ x⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨add_mem (h a) ih.1, by rw [chevalleyEilenbergValue_triv_add D j U k _ _ (h a) ih.1, ih.2]⟩
  exact (key Finset.univ).2

theorem poincare_lemma_vector_valued {V δ : Type} [AddCommGroup V] [Module ℂ V] [Fintype δ] (e : V ≃ₗ[ℂ] (δ → ℂ)) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (hT : ExT D j U) (n : ℕ) (ω : Alt D V (n + 1)) (hω : ω ∈ Om D j (triv D V) U (n + 1))
    (hc : ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D V) (n + 1) ω X ℓ x = 0) :
    ∃ β ∈ Om D j (triv D V) U n, ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D V) n β X ℓ x = ℓ (ω X x) := by
  let P : δ → V →ₗ[ℂ] ℂ := fun q => (LinearMap.proj q) ∘ₗ e.toLinearMap
  have hq : ∀ q, ∃ β ∈ Om D j (triv D ℂ) U n, ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D ℂ) n β X ℓ x = ℓ (cL D (P q) ω X x) :=
    fun q => hT n (cL D (P q) ω) (compLinear_mem_forms D j (P q) U _ ω hω) (fun X ℓ x => by rw [chevalleyEilenbergValue_compLinear]; exact hc X _ x)
  choose β hβ hβc using hq
  let S : δ → ℂ →ₗ[ℂ] V := fun q => e.symm.toLinearMap ∘ₗ LinearMap.single ℂ (fun _ : δ => ℂ) q
  refine ⟨∑ q, cL D (S q) (β q), Submodule.sum_mem _ fun q _ => compLinear_mem_forms D j (S q) U n _ (hβ q), fun X ℓ x => ?_⟩
  rw [chevalleyEilenbergValue_triv_sum D j U n _ (fun q => compLinear_mem_forms D j (S q) U n _ (hβ q))]
  simp only [chevalleyEilenbergValue_compLinear, hβc]
  have e1 : ∀ q, (ℓ ∘ₗ S q) (cL D (P q) ω X x) = ℓ (e.symm (Pi.single q (e (ω X x) q))) := fun q => rfl
  simp only [e1]
  rw [← map_sum, ← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]

end ArtinGaloisProofs.DeRhamExactness
