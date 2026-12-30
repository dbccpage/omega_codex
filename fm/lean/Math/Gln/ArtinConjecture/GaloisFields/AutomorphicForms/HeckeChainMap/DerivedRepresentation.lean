import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.Exponential
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeDifferential
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem expUnit_val₃ (A : Matrix (Fin D.N) (Fin D.N) ℂ) : ((eU D A : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) =
    NormedSpace.exp A :=
  Classical.epsilon_spec (p := fun u : GL (Fin D.N) ℂ => (u : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A)
    ⟨(Matrix.isUnit_exp A).unit, rfl⟩

section entries
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
omit D in
theorem entry_diff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    Differentiable ℂ (fun s : ℂ => NormedSpace.exp (s • A) a b) := by
  intro s
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℂ) A s).differentiableAt
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).differentiableAt.comp s h1
end entries

omit D in
theorem differentiable_mvPolynomial_eval {σ : Type} (f : σ → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i)) (P : MvPolynomial σ ℂ) :
    Differentiable ℂ (fun s => MvPolynomial.eval (fun i => f i s) P) := by
  refine MvPolynomial.induction_on
    (motive := fun P => Differentiable ℂ (fun s => MvPolynomial.eval (fun i => f i s) P)) P ?_ ?_ ?_
  · intro a
    have e : (fun s : ℂ => MvPolynomial.eval (fun i => f i s) (MvPolynomial.C a)) = fun _ => a := by funext s; simp
    rw [e]; exact differentiable_const a
  · intro p q hp hq
    have e : (fun s : ℂ => MvPolynomial.eval (fun i => f i s) (p + q)) =
        (fun s => MvPolynomial.eval (fun i => f i s) p) + (fun s => MvPolynomial.eval (fun i => f i s) q) := by
      funext s; simp
    rw [e]; exact hp.add hq
  · intro p i hp
    have e : (fun s : ℂ => MvPolynomial.eval (fun i => f i s) (p * MvPolynomial.X i)) =
        (fun s => MvPolynomial.eval (fun i => f i s) p) * f i := by
      funext s; simp
    rw [e]; exact hp.mul (hf i)

omit D in
theorem det_diff {n : ℕ} (f : Fin n → Fin n → ℂ → ℂ) (hf : ∀ a b, Differentiable ℂ (f a b)) :
    Differentiable ℂ (fun s => (Matrix.of fun a b => f a b s).det) := by
  have e : ∀ s, (Matrix.of fun a b => f a b s).det =
      MvPolynomial.eval (fun p : Fin n × Fin n => f p.1 p.2 s) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det := by
    intro s
    rw [RingHom.map_det]; congr 1; ext a b; simp [Matrix.mvPolynomialX]
  rw [show (fun s => (Matrix.of fun a b => f a b s).det) = fun s =>
      MvPolynomial.eval (fun p : Fin n × Fin n => f p.1 p.2 s) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det
    from funext e]
  exact differentiable_mvPolynomial_eval (fun p : Fin n × Fin n => f p.1 p.2) (fun p => hf p.1 p.2) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det

theorem rho_diff {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (hext : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D) (w : V)
    (ℓ : Module.Dual ℂ V) : DifferentiableAt ℂ (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) w)) 0 := by
  obtain ⟨P, m, hP⟩ := hext.2 w ℓ
  have hfun := funext fun s : ℂ => hP (fun ι => eU D (s • Z ι))
  simp only [expUnit_val₃] at hfun
  rw [hfun]
  have hnum := differentiable_mvPolynomial_eval (fun x s => NormedSpace.exp (s • Z x.1) x.2.1 x.2.2)
    (fun x => entry_diff _ _ _) P
  have hd : ∀ ι, Differentiable ℂ (fun s : ℂ => (NormedSpace.exp (s • Z ι)).det ^ m) := fun ι =>
    (det_diff (fun a b s => NormedSpace.exp (s • Z ι) a b) (fun a b => entry_diff _ _ _)).pow m
  have key : ∀ t : Finset (D.K →+* ℂ), Differentiable ℂ (fun s : ℂ => ∏ ι ∈ t, (NormedSpace.exp (s • Z ι)).det ^ m) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hd a).mul ih
  refine DifferentiableAt.div (hnum 0) (key _ 0) ?_
  simp

theorem dRho_sum {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (hext : IsArchimedeanExtension D j σ ρi) (Z : ComplexLieAlgebraCoordinates D)
    {α : Type} (u : Finset α) (w : α → V) (ℓ : Module.Dual ℂ V) :
    dRho D ρi Z (∑ c ∈ u, w c) ℓ = ∑ c ∈ u, dRho D ρi Z (w c) ℓ := by
  unfold dRho
  have e : (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) (∑ c ∈ u, w c))) =
      ∑ c ∈ u, (fun s' : ℂ => ℓ (ρi (fun ι => eU D (s' • Z ι)) (w c))) := by
    funext t; simp [map_sum, Finset.sum_apply]
  rw [e]
  exact deriv_sum (fun c _ => rho_diff D j σ ρi hext Z (w c) ℓ)

end ArtinGaloisProofs.CochainHeckeDifferential
