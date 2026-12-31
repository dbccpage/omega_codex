import Gln.AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import Gln.AbelianVarieties.ThetaFunctions.Exponential.DifferentialsBaseChange
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.CountableSubfield
import Gln.AbelianVarieties.ThetaFunctions.FieldEmbeddings.ComplexEmbedding
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ConjugateExponentialStatement
import Gln.AbelianVarieties.ThetaFunctions.Exponential.Conjugate
import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizerHom
import Gln.AbelianVarieties.ThetaFunctions.Meromorphic.Part02
import Gln.AbelianVarieties.ThetaFunctions.Meromorphic.CompactDomain
import Gln.AbelianVarieties.ThetaFunctions.Meromorphic.LinearHomomorphism
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.OpenStabilizer

namespace ThetaUniformization.OpenStabilizer₃

open TorusMeromorphicFunctions TorusMeromorphicFunctions.B.G
open Five ThetaGeometricPoints Filter Topology Matrix CategoryTheory AlgebraicGeometry
open ThetaParts (Pro)
variable {K : Fld} {A : AbVar K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type} [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ AdditiveValuedPoints A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : AdditiveValuedPoints A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem div_eq_div_of_proportional₂ {x y : ι → ℂ} (h : Pro x y) (i j : ι) : x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem ne_zero_iff_of_proportional₂ {x y : ι → ℂ} (h : Pro x y) (j : ι) : x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem rel_of (k : IsExp t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : TorusEmbedding.Emb π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : AdditiveValuedPoints A σ, ⊤ ≤ Q.mor ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r => ev Q.mor V (t r)) P = 0 := by
  classical
  have dm : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have df : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp dm) i
  have an : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    AnalyticThetaSeries.K.analytic_of_differentiableOn isOpen_univ (df i).differentiableOn a trivial
  obtain ⟨C, hC, per⟩ := cpt_of s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).mor V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).mor V (t r)) P = 0 := fun p => by
    refine sieg (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact isLocallyAnalyticQuotient_div (an p.1) (an p.2)
      | some r => exact isLocallyAnalyticQuotient_ev k (t r)
    · obtain ⟨y, hy, m⟩ := per z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, div_eq_div_of_proportional₂ b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, div_eq_div_of_proportional₂ b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none => exact (an i z).continuousAt.div (an j z).continuousAt ((ne_zero_iff_of_proportional₂ b j).1 n)
  | some r => exact ((k.hol V (t r)).2.differentiableAt ((k.hol V (t r)).1.mem_nhds hQ)).continuousAt

theorem hol_exp (k : IsExp t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : TorusEmbedding.Emb π f)
    (e' : TorusEmbedding.Emb π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ} (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → Pro (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, AdditiveValuedPoints.map A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := rel_of k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ := lin_of_rel e' (m.comp (κ.comp ((AdditiveValuedPoints.map A _ c').comp u)))
    (τ := fun z r => ev (u z).mor V (t r)) (analyticAt_pi_iff.2 fun j =>
      AnalyticThetaSeries.K.analytic_of_differentiableOn (k.hol V (t j)).1 (k.hol V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.hol V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := ExponentialDifferentials.ev_comp hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.onto (κ (AdditiveValuedPoints.map A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (ne_zero_iff_of_proportional₂ p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (AdditiveValuedPoints.map A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (div_eq_div_of_proportional₂ p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : AdditiveValuedPoints.map A _ c' (u x) = Q := by
    rw [← hx, pt_map_map_eq (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply AdditiveValuedPoints.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.mor = _
    simp
  rw [← this]
  rfl

end ThetaUniformization.OpenStabilizer₃
