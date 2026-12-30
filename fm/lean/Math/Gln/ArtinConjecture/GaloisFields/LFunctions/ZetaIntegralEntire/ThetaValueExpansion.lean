import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ThetaBilinear
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def cτ (τ : Equiv.Perm (κ X)) : ℂ := ((X.q'.factorial * (Fintype.card X.ι).factorial * X.q.factorial : ℕ) : ℂ)⁻¹ *
  ((Equiv.Perm.sign τ : ℤ) : ℂ) * (-1) ^ (X.Φ.card * (N * (N - 1) / 2))

lemma thetaValue_expand (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (a a' : FiniteAdelicGeneralLinear₂ K N) {x x' : X.H}
    (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ)) (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) :
    thv X P φ a a' x x' α β = ∑ τ : Equiv.Perm (κ X), ∑ s, ∑ t, cτ X τ * X.dlog x (ev X (τ (.inl ()))).1 *
      (α (fun i => (ev X (τ (.inr (.inl i)))).1) s * β (fun i => (ev X (τ (.inr (.inr (.inr i))))).2) t) *
      theta (X.frac P φ a a' (Pi.single s 1) (Pi.single t 1)) (X.form x x')
        (fun i => X.formDerivative x x' (ev X (τ (.inr (.inr (.inl i)))))) := by
  rw [thv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  show _ * (_ * X.dlog x (ev X (τ (.inl ()))).1 * (_ * theta (X.frac P φ a a'
    (α (fun i => (ev X (τ (.inr (.inl i)))).1)) (β (fun i => (ev X (τ (.inr (.inr (.inr i))))).2))) (X.form x x')
        (fun i => X.formDerivative x x' (ev X (τ (.inr (.inr (.inl i)))))))) = _
  rw [theta_bil X hP hPol hφ a a' hx hx', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [cτ]
  ring

lemma continuous_hermitian_inv_cone (σ : X.Φ) : Continuous (fun x : X.cone => (hm ((x : X.H) σ))⁻¹) := by
  have hc : Continuous fun x : X.cone => hm ((x : X.H) σ) := hm_continuous₂.comp ((continuous_apply σ).comp continuous_subtype_val)
  have e : (fun x : X.cone => (hm ((x : X.H) σ))⁻¹) =
      fun x : X.cone => ((hm ((x : X.H) σ)).det)⁻¹ • (hm ((x : X.H) σ)).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hc.matrix_det.inv₀ fun x => det_hm_ne_zero X x.2 σ).smul hc.matrix_adjugate

lemma continuousOn_hermitian_inv_cone (σ : X.Φ) : ContinuousOn (fun x : X.H => (hm (x σ))⁻¹) X.cone :=
  continuousOn_iff_continuous_restrict.2 (continuous_hermitian_inv_cone X σ)

lemma continuousOn_dlog (v : X.H) : ContinuousOn (fun x : X.H => X.dlog x v) X.cone := by
  refine continuousOn_iff_continuous_restrict.2 ?_
  show Continuous fun x : X.cone => X.dlog (x : X.H) v
  simp only [Setup.dlog]
  exact continuous_finset_sum _ fun σ _ => ((continuous_hermitian_inv_cone X σ).matrix_mul continuous_const).matrix_trace

lemma continuous_hermitian_inv_fst_cone_prod (σ : X.Φ) : Continuous (fun p : (X.cone ×ˢ X.cone : Set (X.H × X.H)) => (hm ((p : X.H × X.H).1 σ))⁻¹) :=
  (continuous_hermitian_inv_cone X σ).comp (f := fun p : (X.cone ×ˢ X.cone : Set (X.H × X.H)) => (⟨(p : X.H × X.H).1, p.2.1⟩ : X.cone))
    (continuous_subtype_val.fst.subtype_mk _)

lemma hmP (σ : X.Φ) : Continuous (fun p : (X.cone ×ˢ X.cone : Set (X.H × X.H)) => hm ((p : X.H × X.H).2 σ)) :=
  hm_continuous₂.comp ((continuous_apply σ).comp continuous_subtype_val.snd)

lemma continuousOn_form : ContinuousOn (fun p : X.H × X.H => X.form p.1 p.2) (X.cone ×ˢ X.cone) := by
  refine continuousOn_iff_continuous_restrict.2 ?_
  show Continuous fun p : (X.cone ×ˢ X.cone : Set (X.H × X.H)) => X.form (p : X.H × X.H).1 (p : X.H × X.H).2
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Setup.form, Matrix.of_apply]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    exact ((hmP X j.1).matrix_elem _ _).mul ((continuous_hermitian_inv_fst_cone_prod X j.1).matrix_elem _ _)
  · simp only [h, if_false]
    exact continuous_const

lemma continuousOn_dform (w : X.H × X.H) : ContinuousOn (fun p : X.H × X.H => X.formDerivative p.1 p.2 w) (X.cone ×ˢ X.cone) := by
  refine continuousOn_iff_continuous_restrict.2 ?_
  show Continuous fun p : (X.cone ×ˢ X.cone : Set (X.H × X.H)) => X.formDerivative (p : X.H × X.H).1 (p : X.H × X.H).2 w
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Setup.formDerivative]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    refine (continuous_const.mul ((continuous_hermitian_inv_fst_cone_prod X j.1).matrix_elem _ _)).sub ?_
    exact ((hmP X j.1).matrix_elem _ _).mul
      ((((continuous_hermitian_inv_fst_cone_prod X j.1).matrix_mul continuous_const).matrix_mul (continuous_hermitian_inv_fst_cone_prod X j.1)).matrix_elem _ _)
  · simp only [h, if_false]
    exact continuous_const

end ArtinGaloisProofs.ThetaIntegralHolomorphy
