import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.SmoothVectorDifferences

open Filter Set MeasureTheory
open scoped Classical Topology FourierTransform RealInnerProductSpace SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {π : Aˣ →* (V →L[ℂ] V)}

theorem int_mem {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [CompleteSpace V] (S : Submodule ℂ V) (hS : IsClosed (S : Set V))
    {f : Y → V} (h : ∀ y, f y ∈ S) : ∫ y, f y ∂μ ∈ S := by
  have := hS.completeSpace_coe
  exact (show ∫ y, f y ∂μ = _ from S.subtypeₗᵢ.integral_comp_comm (μ := μ) fun y => ⟨f y, h y⟩) ▸ Subtype.prop _

def Bump {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : X → ℂ) (τ : X → A) : Prop := ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
  ∀ x ∈ tsupport b, IsUnit (τ x) ∧ ∀ r : ℕ, ContDiffAt ℝ r τ x
omit [FiniteDimensional ℝ A] in
theorem fam {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {b : X → ℂ} {τ : X → A} (h : Bump b τ) {w} (s : IsSmoothVector₂ π w) : ∃ v : 𝓢(X, V), ∀ x, v x = b x • orb π w (τ x) :=
  ⟨HasCompactSupport.toSchwartzMap (h.2.1.smul_right (f' := fun x => orb π w (τ x))) (contDiff_infty.2 fun r =>
    contMDiff_iff_contDiff.1 (contMDiff_of_tsupport fun x hx => ContDiffAt.contMDiffAt (by
      obtain ⟨⟨g, e⟩, c⟩ := h.2.2 x (tsupport_smul_subset_left _ _ hx)
      exact (contDiff_infty.1 h.1 r).contDiffAt.smul (ContDiffAt.comp (g := orb π w) x (e ▸ s.at g r) (c r))))), fun _ => rfl⟩
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable (π) in
def kirillovFourierIntegral (c : X → Aˣ) (b : X → ℂ) (τ : X → A) (w : V) : V := ∫ u, π (c u) (𝓕 (fun x => b x • orb π w (τ x)) u)
variable {c : X → Aˣ} {b : X → ℂ} {τ : X → A} {K : ℝ}
omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem four_mem [CompleteSpace V] {w} (S : Submodule ℂ V) (hS : IsClosed (S : Set V)) (i : ∀ g, ∀ v ∈ S, π g v ∈ S) (hw : w ∈ S)
    (u) : 𝓕 (fun x => b x • orb π w (τ x)) u ∈ S := by
  rw [Real.fourier_eq']
  exact int_mem S hS fun x => S.smul_mem _ (S.smul_mem _ (by unfold orb; split_ifs; exacts [i _ _ hw, S.zero_mem]))
theorem integrable_kirillovFourier_integrand [CompleteSpace V] (h : Mod π) (c1 : Continuous c) (c2 : ∀ u, ht (c u) ≤ K * (1 + ‖u‖)) (v : 𝓢(X, V)) {w}
    (s : IsSmoothVector₂ π w) (hv : ∀ x, v x = b x • orb π w (τ x)) : Integrable fun u => π (c u) (𝓕 (v : X → V) u) := by
  obtain ⟨C, N, h2⟩ := id h
  have m := four_mem (b := b) (τ := τ) _ h.cs apply_mem_continuousVectors s.cs
  rw [← funext hv] at m
  rw [← SchwartzMap.fourier_coe] at m ⊢
  generalize 𝓕 v = f at m
  refine (((f.integrable_pow_mul volume 0).add (f.integrable_pow_mul volume N)).const_mul (|C| * |K| ^ N * 2 ^ (N - 1))).mono'
    (h.jt c1 f.continuous m).aestronglyMeasurable (.of_forall fun u => ((π _).le_of_opNorm_le (h2 _) _).trans ?_)
  have := add_pow_le zero_le_one (norm_nonneg u) N
  have : 0 ≤ ht (c u) := by unfold ht; positivity
  calc _ ≤ |C| * (|K| * (1 + ‖u‖)) ^ N * ‖f u‖ := by
        gcongr
        exacts [le_abs_self C, (c2 u).trans (by gcongr; exact le_abs_self K)]
    _ ≤ |C| * (|K| ^ N * (2 ^ (N - 1) * (1 ^ N + ‖u‖ ^ N))) * ‖f u‖ := by rw [mul_pow]; gcongr
    _ = _ := by simp only [Pi.add_apply]; ring
omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem kirillovFourierIntegral_mem [CompleteSpace V] {w} (S : Submodule ℂ V) (hS : IsClosed (S : Set V)) (i : ∀ g, ∀ v ∈ S, π g v ∈ S) (hw : w ∈ S) :
    kirillovFourierIntegral π c b τ w ∈ S := int_mem S hS fun u => i _ _ (four_mem S hS i hw u)
theorem four_clm {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace V] [CompleteSpace W] (l : V →L[ℂ] W)
    {f : X → V} (h : Integrable f) (u) : l (𝓕 f u) = 𝓕 (fun x => l (f x)) u := by
  rw [Real.fourier_eq, Real.fourier_eq, ← l.integral_comp_comm ((Real.fourierIntegral_convergent_iff u).2 h)]
  simp only [Circle.smul_def, map_smul]
theorem contDiffAt_orb_kirillovFourierIntegral (c1 : Continuous c) (c2 : ∀ u, ht (c u) ≤ K * (1 + ‖u‖)) (hb : Bump b τ) (r : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (π : Aˣ →* (V →L[ℂ] V)) (w : V), Mod π → IsSmoothVector₂ π w →
      ContDiffAt ℝ r (orb π (kirillovFourierIntegral π c b τ w)) 1 := by
  induction r with
  | zero =>
    intro V _ _ _ π w h s
    exact contDiffAt_zero.2 ⟨_, nh (1 : Aˣ), fun m ⟨g, e⟩ => e ▸ (cAt (Continuous.congr (kirillovFourierIntegral_mem _ h.cs apply_mem_continuousVectors s.cs)
      fun g => (orb_unit π _ g).symm) g).continuousWithinAt⟩
  | succ r ih =>
    intro V _ _ _ π w h s
    obtain ⟨L, d, s⟩ := s.lift
    obtain ⟨v, hv⟩ := fam hb s
    convert up (kirillovFourierIntegral_mem _ h.closed (fun g _ a => dpi_mem_DS a g) d) (ih _ _ _ h.d s) using 2
    rw [kirillovFourierIntegral, kirillovFourierIntegral, ← funext hv, fst_integral (integrable_kirillovFourier_integrand h.d c1 c2 v s hv)]
    refine congrArg _ (funext fun u => congrArg (π (c u)) (Eq.trans ?_ (four_clm (.fst ℂ _ _) v.integrable u).symm))
    refine congrArg (fun f : X → V => 𝓕 f u) (funext fun x => ?_)
    simp only [hv, orb]
    split_ifs <;> simp [dπ]
theorem ki [CompleteSpace V] (h : Mod π) (c1 : Continuous c) (c2 : ∀ u, ht (c u) ≤ K * (1 + ‖u‖)) (hb : Bump b τ) {w} (s : IsSmoothVector₂ π w) :
    ∃ w', IsSmoothVector₂ π w' ∧ (∀ S : Submodule ℂ V, IsClosed (S : Set V) → (∀ g, ∀ v ∈ S, π g v ∈ S) → w ∈ S → w' ∈ S ∧
      ∀ (l : V →L[ℂ] ℂ) (x : X), (∀ u, ∀ v ∈ S, l (π (c u) v) = 𝐞 ⟪u, x⟫ • l v) → l w' = b x • l (orb π w (τ x))) := by
  refine ⟨kirillovFourierIntegral π c b τ w, fun r => contDiffAt_orb_kirillovFourierIntegral c1 c2 hb r V π w h s, fun S a1 a2 a3 => ⟨kirillovFourierIntegral_mem S a1 a2 a3, fun l x e => ?_⟩⟩
  obtain ⟨v, hv⟩ := fam hb s
  have m := four_mem (b := b) (τ := τ) S a1 a2 a3
  rw [← funext hv] at m
  have i : Integrable (𝓕 (v : X → V)) := SchwartzMap.fourier_coe v ▸ (𝓕 v).integrable
  rw [kirillovFourierIntegral, ← funext hv, ← l.integral_comp_comm (integrable_kirillovFourier_integrand h c1 c2 v s hv), ← map_smul, ← hv,
    ← v.integrable.fourierInv_fourier_eq i v.continuous.continuousAt, Real.fourierInv_eq_fourier_neg, four_clm l i, Real.fourier_eq]
  simp only [e _ _ (m _), inner_neg_right, neg_neg]
theorem ki' [CompleteSpace V] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (B : LinearMap.BilinForm ℝ Y)
    (nd : B.Nondegenerate) {c : Y → Aˣ} {b : Y → ℂ} {τ : Y → A} (h : Mod π) (c1 : Continuous c) (K0 : 0 ≤ K)
    (c2 : ∀ u, ht (c u) ≤ K * (1 + ‖u‖)) (hb : Bump b τ) {w} (s : IsSmoothVector₂ π w) :
    ∃ w', IsSmoothVector₂ π w' ∧ (∀ S : Submodule ℂ V, IsClosed (S : Set V) → (∀ g, ∀ v ∈ S, π g v ∈ S) → w ∈ S → w' ∈ S ∧
      ∀ (l : V →L[ℂ] ℂ) (x : Y), (∀ u, ∀ v ∈ S, l (π (c u) v) = 𝐞 (B u x) • l v) → l w' = b x • l (orb π w (τ x))) := by
  let e := Module.finBasis ℝ Y
  let p := (EuclideanSpace.equiv _ ℝ).trans e.equivFunL.symm
  let q := (EuclideanSpace.equiv _ ℝ).trans (B.dualBasis nd e).equivFunL.symm
  obtain ⟨w', a1, a2⟩ := ki (c := c ∘ q) (b := b ∘ p) (τ := τ ∘ p) (K := K * (1 + ‖q.toContinuousLinearMap‖)) h (c1.comp q.continuous)
    (fun u => (c2 _).trans (by
      rw [mul_assoc]
      have := q.toContinuousLinearMap.le_opNorm u
      exact mul_le_mul_of_nonneg_left (by
        simp only [ContinuousLinearEquiv.coe_coe] at this; nlinarith [norm_nonneg u, norm_nonneg q.toContinuousLinearMap]) K0))
    ⟨hb.1.comp p.contDiff, hb.2.1.comp_homeomorph p.toHomeomorph, fun x hx => (hb.2.2 (p x)
      (tsupport_comp_subset_preimage _ p.continuous hx)).imp_right fun a r => (a r).comp x p.contDiff.contDiffAt⟩ s
  refine ⟨w', a1, fun S a b c => (a2 S a b c).imp_right fun a3 l x hl => ?_⟩
  obtain ⟨x, rfl⟩ := p.surjective x
  refine a3 l x fun u v hv => (hl _ v hv).trans ?_
  rw [show q u = _ from (B.dualBasis nd e).equivFun_symm_apply u.ofLp, show p x = _ from e.equivFun_symm_apply x.ofLp]
  simp [LinearMap.BilinForm.apply_dualBasis_left, PiLp.inner_apply, mul_comm]

end GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap
