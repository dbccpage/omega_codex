import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RepresentativeIndependence.ExteriorMultiplication
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Filter
open scoped Topology Kronecker Matrix ContDiff
open Matrix
noncomputable section
namespace ArtinGaloisProofs.WedgeCentralDirection
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.IntertwinerWhittakerLemmas

variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

def rr (Z : S.g) (τ : G × Gf → ℝ) (c : ℝ) (x : G × Gf) : G × Gf := (x.1 * S.ex Z (-(τ x) / c), x.2)

theorem smooth_comp_mul_exp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Z : S.g) {φ : G → V} (hφ : IsLocallySmoothRestriction S.toLG φ)
    {θ : G → ℝ} (hθ : IsLocallySmoothRestriction S.toLG θ) : IsLocallySmoothRestriction S.toLG (fun g => φ (g * S.ex Z (θ g))) := by
  intro x
  obtain ⟨F, hF, hE⟩ := hφ (x * S.ex Z (θ x))
  obtain ⟨T, hT, hTE⟩ := hθ x
  refine ⟨fun M => F (M * NormedSpace.exp (T M • Z.1)), ?_, ?_⟩
  · exact hF.comp (contDiff_id.mul ((contDiff_iff_contDiffAt.2 fun M => (NormedSpace.exp_analytic (𝕂 := ℝ) M).contDiffAt).comp (hT.smul contDiff_const)))
  · have hc : Continuous θ := continuous_iff_continuousAt.2 fun y => by
      obtain ⟨T', hT', hE'⟩ := hθ y
      exact (hT'.continuous.comp S.emb.continuous).continuousAt.congr (hE'.mono fun z a => a.symm)
    have hm : Tendsto (fun g => g * S.ex Z (θ g)) (𝓝 x) (𝓝 (x * S.ex Z (θ x))) :=
      (continuous_id.mul ((S.toLG.ex_cont Z).comp hc)).tendsto x
    filter_upwards [hm.eventually hE, hTE] with g h1 h2
    rw [h1, map_mul, S.r_ex, h2]

theorem mul_curve (Z : S.g) (descentField1 : ∀ t g, S.ex Z t * g = g * S.ex Z t) (g k : G) (t : ℝ) :
    g * k * S.ex Z t = g * S.ex Z t * k := by
  rw [mul_assoc, ← descentField1 t k, ← mul_assoc]

def KroneckerMultiplication (M : Matrix (Finset ι) (Finset ι) ℂ) (N : Matrix δ δ ℂ) : Matrix (Finset ι × δ) (Finset ι × δ) ℂ := M ⊗ₖ N

theorem kroneckerMultiplication_mul (M M' : Matrix (Finset ι) (Finset ι) ℂ) (N N' : Matrix δ δ ℂ) :
    KroneckerMultiplication M N * KroneckerMultiplication M' N' = KroneckerMultiplication (M * M') (N * N') := (Matrix.mul_kronecker_mul M M' N N').symm

theorem KM_add_KM_eq_smul_of_add_eq_smul_one (M M' : Matrix (Finset ι) (Finset ι) ℂ) (a : ℂ) (N : Matrix δ δ ℂ) (h : M + M' = a • 1) :
    KroneckerMultiplication M N + KroneckerMultiplication M' N = a • KroneckerMultiplication 1 N := by
  unfold KroneckerMultiplication
  rw [← Matrix.add_kronecker, h, Matrix.smul_kronecker]

variable (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf)

set_option maxHeartbeats 800000 in
theorem prim (f g : AutomorphicCohomology.Frm G Gf ι δ) (Z : S.g) (a : ι → ℝ) (τ : G × Gf → ℝ) (c : ℝ) (hc0 : c ≠ 0)
    (hc : c = ∑ i, a i * a i) (hZ : Z.1 = ∑ i, a i • (S.Y i).1)
    (descentField1 : ∀ t g, S.ex Z t * g = g * S.ex Z t) (hdW : w.dW Z = 0)
    (ha : ∀ k ∈ S.K, S.adp k *ᵥ a = a)
    (hτY : ∀ (x : G × Gf) i t, τ (x.1 * S.ex (S.Y i) t, x.2) = τ x + t * a i)
    (hτZ : ∀ (x : G × Gf) t, τ (x.1 * S.ex Z t, x.2) = τ x + t * c)
    (hτK : ∀ k ∈ S.K, ∀ x : G × Gf, τ (x.1 * k, x.2) = τ x)
    (hτL : ∀ (u : L.K) (x : G × Gf), τ (x.1, x.2 * u) = τ x)
    (hτs : ∀ y, IsLocallySmoothRestriction S.toLG fun x => τ (x, y))
    (hfK : ∀ k ∈ S.K, ∀ x : G × Gf, (LocallySymmetricDeRham.complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ f (x.1 * k, x.2) = f x)
    (hfL : ∀ (u : L.K) (x : G × Gf), f (x.1, x.2 * u) = (L.χ u : ℂ) • f x)
    (hfs : AutomorphicCohomology.IsSmoothForm S f)
    (hΓ : ∀ γ ∈ Γ, ∀ x, f (rr Z τ c (γ * x)) = f (rr Z τ c x))
    (hd : AutomorphicCohomology.dExt w f = g) (hgs : AutomorphicCohomology.IsSmoothForm S g) (hgd : AutomorphicCohomology.dExt w g = 0)
    (hgh : ∀ x, KroneckerMultiplication (ev1 fun i => (a i : ℂ))ᵀ (1 : Matrix δ δ ℂ) *ᵥ g x = 0) :
    AutomorphicCohomology.IsExactForm w Γ L g := by
  set ac : ι → ℂ := fun i => (a i : ℂ) with hac
  set vc : ι → ℂ := fun i => (a i : ℂ) / (c : ℂ) with hvc
  set I := KroneckerMultiplication (ev1 ac)ᵀ (1 : Matrix δ δ ℂ) with hI
  set E := KroneckerMultiplication (ev1 vc) (1 : Matrix δ δ ℂ) with hEd
  set T := fun i : ι => KroneckerMultiplication (eps ℂ i) (1 : Matrix δ δ ℂ) with hT
  set U := fun i : ι => KroneckerMultiplication (eps ℂ i) (w.dW (S.Y i)) with hU
  set C := fun i => KroneckerMultiplication (1 : Matrix (Finset ι) (Finset ι) ℂ) (w.dW (S.Y i)) with hC
  have cne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0
  have hva : ∑ i, vc i * ac i = 1 := by
    simp only [hvc, hac, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_one_iff_eq cne, hc]; push_cast; rfl
  have TI : ∀ i N, KroneckerMultiplication (eps ℂ i) N * I + I * KroneckerMultiplication (eps ℂ i) N = ac i • KroneckerMultiplication 1 N := fun i N => by
    rw [hI, kroneckerMultiplication_mul, kroneckerMultiplication_mul, mul_one, one_mul]; exact KM_add_KM_eq_smul_of_add_eq_smul_one _ _ _ _ (wedgeBasis_anticomm_wedgeVector_transpose i ac)
  have TE : ∀ i N, KroneckerMultiplication (eps ℂ i) N * E = -(E * KroneckerMultiplication (eps ℂ i) N) := fun i N => by
    rw [hEd, kroneckerMultiplication_mul, kroneckerMultiplication_mul, mul_one, one_mul, wedgeBasis_mul_wedgeVector_anticomm]; unfold KroneckerMultiplication; ext p q; simp
  have EE : E * E = 0 := by rw [hEd, kroneckerMultiplication_mul, wedgeVector_mul_self]; exact Matrix.zero_kronecker _
  have IE : I * E + E * I = 1 := by
    rw [hI, hEd, kroneckerMultiplication_mul, kroneckerMultiplication_mul, mul_one, KM_add_KM_eq_smul_of_add_eq_smul_one _ _ _ _ (wedgeVector_transpose_anticomm_wedgeVector ac vc), hva, one_smul]
    exact Matrix.one_kronecker_one
  have sC : ∑ i, ac i • C i = 0 := by
    have h0 := (dW_eq_sum_smul_dW_basis w Z a hZ).symm.trans hdW
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, hC, KroneckerMultiplication, Matrix.kroneckerMap_apply, Matrix.zero_apply, smul_eq_mul, hac]
    simp only [mul_left_comm ((a _ : ℝ) : ℂ), ← Finset.mul_sum]
    have := congrFun (congrFun h0 p.2) q.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    rw [this, mul_zero]
  have lin : ∀ φ : AutomorphicCohomology.Frm G Gf ι δ, AutomorphicCohomology.IsSmoothForm S φ → ∀ x : G × Gf,
      ∑ i, ac i • AutomorphicCohomology.rightDerivative S (S.Y i) φ x = AutomorphicCohomology.rightDerivative S Z φ x ∧
      ∀ i b, HasDerivAt (fun t => φ (x.1 * S.ex (S.Y i) t * S.ex Z (b * t), x.2))
        (AutomorphicCohomology.rightDerivative S (S.Y i) φ x + b • AutomorphicCohomology.rightDerivative S Z φ x) 0 := fun φ hφ x => by
    obtain ⟨F, hF, hE⟩ := hφ x.2 x.1
    have hX : ∀ X, AutomorphicCohomology.rightDerivative S X φ x = fderiv ℝ F (S.r x.1) (S.r x.1 * X.1) := fun X =>
      (hasDerivAt_mul_exp (φ := fun y => φ (y, x.2)) x.1 hF hE X).deriv
    refine ⟨?_, fun i b => ?_⟩
    · rw [hX Z, hZ, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, map_smul, hX]
      funext p; simp [hac, Complex.real_smul]
    · have := hasDerivAt_mul_exp_mul_exp (φ := fun y => φ (y, x.2)) x.1 hF hE (S.Y i) Z b
      rw [mul_add, map_add, mul_smul_comm, map_smul, ← hX, ← hX] at this
      exact this
  have gI : ∀ x i, I *ᵥ AutomorphicCohomology.rightDerivative S (S.Y i) g x = 0 := fun x i => by
    obtain ⟨F, hF, hE⟩ := hgs x.2 x.1
    have h1 := hasDerivAt_mul_exp (φ := fun y => g (y, x.2)) x.1 hF hE (S.Y i)
    have h2 := ((Matrix.mulVecLin I).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 : AutomorphicCohomology.rightDerivative S (S.Y i) g x = fderiv ℝ F (S.r x.1) (S.r x.1 * (S.Y i).1) := h1.deriv
    rw [h3]
    refine h2.unique ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    exact hgh _
  have gZ : ∀ x, AutomorphicCohomology.rightDerivative S Z g x = 0 := fun x => by
    have h0 : I *ᵥ AutomorphicCohomology.dExt w g x = 0 := by rw [hgd]; exact Matrix.mulVec_zero _
    have e : ∀ i, I *ᵥ (T i *ᵥ AutomorphicCohomology.rightDerivative S (S.Y i) g x + U i *ᵥ g x) =
        ac i • AutomorphicCohomology.rightDerivative S (S.Y i) g x + (ac i • C i) *ᵥ g x := fun i => by
      have e1 : I * T i = ac i • 1 - T i * I := by
        rw [eq_sub_iff_add_eq, add_comm, hT, TI]; exact congrArg _ Matrix.one_kronecker_one
      have e2 : I * U i = ac i • C i - U i * I := by rw [eq_sub_iff_add_eq, add_comm]; exact TI i _
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e1, e2, Matrix.sub_mulVec, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec _ (T i) I, ← Matrix.mulVec_mulVec _ (U i) I, gI, hgh x, Matrix.mulVec_zero,
        Matrix.mulVec_zero, sub_zero, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
    unfold AutomorphicCohomology.dExt at h0
    rw [Matrix.mulVec_sum] at h0
    change ∑ i, I *ᵥ (T i *ᵥ AutomorphicCohomology.rightDerivative S (S.Y i) g x + U i *ᵥ g x) = 0 at h0
    simp only [e, Finset.sum_add_distrib, ← Matrix.sum_mulVec, sC, Matrix.zero_mulVec, add_zero] at h0
    exact ((lin g hgs x).1).symm.trans h0
  have gc : ∀ x : G × Gf, g (rr Z τ c x) = g x := fun x => by
    have hd' : ∀ t : ℝ, HasDerivAt (fun t => g (x.1 * S.ex Z t, x.2)) 0 t := fun t => by
      obtain ⟨F, hF, hE⟩ := hgs x.2 (x.1 * S.ex Z t)
      have h1 := hasDerivAt_mul_exp (φ := fun y => g (y, x.2)) _ hF hE Z
      rw [← h1.deriv] at h1
      have h1' : HasDerivAt (fun s => g (x.1 * S.ex Z t * S.ex Z s, x.2)) 0 (t - t) := by
        rw [sub_self]; exact h1.congr_deriv (gZ (x.1 * S.ex Z t, x.2))
      refine (h1'.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show g (x.1 * S.ex Z s, x.2) = g (x.1 * S.ex Z t * S.ex Z (s - t), x.2)
      rw [mul_assoc, ← S.toLG.ex_add, add_sub_cancel]
    have := is_const_of_deriv_eq_zero (fun t => (hd' t).differentiableAt) (fun t => (hd' t).deriv) (-(τ x) / c) 0
    simpa [rr, S.toLG.ex_zero] using this
  let h : AutomorphicCohomology.Frm G Gf ι δ := fun x => f (rr Z τ c x)
  let β : AutomorphicCohomology.Frm G Gf ι δ := fun x => (I * E) *ᵥ h x
  have hh : ∀ x i, HasDerivAt (fun t => h (x.1 * S.ex (S.Y i) t, x.2))
      (AutomorphicCohomology.rightDerivative S (S.Y i) f (rr Z τ c x) - vc i • AutomorphicCohomology.rightDerivative S Z f (rr Z τ c x)) 0 := fun x i => by
    have h1 := (lin f hfs (rr Z τ c x)).2 i (-(a i / c))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · show f (rr Z τ c (x.1 * S.ex (S.Y i) t, x.2)) = f (_, x.2)
      unfold rr
      rw [hτY x i t]
      refine congrArg f (Prod.ext ?_ rfl)
      show x.1 * S.ex (S.Y i) t * S.ex Z (-(τ x + t * a i) / c) = x.1 * S.ex Z (-(τ x) / c) * S.ex (S.Y i) t * S.ex Z (-(a i / c) * t)
      rw [← mul_curve Z descentField1 x.1 (S.ex (S.Y i) t) (-(τ x) / c)]
      conv_rhs => rw [mul_assoc, ← S.toLG.ex_add]
      congr 2; ring
    · rw [neg_smul, ← sub_eq_add_neg]
      congr 1
      funext p; simp [hvc, Complex.real_smul]
  refine ⟨β, ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩, ?_⟩
  · have hr : rr Z τ c (x.1 * k, x.2) = ((rr Z τ c x).1 * k, (rr Z τ c x).2) := by
      unfold rr; rw [hτK k hk x]; exact Prod.ext (mul_curve Z descentField1 _ _ _) rfl
    have hP : ∀ b : ι → ℝ, S.adp k *ᵥ b = b →
        ((S.adp k).map Complex.ofReal) *ᵥ (fun i => (b i : ℂ)) = fun i => (b i : ℂ) := fun b hb => by
      funext i
      have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hb i)
      simpa [Matrix.mulVec, dotProduct] using this
    have hPT : (S.adp k)ᵀ *ᵥ a = a := by
      conv_lhs => rw [← ha k hk]
      rw [Matrix.mulVec_mulVec, S.adjointP_orthogonal k hk, Matrix.one_mulVec]
    have hLc : LocallySymmetricDeRham.complexify₂ (Lam (S.adp k)) = Lam ((S.adp k).map Complex.ofReal) := UnitaryBaseChange.Lam_map Complex.ofRealHom _
    have cI : KroneckerMultiplication (LocallySymmetricDeRham.complexify₂ (Lam (S.adp k))) (w.W k) * I = I * KroneckerMultiplication (LocallySymmetricDeRham.complexify₂ (Lam (S.adp k))) (w.W k) := by
      rw [hI, kroneckerMultiplication_mul, kroneckerMultiplication_mul, mul_one, one_mul, hLc, exteriorMap_mul_wedgeVector_transpose]
      funext i
      have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hPT i)
      simpa [Matrix.mulVec, dotProduct, hac] using this
    have cE : KroneckerMultiplication (LocallySymmetricDeRham.complexify₂ (Lam (S.adp k))) (w.W k) * E = E * KroneckerMultiplication (LocallySymmetricDeRham.complexify₂ (Lam (S.adp k))) (w.W k) := by
      rw [hEd, kroneckerMultiplication_mul, kroneckerMultiplication_mul, mul_one, one_mul, hLc, exteriorMap_mul_wedgeVector]
      have : ((S.adp k).map Complex.ofReal) *ᵥ vc = vc := by
        have e : vc = (c : ℂ)⁻¹ • fun i => (a i : ℂ) := by funext i; simp [hvc, div_eq_inv_mul]
        rw [e, Matrix.mulVec_smul, hP a (ha k hk)]
      rw [this]
    show KroneckerMultiplication (LocallySymmetricDeRham.complexify₂ (Lam (S.adp k))) (w.W k) *ᵥ ((I * E) *ᵥ f (rr Z τ c (x.1 * k, x.2))) = (I * E) *ᵥ f (rr Z τ c x)
    rw [Matrix.mulVec_mulVec, ← mul_assoc, cI, mul_assoc, cE, ← mul_assoc, ← Matrix.mulVec_mulVec, hr]
    exact congrArg _ (hfK k hk (rr Z τ c x))
  · show (I * E) *ᵥ f (rr Z τ c (γ * x)) = _
    rw [hΓ γ hγ x]
  · show (I * E) *ᵥ f (rr Z τ c (x.1, x.2 * u)) = (L.χ u : ℂ) • ((I * E) *ᵥ f (rr Z τ c x))
    unfold rr
    rw [hτL u x, ← Matrix.mulVec_smul]
    exact congrArg _ (hfL u (x.1 * S.ex Z (-(τ x) / c), x.2))
  · exact IsLocallySmoothRestriction.comp (smooth_comp_mul_exp Z (hfs y) (θ := fun g => -(τ (g, y)) / c) ((hτs y).comp (contDiff_neg.div_const c)))
      ((Matrix.mulVecLin (I * E)).restrictScalars ℝ).toContinuousLinearMap.contDiff
  · funext x
    have hu : ∀ i, AutomorphicCohomology.rightDerivative S (S.Y i) β x = (I * E) *ᵥ (AutomorphicCohomology.rightDerivative S (S.Y i) f (rr Z τ c x) - vc i • AutomorphicCohomology.rightDerivative S Z f (rr Z τ c x)) := fun i =>
      ((((Matrix.mulVecLin (I * E)).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hh x i))).deriv
    have mv : ∀ i N, KroneckerMultiplication (eps ℂ i) N * (I * E) = E * (ac i • KroneckerMultiplication 1 N) + (I * E) * KroneckerMultiplication (eps ℂ i) N := fun i N => by
      have e1 : KroneckerMultiplication (eps ℂ i) N * I = ac i • KroneckerMultiplication 1 N - I * KroneckerMultiplication (eps ℂ i) N := eq_sub_of_add_eq (TI i N)
      have e2 : KroneckerMultiplication (1 : Matrix (Finset ι) (Finset ι) ℂ) N * E = E * KroneckerMultiplication 1 N := by
        rw [hEd, kroneckerMultiplication_mul, kroneckerMultiplication_mul, one_mul, mul_one, one_mul, mul_one]
      rw [← mul_assoc, e1, sub_mul, mul_assoc I, TE, mul_neg, sub_neg_eq_add, smul_mul_assoc, e2, mul_assoc,
        Matrix.mul_smul]
    unfold AutomorphicCohomology.dExt
    change ∑ i, (T i *ᵥ AutomorphicCohomology.rightDerivative S (S.Y i) β x + U i *ᵥ ((I * E) *ᵥ h x)) = g x
    simp only [hu, Matrix.mulVec_mulVec, hT, hU, mv, Matrix.add_mulVec, Finset.sum_add_distrib]
    have z1 : ∑ i, (E * (ac i • KroneckerMultiplication (1 : Matrix (Finset ι) (Finset ι) ℂ) (1 : Matrix δ δ ℂ))) *ᵥ
        (AutomorphicCohomology.rightDerivative S (S.Y i) f (rr Z τ c x) - vc i • AutomorphicCohomology.rightDerivative S Z f (rr Z τ c x)) = 0 := by
      have e1 : KroneckerMultiplication (1 : Matrix (Finset ι) (Finset ι) ℂ) (1 : Matrix δ δ ℂ) = 1 := Matrix.one_kronecker_one
      simp only [← Matrix.mulVec_mulVec, e1, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_sum, smul_sub, smul_smul,
        Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [(lin f hfs _).1, show ∑ i, ac i * vc i = 1 by simpa [mul_comm] using hva, one_smul, sub_self, Matrix.mulVec_zero]
    have z2 : ∑ i, (E * (ac i • KroneckerMultiplication (1 : Matrix (Finset ι) (Finset ι) ℂ) (w.dW (S.Y i)))) *ᵥ h x = 0 := by
      rw [← Matrix.sum_mulVec, ← Finset.mul_sum, show ∑ i, ac i • KroneckerMultiplication (1 : Matrix (Finset ι) (Finset ι) ℂ) (w.dW (S.Y i)) = 0 from sC,
        mul_zero, Matrix.zero_mulVec]
    rw [z1, z2, zero_add, zero_add]
    simp only [← Matrix.mulVec_mulVec _ (I * E), ← Matrix.mulVec_sum, ← Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Finset.sum_sub_distrib]
    have e3 : ∑ i, vc i • ((I * E) *ᵥ (KroneckerMultiplication (eps ℂ i) (1 : Matrix δ δ ℂ) *ᵥ AutomorphicCohomology.rightDerivative S Z f (rr Z τ c x))) =
        (I * E) *ᵥ (E *ᵥ AutomorphicCohomology.rightDerivative S Z f (rr Z τ c x)) := by
      simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum, ← Matrix.smul_mulVec, ← Matrix.sum_mulVec]
      congr 1
      simp only [Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← Matrix.sum_mulVec]
      congr 1
      ext p q
      simp [hEd, KroneckerMultiplication, ev1, Matrix.sum_apply, Finset.sum_mul, mul_assoc]
    rw [e3, sub_add_eq_add_sub, ← Matrix.mulVec_add, ← Finset.sum_add_distrib]
    have e4 : ∑ i, (KroneckerMultiplication (eps ℂ i) (1 : Matrix δ δ ℂ) *ᵥ AutomorphicCohomology.rightDerivative S (S.Y i) f (rr Z τ c x) + KroneckerMultiplication (eps ℂ i) (w.dW (S.Y i)) *ᵥ h x) = g x :=
      (congrFun hd (rr Z τ c x)).trans (gc x)
    rw [e4, Matrix.mulVec_mulVec, mul_assoc, EE, mul_zero, Matrix.zero_mulVec, sub_zero]
    conv_rhs => rw [← Matrix.one_mulVec (g x), ← IE, Matrix.add_mulVec, ← Matrix.mulVec_mulVec _ E I, hgh x, Matrix.mulVec_zero, add_zero]

end ArtinGaloisProofs.WedgeCentralDirection
