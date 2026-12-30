import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.DerivativeTranslation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OrbitDifferentiability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U curve1)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def W (Uf : Q → AdelicBoundedContinuous k n) (Z : ArchimedeanMatrixSpace₂ k n) (e : Q) (x : Q) : AdelicBoundedContinuous k n := fderiv ℝ (JointOrbitMap Uf) (ue 1, x) (Z, e)

theorem JJ_W_eq_fderiv {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) (Z : ArchimedeanMatrixSpace₂ k n) (e : Q) {z : ArchimedeanMatrixSpace₂ k n × Q} (hz : z ∈ InvertibleMatricesProd k n O) :
    JointOrbitMap (W Uf Z e) z = fderiv ℝ (JointOrbitMap Uf) z (mulLeftRightCLM 1 (Matrix.of Z) z.1, e) := by
  obtain ⟨u, hu⟩ := hz.1
  obtain ⟨z1, z2⟩ := z
  have hu' : z1 = ue u.val := by simp only at hu; rw [hu]; rfl
  subst hu'
  show ob (W Uf Z e z2) (ue u.val) = _
  rw [ob_ue_eq_Rt_jE, W, inv H hO u hz.2 Z e]
  congr 2
  simp [mulLeftRightCLM_apply]
  rfl

theorem contDiffOn_fderiv_jointOrbitMap {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) : ContDiffOn ℝ ∞ (fderiv ℝ (JointOrbitMap Uf)) (InvertibleMatricesProd k n O) :=
  ContDiffOn.fderiv_of_isOpen H (isOpen_jointDomain hO) (by simp)

theorem contDiff_mulLeftRightCLM_prod_const (Z : ArchimedeanMatrixSpace₂ k n) (e : Q) : ContDiff ℝ ∞ (fun z : ArchimedeanMatrixSpace₂ k n × Q => (mulLeftRightCLM 1 (Matrix.of Z) z.1, e)) :=
  ((mulLeftRightCLM 1 (Matrix.of Z)).contDiff.comp contDiff_fst).prodMk contDiff_const

theorem good_W {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) (Z : ArchimedeanMatrixSpace₂ k n) (e : Q) : Good (W Uf Z e) O :=
  ((contDiffOn_fderiv_jointOrbitMap H hO).clm_apply (contDiff_mulLeftRightCLM_prod_const Z e).contDiffOn).congr fun _ hz => JJ_W_eq_fderiv H hO Z e hz

theorem Good.congr {Uf Uf' : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (h : ∀ x ∈ O, Uf' x = Uf x) : Good Uf' O :=
  ContDiffOn.congr H fun z hz => by show ob _ _ = ob _ _; rw [h z.2 hz.2]

theorem hasFDerivAt_of_jointOrbitMap {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) {x : Q} (hx : x ∈ O) :
    HasFDerivAt Uf ((fderiv ℝ (JointOrbitMap Uf) (ue 1, x)).comp (ContinuousLinearMap.inr ℝ (ArchimedeanMatrixSpace₂ k n) Q)) x := by
  have h1 : HasFDerivAt (fun x : Q => (ue (1 : MM k n), x)) (ContinuousLinearMap.inr ℝ (ArchimedeanMatrixSpace₂ k n) Q) x := hasFDerivAt_prodMk_right _ x
  have h := (H.hd hO (one_mem hx)).comp x h1
  have e : (JointOrbitMap Uf ∘ fun x : Q => (ue (1 : MM k n), x)) = Uf := funext fun x => jointOrbitMap_one Uf x
  rwa [e] at h

theorem fd_U {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) {x : Q} (hx : x ∈ O) (e : Q) : fderiv ℝ Uf x e = W Uf 0 e x := by
  rw [(hasFDerivAt_of_jointOrbitMap H hO hx).fderiv]; rfl

theorem Good.cd {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) : ContDiffOn ℝ ∞ Uf O := by
  have h2 : ContDiffOn ℝ ∞ (fun x : Q => (ue (1 : MM k n), x)) O := (contDiff_const.prodMk contDiff_id).contDiffOn
  have h := ContDiffOn.comp H h2 (fun x hx => one_mem hx)
  exact h.congr fun x _ => (jointOrbitMap_one Uf x).symm

theorem dR_Ri_eq_W (A : UniformInfinitePlaces k 𝕜 ι) (j : ι) (p : Fin n × Fin n × Bool) {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) {x : Q} (hx : x ∈ O) :
    vectorDerivative (RepresentationAtInfinitePlace A j) p (Uf x) = W Uf (T A j (uv (LieAlgebraBasisMatrix 𝕜 p))) 0 x := by
  have hc : HasDerivAt (fun t : ℝ => (P A j (vl (ex (LieAlgebraBasisMatrix 𝕜 p) t)), x)) (T A j (uv (LieAlgebraBasisMatrix 𝕜 p)), (0 : Q)) 0 :=
    (P_der A j (LieAlgebraBasisMatrix 𝕜 p)).prodMk (hasDerivAt_const 0 x)
  have h0 : (P A j (vl (ex (LieAlgebraBasisMatrix 𝕜 p) 0)), x) = (ue (1 : MM k n), x) := by rw [ex_zero, affinePlaceMap_apply_toMatrix]; simp
  have hd := H.hd hO (one_mem (k := k) (n := n) hx)
  rw [← h0] at hd
  have h := hd.comp_hasDerivAt (0 : ℝ) hc
  rw [h0] at h
  rw [derivedAction_eq_deriv_basis]
  have e : (fun t : ℝ => RepresentationAtInfinitePlace A j (ex (LieAlgebraBasisMatrix 𝕜 p) t) (Uf x)) = JointOrbitMap Uf ∘ fun t : ℝ => (P A j (vl (ex (LieAlgebraBasisMatrix 𝕜 p) t)), x) :=
    funext fun t => Ri_eq_ob A j _ _
  rw [e, h.deriv]; rfl

theorem WW {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) {x : Q} (hx : x ∈ O) (Z Z' : ArchimedeanMatrixSpace₂ k n) (e e' : Q) :
    W (W Uf Z e) Z' e' x = fderiv ℝ (fderiv ℝ (JointOrbitMap Uf)) (ue 1, x) (Z', e') (Z, e) + fderiv ℝ (JointOrbitMap Uf) (ue 1, x) (mulLeftRightCLM 1 (Matrix.of Z) Z', 0) := by
  have hm := one_mem (k := k) (n := n) hx
  have h1 : HasFDerivAt (fderiv ℝ (JointOrbitMap Uf)) (fderiv ℝ (fderiv ℝ (JointOrbitMap Uf)) (ue 1, x)) (ue (1 : MM k n), x) :=
    (((contDiffOn_fderiv_jointOrbitMap H hO).contDiffAt ((isOpen_jointDomain hO).mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ArchimedeanMatrixSpace₂ k n × Q => (mulLeftRightCLM 1 (Matrix.of Z) z.1, e))
      (((mulLeftRightCLM 1 (Matrix.of Z)).comp (ContinuousLinearMap.fst ℝ (ArchimedeanMatrixSpace₂ k n) Q)).prod (0 : ArchimedeanMatrixSpace₂ k n × Q →L[ℝ] Q)) (ue (1 : MM k n), x) :=
    (((mulLeftRightCLM 1 (Matrix.of Z)).comp (ContinuousLinearMap.fst ℝ (ArchimedeanMatrixSpace₂ k n) Q)).hasFDerivAt).prodMk (hasFDerivAt_const e _)
  have h3 := h1.clm_apply h2
  have he : JointOrbitMap (W Uf Z e) =ᶠ[𝓝 (ue (1 : MM k n), x)] fun z => fderiv ℝ (JointOrbitMap Uf) z (mulLeftRightCLM 1 (Matrix.of Z) z.1, e) := by
    filter_upwards [(isOpen_jointDomain hO).mem_nhds hm] with z hz using JJ_W_eq_fderiv H hO Z e hz
  have hZ : mulLeftRightCLM 1 (Matrix.of Z) (ue (1 : MM k n)) = Z := by
    show ue (1 * 1 * Matrix.of Z) = Z
    simp
    rfl
  show fderiv ℝ (JointOrbitMap (W Uf Z e)) (ue 1, x) (Z', e') = _
  rw [(h3.congr_of_eventuallyEq he).fderiv]
  simp [add_comm, hZ]

theorem comm {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) {x : Q} (hx : x ∈ O) (Z : ArchimedeanMatrixSpace₂ k n) (e : Q) :
    fderiv ℝ (W Uf Z 0) x e = W (W Uf 0 e) Z 0 x := by
  rw [fd_U (good_W H hO Z 0) hO hx, WW H hO hx, WW H hO hx]
  have hs : IsSymmSndFDerivAt ℝ (JointOrbitMap Uf) (ue (1 : MM k n), x) := (H.at hO (one_mem hx)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))
  have h := hs (0, e) (Z, 0)
  have z1 : mulLeftRightCLM 1 (Matrix.of (0 : ArchimedeanMatrixSpace₂ k n)) Z = 0 := by
    show ue (1 * Matrix.of Z * 0) = 0
    simp; rfl
  rw [map_zero, z1]
  exact congrArg (· + _) h

end GeneralLinearForms.Proofs₂.OrbitDifferentiability
