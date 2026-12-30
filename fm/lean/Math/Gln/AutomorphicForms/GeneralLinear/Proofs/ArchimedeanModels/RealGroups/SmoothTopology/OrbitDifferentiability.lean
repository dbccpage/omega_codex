import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.JointOrbitDerivative

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OrbitDifferentiability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U curve1)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

section
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem word (A : UniformInfinitePlaces k 𝕜 ι) {O : Set Q} (hO : IsOpen O) (w : List (ι × Fin n × Fin n × Bool)) :
    ∀ Uf : Q → AdelicBoundedContinuous k n, Good Uf O → Good (fun x => archVectorDerivWord A w (Uf x)) O ∧ ∀ x ∈ O, ∀ e, fderiv ℝ (fun x => archVectorDerivWord A w (Uf x)) x e = archVectorDerivWord A w (fderiv ℝ Uf x e) := by
  induction w with
  | nil => exact fun Uf H => ⟨H, fun _ _ _ => rfl⟩
  | cons p w ih =>
    intro Uf H
    obtain ⟨hG, hD⟩ := ih Uf H
    have e1 : ∀ x ∈ O, archVectorDerivWord A (p :: w) (Uf x) = W (fun x => archVectorDerivWord A w (Uf x)) (T A p.1 (uv (LieAlgebraBasisMatrix 𝕜 p.2))) 0 x :=
      fun x hx => dR_Ri_eq_W A p.1 p.2 hG hO hx
    refine ⟨(good_W hG hO _ 0).congr e1, fun x hx e => ?_⟩
    have he : (fun x => archVectorDerivWord A (p :: w) (Uf x)) =ᶠ[𝓝 x] W (fun x => archVectorDerivWord A w (Uf x)) (T A p.1 (uv (LieAlgebraBasisMatrix 𝕜 p.2))) 0 := by
      filter_upwards [hO.mem_nhds hx] with y hy using e1 y hy
    rw [he.fderiv_eq, comm hG hO hx, ← dR_Ri_eq_W A p.1 p.2 (good_W hG hO 0 e) hO hx, ← fd_U hG hO hx, hD x hx]
    rfl
end

def ExtendedOrbitMap (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (v : AdelicBoundedContinuous k n) (y : V 𝕜 n) : AdelicBoundedContinuous k n := if h : IsUnit (Matrix.of y) then RepresentationAtInfinitePlace A i h.unit v else 0

def OO (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Set (V 𝕜 n) := {y | IsUnit (Matrix.of y)}

theorem OO_eq_U : OO 𝕜 n = U 𝕜 n := by
  ext y
  show IsUnit (Matrix.of y) ↔ (Matrix.of y).det ≠ 0
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem isOpen_orbitDomain : IsOpen (OO 𝕜 n) := by rw [OO_eq_U]; exact U_open

theorem Ub_vl_eq_Ri (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (v : AdelicBoundedContinuous k n) (h : GL (Fin n) 𝕜) : ExtendedOrbitMap A i v (vl h) = RepresentationAtInfinitePlace A i h v := by
  have hu : IsUnit (Matrix.of (vl h)) := h.isUnit
  unfold ExtendedOrbitMap
  rw [dif_pos hu]
  congr 2
  exact Units.ext rfl

theorem contDiff_mul_affinePlaceMap (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : ContDiff ℝ ∞ (fun z : ArchimedeanMatrixSpace₂ k n × V 𝕜 n => ue (Matrix.of z.1 * Matrix.of (P A i z.2))) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  show ContDiff ℝ ∞ fun z : ArchimedeanMatrixSpace₂ k n × V 𝕜 n => (Matrix.of z.1 * Matrix.of (P A i z.2)) a b
  simp only [Matrix.mul_apply, Matrix.of_apply]
  refine ContDiff.sum fun c _ => ContDiff.mul ?_ ?_
  · exact (contDiff_apply_apply ℝ (RankinSelbergDefinitions.EE k) a c).comp contDiff_fst
  · exact (contDiff_apply_apply ℝ (RankinSelbergDefinitions.EE k) c b).comp ((contDiff_affinePlaceMap_arch A i).comp contDiff_snd)

theorem good_extendedOrbitMap (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) : Good (ExtendedOrbitMap A i v) (OO 𝕜 n) := by
  have h := ContDiffOn.comp (contDiffOn_ob_of_Sm hv) (contDiff_mul_affinePlaceMap A i).contDiffOn (s := InvertibleMatricesProd k n (OO 𝕜 n)) (fun z hz => by
    obtain ⟨u, hu⟩ := hz.1
    obtain ⟨h, hh⟩ := hz.2
    have e2 : z.2 = vl h := by show z.2 = uv h.val; rw [hh]; rfl
    show IsUnit (Matrix.of z.1 * Matrix.of (P A i z.2))
    rw [e2, affinePlaceMap_apply_toMatrix]
    exact hz.1.mul (A.infinitePlaceEmbedding₃ i h).isUnit)
  refine h.congr fun z hz => ?_
  obtain ⟨u, hu⟩ := hz.1
  obtain ⟨h, hh⟩ := hz.2
  have e2 : z.2 = vl h := by show z.2 = uv h.val; rw [hh]; rfl
  show RankinSelbergDefinitions.orb (ExtendedOrbitMap A i v z.2) (Matrix.of z.1) = RankinSelbergDefinitions.orb v (Matrix.of z.1 * Matrix.of (P A i z.2))
  rw [e2, Ub_vl_eq_Ri, affinePlaceMap_apply_toMatrix, ← hu]
  show _ = RankinSelbergDefinitions.orb v (u.val * (A.infinitePlaceEmbedding₃ i h).val)
  rw [← Units.val_mul, orb_u, orb_u, map_mul, rightTranslate_mul_eq_comp]
  rfl

theorem main : SmoothVectors₃.AllRightTranslationProperties → SmoothVectorsStableUnderDerivatives → TranslateDerivativesSmooth := by
  intro _ hA k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 hcs h𝒱 i w v hv
  have hs : IsSmoothVector₃ v := ((h𝒱 v).1 hv).2
  obtain ⟨hG, hD⟩ := word A isOpen_orbitDomain w (ExtendedOrbitMap A i v) (good_extendedOrbitMap A i hs)
  refine ⟨hG.cd.congr fun y hy => ?_, fun p g => ?_⟩
  · have hy' : IsUnit (Matrix.of y) := hy
    simp only [dif_pos hy', ExtendedOrbitMap]
  · have hg : vl g ∈ OO 𝕜 f.n := g.isUnit
    have hc := curve1 g (LieAlgebraBasisMatrix 𝕜 p)
    have h0 : vl (g * ex (LieAlgebraBasisMatrix 𝕜 p) 0) = vl g := by rw [ex_zero, mul_one]
    have k1 := hasFDerivAt_of_jointOrbitMap hG isOpen_orbitDomain hg
    have k2 := hasFDerivAt_of_jointOrbitMap (good_extendedOrbitMap A i hs) isOpen_orbitDomain hg
    rw [← h0] at k1 k2
    have d1 := k1.comp_hasDerivAt (0 : ℝ) hc
    have d2 := k2.comp_hasDerivAt (0 : ℝ) hc
    rw [h0] at d1 d2
    have t := ((hA k 𝕜 μ ι A f M 𝒰 𝒱 hcs h𝒱 v hv).2.2 i p).2.2.1 g
    have e2 : (ExtendedOrbitMap A i v ∘ fun t : ℝ => vl (g * ex (LieAlgebraBasisMatrix 𝕜 p) t)) = fun t : ℝ => RepresentationAtInfinitePlace A i (g * ex (LieAlgebraBasisMatrix 𝕜 p) t) v := funext fun t => Ub_vl_eq_Ri A i v _
    rw [e2] at d2
    have u2 := d2.unique t
    have e1 : ((fun x => archVectorDerivWord A w (ExtendedOrbitMap A i v x)) ∘ fun t : ℝ => vl (g * ex (LieAlgebraBasisMatrix 𝕜 p) t)) = fun t : ℝ => archVectorDerivWord A w (RepresentationAtInfinitePlace A i (g * ex (LieAlgebraBasisMatrix 𝕜 p) t) v) :=
      funext fun t => congrArg (archVectorDerivWord A w) (Ub_vl_eq_Ri A i v _)
    rw [e1] at d1
    have key := hD (vl g) hg (uv (g.val * LieAlgebraBasisMatrix 𝕜 p))
    rw [(hasFDerivAt_of_jointOrbitMap hG isOpen_orbitDomain hg).fderiv, (hasFDerivAt_of_jointOrbitMap (good_extendedOrbitMap A i hs) isOpen_orbitDomain hg).fderiv, u2] at key
    rw [key] at d1
    exact d1

end GeneralLinearForms.Proofs₂.OrbitDifferentiability
