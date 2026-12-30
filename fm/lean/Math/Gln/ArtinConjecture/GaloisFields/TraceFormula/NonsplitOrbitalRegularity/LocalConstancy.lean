import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalRegularity.Nonvanishing
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_reg
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertOrbitStepZero (nRow_mul nRow_zero nRow_cont)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

section
variable {n r j L : ℕ}

def wF (n r j L : ℕ) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    (Fin L → Q.y.K) × (Q.SectionCoordinates n r (j - 1) × (Fin r → Q.x.K)) → Matrix (Fin n) (Fin n) Q.x.K := fun q =>
  Q.nRow n r j (-q.2.2) * M⁻¹ * (Q.uP n r (j - 1) q.2.1).adjugate * Q.nRow n r j (-(Q.δv • Q.zc r L q.1)) *
    (Q.uP n r (j - 1) q.2.1 * M * Q.nRow n r j q.2.2)

def F2 (n r j : ℕ) (M : Matrix (Fin n) (Fin n) Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K × (Fin r → Q.x.K) → Matrix (Fin n) (Fin n) Q.x.K := fun q =>
  (M * Q.nRow n r j q.2) * q.1 * Q.entrywiseConjugate (Q.nRow n r j (-q.2) * M⁻¹)

theorem F2_cont (M : Matrix (Fin n) (Fin n) Q.x.K) : Continuous (F2 Q n r j M) := by
  have hN : Continuous fun x : Fin r → Q.x.K => Q.nRow n r j x := nRow_cont Q
  exact ((continuous_const.matrix_mul (hN.comp continuous_snd)).matrix_mul continuous_fst).matrix_mul
      ((ArtinGaloisProofs.InertOrbitalIntegrability.jj.cont_bar Q).comp ((hN.comp continuous_snd.neg).matrix_mul continuous_const))

theorem uP_cont : Continuous fun p : Q.SectionCoordinates n r (j - 1) => Q.uP n r (j - 1) p := by
  have := ArtinGaloisProofs.InertOrbitalIntegrability.jj.continuous_stabiliserQuotientSection Q (n := n) (r := r) (j := j - 1)
  exact this

theorem wF_cont (M : Matrix (Fin n) (Fin n) Q.x.K) : Continuous (wF Q n r j L M) := by
  have hN : Continuous fun x : Fin r → Q.x.K => Q.nRow n r j x := nRow_cont Q
  have hu := uP_cont Q (n := n) (r := r) (j := j)
  have h1 : Continuous fun q : (Fin L → Q.y.K) × (Q.SectionCoordinates n r (j - 1) × (Fin r → Q.x.K)) => Q.nRow n r j (-q.2.2) :=
    hN.comp (continuous_snd.comp continuous_snd).neg
  have h2 : Continuous fun q : (Fin L → Q.y.K) × (Q.SectionCoordinates n r (j - 1) × (Fin r → Q.x.K)) => Q.uP n r (j - 1) q.2.1 :=
    hu.comp (continuous_fst.comp continuous_snd)
  have hz : Continuous fun q : (Fin L → Q.y.K) × (Q.SectionCoordinates n r (j - 1) × (Fin r → Q.x.K)) => Q.zc r L q.1 :=
    (continuous_zeroExtension Q).comp continuous_fst
  have h3 : Continuous fun q : (Fin L → Q.y.K) × (Q.SectionCoordinates n r (j - 1) × (Fin r → Q.x.K)) =>
      Q.nRow n r j (-(Q.δv • Q.zc r L q.1)) := hN.comp (hz.const_smul Q.δv).neg
  have h4 : Continuous fun q : (Fin L → Q.y.K) × (Q.SectionCoordinates n r (j - 1) × (Fin r → Q.x.K)) => Q.nRow n r j q.2.2 :=
    hN.comp (continuous_snd.comp continuous_snd)
  have h5 := h2.matrix_adjugate
  have h6 := ((h1.matrix_mul (continuous_const (y := M⁻¹))).matrix_mul h5).matrix_mul h3
  have h7 := (h2.matrix_mul (continuous_const (y := M))).matrix_mul h4
  exact h6.matrix_mul h7

theorem uP_det (hrn : r ≤ n) (hrj : r < j) (p : Q.SectionCoordinates n r (j - 1)) : (Q.uP n r (j - 1) p).det = 1 :=
  ArtinGaloisProofs.InertOrbitalIntegrability.u_det Q hrn (by omega) _ _ _ _

theorem wF_zero (hrn : r ≤ n) (hrj : r < j) (M : Matrix (Fin n) (Fin n) Q.x.K) (hM : IsUnit M.det)
    (q : Q.SectionCoordinates n r (j - 1) × (Fin r → Q.x.K)) : wF Q n r j L M (0, q) = 1 := by
  simp only [wF]
  rw [columnVector_zero, smul_zero, neg_zero, nRow_zero, Matrix.mul_one]
  rw [show Q.nRow n r j (-q.2) * M⁻¹ * (Q.uP n r (j - 1) q.1).adjugate * (Q.uP n r (j - 1) q.1 * M * Q.nRow n r j q.2) =
    Q.nRow n r j (-q.2) * (M⁻¹ * (((Q.uP n r (j - 1) q.1).adjugate * Q.uP n r (j - 1) q.1) * (M * Q.nRow n r j q.2))) by
      simp only [Matrix.mul_assoc]]
  rw [adjugate_mul, uP_det Q hrn hrj, one_smul, Matrix.one_mul, ← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ hM,
    Matrix.one_mul, nRow_neg' Q hrj]

theorem wF_key (hrn : r ≤ n) (hrj : r < j) (M : Matrix (Fin n) (Fin n) Q.x.K) (hM : IsUnit M.det)
    (p : Q.SectionCoordinates n r (j - 1)) (x : Fin r → Q.x.K) (Δ : Fin L → Q.y.K) :
    Q.uP n r (j - 1) p * M * Q.nRow n r j x * wF Q n r j L M (Δ, (p, x)) =
      Q.nRow n r j (-(Q.δv • Q.zc r L Δ)) * (Q.uP n r (j - 1) p * M * Q.nRow n r j x) := by
  simp only [wF]
  rw [show Q.uP n r (j - 1) p * M * Q.nRow n r j x * (Q.nRow n r j (-x) * M⁻¹ * (Q.uP n r (j - 1) p).adjugate *
    Q.nRow n r j (-(Q.δv • Q.zc r L Δ)) * (Q.uP n r (j - 1) p * M * Q.nRow n r j x)) =
    Q.uP n r (j - 1) p * (M * ((Q.nRow n r j x * Q.nRow n r j (-x)) * (M⁻¹ * ((Q.uP n r (j - 1) p).adjugate *
      (Q.nRow n r j (-(Q.δv • Q.zc r L Δ)) * (Q.uP n r (j - 1) p * M * Q.nRow n r j x)))))) by
    simp only [Matrix.mul_assoc]]
  rw [nRow_neg Q hrj, Matrix.one_mul, ← Matrix.mul_assoc M M⁻¹, mul_nonsing_inv _ hM, Matrix.one_mul,
    ← Matrix.mul_assoc (Q.uP n r (j - 1) p) (Q.uP n r (j - 1) p).adjugate, mul_adjugate, uP_det Q hrn hrj, one_smul,
    Matrix.one_mul]

theorem act_mem_image_tsupport_prod (hrj : r < j) (M : Matrix (Fin n) (Fin n) Q.x.K) (hM : IsUnit M.det)
    {η : (Fin r → Q.x.K) → ℂ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (T : Matrix (Fin n) (Fin n) Q.x.K) (p : Q.SectionCoordinates n r (j - 1)) (x : Fin r → Q.x.K) (hx : η x ≠ 0)
    (hΦx : Φ (Q.act (Q.act T (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x)) ≠ 0) :
    Q.act T (Q.uP n r (j - 1) p) ∈ F2 Q n r j M '' (tsupport Φ ×ˢ tsupport η) := by
  refine ⟨(Q.act (Q.act T (Q.uP n r (j - 1) p * M)) (Q.nRow n r j x), x),
    ⟨subset_tsupport _ hΦx, subset_tsupport _ hx⟩, ?_⟩
  have hNu : IsUnit (Q.nRow n r j x).det :=
    IsUnit.of_mul_eq_one (Q.nRow n r j (-x)).det (by rw [← det_mul, nRow_neg Q hrj, det_one])
  have hB : IsUnit (M * Q.nRow n r j x).det := by rw [det_mul]; exact hM.mul hNu
  have hBinv : (M * Q.nRow n r j x)⁻¹ = Q.nRow n r j (-x) * M⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (nRow_neg Q hrj x)]
  simp only [F2]
  rw [act_back Q T (Q.uP n r (j - 1) p) (M * Q.nRow n r j x) hB, hBinv, act_act_eq_act_mul]
  simp only [Matrix.mul_assoc]

end

theorem lc_of_shift {Y Z : Type} [TopologicalSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y] (f : Y → Z)
    (U : Set Y) (hU : U ∈ 𝓝 (0 : Y)) (h : ∀ y Δ, Δ ∈ U → f (y + Δ) = f y) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y0
  have ht : Tendsto (fun y : Y => y - y0) (𝓝 y0) (𝓝 0) := by
    have := (continuous_sub_right y0).tendsto y0
    rwa [sub_self] at this
  filter_upwards [ht hU] with y hy
  have e := h y0 (y - y0) hy
  rwa [add_sub_cancel] at e

theorem hasCompactSupport_of_subset_compact {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : Y → ℂ) (K : Set Y) (hK : IsCompact K)
    (h : ∀ y, f y ≠ 0 → y ∈ K) : HasCompactSupport f :=
  HasCompactSupport.intro hK fun y hy => by
    by_contra hne
    exact hy (h y hne)

end ArtinGaloisProofs.a5y_reg
