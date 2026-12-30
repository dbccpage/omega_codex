import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaConvergence.SupportBound
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_conv
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

open ArtinGaloisProofs.InertUnramifiedVector (det_deltaUnitriangular σe σδ cont_cAt)
open ArtinGaloisProofs.WhittakerOfAverage (continuous_unipotentSection₃)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}
local instance : BorelSpace Q.y.K := ⟨rfl⟩

theorem bar_neg {l p : ℕ} (A : Matrix (Fin l) (Fin p) Q.x.K) : Q.entrywiseConjugate (-A) = -Q.entrywiseConjugate A :=
  Matrix.ext fun _ _ => map_neg Q.σ _

theorem pt_inv {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (hr : r ≤ n)
    (g : Q.x.G r) : ∃ ε : ℝ, 0 < ε ∧
      ∀ (hy : Q.y.G r) (X Z : Fin (n - r) → Fin r → Q.y.K) (b : Tri (n - r) → Q.y.K),
        (∀ i, ‖Z i ᵥ* hy.val‖ ≤ ε) →
          Φ (pt Q n (X + Z) b (Q.up hy.val * g.val)) = Φ (pt Q n X b (Q.up hy.val * g.val)) := by
  obtain ⟨K, R, hK, hsupp⟩ := supp_le Q hΦ hr g
  obtain ⟨V, hV, hinv⟩ := hΦ.2.1
  let Wm : (Fin (n - r) → Fin r → Q.y.K) → (Tri (n - r) → Q.y.K) → Matrix (Fin (n - r)) (Fin r) Q.x.K :=
    fun ZH b => -(HMul.hMul (HMul.hMul (adjugate (Q.unipotentQuotientRepresentative b)) (Q.δv • Q.up (Matrix.of ZH))) g.val)
  let Gm : (Fin (n - r) → Fin r → Q.y.K) → (Tri (n - r) → Q.y.K) → Matrix (Fin n) (Fin n) Q.x.K :=
    fun ZH b => (Matrix.fromBlocks 1 0 (Wm ZH b) 1).submatrix (eN hr).symm (eN hr).symm
  have cG : Continuous fun p : (Fin (n - r) → Fin r → Q.y.K) × (Tri (n - r) → Q.y.K) => Gm p.1 p.2 := by
    refine Continuous.matrix_submatrix (Continuous.matrix_fromBlocks continuous_const continuous_const ?_
      continuous_const) _ _
    refine ((((continuous_unipotentSection₃ Q).comp continuous_snd).matrix_adjugate.matrix_mul ?_).matrix_mul continuous_const).neg
    refine continuous_matrix fun i j => ?_
    exact continuous_const.mul (Q.e.cont.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)))
  have h0 : ∀ b, Gm 0 b = 1 := fun b => by
    have : Q.δv • Q.up (Matrix.of (0 : Fin (n - r) → Fin r → Q.y.K)) = 0 := Matrix.ext fun i j => by
      show Q.δv * Q.e.f 0 = 0
      rw [map_zero, mul_zero]
    simp only [Gm, Wm, this, Matrix.mul_zero, Matrix.zero_mul, neg_zero, Matrix.fromBlocks_one]
    exact Matrix.submatrix_one_equiv _
  have hev : ∀ᶠ ZH in 𝓝 (0 : Fin (n - r) → Fin r → Q.y.K), ∀ b ∈ K, Gm ZH b ∈ V :=
    hK.eventually_forall_of_forall_eventually fun b _ => cG.continuousAt.preimage_mem_nhds (by
      show V ∈ 𝓝 (Gm 0 b)
      rw [h0]; exact hV)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, by positivity, fun hy X Z b hZ => ?_⟩
  set a := Q.up hy.val * g.val with ha
  by_cases hb : b ∈ K
  · have hd : dist (fun i => Z i ᵥ* hy.val) 0 < ε := by
      rw [dist_zero_right]
      exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 hZ).trans_lt (by linarith)
    have hm := hball hd b hb
    rw [← hinv (pt Q n X b a) _ hm]
    congr 1
    have hadet : a.det ≠ 0 := GeneralLinearGroup.det_ne_zero (upG Q hy * g)
    refine ((Matrix.reindex (eN hr).symm (eN hr).symm).injective ?_)
    simp only [Matrix.reindex_apply, Equiv.symm_symm]
    have hW : Wm (fun i => Z i ᵥ* hy.val) b = -(HMul.hMul (HMul.hMul (adjugate (Q.unipotentQuotientRepresentative b)) (Q.δv • Q.up (Matrix.of Z))) a) := by
      show -(_) = -(_)
      rw [show (Matrix.of fun i => Z i ᵥ* hy.val) = HMul.hMul (Matrix.of Z) hy.val from rfl,
        show Q.up (HMul.hMul (Matrix.of Z) hy.val) = HMul.hMul (Q.up (Matrix.of Z)) (Q.up hy.val) from Matrix.map_mul]
      simp only [a, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    have hGs : (Gm (fun i => Z i ᵥ* hy.val) b).submatrix (eN hr) (eN hr) =
        Matrix.fromBlocks 1 0 (Wm (fun i => Z i ᵥ* hy.val) b) 1 := by
      simp only [Gm, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    have hGi : (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) Q.x.K) 0 (Wm (fun i => Z i ᵥ* hy.val) b) 1)⁻¹ =
        Matrix.fromBlocks 1 0 (-(Wm (fun i => Z i ᵥ* hy.val) b)) 1 :=
      Matrix.inv_eq_right_inv (by rw [Matrix.fromBlocks_multiply]; simp)
    rw [QL.act, ← Matrix.submatrix_mul_equiv _ _ _ (eN hr) _, ← Matrix.submatrix_mul_equiv _ _ _ (eN hr) _,
      ← Matrix.inv_submatrix_equiv, QL.entrywiseConjugate, Matrix.submatrix_map, hGs, hGi, sub_pt Q _ _ _ hadet,
      sub_pt Q _ _ _ hadet, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.map_one _ (map_zero Q.σ) (map_one Q.σ), Matrix.map_zero _ (map_zero Q.σ), Matrix.one_mul,
      Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1
    have hU : IsUnit (Q.unipotentQuotientRepresentative b).det := by rw [det_deltaUnitriangular]; exact isUnit_one
    have hUi : (Q.unipotentQuotientRepresentative b)⁻¹ = adjugate (Q.unipotentQuotientRepresentative b) := by rw [Matrix.inv_def, det_deltaUnitriangular, Ring.inverse_one, one_smul]
    have hbadj : Q.entrywiseConjugate (adjugate (Q.unipotentQuotientRepresentative b)) = adjugate (Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b)) := Q.σ.toRingHom.map_adjugate _
    have hbδ : Q.entrywiseConjugate (Q.δv • Q.up (Matrix.of Z)) = -(Q.δv • Q.up (Matrix.of Z)) := Matrix.ext fun i j => by
      show Q.σ (Q.δv * Q.e.f (Z i j)) = -(Q.δv * Q.e.f (Z i j))
      rw [map_mul, σδ Q, σe Q, neg_mul]
    have hbdet : (Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b)).det = 1 := by
      rw [show Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b) = Q.σ.toRingHom.mapMatrix (Q.unipotentQuotientRepresentative b) from rfl, ← RingHom.map_det, det_deltaUnitriangular, map_one]
    have hbW : (Wm (fun i => Z i ᵥ* hy.val) b).map Q.σ =
        HMul.hMul (HMul.hMul (adjugate (Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b))) (Q.δv • Q.up (Matrix.of Z))) (Q.entrywiseConjugate a) := by
      rw [hW]
      show Q.entrywiseConjugate _ = _
      rw [bar_neg, bar_mul, bar_mul, hbadj, hbδ, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    have hup : (2 * Q.δv) • Q.up (Matrix.of (X + Z)) =
        (2 * Q.δv) • Q.up (Matrix.of X) + Q.δv • Q.up (Matrix.of Z) + Q.δv • Q.up (Matrix.of Z) :=
      Matrix.ext fun i j => by
        show 2 * Q.δv * Q.e.f (X i j + Z i j) = 2 * Q.δv * Q.e.f (X i j) + Q.δv * Q.e.f (Z i j) + Q.δv * Q.e.f (Z i j)
        rw [map_add]; ring
    rw [hbW, hW, hUi, neg_neg, hup, ArtinGaloisProofs.InertUnramifiedVector.X]
    have e1 : HMul.hMul (HMul.hMul (HMul.hMul (adjugate (Q.unipotentQuotientRepresentative b)) (Q.δv • Q.up (Matrix.of Z))) a) (a⁻¹ * Q.entrywiseConjugate a) =
        HMul.hMul (HMul.hMul (adjugate (Q.unipotentQuotientRepresentative b)) (Q.δv • Q.up (Matrix.of Z))) (Q.entrywiseConjugate a) := by
      rw [Matrix.mul_assoc _ a, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hadet)]
    have e2 : adjugate (Q.unipotentQuotientRepresentative b) * Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b) * adjugate (Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b)) = adjugate (Q.unipotentQuotientRepresentative b) := by
      rw [Matrix.mul_assoc, mul_adjugate, hbdet, one_smul, Matrix.mul_one]
    rw [e1, ← Matrix.mul_assoc (adjugate (Q.unipotentQuotientRepresentative b) * Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b)), ← Matrix.mul_assoc (adjugate (Q.unipotentQuotientRepresentative b) * Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b)), e2]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  · have h1 : ∀ X, Φ (pt Q n X b a) = 0 := fun X => by_contra fun h => hb (hsupp hy X b h).1
    rw [h1, h1]

def rows (p : Fin (n - r - 1) × Fin r → Q.y.K) (xr : Fin r → Q.y.K) : Fin (n - r) → Fin r → Q.y.K :=
  fun i => if h : i.val < n - r - 1 then (fun c => p (⟨i.val, h⟩, c)) else xr

theorem Fa_add_eq_of_norm_vecMul_le {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (hr : r < n)
    (g : Q.x.G r) : ∃ ε : ℝ, 0 < ε ∧ ∀ (hy : Q.y.G r) (xr z : Fin r → Q.y.K), ‖z ᵥ* hy.val‖ ≤ ε →
      Q.InertPartialOrbitalIntegral n r Φ (upG Q hy * g).val (xr + z) = Q.InertPartialOrbitalIntegral n r Φ (upG Q hy * g).val xr := by
  obtain ⟨ε, hε, h⟩ := pt_inv Q hΦ hr.le g
  refine ⟨ε, hε, fun hy xr z hz => ?_⟩
  show _ * _ = _ * _
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun p => congrArg (· * _) ?_))
  show Φ (pt Q n (rows Q p.1 (xr + z)) p.2 (Q.up hy.val * g.val)) = Φ (pt Q n (rows Q p.1 xr) p.2 (Q.up hy.val * g.val))
  rw [← h hy (rows Q p.1 xr) (fun i => if i.val < n - r - 1 then 0 else z) p.2 fun i => by
    split_ifs <;> simp [hz, hε.le]]
  congr 2
  funext i c
  simp only [rows, Pi.add_apply]
  split_ifs <;> simp

theorem Fa_support_and_norm_le {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (hr : r < n)
    (g : Q.x.G r) : ∃ (R : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (hy : Q.y.G r) (xr : Fin r → Q.y.K) (T : ℕ),
      (∀ v : Fin r → Q.y.K, ‖v‖ ≤ (Q.y.q : ℝ) ^ T * ‖v ᵥ* hy.val‖) → ‖hy.val.det‖ ≤ (Q.y.q : ℝ) ^ T →
      (Q.InertPartialOrbitalIntegral n r Φ (upG Q hy * g).val xr ≠ 0 → ‖xr ᵥ* hy.val‖ ≤ (Q.y.q : ℝ) ^ R) ∧
      ‖Q.InertPartialOrbitalIntegral n r Φ (upG Q hy * g).val xr‖ ≤ C * ((Q.y.q : ℝ) ^ (2 * n + (n - r - 1) * r)) ^ T := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  obtain ⟨K, R, hK, hsupp⟩ := supp_le Q hΦ hr.le g
  obtain ⟨M, hM, hΦM⟩ := test_bdd Q hΦ
  obtain ⟨C1, hC1, hvol⟩ := box_le Q.Dy (Fin (n - r - 1) × Fin r) R
  have hq := q1 Q.y
  let S2 : Set (Tri (n - r) → Q.y.K) := {b | ∀ p, ‖b p‖ ≤ (Q.y.q : ℝ) ^ R}
  let P1 := Measure.pi fun _ : Fin (n - r - 1) × Fin r => Q.Dy.dx
  let P2 := Measure.pi fun _ : Tri (n - r) => Q.Dy.dx
  refine ⟨R, (max 1 ‖g.val.det‖) ^ n * M * C1 * P2.real S2, by positivity, fun hy xr T hT hD => ?_⟩
  let f : (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K) → ℂ := fun p =>
    Φ (pt Q n (rows Q p.1 xr) p.2 (Q.up hy.val * g.val)) *
      conj ((Q.Dy.ψ (∑ q : Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
  have hFa : Q.InertPartialOrbitalIntegral n r Φ (upG Q hy * g).val xr =
      ((‖(upG Q hy * g).val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) * ∫ p, f p ∂(P1.prod P2) := rfl
  let S1 : Set (Fin (n - r - 1) × Fin r → Q.y.K) := {p | ∀ i, ‖p i‖ ≤ (Q.y.q : ℝ) ^ (R + T)}
  have hrow : ∀ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K), f p ≠ 0 →
      p ∈ S1 ×ˢ S2 ∧ ‖xr ᵥ* hy.val‖ ≤ (Q.y.q : ℝ) ^ R := fun p hp => by
    obtain ⟨-, hb, hX⟩ := hsupp hy _ _ (left_ne_zero_of_mul hp)
    have hX' : ∀ i, ‖rows Q p.1 xr i ᵥ* hy.val‖ ≤ (Q.y.q : ℝ) ^ R := fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 (hX i)
    refine ⟨⟨fun ic => ?_, hb⟩, ?_⟩
    · have h1 := (hT _).trans (mul_le_mul_of_nonneg_left (hX' ⟨ic.1.val, by omega⟩) (by positivity))
      refine (le_trans ?_ h1).trans (le_of_eq (by rw [pow_add, mul_comm]))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ ic.2)
      simp [rows]
    · have h1 := hX' ⟨n - r - 1, by omega⟩
      simpa [rows] using h1
  refine ⟨fun hne => ?_, ?_⟩
  · by_contra hx
    refine hne ?_
    rw [hFa, integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => by_contra fun hp => hx (hrow p hp).2),
      mul_zero]
  have hS1 : IsCompact S1 := by
    have : S1 = Set.univ.pi fun _ => Metric.closedBall (0 : Q.y.K) ((Q.y.q : ℝ) ^ (R + T)) := by
      ext p; simp [S1, Metric.mem_closedBall]
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hS2 : IsCompact S2 := by
    have : S2 = Set.univ.pi fun _ => Metric.closedBall (0 : Q.y.K) ((Q.y.q : ℝ) ^ R) := by
      ext p; simp [S2, Metric.mem_closedBall]
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hint : ‖∫ p, f p ∂(P1.prod P2)‖ ≤ M * (P1.real S1 * P2.real S2) := by
    have hi : Integrable ((S1 ×ˢ S2).indicator fun _ => M) (P1.prod P2) :=
      (integrable_indicator_iff (hS1.prod hS2).isClosed.measurableSet).2
        (integrableOn_const (hS1.prod hS2).measure_lt_top.ne)
    refine (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun p => ?_)).trans (le_of_eq ?_)
    · by_cases hp : f p = 0
      · rw [hp, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hM) _
      · rw [Set.indicator_of_mem (hrow p hp).1]
        refine (norm_mul_le _ _).trans ?_
        rw [Complex.norm_conj, Circle.norm_coe, mul_one]
        exact hΦM _
    · rw [integral_indicator_const _ (hS1.prod hS2).isClosed.measurableSet, measureReal_prod_prod, smul_eq_mul,
        mul_comm]
  have hdet : ‖(upG Q hy * g).val.det‖ ≤ max 1 ‖g.val.det‖ * ((Q.y.q : ℝ) ^ 2) ^ T := by
    rw [Units.val_mul, det_mul, norm_mul, mul_comm]
    refine mul_le_mul (le_max_right _ _) ?_ (norm_nonneg _) (by positivity)
    rw [show (upG Q hy).val.det = Q.e.f hy.val.det from (RingHom.map_det _ _).symm,
      ArtinGaloisProofs.InertUnramifiedVector.norm_e, ← pow_mul, mul_comm 2 T, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hD _
  have hdet' : ‖((‖(upG Q hy * g).val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2)‖ ≤
      (max 1 ‖g.val.det‖ * ((Q.y.q : ℝ) ^ 2) ^ T) ^ n := by
    have hpos : 0 < ‖(upG Q hy * g).val.det‖ := norm_pos_iff.2 (GeneralLinearGroup.det_ne_zero _)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_natCast _ n]
    have hre : (((n : ℂ) - r - 1) / 2).re = ((n : ℝ) - r - 1) / 2 := by simp
    have h1 : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
    rw [hre]
    refine (Real.rpow_le_rpow hpos.le hdet (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (one_le_pow₀ hq.le))
    · have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
  rw [hFa, norm_mul]
  refine (mul_le_mul hdet' (hint.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hvol T) measureReal_nonneg) hM)) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_mul, show 2 * (T * n) = 2 * n * T by ring]
  ring

end ArtinGaloisProofs.a5y_conv
