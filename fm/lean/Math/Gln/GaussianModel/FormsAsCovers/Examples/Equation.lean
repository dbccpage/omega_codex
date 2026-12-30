import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.ThetaProfileExamples
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.FiniteCover
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Main

namespace FormsAsCovers.Graph.GraphEquationExamples

section
open Grand Grand.𝔸 Grand.Chain Real Set FormsAsCovers.Tube NumberField GraphBandOrders
open Matrix hiding vec diag

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]

variable (n) in
theorem exists_square' : ∃ R : GL (Fin n) ℝ, |R.1.det| = 1 ∧ Base.IsSquareFrame (ratGL (coords n).mat * Chain.join R 1) ∧ ∀ c : Chain n, c.IsFixed →
    Turns ((Chain.join R 1)⁻¹ • view c 1) ∧ Turns ((Chain.join R 1)⁻¹ • view c 1).mirror := by
  have d := fieldRank_mul_finrank n
  rw [RankOne.out n, one_mul] at d
  obtain e | ⟨e, i, sq⟩ := IsGauss.exists_root (Fld n) <;> obtain rfl := e.symm.trans d
  · have k (c : Chain 1) : Turns c := ⟨fun _ => by simp [show quarter 1 = 0 by ext; simp [quarter]], 1, .inl rfl, by simp⟩
    refine ⟨1, by simp, fun i sq => ?_, fun _ _ => ⟨k _, k _⟩⟩
    obtain ⟨q, k⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 e).2 i.1
    have : q * q = -1 := (algebraMap ℚ (Fld 1)).injective (by rw [map_mul, k, ← Units.val_mul, sq]; simp)
    nlinarith
  obtain ⟨b, o⟩ : IsUnit (i : Fld 2) := by simpa using show i ≠ 0 by rintro rfl; simp at sq
  have int : IsInt _ (acting 2 i) := isInt_mult o
  have S : acting 2 i * acting 2 i = -1 := by simp [acting, ← map_mul, smul_smul, sq]
  generalize acting 2 i = M at S int
  obtain ⟨R, det, comm⟩ : ∃ R : Matrix (Fin 2) (Fin 2) ℝ, |R.det| = 1 ∧ M.map Int.cast * R = R * quarter 2 := by
    have p : (M 0 0 * M 0 0 + M 0 1 * M 1 0 : ℝ) = -1 := by simpa [Matrix.mul_apply] using congrArg (Int.cast (R := ℝ)) (congrFun₂ S 0 0)
    have q : (M 1 0 * M 0 0 + M 1 1 * M 1 0 : ℝ) = 0 := by simpa [Matrix.mul_apply] using congrArg (Int.cast (R := ℝ)) (congrFun₂ S 1 0)
    have z : (M 1 0 : ℝ) ≠ 0 := fun z => by nlinarith [z ▸ p]
    refine ⟨(√|(M 1 0 : ℝ)|)⁻¹ • !![(1 : ℝ), M 0 0; 0, M 1 0], by rw [det_smul]; simp [abs_ne_zero.2 z], ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [quarter, Matrix.mul_apply, p, q]
  let G := GeneralLinearGroup.mkOfDetNeZero R (abs_pos.1 (det ▸ one_pos))
  let J := (Chain.join G 1)⁻¹ * reframe.symm (multGL 2 b) * Chain.join G 1
  have re : (realGL J).1 = quarter 2 := by
    simp only [J, map_mul, map_inv, Chain.join, realGL_joinGL, Units.val_mul, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    exact .trans (congrArg (fun A : Matrix _ _ 𝔸 => A.map Prod.fst * R) int) comm
  have fin : (finiteGL J).1 = M.map Int.cast := by
    simp only [J, map_mul, map_inv, Chain.join, finiteGL_joinGL, map_one, inv_one, one_mul, mul_one]
    exact congrArg (fun A : Matrix _ _ 𝔸 => A.map Prod.snd) int
  have val (i j) : J.1 i j = (quarter 2 i j, (M i j : 𝔸f)) := Prod.ext (congrFun₂ re i j) (congrFun₂ fin i j)
  have bb : b * b = -1 := Units.ext (by simpa [o] using congrArg (algebraMap (𝓞 (Fld 2)) (Fld 2)) sq)
  have conj (j : (Fld 2)ˣ) : (ratGL (coords 2).mat * Chain.join G 1)⁻¹ * multGL 2 j * (ratGL (coords 2).mat * Chain.join G 1) =
      (Chain.join G 1)⁻¹ * reframe.symm (multGL 2 j) * Chain.join G 1 := by simp only [reframe, MulAut.conj_symm_apply]; group
  have cube : (Chain.join G 1)⁻¹ * reframe.symm (multGL 2 (b * b * b)) * Chain.join G 1 = J * J * J := by simp only [J, map_mul]; group
  have ort : (realGL J).1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := (Matrix.mem_orthogonalGroup_iff _ _).2 (by
    rw [re]; ext u v; fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, quarter])
  have inte : finiteGL J ∈ integralGL (Fin 2) := by
    have : (finiteGL J)⁻¹.1 = (-M).map Int.cast := Units.inv_eq_of_mul_eq_one_right (by rw [fin, ← GraphBandOrders.cast_mul, mul_neg, S, neg_neg]; simp)
    exact mem_integralGL.2 ⟨fun u v => by rw [fin]; exact intCast_mem _ _, fun u v => by rw [this]; exact intCast_mem _ _⟩
  refine ⟨G, det, fun j k => ?_, fun c f => ?_⟩
  · rw [conj]
    obtain q | q := mul_self_eq_mul_self_iff.1 (congrArg Units.val (k.trans bb.symm))
    · rw [Units.ext q]; exact ⟨ort, inte⟩
    rw [show j = b * b * b from Units.ext (by rw [bb]; simpa using q), cube]
    clear_value J
    simp only [map_mul, Units.val_mul]
    exact ⟨mul_mem (mul_mem ort ort) ort, mul_mem (mul_mem inte inte) inte⟩
  have same : Same (J • (Chain.join G 1)⁻¹ • view c 1) ((Chain.join G 1)⁻¹ • view c 1) := by
    convert ((f.same b).smul (1 * ratGL (coords 2).mat)⁻¹).smul (Chain.join G 1)⁻¹ using 1
    · simp only [view, smul_smul, J, reframe, MulAut.conj_symm_apply]; congr 1; group
    · rfl
  obtain ⟨T, sq⟩ := turns_of_same S val same
  have one : absDet J = 1 := by rw [map_mul, map_mul, int.absDet, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have inv : J⁻¹.1 = -J.1 := Units.inv_eq_of_mul_eq_one_right (by rw [mul_neg, sq, neg_neg])
  refine ⟨T, (turns_of_same (M := -Mᵀ) (by simp [← transpose_mul, S]) (fun i j => ?_) (smul_mirror one ▸ same.mirror)).1⟩
  rw [val_dualGL, inv]; simp [val, quarter]


variable [NeZero n]

theorem link {φ : Exponent n} {f : ℝ → ℝ} (p : Base.HasProfile φ f) : ∃ ψ : Exponent n, Base.HasProfile ψ f ∧
    ∀ c : Chain n, c.IsFixed → IsFinite c → HasSum (fun σ => graph c σ * f σ) (c.val ψ) := by
  obtain ⟨h, F, G, -, k, -, e⟩ := p
  obtain ⟨R, det, sq, turns⟩ := exists_square' n
  obtain ⟨g, m, d⟩ : ∃ g ∈ linearGL n, absDet g = absDet h := by
    have := Far.density_shrink (n := n) (rpow_pos_of_pos (absDet_pos h) (n⁻¹ : ℝ))
    rw [rpow_inv_natCast_pow (absDet_pos h).le (NeZero.ne n), Far.density, ← map_inv] at this
    exact ⟨_, inv_mem (Far.shrink_mem _), this⟩
  let χ : Exponent n := ⟨Test.cell F 0 1, by simpa [Test.cell_apply] using k.zero, by simpa [Test.cell_apply, k.zero'] using congrArg (· 0) k.pair.mirror⟩
  refine ⟨(g * (ratGL (coords n).mat * Chain.join R 1)) • χ, ⟨_, F, G, sq.mul m, k, rfl, fun σ => ?_⟩, fun c fix z => ?_⟩
  · rw [e, map_mul, map_mul, absDet_rationalGL, one_mul, Chain.join, absDet_joinGL _ ⟨1, rfl⟩, det, mul_one, d]
  have eq : (Chain.join R 1)⁻¹ • view (g⁻¹ • c) 1 = (g * (ratGL (coords n).mat * Chain.join R 1))⁻¹ • c := by simp only [view, smul_smul]; congr 1; group
  obtain ⟨a, b⟩ := turns _ (fix.smul (inv_mem m))
  have := a.hasSum b (by
    rw [eq]; refine ⟨(smul_z ..).trans z.1, ?_⟩
    rw [Chain.z, mirror_anomaly _ two_ne_zero]
    have := z.2; rw [Chain.z] at this
    revert this; simp [mul_nonneg_iff_of_pos_left (absDet_pos _), -map_mul]) k.pair k.zero k.zero'
  rw [← inv_inv (g * _), ← Chain.smul_val, ← eq]
  refine ((Equiv.addRight (position g⁻¹)).hasSum_iff.2 this).congr_fun fun σ => ?_
  simp only [Function.comp_apply, Equiv.coe_addRight]
  congr 1
  · rw [← densityTime_join R 1, smul_inv_smul, det, log_one, sub_zero]; exact (graph_smul fix (inv_mem m) σ).symm
  rw [e, position, map_inv, log_inv, neg_neg, d]
  exact tsum_congr fun v => k.radial _ _ (by simp [GraphBandOrders.node, norm_smul])

end

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Grand Base Powers Powers.Bands Filter Real NumberField
open scoped ContDiff

theorem exists_hasSum_graph_mul (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [Graph.IsGauss (Fld n)]
    {a : ℝ → ℝ} (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) {ε : ℝ} (p : 0 < ε) (T : Finset (Sight n (Sht (matrices L) n))) (far : ∀ S ∈ T, S.IsFar) :
    ∃ (Z : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Z) (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Integers.Realisation N L')
      (θ : Z → ℝ) (f : ℝ → ℝ) (φ : Exponent n) (γ : SitedFieldEmbedding (CoverField.of N).Sq (Sht (matrices L) n)) (e : ℕ → Eqn R.curve) (q : Copy L' L),
      N.field = legField L n ∧ IsBand N n θ f ∧ (∀ σ, |f σ - ∫ t, GraphBandOrders.profile n t * a (σ - t)| ≤ ε * exp (σ / 2)) ∧ OnLegs 0 0 γ ∧
      (∀ i : ℕ, (e i).IsFor θ (1 / (i + 1))) ∧ (∀ S ∈ T, S.Agrees atTop (fun i => InvertibleMatrixClass.emb γ ((e i).matrix q)) φ) ∧
      ∀ c : Chain n, c.IsFixed → IsFinite c → HasSum (fun σ => graph c σ * f σ) (c.val φ) := by
  obtain ⟨Z, N, lie, -, eq⟩ := exists_legCover L n
  obtain ⟨L', _, _, _, R, rich⟩ := Bands.exists_realisation_rich N
  obtain ⟨θ, θ', φ, f, m, prof, shape, near⟩ := exists_matched_profile eq.ge R d k p
  obtain ⟨φ, prof, sum⟩ := link prof
  have x := m.1.null; have y := m.2.1.null
  have b : IsBand N n (θ - θ') f := ⟨eq.ge, x.continuous.sub y.continuous, ⟨x.integrable.sub y.integrable, by
    convert x.integrable_adj.sub y.integrable_adj using 1; ext u; simp [Flow.adj, mul_sub]⟩, shape⟩
  obtain ⟨γ, e, o, is, ag⟩ := exists_true_unit lie rich eq.le m b prof
  obtain ⟨q, h⟩ := ((eventually_all_finset T).2 fun S m => ag S (far S m)).exists
  exact ⟨Z, N, L', _, _, _, R, _, f, φ, γ, e, q, eq, b, near, o, fun i => (is i).1, h, sum⟩

end FormsAsCovers.Graph.GraphEquationExamples
