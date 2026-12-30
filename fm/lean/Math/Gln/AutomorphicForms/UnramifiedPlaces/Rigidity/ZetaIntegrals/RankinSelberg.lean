import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.RankinSelbergLemmas
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.ZetaIntegrals.RankinSelbergLowerBound

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top

namespace Rankin
variable {n r : ℕ}

theorem exists_coe_eq_of_boundedContinuous {f : Fn n} (h : Bc f) : ∃ φ : AdelicBoundedContinuous ℚ n, ⇑φ = f :=
  let ⟨C, hC⟩ := h.bdd; ⟨.ofNormedAddCommGroup f h.cont C hC, rfl⟩
theorem whittakerFunction_unipotent_equivariant {f : Fn n} (h : Au f) {y : G ℚ n} (hy : Uni y) (g : G ℚ n) : whittakerFunction f (y * g) = psi (sup 0 y) * whittakerFunction f g := by
  obtain ⟨φ, rfl⟩ := exists_coe_eq_of_boundedContinuous h.toBc
  have := (s_Rw_St_co2 ℚ n 1 φ h.inv 0).2.1 y g ⟨hy, fun a b l e => (hy a b (by rw [Fin.le_def]; omega)).trans (if_neg e)⟩
  rwa [map_one, one_mul] at this
theorem continuous_whittakerFunction_of_bounded {f : Fn n} (h : Bc f) : Continuous (whittakerFunction f) := by
  obtain ⟨φ, rfl⟩ := exists_coe_eq_of_boundedContinuous h
  obtain ⟨L, -, e⟩ := (s_Rw_St_co1 ℚ n 1).clm 0
  rw [whittakerFunction, ← e]; exact (L φ).continuous
theorem ne_zero_of_whittaker_ne_zero {f : Fn n} {g : G ℚ n} (h : whittakerFunction f g ≠ 0) : f ≠ 0 := by
  rintro rfl
  have := (s_Rw_St_co1 ℚ n 1).cen 0 0 1 0 (fun _ => by simp) ((blockScalarDiagonal n 1)⁻¹ * g)
  rw [mul_inv_cancel_left, zero_mul] at this
  exact h this
theorem spherical_whittaker {f : Fn n} {v : Pl ℚ} (h : Sph v f) : Sph v (whittakerFunction f) := fun x hx g => by
  rw [whittakerFunction, ← (s_Rw_St_co1 ℚ n 1).rt]; simp only [h x hx]

theorem localComponent_blockEmbedding_eq (v : Pl ℚ) (g : G ℚ r) : gv v (up r.le_succ g) = up r.le_succ (gv v g) := Proofs₂.GluingExtension.map_up _ _ _
theorem pad_snoc (l : Fin r → ℤ) : RankinSelbergIntegrals.padWithZeros (r + 1) l = Fin.snoc l 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [RankinSelbergIntegrals.padWithZeros]

theorem good_whittakerPair {S : Finset (Pl ℚ)} {φ φ' : Fn (r + 1)} (a : Au φ) (a' : Au φ') (s : SphOff S φ) (s' : SphOff S φ') : Good S (whittakerPair φ φ') where
  cont := ((continuous_whittakerFunction_of_bounded a.toBc).comp (Proofs₂.LastRowFamilies.cont_up _)).mul (continuous_conj.comp ((continuous_whittakerFunction_of_bounded a'.toBc).comp (Proofs₂.LastRowFamilies.cont_up _)))
  inv y g hy := by
    have u := Proofs₂.MatrixBlockEmbedding.up_uni r.le_succ y hy.1
    have e : psi (sup 0 (up r.le_succ y)) * conj (psi (sup 0 (up r.le_succ y))) = 1 := by rw [mul_conj', (adelic_analysis_additive_character ℚ).2.1]; simp
    rw [whittakerPair, whittakerPair, map_mul, whittakerFunction_unipotent_equivariant a u, whittakerFunction_unipotent_equivariant a' u, map_mul, mul_mul_mul_comm, e, one_mul]
  sph v hv x hx g := by
    have k := Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v x hx
    rw [whittakerPair, whittakerPair, map_mul, Proofs₂.RankinSelbergPairLocalFactors.up_jFin, spherical_whittaker (s v hv) _ k, spherical_whittaker (s' v hv) _ k]

theorem fac (hl : St_local) {φ : Fn (r + 1)} (A : Au φ) {v : Pl ℚ} {a : Multiset ℂ} (h : Sat v φ a) (u : ∀ z ∈ a, ‖z‖ = 1) {ϖ : (v.adicCompletion ℚ)ˣ} (hϖ : Unif v ϖ) :
    ∃ s : (Fin (r + 1) → ℤ) → ℂ, ∀ g : G ℚ r, gv v g ∈ KO v r → (whittakerFunction φ (up r.le_succ g) ≠ 0 → Pieri a s ∧ s 0 = 1) ∧
      ∀ l, whittakerFunction φ (up r.le_succ (tau v ϖ l * g)) = s (Fin.snoc l 0) / (√(q v) : ℂ) ^ (twoRhoPairing l + ∑ j, l j) * whittakerFunction φ (up r.le_succ g) := by
  obtain ⟨φ, rfl⟩ := exists_coe_eq_of_boundedContinuous A.toBc
  obtain ⟨s, hs⟩ := s_Rw_St_fac ℚ (r + 1) 1 1 v ϖ a ⟨by simp, fun w => by simp, fun w y => by simpa using hl.dual w y⟩ hϖ
    (norm_ne_zero_iff.1 (by rw [norm_prod_one a u]; exact one_ne_zero))
  refine ⟨s, fun g hg => ?_⟩
  have F := hs φ ∅ (fun _ => 1) (up r.le_succ g) A.inv h (by simp) (fun i => ⟨by simp, by simp, fun _ w _ => by simp [rt]⟩)
    (by rw [localComponent_blockEmbedding_eq]; exact Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v _ hg)
  simp only [Proofs₂.RankinSelbergPairLocalFactors.diagonalGL_fun_one, one_mul] at F
  refine ⟨F.1, fun l => ?_⟩
  have e := Proofs₂.PairCauchyLocalFactor.twoRho_padInt r 1 l
  rw [Nat.cast_one, one_mul] at e
  rw [map_mul, tau, Proofs₂.RankinSelbergPairLocalFactors.up_jFin, Proofs₂.RankinSelbergPairLocalFactors.upperBlock_diagonalGL_zpow, ← e, ← pad_snoc]
  exact F.2 _

theorem pieri_conj {b : Multiset ℂ} {t : (Fin n → ℤ) → ℂ} (h : Pieri b t) : Pieri (b.map conj) fun l => conj (t l) where
  card := by rw [Multiset.card_map, h.card]
  ne := by rw [← map_multiset_prod]; exact (map_ne_zero _).2 h.ne
  zero l a := by rw [h.zero l a, map_zero]
  rule l a i hi := by rw [← map_sum, h.rule l a i hi, map_mul, esymm_conj]

theorem factor2 (hr : 1 ≤ r) {a b : Multiset ℂ} {s t : (Fin (r + 1) → ℤ) → ℂ} (hs : Pieri a s) (ht : Pieri b t) (s0 : s 0 = 1) (t0 : t 0 = 1)
    (ua : ∀ z ∈ a, ‖z‖ = 1) (ub : ∀ z ∈ b, ‖z‖ = 1) (X : ℝ) (hX : 0 < X) (hX1 : X ≤ 1 / 2) (L : ℂ)
    (hL : HasSum (fun l : Fin r → ℤ => s (Fin.snoc l 0) * conj (t (Fin.snoc l 0)) * (X : ℂ) ^ ∑ j, l j) L) :
    Real.exp ((a.sum * conj b.sum).re * X - (((r + 1) * (r + 1) : ℕ) + 2) * X ^ 2) ≤ ‖L‖ := by
  have ht' := pieri_conj ht
  have ub' : ∀ z ∈ b.map conj, ‖z‖ = 1 := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_conj, ub x hx]
  have := factor hr (ten a (b.map conj)) a.prod (b.map conj).prod L s (fun l => conj (t l)) X hX hX1 (fun z hz => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Proofs₂.TraceMeansTensorWords.exists_mul_of_mem_ten hz
      rw [norm_mul, ua x hx, ub' y hy, mul_one]) (norm_prod_one _ ua) (norm_prod_one _ ub') hs.zero
    (fun l c => top a s l hs.card (hs.rule l c _ le_rfl)) (fun l c => top _ (fun l => conj (t l)) l ht'.card (ht'.rule l c _ le_rfl))
    (fun L h => by
      have c := symmetric_functions_cauchy_identity _ _ _ _ _ _ X L le_rfl hs ht' (by simp only [Proofs₂.PairCauchyLocalFactor.pad_self]; exact h)
      rw [s0, t0, map_one, mul_one] at c
      exact c) hL
  rwa [Proofs₂.TraceMeansTensorWords.sum_ten_eq_mul, Proofs₂.DegreeOnePlaceParameters.card_multisetTensor₂, hs.card, ht'.card, ← map_multiset_sum] at this

theorem tr_le {σ : Class n} (A : CuspidalClassProperties σ) (v : Pl ℚ) : ‖σ.tr v‖ ≤ n := by
  refine (norm_sum_le' _ (A.unit v).1).trans ?_
  by_cases h : σ.sat v = 0
  · simp [h]
  · rw [(A.unit v).2 h]

theorem main (hl : St_local) (hc : St_class) (hr : 1 ≤ r) (S : Finset (Pl ℚ)) (𝒜 : Fn r) (w : Weight S 𝒜) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (σ σ' : Class (r + 1)) φ φ', σ.Has φ → σ'.Has φ' → Shape S 𝒜 φ → Shape S 𝒜 φ' →
      (∀ h, whittakerPair φ φ' h ≠ 0 → lnd h ≤ C) ∧ ∀ s ∈ Set.Ioc (1 : ℝ) 2, Integrable (fun h => whittakerPair φ φ' h * Real.exp ((s - 1) * lnd h)) (qm ℚ r 0) →
        ‖whittakerFunction φ 1‖ * ‖whittakerFunction φ' 1‖ * Real.exp (pair (fun v : Pl ℚ => q v) s σ.tr σ'.tr) ≤ C * ‖∫ h, whittakerPair φ φ' h * Real.exp ((s - 1) * lnd h) ∂qm ℚ r 0‖ := by
  obtain ⟨c, w1, K, hK, wK⟩ := w
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image (continuous_logNormDet_numberField (k := ℚ) (n := r)).continuousOn
  obtain ⟨B, Bs, B0, hB⟩ := thick S 𝒜 c w1
  obtain ⟨m, hm⟩ : ∃ m, m = (min 1 (qm ℚ r 0 B)).toReal := ⟨_, rfl⟩
  have m0 : 0 < m := hm ▸ ENNReal.toReal_pos (lt_min one_pos (pos_iff_ne_zero.2 B0)).ne' ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((r + 1) * (r + 1) : ℕ) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := hA ▸ Nat.cast_nonneg _
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp ((A + 2) * ∑' v : Pl ℚ, q v ^ (-2 : ℝ) + S.card * A) := ⟨_, rfl⟩
  have E0 : 0 < E := hE ▸ Real.exp_pos _
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / 2 * (1 / 2) * Real.exp (-1) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  have api := (hc (r + 1) (by omega)).1
  refine ⟨max C₀ (E / (ε * m)), le_max_of_le_right (by positivity), fun σ σ' φ φ' h h' sh sh' => ?_⟩
  have au : Au φ := h.toFa.toAu
  have au' : Au φ' := h'.toFa.toAu
  have gd := good_whittakerPair au au' sh.1 sh'.1
  have val : ∀ g, IsTrivialOff (S : Set (Pl ℚ)) g → whittakerPair φ φ' g = (‖𝒜 g‖ * ‖𝒜 g‖ : ℝ) * (whittakerFunction φ 1 * conj (whittakerFunction φ' 1)) := fun g a => by
    rw [whittakerPair, sh.2 g a, sh'.2 g a, map_mul, mul_mul_mul_comm, mul_conj', ofReal_mul, sq]
  have lc := fun (a : φ ≠ 0) (a' : φ' ≠ 0) (v : Pl ℚ) (hv : v ∉ S) (ϖ : (v.adicCompletion ℚ)ˣ) (hϖ : Unif v ϖ) => And.intro
    (fac hl au (σ.sph v φ a h (sh.1 v hv)) ((api σ).unit v).1 hϖ) (fac hl au' (σ'.sph v φ' a' h' (sh'.1 v hv)) ((api σ').unit v).1 hϖ)
  have ne2 : ∀ g, whittakerPair φ φ' g ≠ 0 ↔ whittakerFunction φ (up r.le_succ g) ≠ 0 ∧ whittakerFunction φ' (up r.le_succ g) ≠ 0 := fun g => by
    rw [whittakerPair, mul_ne_zero_iff, map_ne_zero]
  refine ⟨fun g hg => le_max_of_le_left ?_, fun s hs hI => ?_⟩
  · obtain ⟨g', c1, c2, c3⟩ := down S gd.inv (fun v hv => by
      obtain ⟨ϖ, hϖ⟩ := Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
      obtain ⟨⟨s, hs⟩, t, ht⟩ := lc (ne_zero_of_whittaker_ne_zero ((ne2 g).1 hg).1) (ne_zero_of_whittaker_ne_zero ((ne2 g).1 hg).2) v hv ϖ hϖ
      refine ⟨ϖ, hϖ, fun x l hx a => ?_⟩
      rw [ne2, (hs x hx).2, (ht x hx).2] at a
      refine ⟨(ne2 x).2 ⟨right_ne_zero_of_mul a.1, right_ne_zero_of_mul a.2⟩, Finset.sum_nonneg fun j _ => ?_⟩
      have an : Antitone (Fin.snoc l 0 : Fin (r + 1) → ℤ) := by
        by_contra b
        exact a.1 (by rw [((hs x hx).1 (right_ne_zero_of_mul a.1)).1.zero _ b, zero_div, zero_mul])
      simpa using an (Fin.le_last j.castSucc)) g hg
    obtain ⟨x, p1, -, -, p4, p5⟩ := part S g' c1
    rw [p5 _ gd, val x p1] at c2
    obtain ⟨y, z, hz, hy, rfl⟩ := wK x p1 fun e => c2 (by simp [e])
    rw [p4, logNormDet_mul_numberField, logNormDet_unipotent₃ hy, zero_add] at c3
    exact c3.trans (hC₀ ⟨z, hz, rfl⟩)
  obtain ⟨z, hz⟩ : ∃ z, z = whittakerFunction φ 1 * conj (whittakerFunction φ' 1) := ⟨_, rfl⟩
  rw [← norm_conj (whittakerFunction φ' 1), ← norm_mul, ← hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  by_cases z0 : z = 0
  · rw [z0, norm_zero, zero_mul]; positivity
  have n1 : whittakerFunction φ (up r.le_succ 1) ≠ 0 ∧ whittakerFunction φ' (up r.le_succ 1) ≠ 0 := by
    rw [map_one]; rwa [hz, ← ne_eq, mul_ne_zero_iff, map_ne_zero] at z0
  have q2 := (numberFieldPlaces_residueCard_holds ℚ).1
  have X0 : ∀ (v : Pl ℚ) (x : ℝ), 0 < q v ^ x := fun v x => Real.rpow_pos_of_pos (q0 v) x
  have X1 : ∀ v : Pl ℚ, q v ^ (-s) ≤ 1 / 2 := fun v => by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [q2 v]) (neg_le_neg hs.1.le)).trans ?_
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos (q2 v)
  have X2 : ∀ v : Pl ℚ, (q v ^ (-s)) ^ 2 ≤ q v ^ (-2 : ℝ) := fun v => by
    rw [sq, ← Real.rpow_add (q0 v)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [q2 v]) (by linarith [hs.1])
  obtain ⟨τ, t1, t2⟩ := tail S (fun v => (σ.tr v * conj (σ'.tr v)).re * q v ^ (-s)) (fun v => q v ^ (-s)) (fun v => q v ^ (-2 : ℝ)) A (A + 2) (by linarith)
    (number_field_places_second_quadratic_statement ℚ s hs.1) (number_field_places_second_quadratic_statement ℚ 2 one_lt_two) (fun v => (X1 v).trans (by norm_num)) (fun v => (X0 v _).le) A0 fun v => by
      rw [abs_mul, abs_of_pos (X0 v _)]
      refine mul_le_mul_of_nonneg_right ((abs_re_le_norm _).trans ?_) (X0 v _).le
      rw [norm_mul, norm_conj, hA, Nat.cast_mul]
      exact mul_le_mul (tr_le (api σ) v) (tr_le (api σ') v) (norm_nonneg _) (Nat.cast_nonneg _)
  have cH : Continuous fun h : G ℚ r => whittakerPair φ φ' h * Real.exp ((s - 1) * lnd h) :=
    gd.cont.mul (continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_logNormDet_numberField)))
  have eu := euler_ge S cH.measurable (fun y g hy => by simp only [gd.inv y g hy, logNormDet_mul_numberField, logNormDet_unipotent₃ hy.1, zero_add]) hI
    (fun v => (σ.tr v * conj (σ'.tr v)).re * q v ^ (-s) - (A + 2) * q v ^ (-2 : ℝ)) τ t1 fun v hv => by
      obtain ⟨ϖ, hϖ⟩ := Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
      obtain ⟨⟨a, ha⟩, b, hb⟩ := lc (ne_zero_of_whittaker_ne_zero n1.1) (ne_zero_of_whittaker_ne_zero n1.2) v hv ϖ hϖ
      have k1 : gv v (1 : G ℚ r) ∈ KO v r := by rw [map_one]; exact one_mem _
      refine ⟨ϖ, fun l => a (Fin.snoc l 0) * conj (b (Fin.snoc l 0)) * ((q v ^ (-s) : ℝ) : ℂ) ^ (∑ j, l j) / (q v : ℂ) ^ twoRhoPairing l, hϖ, fun g l hg => ?_, fun L hL => ?_⟩
      · simp only [whittakerPair]
        rw [(ha g hg).2, (hb g hg).2, logNormDet_mul_numberField, logNormDet_uniformizerTorus v hϖ]
        exact term _ _ _ (q0 v) _ _ _ _ _ _
      · have Q0 : ∀ R : ℤ, (q v : ℂ) ^ R ≠ 0 := fun R => zpow_ne_zero _ (ofReal_ne_zero.2 (q0 v).ne')
        simp only [div_mul_cancel₀ _ (Q0 _)] at hL
        refine le_trans (Real.exp_le_exp.2 ?_) (factor2 hr ((ha 1 k1).1 n1.1).1 ((hb 1 k1).1 n1.2).1 ((ha 1 k1).1 n1.1).2 ((hb 1 k1).1 n1.2).2
          ((api σ).unit v).1 ((api σ').unit v).1 _ (X0 v _) (X1 v) L hL)
        rw [← hA]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (X2 v) (by linarith)) _
  have ph := phase ((qm ℚ r 0).restrict (cells S r)) _ z B ε ε0 z0 hI.integrableOn ((ae_restrict_mem (cells_meas S)).mono fun g hg => by
      obtain ⟨x, p1, -, -, -, p5⟩ := part S g hg
      refine ⟨‖𝒜 x‖ * ‖𝒜 x‖ * Real.exp ((s - 1) * lnd g), by positivity, ?_⟩
      rw [p5 _ gd, val x p1, ← hz, mul_right_comm, ← ofReal_mul]) fun g hg => by
      obtain ⟨p0, x, p1, p2, p3⟩ := hB g hg
      rw [p3 _ gd, val x p1, ← hz, mul_right_comm, ← ofReal_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), hε]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul p2 p2 (by norm_num) (norm_nonneg _)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (by positivity)) (norm_nonneg _)
      nlinarith [hs.1, hs.2]
  rw [Measure.restrict_apply' (cells_meas S), Set.inter_eq_left.2 Bs, ← hm] at ph
  have e1 : Real.exp (pair (fun v : Pl ℚ => q v) s σ.tr σ'.tr) ≤ Real.exp τ * E := by rw [hE, ← Real.exp_add]; exact Real.exp_le_exp.2 t2
  refine (mul_le_mul_of_nonneg_left e1 (norm_nonneg _)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ph (Real.exp_pos τ).le).trans eu) (by positivity)))
  refine le_of_eq ?_
  field_simp

theorem near_mono {M M' : (Ad ℚ)ˣ} (h : IsIntegralAdele₂ M'.val) {y : G ℚ n} (hy : Near Set.univ 0 (M * M') y) : Near Set.univ 0 M y :=
  ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h v))⟩⟩
theorem restrict_band_finite_and_mass_eq (H : HilbertSpaceProperties n) (t : ℝ) : IsFiniteMeasure ((qm ℚ n n).restrict (determinantBand n t)) ∧
    ((qm ℚ n n).restrict (determinantBand n t)).real Set.univ = (slabMeasure n).real Set.univ := by
  have fa_one : Fa (fun _ => 1 : Fn n) := ⟨⟨⟨continuous_const, 1, fun _ => by simp⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  have e := H.integralDeterminantBandEq _ fa_one t
  rw [integral_const, integral_const, Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.ofReal_inj] at e
  refine ⟨⟨lt_top_iff_ne_top.2 fun h => ?_⟩, e⟩
  rw [Measure.real, h, ENNReal.toReal_top] at e
  have := congrFun (H.zero _ fa_one (by simp [nrm, ← e])) 1
  simp at this
theorem norm_horosphereIntegral_le₂ (H : HilbertSpaceProperties r) {F : Fn (r + 1)} {A : ℝ} (h : ∀ g, ‖F g‖ ≤ A) (t : ℝ) : ‖hor F t‖ ≤ A * (slabMeasure r).real Set.univ := by
  obtain ⟨_, e⟩ := restrict_band_finite_and_mass_eq H t
  rw [← e]
  exact norm_integral_le_of_norm_le_const (.of_forall fun h' => (adelicAnalysis_average_holds ℚ (Fin r)).le _ _ fun _ => h _)

theorem tame_mul {S : Finset (Pl ℚ)} {D D' : ℝ} {φ φ' : Fn n} (h : Tame S D φ) (h' : Tame S D' φ') : Tame S (2 * D * D') fun g => φ g * conj (φ' g) := by
  have d : 0 ≤ D := (norm_nonneg _).trans (h.le 1)
  have d' : 0 ≤ D' := (norm_nonneg _).trans (h'.le 1)
  have dd := mul_nonneg d d'
  obtain ⟨M, m1, m2, m3⟩ := h.lvl
  obtain ⟨M', m1', m2', m3'⟩ := h'.lvl
  refine ⟨⟨M * M', ⟨by rw [Units.val_mul, map_mul, m1.1, m1'.1, mul_one], fun v => ?_, fun v hv => ?_⟩, fun y g hy => ?_, ?_⟩, fun g => ?_, fun g x => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (m1.2.1 v) (norm_nonneg _) (m1'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, m1.2.2 v hv, m1'.2.2 v hv, mul_one]
  · simp only [m2 y g (near_mono m1'.2.1 hy), m2' y g (near_mono m1.2.1 (by rwa [mul_comm]))]
  · rw [(adelic_analysis_logarithm_statement ℚ).mul, neg_add, Real.exp_add]
    linarith [mul_le_mul m3 m3' (Real.exp_pos _).le d]
  · rw [norm_mul, norm_conj]
    linarith [mul_le_mul (h.le g) (h'.le g) (norm_nonneg _) d]
  · have e : φ (g * jE x) * conj (φ' (g * jE x)) - φ g * conj (φ' g) =
        (φ (g * jE x) - φ g) * conj (φ' (g * jE x)) + φ g * conj (φ' (g * jE x) - φ' g) := by rw [map_sub]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_conj, norm_conj]
    linarith [mul_le_mul (h.lip g x) (h'.le (g * jE x)) (norm_nonneg _) (mul_nonneg d (norm_nonneg _)),
      mul_le_mul (h.le g) (h'.lip g x) (norm_nonneg _) d]

theorem isFlatAutomorphic_mul_conj_of_bound {φ φ' : Fn n} (h : Fa φ) (h' : Fa φ') {D : ℝ} (b : ∀ g, ‖φ g * conj (φ' g)‖ ≤ D) : Fa fun g => φ g * conj (φ' g) :=
  ⟨⟨⟨h.cont.mul (continuous_conj.comp h'.cont), D, b⟩, fun γ g a => by simp only [h.inv γ g a, h'.inv γ g a]⟩, fun x g => by simp only [h.flat x g, h'.flat x g]⟩

theorem cen_mul {φ φ' : Fn n} {η η' : (Ad ℚ)ˣ →* ℂ} (h : Central η φ) (h' : Central η' φ') : ∃ χ, Central χ fun g => φ g * conj (φ' g) := by
  let χ : (Ad ℚ)ˣ →* ℂ := ⟨⟨fun z => η z * conj (η' z), by simp⟩, fun x y => by simp only [map_mul]; ring⟩
  have e : ∀ z, χ z = η z * conj (η' z) := fun _ => rfl
  refine ⟨χ, ⟨h.1.cont.mul (continuous_conj.comp h'.1.cont), fun z => ?_, fun x => ?_⟩, fun z g => ?_⟩
  · rw [e, norm_mul, norm_conj, h.1.abs, h'.1.abs, mul_one]
  · rw [e, h.1.triv, h'.1.triv, map_one, mul_one]
  · simp only [e, h.2 z g, h'.2 z g, map_mul]; ring

theorem sq_le (H : HilbertSpaceProperties r) (hp : ParsevalFormula) (hr : 1 ≤ r) {φ : Fn (r + 1)} (a : Au φ) (c : IsCuspidalFunction₂ φ) {D : ℝ} (b : ∀ g, ‖φ g * conj (φ g)‖ ≤ D) (t : ℝ) :
    ∫ h in determinantBand r t, ‖whittakerPair φ φ h‖ ∂qm ℚ r 0 ≤ D * (slabMeasure r).real Set.univ := by
  have e : ∀ h, whittakerPair φ φ h = (‖whittakerPair φ φ h‖ : ℝ) := fun h => by rw [whittakerPair, norm_mul, norm_conj, mul_conj', ofReal_mul, sq]
  have := norm_horosphereIntegral_le₂ H b t
  rw [(hp r hr φ φ t a c a c).2, integral_congr_ae (.of_forall e), integral_complex_ofReal, norm_real] at this
  exact (le_abs_self _).trans this

end Rankin
open Rankin

theorem s_rankin (hl : St_local) (hc : St_class) : St_rankin := fun _ hr => ⟨∅, fun S _ 𝒜 w => (main hl hc hr S 𝒜 w).imp fun _ h => h.2⟩

theorem s_convex (hl : St_local) (hh : HilbertPeterssonConvolutionStatement) (hc : St_class) (ho : St_horo) (hp : ParsevalFormula) (hv : St_vec) : St_convex := by
  intro r hr
  obtain ⟨d, z, cap, vec⟩ := hv r hr
  refine ⟨d, z, cap, fun S => ?_⟩
  obtain ⟨𝒜, C₁, w, vec⟩ := vec S
  obtain ⟨K, K0, rk⟩ := main hl hc hr S 𝒜 w
  obtain ⟨κ, -, N, N0, horo⟩ := ho r hr S
  have H := hh r hr
  have api := (hc (r + 1) (by omega)).1
  have V0 : 0 ≤ (slabMeasure r).real Set.univ := measureReal_nonneg
  obtain ⟨C, hC⟩ := num C₁ K _ _ N N0 K0 V0 (Real.exp_pos (2 * (K + 1))).le
  refine ⟨C, fun σ σ' m ne le le' s hs => ?_⟩
  obtain ⟨φ, D, h, sh, tm, lo, hi⟩ := vec σ m le
  obtain ⟨φ', D', h', sh', tm', lo', hi'⟩ := vec σ' m le'
  have sz : ∀ x : Fin d → ℂ, 0 ≤ Real.log (size x) := fun x => Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have d0 : 0 ≤ D := (norm_nonneg _).trans (tm.le 1)
  have d0' : 0 ≤ D' := (norm_nonneg _).trans (tm'.le 1)
  have au : Au φ := h.toFa.toAu
  have au' : Au φ' := h'.toFa.toAu
  obtain ⟨r1, r2⟩ := rk σ σ' φ φ' h h' sh sh'
  have T := tame_mul tm tm'
  obtain ⟨η, hη⟩ := (api σ).cen
  obtain ⟨η', hη'⟩ := (api σ').cen
  obtain ⟨χ, hχ⟩ := cen_mul (hη φ h) (hη' φ' h')
  have orth : ∫ g, φ g * conj (φ' g) ∂slabMeasure (r + 1) = 0 := (api σ).orth σ' φ φ' ne h h'
  have : SFinite (qm ℚ r 0) := by unfold qm; infer_instance
  have ab := abel (qm ℚ r 0) (fun g => -lnd g) (whittakerPair φ φ') (continuous_logNormDet_numberField (k := ℚ) (n := r)).neg.measurable (good_whittakerPair au au' sh.1 sh'.1).cont.measurable (s - 1) K
    (2 * D * D * (slabMeasure r).real Set.univ + 2 * D' * D' * (slabMeasure r).real Set.univ) (N * (2 * D * D') ^ N + 2 * D * D' * (slabMeasure r).real Set.univ) N
    (by linarith [hs.1]) (by linarith [hs.2]) K0 N0 (fun g a => neg_le_neg (r1 g a)) (fun t => (hp r hr φ φ' t au h.cu au' h'.cu).1) (fun t => by
      have i1 := (hp r hr φ φ t au h.cu au h.cu).1.norm
      have i2 := (hp r hr φ' φ' t au' h'.cu au' h'.cu).1.norm
      refine le_trans ?_ (add_le_add (sq_le H hp hr au h.cu (tame_mul tm tm).le t) (sq_le H hp hr au' h'.cu (tame_mul tm' tm').le t))
      rw [← integral_add i1 i2]
      refine integral_mono (hp r hr φ φ' t au h.cu au' h'.cu).1.norm (i1.add i2) fun g => ?_
      simp only [whittakerPair, norm_mul, norm_conj]
      nlinarith [sq_nonneg (‖whittakerFunction φ (up r.le_succ g)‖ - ‖whittakerFunction φ' (up r.le_succ g)‖),
        mul_nonneg (norm_nonneg (whittakerFunction φ (up r.le_succ g))) (norm_nonneg (whittakerFunction φ' (up r.le_succ g)))]) fun t => by
      refine (congrArg norm (hp r hr φ φ' t au h.cu au' h'.cu).2.symm).trans_le ?_
      have p1 : 0 ≤ N * (2 * D * D') ^ N := by positivity
      have p2 : 0 ≤ 2 * D * D' * (slabMeasure r).real Set.univ := by positivity
      rcases le_total 0 t with a | a
      · have := horo _ χ _ (isFlatAutomorphic_mul_conj_of_bound h.toFa h'.toFa T.le) hχ T t a
        rw [orth, mul_zero, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p2) (Real.exp_pos _).le)
      · exact (norm_horosphereIntegral_le₂ H T.le t).trans ((le_add_of_nonneg_left p1).trans (le_mul_of_one_le_right (add_nonneg p1 p2)
          (Real.one_le_exp (div_nonneg (neg_nonneg.2 a) (Nat.cast_nonneg _)))))
  simp only [mul_neg, neg_neg] at ab
  exact hC _ D D' _ _ m _ _ (Nat.cast_nonneg _) (sz _) (sz _) d0 d0' lo lo' hi hi' ((r2 s hs ab.1).trans (mul_le_mul_of_nonneg_left ab.2 K0))

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
