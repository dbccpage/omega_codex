import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Rankin
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.EulerProductOnePlace (IwasawaCell P wt)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem q0 (v : Pl k) : 0 < q v := by linarith [(numberFieldPlaces_residueCard_holds k).1 v]
theorem zs0 {R : Type} [CommRing R] {y : GL (Fin n) R} (h : Uni y) : IsUnipotentTrivialColumns₂ 0 y := ⟨h, fun _ _ a => absurd a (Nat.not_lt_zero _)⟩
theorem logNormDet_mul_numberField (g h : G k n) : lnd (g * h) = lnd g + lnd h := (Proofs₂.IwasawaCompactSets.lnd_continuous_map_mul_and_rat_eq_zero (adelic_analysis_logarithm_statement k)).2.1 g h
theorem continuous_logNormDet_numberField : Continuous (lnd : G k n → ℝ) := (Proofs₂.IwasawaCompactSets.lnd_continuous_map_mul_and_rat_eq_zero (adelic_analysis_logarithm_statement k)).1
theorem logNormDet_unipotent₃ {y : G k n} (h : Uni y) : lnd y = 0 := Proofs₂.IntegralEulerProduct.logNormDet_eq_zero_of_unipotentStep (adelic_analysis_logarithm_statement k) (reductionTheory_matrix_holds _ _) y (zs0 h)

def cell (v : Pl k) (n : ℕ) : Set (G k n) := {g | gv v g ∈ IwasawaCell (KO v n) fun _ => 1}
def cells (S : Finset (Pl k)) (n : ℕ) : Set (G k n) := {g | ∀ v ∉ S, g ∈ cell v n}
def tau (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) : G k n := finitePlaceEmbedding v (dg fun j => ϖ ^ l j)

theorem cell_eq (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) : cell v n = P v ϖ 0 := by
  have : wt (n := n) v ϖ 0 = fun _ => 1 := by funext j; simp [wt]
  simp only [P, this, cell]
theorem cell_closed (v : Pl k) : IsClosed (cell v n) := by
  obtain ⟨ϖ, h⟩ := Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  rw [cell_eq v ϖ]
  exact (Proofs₂.EulerProductOnePlace.P_clopen everyPlace_iwa_holds (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k n) v ϖ h 0).1
theorem cell_left (v : Pl k) {y : G k n} (h : Uni y) (g : G k n) : y * g ∈ cell v n ↔ g ∈ cell v n := by
  rw [cell_eq v 1]; exact Proofs₂.EulerProductOnePlace.P_left reductionTheory_matrix_holds v 1 0 y g (zs0 h)
theorem mem_cell_of_mem_maximalCompact {v : Pl k} {g : G k n} (h : gv v g ∈ KO v n) : g ∈ cell v n :=
  ⟨1, _, Proofs₂.EulerFactorisationIwasawaSplitting.uni_one, h, by rw [Proofs₂.EulerProductOnePlace.diagonalGL_fun_one₂, one_mul, one_mul]⟩
theorem cells_meas (S : Finset (Pl k)) : MeasurableSet (cells S n) := by
  have : cells S n = ⋂ v : {v // v ∉ S}, cell v.1 n := by ext; simp [cells]
  rw [this]
  exact (isClosed_iInter fun v : {v // v ∉ S} => cell_closed (n := n) v.1).measurableSet
theorem logNormDet_uniformizerTorus (v : Pl k) {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) (l : Fin n → ℤ) : lnd (tau v ϖ l) = -((∑ j, l j : ℤ) : ℝ) * Real.log (q v) :=
  Proofs₂.IntegralEulerProduct.logNormDet_embedding (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k n) (adelic_analysis_logarithm_statement k) v (q0 v) ϖ h l

theorem rule {H : G k n → ℂ} (hZ : IsInvariantUnipotentTrivialColumns 0 H) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) (c : ℂ)
    (h : ∀ g, gv v g ∈ KO v n → H (tau v ϖ l * g) = c * H g) (g : G k n) (hg : g ∈ cell v n) : H (tau v ϖ l * g) = c * H g := by
  obtain ⟨y, x, hy, hx, e⟩ := hg
  rw [Proofs₂.EulerProductOnePlace.diagonalGL_fun_one₂, mul_one] at e
  have z1 : Uni (finitePlaceEmbedding v y : G k n) := Proofs₂.IntegralEulerProduct.emb_uni _ y hy
  have z2 : Uni (finitePlaceEmbedding v (dg (fun j => ϖ ^ l j) * y * (dg fun j => ϖ ^ l j)⁻¹) : G k n) :=
    Proofs₂.IntegralEulerProduct.emb_uni _ _ (Proofs₂.EulerProductOnePlace.uni_cj' (reductionTheory_matrix_holds _ _) _ hy)
  have e1 : gv v ((finitePlaceEmbedding v y)⁻¹ * g) ∈ KO v n := by rw [map_mul, map_inv, ((adelicAnalysis_aux_three_holds k n).jF v y).2.1, e, inv_mul_cancel_left]; exact hx
  have e2 : tau v ϖ l * g = finitePlaceEmbedding v (dg (fun j => ϖ ^ l j) * y * (dg fun j => ϖ ^ l j)⁻¹) * (tau v ϖ l * ((finitePlaceEmbedding v y)⁻¹ * g)) := by
    simp only [tau, map_mul, map_inv]; group
  rw [e2, hZ _ _ (zs0 z2), h _ e1, ← hZ _ _ (zs0 z1), mul_inv_cancel_left]

structure Good (S : Finset (Pl k)) (H : G k n → ℂ) : Prop where
  cont : Continuous H
  inv : IsInvariantUnipotentTrivialColumns 0 H
  sph : ∀ v ∉ S, ∀ x ∈ KO v n, ∀ g, H (g * finitePlaceEmbedding v x) = H g

theorem part (S : Finset (Pl k)) (g : G k n) (hg : g ∈ cells S n) : ∃ h, IsTrivialOff (S : Set (Pl k)) h ∧ glInfiniteComponent h = glInfiniteComponent g ∧ (∀ v ∈ S, gv v h = gv v g) ∧
    lnd g = lnd h ∧ ∀ H, Good S H → H g = H h := by
  have C := adelicAnalysis_aux_three_holds k n
  have B := adelic_analysis_basis_statement k
  have : ∀ v : Pl k, ∃ y, Uni y ∧ (v ∈ S → y = 1) ∧ (gv v g ∈ KO v n → y ∈ KO v n) ∧ (v ∉ S → y⁻¹ * gv v g ∈ KO v n) := fun v => by
    by_cases a : v ∈ S
    · exact ⟨1, Proofs₂.EulerFactorisationIwasawaSplitting.uni_one, fun _ => rfl, fun _ => one_mem _, fun b => absurd a b⟩
    · obtain ⟨y, x, hy, hx, e⟩ := hg v a
      rw [Proofs₂.EulerProductOnePlace.diagonalGL_fun_one₂, mul_one] at e
      refine ⟨y, hy, fun b => absurd b a, fun b => ?_, fun _ => by rw [e, inv_mul_cancel_left]; exact hx⟩
      rw [e] at b
      exact (Subgroup.mul_mem_cancel_right _ hx).1 b
  choose f f1 f2 f3 f4 using this
  obtain ⟨y, y1, y2⟩ := C.ex 1 f ((C.ae g).mono f3)
  obtain ⟨h, h1, h2⟩ := C.ex (glInfiniteComponent g) (fun v => if v ∈ S then gv v g else 1) ((C.ae g).mono fun v a => by
    split_ifs
    · exact a
    · exact one_mem _)
  have uy : Uni y := Proofs₂.EulerFactorisationIwasawaSplitting.uni_of B y y1 fun v => by rw [y2]; exact f1 v
  have k1 : glInfiniteComponent ((y * h)⁻¹ * g) = 1 := by rw [map_mul, map_inv, map_mul, y1, h1, one_mul, inv_mul_cancel]
  have k3 : ∀ v ∈ S, gv v ((y * h)⁻¹ * g) = 1 := fun v a => by rw [map_mul, map_inv, map_mul, y2, h2, f2 v a, if_pos a, one_mul, inv_mul_cancel]
  have k2 : ∀ v, gv v ((y * h)⁻¹ * g) ∈ KO v n := fun v => by
    by_cases a : v ∈ S
    · rw [k3 v a]; exact one_mem _
    · rw [map_mul, map_inv, map_mul, y2, h2, if_neg a, mul_one]; exact f4 v a
  have e : g = y * h * ((y * h)⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  generalize (y * h)⁻¹ * g = κ at k1 k2 k3 e
  refine ⟨h, fun v a => by rw [h2, if_neg (by simpa using a)], h1, fun v a => by rw [h2, if_pos a], ?_, fun H hH => ?_⟩
  · rw [e, logNormDet_mul_numberField, logNormDet_mul_numberField, logNormDet_unipotent₃ uy, Proofs₂.EulerFactorisationIwasawaSplitting.logNormDet_eq_zero_of_integral B (adelic_analysis_logarithm_statement k) κ k1 k2, zero_add, add_zero]
  · rw [e, C.lev (S : Set (Pl k))ᶜ 1 H hH.cont (fun v a => Proofs₂.WhittakerBasePoint.level_singleton_of_maximalCompact_invariant₂ C H v (hH.sph v (by simpa using a)) 1) κ _
      (Proofs₂.EulerFactorisationIwasawaSplitting.near_K B C S κ k1 k2 k3), hH.inv _ _ (zs0 uy)]

theorem down (S : Finset (Pl k)) {H : G k n → ℂ} (hZ : IsInvariantUnipotentTrivialColumns 0 H)
    (h : ∀ v ∉ S, ∃ ϖ, Unif v ϖ ∧ ∀ g l, gv v g ∈ KO v n → H (tau v ϖ l * g) ≠ 0 → H g ≠ 0 ∧ 0 ≤ ∑ j, l j) (g : G k n) (hg : H g ≠ 0) :
    ∃ g' ∈ cells S n, H g' ≠ 0 ∧ lnd g ≤ lnd g' := by
  have C := adelicAnalysis_aux_three_holds k n
  have : ∀ T : Finset (Pl k), ∀ g : G k n, (∀ v ∉ S, v ∉ T → gv v g ∈ KO v n) → H g ≠ 0 → ∃ g' ∈ cells S n, H g' ≠ 0 ∧ lnd g ≤ lnd g' := fun T => by
    induction T using Finset.induction_on with
    | empty => exact fun g a b => ⟨g, fun v hv => mem_cell_of_mem_maximalCompact (a v hv (by simp)), b, le_rfl⟩
    | insert v T _ ih =>
      intro g a b
      by_cases hv : v ∈ S
      · exact ih g (fun w c d => a w c (by rintro e; rcases Finset.mem_insert.1 e with rfl | e; exacts [c hv, d e])) b
      obtain ⟨ϖ, hϖ, r⟩ := h v hv
      obtain ⟨l, ⟨y, x, hy, hx, e⟩, -⟩ := everyPlace_iwa_holds k v n ϖ hϖ (gv v g)
      obtain ⟨g', hg'⟩ : ∃ g' : G k n, g' = (finitePlaceEmbedding v y * tau v ϖ l)⁻¹ * g := ⟨_, rfl⟩
      have z1 : Uni (finitePlaceEmbedding v y : G k n) := Proofs₂.IntegralEulerProduct.emb_uni _ y hy
      have e1 : gv v g' ∈ KO v n := by
        rw [hg', map_mul, map_inv, map_mul, tau, (C.jF v _).2.1, (C.jF v _).2.1, e, inv_mul_cancel_left]; exact hx
      have e2 : g = finitePlaceEmbedding v y * (tau v ϖ l * g') := by rw [hg']; group
      rw [e2, hZ _ _ (zs0 z1)] at b
      obtain ⟨b1, b2⟩ := r g' l e1 b
      obtain ⟨g'', c1, c2, c3⟩ := ih g' (fun w c d => by
        by_cases f : w = v
        · rw [f]; exact e1
        · rw [hg', map_mul, map_inv, map_mul, tau, (C.jF v _).2.2 w f, (C.jF v _).2.2 w f, mul_one, inv_one, one_mul]
          exact a w c (by simp [f, d])) b1
      refine ⟨g'', c1, c2, le_trans ?_ c3⟩
      rw [e2, logNormDet_mul_numberField, logNormDet_mul_numberField, logNormDet_unipotent₃ z1, logNormDet_uniformizerTorus v hϖ]
      have : (0 : ℝ) ≤ ((∑ j, l j : ℤ) : ℝ) * Real.log (q v) := mul_nonneg (by exact_mod_cast b2) (Real.log_nonneg (by linarith [(numberFieldPlaces_residueCard_holds k).1 v]))
      linarith
  have fin : {v | ¬gv v g ∈ KO v n}.Finite := C.ae g
  exact this fin.toFinset g (fun v _ a => by simpa using a) hg

variable [AdeleTopologyProperties k]

instance lcG : LocallyCompactSpace (G k n) :=
  haveI : T1Space (Matrix (Fin n) (Fin n) (Ad k)) := @T2Space.t1Space _ _ (inferInstanceAs (T2Space (Fin n → Fin n → Ad k)))
  Units.isClosedEmbedding_embedProduct.locallyCompactSpace

theorem shift {H : G k n → ℂ} (hH : Measurable H) (hZ : IsInvariantUnipotentTrivialColumns 0 H) (v : Pl k) {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) (l : Fin n → ℤ) :
    ∫ g, H g ∂qm k n 0 = (q v : ℂ) ^ twoRhoPairing l * ∫ g, H (tau v ϖ l * g) ∂qm k n 0 := by
  have m2 : Measurable fun g => H (tau v ϖ l * g) := hH.comp (measurable_const_mul _)
  have e : (qm k n 0).map H = ENNReal.ofReal (q v ^ twoRhoPairing l) • (qm k n 0).map fun g => H (tau v ϖ l * g) := by
    ext s hs
    rw [Measure.smul_apply, Measure.map_apply hH hs, Measure.map_apply m2 hs, ← lintegral_indicator_one (hH hs), ← lintegral_indicator_one (m2 hs), smul_eq_mul]
    exact Proofs₂.EulerProductOnePlace.shiftL reductionTheory_matrix_holds reduction_theory_aux_four (adelic_analysis_basis_statement k) (adelic_analysis_logarithm_statement k) (adelicAnalysis_aux_three_holds k n) v (q0 v) ϖ h l _ (measurable_one.indicator (hH hs))
      fun y g hy => by simp only [Set.indicator_apply, Set.mem_preimage, hZ y g hy, Pi.one_apply]
  have a := integral_map (μ := qm k n 0) (f := fun z : ℂ => z) hH.aemeasurable aestronglyMeasurable_id
  have b := integral_map (μ := qm k n 0) (f := fun z : ℂ => z) m2.aemeasurable aestronglyMeasurable_id
  rw [← a, ← b, e, integral_smul_measure, ENNReal.toReal_ofReal (zpow_pos (q0 v) _).le, real_smul, ofReal_zpow]

theorem one {H : G k n → ℂ} (hH : Measurable H) (hZ : IsInvariantUnipotentTrivialColumns 0 H) (hI : Integrable H (qm k n 0)) (v : Pl k) {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ)
    (c : (Fin n → ℤ) → ℂ) (hc : ∀ g l, gv v g ∈ KO v n → H (tau v ϖ l * g) = c l * H g) :
    HasSum (fun l => c l * (q v : ℂ) ^ twoRhoPairing l * ∫ g in cell v n, H g ∂qm k n 0) (∫ g, H g ∂qm k n 0) := by
  have mP := fun l : Fin n → ℤ => (Proofs₂.EulerProductOnePlace.P_clopen everyPlace_iwa_holds (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k n) v ϖ h l).2.measurableSet
  have e : ∀ l, ∫ g in P v ϖ l, H g ∂qm k n 0 = c l * (q v : ℂ) ^ twoRhoPairing l * ∫ g in cell v n, H g ∂qm k n 0 := fun l => by
    rw [← integral_indicator (mP l), shift (hH.indicator (mP l)) (fun y g hy => by
      simp only [Set.indicator_apply, Proofs₂.EulerProductOnePlace.P_left reductionTheory_matrix_holds v ϖ l y g hy, hZ y g hy]) v h l, mul_comm (c l), mul_assoc,
      ← integral_indicator (cell_closed v).measurableSet, ← integral_const_mul (c l)]
    congr 2
    funext g
    have : tau v ϖ l * g ∈ P v ϖ l ↔ g ∈ cell v n := by
      show gv v (tau v ϖ l * g) ∈ IwasawaCell _ _ ↔ _
      rw [map_mul, tau, ((adelicAnalysis_aux_three_holds k n).jF v _).2.1]
      exact Proofs₂.EulerProductOnePlace.diagonal_mul_mem_cell_iff (reductionTheory_matrix_holds _ _) _ _ _
    simp only [Set.indicator_apply, this]
    split_ifs with a
    · exact rule hZ v ϖ l _ (fun g => hc g l) g a
    · simp
  have := hasSum_integral_iUnion mP (Proofs₂.EulerProductOnePlace.P_disj everyPlace_iwa_holds v ϖ h) (f := H) (μ := qm k n 0) hI.integrableOn
  rw [Proofs₂.EulerProductOnePlace.P_union everyPlace_iwa_holds v ϖ h, Measure.restrict_univ] at this
  simpa only [e] using this

theorem euler_ge (S : Finset (Pl k)) {H : G k n → ℂ} (hH : Measurable H) (hZ : IsInvariantUnipotentTrivialColumns 0 H) (hI : Integrable H (qm k n 0)) (p : Pl k → ℝ) (σ : ℝ)
    (hp : HasSum (fun v : {v // v ∉ S} => p v) σ) (hl : ∀ v ∉ S, ∃ (ϖ : (v.adicCompletion k)ˣ) (c : (Fin n → ℤ) → ℂ), Unif v ϖ ∧
      (∀ g l, gv v g ∈ KO v n → H (tau v ϖ l * g) = c l * H g) ∧ ∀ L, HasSum (fun l => c l * (q v : ℂ) ^ twoRhoPairing l) L → Real.exp (p v) ≤ ‖L‖) :
    Real.exp σ * ‖∫ g in cells S n, H g ∂qm k n 0‖ ≤ ‖∫ g, H g ∂qm k n 0‖ := by
  have := Proofs₂.EulerProductAllPlaces.countable_finite_places k
  let A : Finset {v // v ∉ S} → Set (G k n) := fun T => {g | ∀ v ∈ T, g ∈ cell v.1 n}
  have mA : ∀ T, MeasurableSet (A T) := fun T => by
    have : A T = ⋂ v ∈ T, cell v.1 n := by ext; simp [A]
    rw [this]
    exact (isClosed_biInter fun v _ => cell_closed v.1).measurableSet
  have lim : Tendsto (fun T => ∫ g in A T, H g ∂qm k n 0) atTop (𝓝 (∫ g in cells S n, H g ∂qm k n 0)) := by
    rw [← integral_indicator (cells_meas S)]
    simp only [← integral_indicator (mA _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => ‖H g‖) (.of_forall fun T => (hH.indicator (mA T)).aestronglyMeasurable)
      (.of_forall fun T => .of_forall fun g => norm_indicator_le_norm_self _ _) hI.norm (.of_forall fun g => ?_)
    by_cases hg : g ∈ cells S n
    · refine tendsto_const_nhds.congr fun T => ?_
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem (show g ∈ A T from fun v _ => hg v.1 v.2)]
    · obtain ⟨v, hv, hn⟩ : ∃ v, v ∉ S ∧ g ∉ cell v n := by
        by_contra a
        exact hg fun v hv => by_contra fun b => a ⟨v, hv, b⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({⟨v, hv⟩} : Finset {v // v ∉ S})] with T hT
      rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (show g ∉ A T from fun h => hn (h ⟨v, hv⟩ (hT (Finset.mem_singleton_self _))))]
  refine le_of_tendsto' (((Real.continuous_exp.tendsto σ).comp hp).mul lim.norm) fun T => ?_
  show Real.exp (∑ v ∈ T, p v) * _ ≤ _
  induction T using Finset.induction_on with
  | empty =>
    have : A ∅ = Set.univ := by ext; simp [A]
    rw [this, setIntegral_univ]; simp
  | insert v T hv ih =>
    refine le_trans ?_ ih
    rw [Finset.sum_insert hv, add_comm, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases h0 : ∫ g in A (insert v T), H g ∂qm k n 0 = 0
    · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
    obtain ⟨ϖ, c, hϖ, hr, hL⟩ := hl v.1 v.2
    have e : A (insert v T) = A T ∩ cell v.1 n := Set.ext fun g => (Finset.forall_mem_insert _ _ _).trans and_comm
    have s := one (hH.indicator (mA T)) (fun y g hy => by
      have : y * g ∈ A T ↔ g ∈ A T := forall₂_congr fun w _ => cell_left w.1 hy.1 g
      simp only [Set.indicator_apply, this, hZ y g hy]) (hI.indicator (mA T)) v.1 hϖ c fun g l hg => by
      have : tau v.1 ϖ l * g ∈ A T ↔ g ∈ A T := forall₂_congr fun w hw => by
        show gv w.1 (tau v.1 ϖ l * g) ∈ IwasawaCell _ _ ↔ _
        rw [map_mul, tau, ((adelicAnalysis_aux_three_holds k n).jF v.1 _).2.2 w.1 (fun e => hv (Subtype.ext e ▸ hw)), one_mul]
        rfl
      simp only [Set.indicator_apply, this]
      split_ifs
      · exact hr g l hg
      · simp
    simp only [integral_indicator (mA T), Measure.restrict_restrict (mA T), ← e] at s
    have h2 := s.mul_right (∫ g in A (insert v T), H g ∂qm k n 0)⁻¹
    simp only [mul_inv_cancel_right₀ h0] at h2
    have h3 := hL _ h2
    rwa [norm_mul, norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 h0)] at h3

theorem qm_ne_zero_of_mem_nhds_one (B : Set (G k n)) (h1 : B ∈ 𝓝 1) (h2 : ∀ y g, Uni y → g ∈ B → y * g ∈ B) : qm k n 0 B ≠ 0 := fun e => by
  have ex := Proofs₂.QuotientFundamentalDomain.exists_fd _ (Proofs₂.AdelicQuotientMeasure.nbhd adelic_analysis_strong_approximation k n 0 (reductionTheory_matrix_holds _ _))
  have e1 : fd ((Subgroup.closure {γ : GL (Fin n) k | IsUnipotentFromRow 0 γ}).map (rat (k := k))) = ex.choose := by unfold fd; rw [dif_pos ex]
  obtain ⟨mD, hD⟩ := ex.choose_spec
  rw [qm, e1, Measure.restrict_apply' mD] at e
  have := Proofs₂.AdelicQuotientMeasure.count k n 0
  refine (Measure.measure_pos_of_mem_nhds (Measure.haar : Measure (G k n)) h1).ne' (measure_mono_null
    (t := ⋃ γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, (fun g => rat γ.1 * g) ⁻¹' (B ∩ ex.choose)) (fun g hg => ?_) (measure_iUnion_null fun γ => ?_))
  · obtain ⟨⟨x, hx⟩, a, -⟩ := hD g
    obtain ⟨γ, b, rfl⟩ := (Proofs₂.AdelicQuotientMeasure.mem_map_closure_mirabolic_iff 0 (reductionTheory_matrix_holds _ _) x).1 hx
    refine Set.mem_iUnion.2 ⟨⟨γ, b⟩, h2 _ g (fun i j hij => ?_) hg, a⟩
    rw [Proofs₂.AdelicQuotientMeasure.rat_val, b i j (Nat.zero_le _) hij]
    split_ifs <;> simp
  · rw [measure_preimage_mul, e]

theorem thick (S : Finset (Pl k)) (𝒜 : G k n → ℂ) (c : Continuous 𝒜) (h1 : 𝒜 1 = 1) : ∃ B ⊆ cells S n, qm k n 0 B ≠ 0 ∧
    ∀ g ∈ B, -1 ≤ lnd g ∧ ∃ h, IsTrivialOff (S : Set (Pl k)) h ∧ 1 / 2 ≤ ‖𝒜 h‖ ∧ ∀ H, Good S H → H g = H h := by
  have C := adelicAnalysis_aux_three_holds k n
  refine ⟨{g | g ∈ cells S n ∧ -1 ≤ lnd g ∧ ∃ h, IsTrivialOff (S : Set (Pl k)) h ∧ 1 / 2 ≤ ‖𝒜 h‖ ∧ ∀ H, Good S H → H g = H h}, fun g a => a.1,
    qm_ne_zero_of_mem_nhds_one _ ?_ ?_, fun g a => a.2⟩
  · obtain ⟨ε, M, e0, -, hU⟩ := C.nhd {h | 1 / 2 < ‖𝒜 h‖} ((isOpen_lt continuous_const c.norm).mem_nhds (by simp [h1]; norm_num)) S
    have l1 : lnd (1 : G k n) = 0 := logNormDet_unipotent₃ Proofs₂.EulerFactorisationIwasawaSplitting.uni_one
    filter_upwards [C.opn ε M e0, (isOpen_lt (continuous_const (y := (-1 : ℝ))) (continuous_logNormDet_numberField (k := k) (n := n))).mem_nhds (by simp [l1])] with g a b
    have hg : g ∈ cells S n := fun v _ => mem_cell_of_mem_maximalCompact (a.2.2 v).1
    obtain ⟨h, p1, p2, p3, -, p5⟩ := part S g hg
    refine ⟨hg, le_of_lt b, h, p1, le_of_lt (hU h ⟨by rw [p2]; exact a.1, p1, fun v => ?_⟩), p5⟩
    by_cases hv : v ∈ S
    · rw [p3 v hv]; exact a.2.2 v
    · rw [p1 v (by simpa using hv)]
      exact ⟨one_mem _, fun i j => by simp⟩
  · rintro y g hy ⟨a, b, h, p1, p2, p3⟩
    exact ⟨fun v hv => (cell_left v hy g).2 (a v hv), by rw [logNormDet_mul_numberField, logNormDet_unipotent₃ hy, zero_add]; exact b, h, p1, p2, fun H hH => (hH.inv y g (zs0 hy)).trans (p3 H hH)⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Rankin
