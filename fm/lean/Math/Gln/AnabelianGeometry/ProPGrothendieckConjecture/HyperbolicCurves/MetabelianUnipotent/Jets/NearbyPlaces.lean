import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.VanishingOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.ExponentialGerms.ParallelRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.DifferenceQuotients

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {V : A.P} {N N' : OpenSubgroup Y.Q} {ρ ρ' : Qb p} {b b' : X.Ω} {ψ c c' : Y.Q → ℂ_[p]} {j : ℕ} {L L' : ℂ_[p]}
theorem exists_uniform_leading_coeff_of_approx {I P : Type} {𝓕 : Filter P} {f : I → P → ℂ_[p]} {σ : P → ℂ_[p]} (fr : ∃ᶠ W in 𝓕, σ W ≠ 0) (h : ∀ ε > (0 : ℝ), ∃ T ∈ 𝓕, ∀ a, ∃ L, ∀ W ∈ T, ‖f a W - L * σ W‖ ≤ ε * ‖σ W‖) :
    ∃ L : I → ℂ_[p], ∀ ε > (0 : ℝ), ∀ᶠ W in 𝓕, ∀ a, ‖f a W - L a * σ W‖ ≤ ε * ‖σ W‖ := by
  have nb := frequently_iff_neBot.1 fr
  have k : ∀ a ε L, ∀ T ∈ 𝓕, (∀ W ∈ T, ‖f a W - L * σ W‖ ≤ ε * ‖σ W‖) → ∀ᶠ W in 𝓕 ⊓ 𝓟 {W | σ W ≠ 0}, f a W / σ W ∈ Metric.closedBall L ε := fun a ε L T m o =>
    eventually_inf_principal.2 (mem_of_superset m fun W w n => by
      rw [mem_closedBall_iff_norm, div_sub' n, norm_div, div_le_iff₀ (norm_pos_iff.2 n), mul_comm]; exact o W w)
  choose Λ hΛ using fun a => cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨nb.map fun W => f a W / σ W, fun ε e => by
    obtain ⟨T, m, o⟩ := h _ (half_pos e)
    obtain ⟨L, o⟩ := o a
    exact ⟨_, k a _ L T m o, fun x u y v => ((IsUltrametricDist.dist_triangle_max x L y).trans (max_le u (Metric.mem_closedBall'.1 v))).trans_lt (half_lt_self e)⟩⟩)
  refine ⟨Λ, fun ε e => ?_⟩
  obtain ⟨T, m, o⟩ := h ε e
  refine mem_of_superset m fun W w a => ?_
  obtain ⟨L, o⟩ := o a
  simpa [sub_mul] using ultrametric_norm_sub_le_of_le_of_le (o W w) (norm_mul_le_mul_of_le_of_le (mem_closedBall_iff_norm.1 (Metric.isClosed_closedBall.mem_of_tendsto (hΛ a) (k a ε L T m o))) (le_refl ‖σ W‖))
variable (V N) in
theorem exists_sheet_of_openSubgroup : ∃ ρ b, A.LayerPlaceCondition N.toSubgroup V ρ b := ((padicSimpson_areEdgeRepresentatives p X Y.odd).2.1 _ _ _ _ _ (co_rc0 A.mp N) fun _ a => A.mp.ft a.1).1 V V.2
theorem exists_small_sheet_inf (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (k : A.LayerPlaceCondition N'.toSubgroup V ρ' b') {δ : ℝ} (d : 0 < δ) :
    ∃ r, ‖r‖ ≤ δ ∧ A.LayerPlaceCondition (N ⊓ N').toSubgroup V r (b * b') ∧ ∀ W, A.IsNearbyPlace V r (b * b') W → A.IsNearbyPlace V ρ b W ∧ A.IsNearbyPlace V ρ' b' W := by
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d (lt_min (norm_pos_iff.2 h.1) (norm_pos_iff.2 k.1)))
  simp only [lt_min_iff] at r1
  have h' := (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ h _ h.2.1 r (norm_pos_iff.1 r0) r1.2.1.le
  have k' := (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ k _ k.2.1 r (norm_pos_iff.1 r0) r1.2.2.le
  have := s0_int Y.odd A.mp.rc.1 h' k'
  rw [show A.LayerAutomorphismSet N.toSubgroup ∩ A.LayerAutomorphismSet N'.toSubgroup = A.LayerAutomorphismSet (N ⊓ N').toSubgroup from Set.ext fun s => and_and_left.symm] at this
  exact ⟨r, r1.1.le, this, fun W m => ((mem_sheet_mul_iff h' k').1 m).imp (fun a => ⟨PP_mono (Metric.closedBall_subset_closedBall r1.2.1.le) a.1, a.2⟩)
    fun a => ⟨PP_mono (Metric.closedBall_subset_closedBall r1.2.2.le) a.1, a.2⟩⟩
variable (V) in
def j3F : Filter A.P where
  sets := {T | ∃ (N : OpenSubgroup Y.Q) (ρ : _) (b : _), A.LayerPlaceCondition N.toSubgroup V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → W ∈ T}
  univ_sets := let ⟨ρ, b, h⟩ := exists_sheet_of_openSubgroup V ⊤; ⟨⊤, ρ, b, h, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨N, ρ, b, h, k⟩ l => ⟨N, ρ, b, h, fun W m => l (k W m)⟩
  inter_sets := fun ⟨_, _, _, h, k⟩ ⟨_, _, _, h', k'⟩ => let ⟨r, _, a, o⟩ := exists_small_sheet_inf h h' one_pos; ⟨_, r, _, a, fun W m => ⟨k W (o W m).1, k' W (o W m).2⟩⟩
theorem exists_small_sheets_of_eventually_near {R : A.P → Prop} (h : ∀ᶠ W in j3F V, R W) : ∃ N₁ : OpenSubgroup Y.Q, ∀ N ≤ N₁, ∀ δ > (0 : ℝ), ∃ ρ b, A.LayerPlaceCondition N.toSubgroup V ρ b ∧ ‖ρ‖ ≤ δ ∧ ∀ W, A.IsNearbyPlace V ρ b W → R W := by
  obtain ⟨N₁, ρ, b, h, k⟩ := h
  refine ⟨N₁, fun N le δ d => ?_⟩
  obtain ⟨_, _, h'⟩ := exists_sheet_of_openSubgroup V N
  obtain ⟨r, r1, a, o⟩ := exists_small_sheet_inf h h' d
  rw [inf_eq_right.2 le] at a
  exact ⟨r, _, a, r1, fun W m => k W (o W m).1⟩
variable (V) in
def localParameterAt₂ (W : X.ValuationRings) : ℂ_[p] := (X.ev W A.t - X.ev V A.t : Qb p)
theorem mem_unmarked_places_of_mem_sheet {J} (h : IsSheetOverDisc X A.t A.B J V ρ b) {W} (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b) : W ∈ X.PP A.t A.Bᶜ := ⟨m.1.1, m.1.2.1, (h.2.2.2.1 _ m.1.2.2).1⟩
theorem norm_localParameterAt_le_radius {W} (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b) : ‖localParameterAt₂ V W‖ ≤ ‖ρ‖ := (PadicComplex.norm_extends _ _).trans_le (mem_closedBall_iff_norm.1 m.1.2.2)
theorem frequently_localParameterAt_pow_ne_zero : ∃ᶠ W : A.P in j3F V, localParameterAt₂ V W ^ j ≠ 0 := fun ⟨N, ρ, b, h, k⟩ => by
  obtain ⟨W, m, e⟩ := (h.2.2.2.1 (X.ev V A.t + ρ) (by simp)).2.1
  refine k ⟨W, mem_unmarked_places_of_mem_sheet h m⟩ m (pow_ne_zero _ (norm_pos_iff.1 ?_))
  rw [localParameterAt₂, e, PadicComplex.norm_extends, add_sub_cancel_left]; exact norm_pos_iff.2 h.1
theorem eventually_norm_localParameterAt_le {δ : ℝ} (d : 0 < δ) : ∀ᶠ W : A.P in j3F V, ‖localParameterAt₂ V W‖ ≤ δ := by
  obtain ⟨N, h⟩ := exists_small_sheets_of_eventually_near (V := V) (eventually_true _)
  obtain ⟨ρ, b, h, k, -⟩ := h N le_rfl δ d
  exact ⟨N, ρ, b, h, fun W m => (norm_localParameterAt_le_radius m).trans k⟩
variable (V j ψ c L) in
def isJetCoefficient : Prop := (fun W => A.bz ψ c W - L * localParameterAt₂ V W ^ j) =o[j3F V] fun W => localParameterAt₂ V W ^ j
theorem isJetCoefficient_smul_add (a : ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c') (h : isJetCoefficient V ψ c j L) (h' : isJetCoefficient V ψ c' j L') : isJetCoefficient V ψ (a • c + c') j (a * L + L') :=
  ((h.const_mul_left a).add h').congr_left fun W => by rw [twistedForm_smul_add A Y.odd W a z z']; ring
theorem isJetCoefficient_unique (h : isJetCoefficient V ψ c j L) (h' : isJetCoefficient V ψ c j L') : L = L' := by_contra fun n =>
  isLittleO_irrefl frequently_localParameterAt_pow_ne_zero ((isLittleO_const_mul_left_iff (sub_ne_zero.2 n)).1 ((h'.sub h).congr_left fun W => by ring))
theorem formValue_zero_cocycle (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (W : A.P) : A.bz ψ 0 W = 0 := by simpa using twistedForm_smul_add A Y.odd W 1 (dp_z0 z) (dp_z0 z)
theorem isJetCoefficient_zero (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : isJetCoefficient V ψ 0 j 0 := (isLittleO_zero _ _).congr_left fun W => by simp [formValue_zero_cocycle z]
theorem isJetCoefficient_iff_eventually_norm_le : isJetCoefficient V ψ c j L ↔ ∀ ε > (0 : ℝ), ∀ᶠ W in j3F V, ‖A.bz ψ c W - L * localParameterAt₂ V W ^ j‖ ≤ ε * ‖localParameterAt₂ V W ^ j‖ := isLittleO_iff
theorem higgsField_character_eq_formValue (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (W : A.P) : th X A.t (fun g => !![ψ (A.π g)]) W 0 0 = A.bz ψ (ψ - 1) W := congrFun (congrFun (representationField_character A Y.odd W z) 0) 0
theorem norm_formValue_le_of_isJetCoefficient_zero (jm : VanishingOrderRises) (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (r1 : ‖ρ‖ ≤ 1) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (sm : ∀ u ∈ N, ‖ψ u - 1‖ * p ^ 12 ≤ 1) {M : ℝ}
    (bd : ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz ψ (ψ - 1) W‖ ≤ M * ‖localParameterAt₂ V W‖ ^ j ∧ ‖A.bz ψ c W‖ ≤ M) (o : ∀ i < j, isJetCoefficient V ψ c i 0) :
    ∀ i ≤ j, ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz ψ c W‖ ≤ M / ‖ρ‖ ^ i * ‖localParameterAt₂ V W‖ ^ i := fun i => by
  have r0 := norm_pos_iff.2 h.1
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bd V h.2.1).2
  induction i with
  | zero => exact fun _ W m => by simpa using (bd W m).2
  | succ i ih =>
    intro le W m
    rw [pow_succ ‖ρ‖, ← div_div, div_mul_eq_mul_div, le_div_iff₀ r0]
    refine jm p X Y.odd A.t A.B (co_sub A.mp N.toSubgroup) V ρ b _ _ (localParameterAt₂ V) i _ h (fun _ a => A.mp.ft a.1) (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z) N) (fun _ => rfl)
      (fun U u => ⟨?_, ih (by omega) ⟨U, mem_unmarked_places_of_mem_sheet h u⟩ u⟩) (fun g a => sm _ a.2) (fun δ d => ?_) W m
    · refine (congrArg norm (higgsField_character_eq_formValue z ⟨U, mem_unmarked_places_of_mem_sheet h u⟩)).trans_le ((bd ⟨U, mem_unmarked_places_of_mem_sheet h u⟩ u).1.trans (mul_le_mul (le_div_self M0 (pow_pos r0 _) (pow_le_one₀ r0.le r1))
        (pow_le_pow_of_le_one (norm_nonneg _) ((norm_localParameterAt_le_radius u).trans r1) le) (by positivity) (by positivity)))
    · obtain ⟨N₁, k⟩ := exists_small_sheets_of_eventually_near (isJetCoefficient_iff_eventually_norm_le.1 (o i le) δ d)
      obtain ⟨r, β, k, -, k'⟩ := k (N ⊓ N₁) inf_le_right 1 one_pos
      exact ⟨co_sub A.mp (N ⊓ N₁).toSubgroup, r, β, fun _ a => ⟨a.1, a.2.1⟩, gm_mem_of_rc (co_rc0 A.mp _), k, fun U u => by
        have := k' ⟨U, mem_unmarked_places_of_mem_sheet k u⟩ u
        rwa [zero_mul, sub_zero, norm_pow] at this⟩
variable {I : Type} {Ψ γ : I → Y.Q → ℂ_[p]} (z : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ a) (γ a)) (n1 : ∀ a u, ‖γ a u‖ ≤ 1) (sm : ∀ ε > (0 : ℝ), ∃ N : OpenSubgroup Y.Q, ∀ a, ∀ u ∈ N, ‖Ψ a u - 1‖ ≤ ε)
  (o : ∀ a, ∀ i < j, isJetCoefficient V (Ψ a) (γ a) i 0)
include z n1 sm
theorem exists_sheet_uniform_formValue_bound {M : ℝ} (t : ∀ᶠ W in j3F V, ∀ a, ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ M * ‖localParameterAt₂ V W‖ ^ j) : ∃ (N : OpenSubgroup Y.Q) (ρ : _) (b : _) (K : ℝ), A.LayerPlaceCondition N.toSubgroup V ρ b ∧ ‖ρ‖ ≤ 1 ∧
    ∀ a, (∀ u ∈ N, ‖Ψ a u - 1‖ * p ^ 12 ≤ 1) ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ K * ‖localParameterAt₂ V W‖ ^ j ∧ ‖A.bz (Ψ a) (γ a) W‖ ≤ K := by
  have p0 : (0 : ℝ) < p ^ 12 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  obtain ⟨N, sm⟩ := sm _ (one_div_pos.2 p0)
  obtain ⟨N₁, k⟩ := exists_small_sheets_of_eventually_near t
  obtain ⟨ρ, b, h, r, k⟩ := k (N ⊓ N₁) inf_le_right _ (lt_min one_pos (show 0 < 1 / ((|M| + 1) * p ^ 12) by positivity))
  rw [le_min_iff, le_div_iff₀ (by positivity)] at r
  have k' : ∀ W, A.IsNearbyPlace V ρ b W → ∀ a, ∀ K, |M| ≤ K → ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ K * ‖localParameterAt₂ V W‖ ^ j := fun W m a K l =>
    (k W m a).trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans l) (by positivity))
  refine ⟨_, ρ, b, max |M| (p ^ 12 / ‖ρ‖), h, r.1, fun a => ⟨fun u m => (le_div_iff₀ p0).1 (sm a u m.1), fun W m => ⟨k' W m a _ (le_max_left _ _), le_max_of_le_right ?_⟩⟩⟩
  rw [le_div_iff₀' (norm_pos_iff.2 h.1)]
  refine gg_holds₂ p X Y.odd A.t A.B (co_sub A.mp (N ⊓ N₁).toSubgroup) V ρ b _ _ h (fun _ a => A.mp.ft a.1) (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle (z a)) _) (fun _ _ => n1 a _) (fun U u => le_trans ?_ r.2) W m
  have := (k' ⟨U, mem_unmarked_places_of_mem_sheet h u⟩ u a (|M| + 1) (by linarith)).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) ((norm_localParameterAt_le_radius u).trans r.1)))
  rw [← higgsField_character_eq_formValue (z a)] at this
  rw [mul_assoc]; gcongr
include o
theorem exists_uniform_formValue_bound_pow (jm : VanishingOrderRises) {M : ℝ} (t : ∀ᶠ W in j3F V, ∀ a, ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ M * ‖localParameterAt₂ V W‖ ^ j) : ∃ K : ℝ, ∀ᶠ W in j3F V, ∀ a, ‖A.bz (Ψ a) (γ a) W‖ ≤ K * ‖localParameterAt₂ V W‖ ^ j := by
  obtain ⟨N, ρ, b, K, h, r, k⟩ := exists_sheet_uniform_formValue_bound z n1 sm t
  exact ⟨_, N, ρ, b, h, fun W m a => norm_formValue_le_of_isJetCoefficient_zero jm h r (z a) (k a).1 (k a).2 (o a) j le_rfl W m⟩
theorem exists_uniform_jetCoefficient_of_bounded (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) {M : ℝ} (t : ∀ᶠ W in j3F V, ∀ a, ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ M * ‖localParameterAt₂ V W‖ ^ (j + 1)) :
    ∃ L : I → ℂ_[p], ∀ ε > (0 : ℝ), ∀ᶠ W in j3F V, ∀ a, ‖A.bz (Ψ a) (γ a) W - L a * localParameterAt₂ V W ^ j‖ ≤ ε * ‖localParameterAt₂ V W ^ j‖ := by
  obtain ⟨K, k⟩ := exists_uniform_formValue_bound_pow z n1 sm o jm (M := |M|) ((t.and (eventually_norm_localParameterAt_le one_pos)).mono fun W w a => (w.1 a).trans
    (mul_le_mul (le_abs_self M) (pow_le_pow_of_le_one (norm_nonneg _) w.2 j.le_succ) (by positivity) (abs_nonneg M)))
  obtain ⟨N₁, k⟩ := exists_small_sheets_of_eventually_near (t.and k)
  refine exists_uniform_leading_coeff_of_approx frequently_localParameterAt_pow_ne_zero fun ε e => ?_
  have e' : 0 < ε / (p ^ 12 * max |M| K + 1) := by positivity
  obtain ⟨N, sm⟩ := sm _ e'
  obtain ⟨ρ, b, h, r, k⟩ := k (N ⊓ N₁) inf_le_right _ (lt_min one_pos e')
  have r0 := norm_pos_iff.2 h.1
  refine ⟨_, Eventually.and (show ∀ᶠ W in j3F V, A.IsNearbyPlace V ρ b W from ⟨_, ρ, b, h, fun _ m => m⟩) (eventually_norm_localParameterAt_le (mul_pos e' r0)), fun a => ?_⟩
  refine (jl p X Y.odd A.t A.B (co_sub A.mp (N ⊓ N₁).toSubgroup) V ρ b _ _ (localParameterAt₂ V) j (max |M| K) h (fun _ a => A.mp.ft a.1) (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle (z a)) _) (fun _ => rfl)
    (fun U u => ⟨(congrArg norm (higgsField_character_eq_formValue (z a) ⟨U, mem_unmarked_places_of_mem_sheet h u⟩)).trans_le (((k ⟨U, mem_unmarked_places_of_mem_sheet h u⟩ u).1 a).trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_abs_self M)) (by positivity))),
      ((k ⟨U, mem_unmarked_places_of_mem_sheet h u⟩ u).2 a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩) _ (r.trans (min_le_left _ _)) fun g m => ⟨sm a _ m.2.1, n1 a _⟩).imp
    fun L l W m => (l W m.1).trans ?_
  rw [norm_pow, max_eq_left (r.trans (min_le_right _ _)), max_eq_left ((div_le_iff₀ r0).2 m.2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith
end ProPGrothendieck.HyperbolicCurves
