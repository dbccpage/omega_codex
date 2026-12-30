import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Jets.Flag

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
structure rfG (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  r : ℕ
  x : Fin (r + 1) → Q
  odd : p ≠ 2
  r1 : 1 ≤ r
  fr : Fr p ⊤ x
attribute [instance] rfG.q1 rfG.q2 rfG.q3 rfG.q4 rfG.q5 rfG.q6
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} {V : A.P} {N N' : OpenSubgroup Y.Q} {ρ ρ' : Qb p} {b b' : X.Ω} {ψ c c' : Y.Q → ℂ_[p]} {j : ℕ} {L L' : ℂ_[p]}
variable (V N) in
theorem open_exists_sheet_of_openSubgroup : ∃ ρ b, A.LayerPlaceCondition N.toSubgroup V ρ b := ((padicSimpson_areEdgeRepresentatives p X Y.odd).2.1 _ _ _ _ _ (co_rc0 A.mp N) fun _ a => A.mp.ft a.1).1 V V.2
theorem open_exists_small_sheet_inf (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (k : A.LayerPlaceCondition N'.toSubgroup V ρ' b') {δ : ℝ} (d : 0 < δ) :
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
def nearbyPlacesFilter : Filter A.P where
  sets := {T | ∃ (N : OpenSubgroup Y.Q) (ρ : _) (b : _), A.LayerPlaceCondition N.toSubgroup V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → W ∈ T}
  univ_sets := let ⟨ρ, b, h⟩ := open_exists_sheet_of_openSubgroup V ⊤; ⟨⊤, ρ, b, h, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨N, ρ, b, h, k⟩ l => ⟨N, ρ, b, h, fun W m => l (k W m)⟩
  inter_sets := fun ⟨_, _, _, h, k⟩ ⟨_, _, _, h', k'⟩ => let ⟨r, _, a, o⟩ := open_exists_small_sheet_inf h h' one_pos; ⟨_, r, _, a, fun W m => ⟨k W (o W m).1, k' W (o W m).2⟩⟩
theorem exists_small_sheets_of_nearbyPlacesFilter {R : A.P → Prop} (h : ∀ᶠ W in nearbyPlacesFilter V, R W) : ∃ N₁ : OpenSubgroup Y.Q, ∀ N ≤ N₁, ∀ δ > (0 : ℝ), ∃ ρ b, A.LayerPlaceCondition N.toSubgroup V ρ b ∧ ‖ρ‖ ≤ δ ∧ ∀ W, A.IsNearbyPlace V ρ b W → R W := by
  obtain ⟨N₁, ρ, b, h, k⟩ := h
  refine ⟨N₁, fun N le δ d => ?_⟩
  obtain ⟨_, _, h'⟩ := open_exists_sheet_of_openSubgroup V N
  obtain ⟨r, r1, a, o⟩ := open_exists_small_sheet_inf h h' d
  rw [inf_eq_right.2 le] at a
  exact ⟨r, _, a, r1, fun W m => k W (o W m).1⟩
variable (V) in
def localParameterAt (W : X.ValuationRings) : ℂ_[p] := (X.ev W A.t - X.ev V A.t : Qb p)
theorem open_mem_unmarked_places_of_mem_sheet {J} (h : IsSheetOverDisc X A.t A.B J V ρ b) {W} (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b) : W ∈ X.PP A.t A.Bᶜ := ⟨m.1.1, m.1.2.1, (h.2.2.2.1 _ m.1.2.2).1⟩
theorem open_norm_localParameterAt_le_radius {W} (m : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b) : ‖localParameterAt V W‖ ≤ ‖ρ‖ := (PadicComplex.norm_extends _ _).trans_le (mem_closedBall_iff_norm.1 m.1.2.2)
theorem frequently_nearby_localParameterAt_pow_ne_zero : ∃ᶠ W : A.P in nearbyPlacesFilter V, localParameterAt V W ^ j ≠ 0 := fun ⟨N, ρ, b, h, k⟩ => by
  obtain ⟨W, m, e⟩ := (h.2.2.2.1 (X.ev V A.t + ρ) (by simp)).2.1
  refine k ⟨W, open_mem_unmarked_places_of_mem_sheet h m⟩ m (pow_ne_zero _ (norm_pos_iff.1 ?_))
  rw [localParameterAt, e, PadicComplex.norm_extends, add_sub_cancel_left]; exact norm_pos_iff.2 h.1
theorem eventually_nearby_norm_localParameterAt_le {δ : ℝ} (d : 0 < δ) : ∀ᶠ W : A.P in nearbyPlacesFilter V, ‖localParameterAt V W‖ ≤ δ := by
  obtain ⟨N, h⟩ := exists_small_sheets_of_nearbyPlacesFilter (V := V) (eventually_true _)
  obtain ⟨ρ, b, h, k, -⟩ := h N le_rfl δ d
  exact ⟨N, ρ, b, h, fun W m => (open_norm_localParameterAt_le_radius m).trans k⟩
variable (V j ψ c L) in
def isCoeffOfOrder : Prop := (fun W => A.bz ψ c W - L * localParameterAt V W ^ j) =o[nearbyPlacesFilter V] fun W => localParameterAt V W ^ j
theorem isCoeffOfOrder_lin (a : ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c') (h : isCoeffOfOrder V ψ c j L) (h' : isCoeffOfOrder V ψ c' j L') : isCoeffOfOrder V ψ (a • c + c') j (a * L + L') :=
  ((h.const_mul_left a).add h').congr_left fun W => by rw [twistedForm_smul_add A Y.odd W a z z']; ring
theorem isCoeffOfOrder_unique (h : isCoeffOfOrder V ψ c j L) (h' : isCoeffOfOrder V ψ c j L') : L = L' := by_contra fun n =>
  isLittleO_irrefl frequently_nearby_localParameterAt_pow_ne_zero ((isLittleO_const_mul_left_iff (sub_ne_zero.2 n)).1 ((h'.sub h).congr_left fun W => by ring))
theorem open_formValue_zero_cocycle (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (W : A.P) : A.bz ψ 0 W = 0 := by simpa using twistedForm_smul_add A Y.odd W 1 (dp_z0 z) (dp_z0 z)
theorem isCoeffOfOrder_0 (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : isCoeffOfOrder V ψ 0 j 0 := (isLittleO_zero _ _).congr_left fun W => by simp [open_formValue_zero_cocycle z]
theorem isCoeffOfOrder_iff : isCoeffOfOrder V ψ c j L ↔ ∀ ε > (0 : ℝ), ∀ᶠ W in nearbyPlacesFilter V, ‖A.bz ψ c W - L * localParameterAt V W ^ j‖ ≤ ε * ‖localParameterAt V W ^ j‖ := isLittleO_iff
theorem open_higgsField_character_eq_formValue (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (W : A.P) : th X A.t (fun g => !![ψ (A.π g)]) W 0 0 = A.bz ψ (ψ - 1) W := congrFun (congrFun (representationField_character A Y.odd W z) 0) 0
theorem norm_formValue_le_of_isCoeffOfOrder_zero (jm : VanishingOrderRises) (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (r1 : ‖ρ‖ ≤ 1) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (sm : ∀ u ∈ N, ‖ψ u - 1‖ * p ^ 12 ≤ 1) {M : ℝ}
    (bd : ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz ψ (ψ - 1) W‖ ≤ M * ‖localParameterAt V W‖ ^ j ∧ ‖A.bz ψ c W‖ ≤ M) (o : ∀ i < j, isCoeffOfOrder V ψ c i 0) :
    ∀ i ≤ j, ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz ψ c W‖ ≤ M / ‖ρ‖ ^ i * ‖localParameterAt V W‖ ^ i := fun i => by
  have r0 := norm_pos_iff.2 h.1
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bd V h.2.1).2
  induction i with
  | zero => exact fun _ W m => by simpa using (bd W m).2
  | succ i ih =>
    intro le W m
    rw [pow_succ ‖ρ‖, ← div_div, div_mul_eq_mul_div, le_div_iff₀ r0]
    refine jm p X Y.odd A.t A.B (co_sub A.mp N.toSubgroup) V ρ b _ _ (localParameterAt V) i _ h (fun _ a => A.mp.ft a.1) (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z) N) (fun _ => rfl)
      (fun U u => ⟨?_, ih (by omega) ⟨U, open_mem_unmarked_places_of_mem_sheet h u⟩ u⟩) (fun g a => sm _ a.2) (fun δ d => ?_) W m
    · refine (congrArg norm (open_higgsField_character_eq_formValue z ⟨U, open_mem_unmarked_places_of_mem_sheet h u⟩)).trans_le ((bd ⟨U, open_mem_unmarked_places_of_mem_sheet h u⟩ u).1.trans (mul_le_mul (le_div_self M0 (pow_pos r0 _) (pow_le_one₀ r0.le r1))
        (pow_le_pow_of_le_one (norm_nonneg _) ((open_norm_localParameterAt_le_radius u).trans r1) le) (by positivity) (by positivity)))
    · obtain ⟨N₁, k⟩ := exists_small_sheets_of_nearbyPlacesFilter (isCoeffOfOrder_iff.1 (o i le) δ d)
      obtain ⟨r, β, k, -, k'⟩ := k (N ⊓ N₁) inf_le_right 1 one_pos
      exact ⟨co_sub A.mp (N ⊓ N₁).toSubgroup, r, β, fun _ a => ⟨a.1, a.2.1⟩, gm_mem_of_rc (co_rc0 A.mp _), k, fun U u => by
        have := k' ⟨U, open_mem_unmarked_places_of_mem_sheet k u⟩ u
        rwa [zero_mul, sub_zero, norm_pow] at this⟩
variable {I : Type} {Ψ γ : I → Y.Q → ℂ_[p]} (z : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ a) (γ a)) (n1 : ∀ a u, ‖γ a u‖ ≤ 1) (sm : ∀ ε > (0 : ℝ), ∃ N : OpenSubgroup Y.Q, ∀ a, ∀ u ∈ N, ‖Ψ a u - 1‖ ≤ ε)
  (o : ∀ a, ∀ i < j, isCoeffOfOrder V (Ψ a) (γ a) i 0)
include z n1 sm
theorem open_exists_sheet_uniform_formValue_bound {M : ℝ} (t : ∀ᶠ W in nearbyPlacesFilter V, ∀ a, ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ M * ‖localParameterAt V W‖ ^ j) : ∃ (N : OpenSubgroup Y.Q) (ρ : _) (b : _) (K : ℝ), A.LayerPlaceCondition N.toSubgroup V ρ b ∧ ‖ρ‖ ≤ 1 ∧
    ∀ a, (∀ u ∈ N, ‖Ψ a u - 1‖ * p ^ 12 ≤ 1) ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ K * ‖localParameterAt V W‖ ^ j ∧ ‖A.bz (Ψ a) (γ a) W‖ ≤ K := by
  have p0 : (0 : ℝ) < p ^ 12 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  obtain ⟨N, sm⟩ := sm _ (one_div_pos.2 p0)
  obtain ⟨N₁, k⟩ := exists_small_sheets_of_nearbyPlacesFilter t
  obtain ⟨ρ, b, h, r, k⟩ := k (N ⊓ N₁) inf_le_right _ (lt_min one_pos (show 0 < 1 / ((|M| + 1) * p ^ 12) by positivity))
  rw [le_min_iff, le_div_iff₀ (by positivity)] at r
  have k' : ∀ W, A.IsNearbyPlace V ρ b W → ∀ a, ∀ K, |M| ≤ K → ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ K * ‖localParameterAt V W‖ ^ j := fun W m a K l =>
    (k W m a).trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans l) (by positivity))
  refine ⟨_, ρ, b, max |M| (p ^ 12 / ‖ρ‖), h, r.1, fun a => ⟨fun u m => (le_div_iff₀ p0).1 (sm a u m.1), fun W m => ⟨k' W m a _ (le_max_left _ _), le_max_of_le_right ?_⟩⟩⟩
  rw [le_div_iff₀' (norm_pos_iff.2 h.1)]
  refine gg_holds₂ p X Y.odd A.t A.B (co_sub A.mp (N ⊓ N₁).toSubgroup) V ρ b _ _ h (fun _ a => A.mp.ft a.1) (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle (z a)) _) (fun _ _ => n1 a _) (fun U u => le_trans ?_ r.2) W m
  have := (k' ⟨U, open_mem_unmarked_places_of_mem_sheet h u⟩ u a (|M| + 1) (by linarith)).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) ((open_norm_localParameterAt_le_radius u).trans r.1)))
  rw [← open_higgsField_character_eq_formValue (z a)] at this
  rw [mul_assoc]; gcongr
include o
theorem exists_nearby_uniform_formValue_bound_pow (jm : VanishingOrderRises) {M : ℝ} (t : ∀ᶠ W in nearbyPlacesFilter V, ∀ a, ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ M * ‖localParameterAt V W‖ ^ j) : ∃ K : ℝ, ∀ᶠ W in nearbyPlacesFilter V, ∀ a, ‖A.bz (Ψ a) (γ a) W‖ ≤ K * ‖localParameterAt V W‖ ^ j := by
  obtain ⟨N, ρ, b, K, h, r, k⟩ := open_exists_sheet_uniform_formValue_bound z n1 sm t
  exact ⟨_, N, ρ, b, h, fun W m a => norm_formValue_le_of_isCoeffOfOrder_zero jm h r (z a) (k a).1 (k a).2 (o a) j le_rfl W m⟩
theorem exists_uniform_coeffOfOrder_of_bounded (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises) {M : ℝ} (t : ∀ᶠ W in nearbyPlacesFilter V, ∀ a, ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ M * ‖localParameterAt V W‖ ^ (j + 1)) :
    ∃ L : I → ℂ_[p], ∀ ε > (0 : ℝ), ∀ᶠ W in nearbyPlacesFilter V, ∀ a, ‖A.bz (Ψ a) (γ a) W - L a * localParameterAt V W ^ j‖ ≤ ε * ‖localParameterAt V W ^ j‖ := by
  obtain ⟨K, k⟩ := exists_nearby_uniform_formValue_bound_pow z n1 sm o jm (M := |M|) ((t.and (eventually_nearby_norm_localParameterAt_le one_pos)).mono fun W w a => (w.1 a).trans
    (mul_le_mul (le_abs_self M) (pow_le_pow_of_le_one (norm_nonneg _) w.2 j.le_succ) (by positivity) (abs_nonneg M)))
  obtain ⟨N₁, k⟩ := exists_small_sheets_of_nearbyPlacesFilter (t.and k)
  refine exists_uniform_leading_coeff_of_approx frequently_nearby_localParameterAt_pow_ne_zero fun ε e => ?_
  have e' : 0 < ε / (p ^ 12 * max |M| K + 1) := by positivity
  obtain ⟨N, sm⟩ := sm _ e'
  obtain ⟨ρ, b, h, r, k⟩ := k (N ⊓ N₁) inf_le_right _ (lt_min one_pos e')
  have r0 := norm_pos_iff.2 h.1
  refine ⟨_, Eventually.and (show ∀ᶠ W in nearbyPlacesFilter V, A.IsNearbyPlace V ρ b W from ⟨_, ρ, b, h, fun _ m => m⟩) (eventually_nearby_norm_localParameterAt_le (mul_pos e' r0)), fun a => ?_⟩
  refine (jl p X Y.odd A.t A.B (co_sub A.mp (N ⊓ N₁).toSubgroup) V ρ b _ _ (localParameterAt V) j (max |M| K) h (fun _ a => A.mp.ft a.1) (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle (z a)) _) (fun _ => rfl)
    (fun U u => ⟨(congrArg norm (open_higgsField_character_eq_formValue (z a) ⟨U, open_mem_unmarked_places_of_mem_sheet h u⟩)).trans_le (((k ⟨U, open_mem_unmarked_places_of_mem_sheet h u⟩ u).1 a).trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_abs_self M)) (by positivity))),
      ((k ⟨U, open_mem_unmarked_places_of_mem_sheet h u⟩ u).2 a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩) _ (r.trans (min_le_left _ _)) fun g m => ⟨sm a _ m.2.1, n1 a _⟩).imp
    fun L l W m => (l W m.1).trans ?_
  rw [norm_pow, max_eq_left (r.trans (min_le_right _ _)), max_eq_left ((div_le_iff₀ r0).2 m.2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : rfG p} {A : Cu X Y.Q} {V : A.P} {ψ ψ' c c' l : Y.Q → ℂ_[p]} {j : ℕ} {L : ℂ_[p]} (jl : LeadingCoefficientEstimate) (jm : VanishingOrderRises)
section
variable {I : Type} {Ψ γ : I → Y.Q → ℂ_[p]} (z : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ a) (γ a)) {K : ℝ} (n1 : ∀ a u, ‖γ a u‖ ≤ K)
include z n1
theorem exists_rescaled_cocycles_isCoeffOfOrder : ∃ t ≠ (0 : ℂ_[p]), ∃ γ' : I → Y.Q → ℂ_[p], (∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ a) (γ' a)) ∧ (∀ a u, ‖γ' a u‖ ≤ 1) ∧ (∀ a W, A.bz (Ψ a) (γ a) W = t * A.bz (Ψ a) (γ' a) W) ∧
    ∀ a i, isCoeffOfOrder V (Ψ a) (γ a) i 0 → isCoeffOfOrder V (Ψ a) (γ' a) i 0 := by
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max K 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  refine ⟨t, norm_pos_iff.1 t0, fun a => t⁻¹ • γ a + 0, fun a => d1_lin _ (z a) (dp_z0 (z a)), fun a u => by simpa [inv_mul_le_one₀ t0] using (n1 a u).trans ((le_max_left _ _).trans ht.le),
    fun a W => by rw [twistedForm_smul_add A Y.odd W _ (z a) (dp_z0 (z a)), open_formValue_zero_cocycle (z a), add_zero, mul_inv_cancel_left₀ (norm_pos_iff.1 t0)], fun a i h => ?_⟩
  have := isCoeffOfOrder_lin t⁻¹ (z a) (dp_z0 (z a)) h (isCoeffOfOrder_0 (z a))
  rwa [mul_zero, zero_add (0 : ℂ_[p])] at this
variable (sm : ∀ ε > (0 : ℝ), ∃ N : OpenSubgroup Y.Q, ∀ a, ∀ u ∈ N, ‖Ψ a u - 1‖ ≤ ε) (o : ∀ a, ∀ i < j, isCoeffOfOrder V (Ψ a) (γ a) i 0)
include sm o jl jm
theorem exists_uniform_coeffOfOrder {M : ℝ} (t : ∀ᶠ W in nearbyPlacesFilter V, ∀ a, ‖A.bz (Ψ a) (Ψ a - 1) W‖ ≤ M * ‖localParameterAt V W‖ ^ (j + 1)) :
    ∃ L : I → ℂ_[p], ∀ ε > (0 : ℝ), ∀ᶠ W in nearbyPlacesFilter V, ∀ a, ‖A.bz (Ψ a) (γ a) W - L a * localParameterAt V W ^ j‖ ≤ ε * ‖localParameterAt V W ^ j‖ := by
  obtain ⟨y, y0, γ', z', n', e, o'⟩ := exists_rescaled_cocycles_isCoeffOfOrder (V := V) z n1
  obtain ⟨L, h⟩ := exists_uniform_coeffOfOrder_of_bounded z' n' sm (fun a i l => o' a i (o a i l)) jl jm t
  have y1 := norm_pos_iff.2 y0
  refine ⟨fun a => y * L a, fun ε e0 => (h _ (div_pos e0 y1)).mono fun W w a => ?_⟩
  rw [e, mul_assoc, ← mul_sub, norm_mul, ← le_div_iff₀' y1, ← div_mul_eq_mul_div]
  exact w a
end
theorem open_cocycle_bounded_and_character_near_one (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : (∃ K, ∀ u, ‖c u‖ ≤ K) ∧ ∀ ε > (0 : ℝ), ∃ N : OpenSubgroup Y.Q, ∀ _ : Unit, ∀ u ∈ N, ‖ψ u - 1‖ ≤ ε := by
  refine ⟨(isCompact_univ.exists_bound_of_continuousOn z.2.1).imp fun _ a u => a u trivial, fun ε e => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_lt ((cocycle_continuous_and_map_mul z).1.sub continuous_one).norm (continuous_const (y := ε))) (by simpa [z.2.2.1] using e)
  exact ⟨N.toOpenSubgroup, fun _ u m => le_of_lt (hN m)⟩
include jm in
theorem formValue_isBigO_nearby_localParameterAt_pow (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (o : ∀ i < j, isCoeffOfOrder V ψ c i 0) (t : A.bz ψ (ψ - 1) =O[nearbyPlacesFilter V] fun W => localParameterAt V W ^ j) : A.bz ψ c =O[nearbyPlacesFilter V] fun W => localParameterAt V W ^ j := by
  obtain ⟨⟨K, k⟩, sm⟩ := open_cocycle_bounded_and_character_near_one z
  obtain ⟨M, t⟩ := t.bound
  obtain ⟨y, -, γ', z', n', e, o'⟩ := exists_rescaled_cocycles_isCoeffOfOrder (V := V) (fun _ : Unit => z) fun _ => k
  obtain ⟨K, h⟩ := exists_nearby_uniform_formValue_bound_pow z' n' sm (fun a i l => o' a i (o i l)) jm (t.mono fun W w _ => norm_pow (localParameterAt V W) j ▸ w)
  exact ((IsBigO.of_bound K (h.mono fun W w => (norm_pow (localParameterAt V W) j).symm ▸ w ())).const_mul_left y).congr_left fun W => (e () W).symm
theorem form_trivial_character_sub_one_eq_zero : A.bz 1 (1 - 1) = 0 := funext fun W => by rw [sub_self]; exact open_formValue_zero_cocycle (d1_zero _) W
include jl jm in
theorem exists_order_of_form_ne_zero (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (n : A.bz 1 l ≠ 0) : ∃ e, (∀ i < e, isCoeffOfOrder V 1 l i 0) ∧ (fun W : A.P => localParameterAt V W ^ e) =O[nearbyPlacesFilter V] A.bz 1 l := by
  classical
  obtain ⟨⟨K, k⟩, sm⟩ := open_cocycle_bounded_and_character_near_one z
  have ex : ∃ e, ¬ isCoeffOfOrder V 1 l e 0 := by_contra fun o => by
    push Not at o
    obtain ⟨y, -, γ', z', n', e, o'⟩ := exists_rescaled_cocycles_isCoeffOfOrder (V := V) (fun _ : Unit => z) fun _ => k
    obtain ⟨N, ρ, b, M, h, r, w⟩ := open_exists_sheet_uniform_formValue_bound (V := V) (j := 0) (M := 0) z' n' sm (.of_forall fun W _ => by simp only [form_trivial_character_sub_one_eq_zero]; simp)
    have r0 := norm_pos_iff.2 h.1
    have M0 : 0 ≤ M := (norm_nonneg _).trans ((w ()).2 V h.2.1).2
    refine n ((zeros_lemma_holds p X Y.odd A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ (((co_holds p X Y.odd _ _ _ Y.Q _ A.mp ⊤).2 1 l z).2.2.1 rfl)
      ((infinite_of_mem_nhds (X.ev V A.t) (Metric.ball_mem_nhds _ r0)).mono fun x m => ?_))
    obtain ⟨W, u, q⟩ := (h.2.2.2.1 x (Metric.ball_subset_closedBall m)).2.1
    refine ⟨⟨W, open_mem_unmarked_places_of_mem_sheet h u⟩, (e () _).trans (mul_eq_zero_of_right _ (norm_le_zero_iff.1 (ge_of_tendsto' (f := fun i => M * (‖localParameterAt V W‖ / ‖ρ‖) ^ i) (x := atTop) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one r0).2 (show ‖localParameterAt V W‖ < _ by
        rw [localParameterAt, PadicComplex.norm_extends, q]; exact mem_ball_iff_norm.1 m))).const_mul M) fun i => ?_))), q⟩
    exact (norm_formValue_le_of_isCoeffOfOrder_zero jm h r (z' ()) (w ()).1 (fun U m => ⟨by simp only [form_trivial_character_sub_one_eq_zero, Pi.zero_apply, norm_zero]; positivity, ((w ()).2 U m).2⟩) (fun i _ => o' () i (o i)) i le_rfl ⟨W, open_mem_unmarked_places_of_mem_sheet h u⟩ u).trans_eq (by ring)
  have lo := fun i (l : i < Nat.find ex) => not_not.1 (Nat.find_min ex l)
  obtain ⟨L, h⟩ := exists_uniform_coeffOfOrder (M := 0) jl jm (fun _ : Unit => z) (fun _ => k) sm (fun _ => lo) (.of_forall fun W _ => by simp only [form_trivial_character_sub_one_eq_zero]; simp)
  replace h : isCoeffOfOrder V 1 l _ (L ()) := isCoeffOfOrder_iff.2 fun ε e => (h ε e).mono fun W w => w ()
  have L0 : L () ≠ 0 := fun e => Nat.find_spec ex (by rwa [e] at h)
  exact ⟨_, lo, (isBigO_self_const_mul L0 _ _).trans (IsEquivalent.isBigO_symm (u := A.bz 1 l) (h.const_mul_right L0))⟩
theorem exists_norm_form_le_of_isBigO {G : X.Ω} (g : A.Lw ⊤ G) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (n : ∀ u, ‖ψ u‖ ≤ 1) {y : ℂ_[p]} (t : ∀ W, A.bz ψ (ψ - 1) W = y * X.ev W G) (h : A.bz ψ c =O[nearbyPlacesFilter V] fun W => (X.ev W G : ℂ_[p])) :
    ∃ ρ b, ∃ M : ℝ, A.LayerPlaceCondition ⊤ V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖A.bz ψ c W‖ ≤ M * ‖X.ev W G‖ := by
  obtain ⟨⟨K, k⟩, -⟩ := open_cocycle_bounded_and_character_near_one z
  obtain ⟨M, N, ρ₁, b₁, h₁, h⟩ := h.bound
  obtain ⟨ρ, b, s⟩ := open_exists_sheet_of_openSubgroup V ⊤
  obtain ⟨r, r1, a, o⟩ := open_exists_small_sheet_inf s h₁ (norm_pos_iff.2 s.1)
  refine ⟨r, b, max M (K * ‖y‖), (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ s _ s.2.1 r a.1 r1, fun W m => ?_⟩
  obtain ⟨U, u, e⟩ := (a.2.2.2.1 _ m.1.2.2).2.1
  obtain ⟨q, hq, e⟩ := (((ev_holds₂ p X Y.odd).2 _ A.mp.rc.1).2.1 _).2 U ⟨u.1.1, u.1.2.1, e⟩ W ⟨m.1.1, m.1.2.1, rfl⟩
  lift U to A.P using open_mem_unmarked_places_of_mem_sheet a u
  have mq := s.2.2.2.2 q hq U (o U u).1 (e ▸ ⟨PP_mono (Metric.closedBall_subset_closedBall r1) m.1, m.2⟩)
  have f := th_smul_mul_eq_mul_th fieldNaturality_holds Y.odd U.2 (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z) ⊤) mq (mem_Fx_insert_Cs_iff.1 hq).1
  rw [e, show th X A.t _ W.1 = _ from representationField_cocycle A Y.odd W z, show th X A.t _ U.1 = _ from representationField_cocycle A Y.odd U z] at f
  replace f := congrFun (congrFun f 0) 1
  simp [Matrix.mul_apply] at f
  have v := ev_smul_apply_of_fixes_c U.2.1 (mem_Fx_insert_Cs_iff.1 hq).2 (g.2.1 U)
  rw [e, g.1 q mq] at v
  rw [eq_sub_of_add_eq' f, t, ← PadicComplex.norm_extends]
  refine ultrametric_norm_sub_le_of_le_of_le ((norm_mul_le_of_le_one_of_le₃ (n _) (h U (o U u).2)).trans ?_) ?_
  · rw [v]; gcongr; exact le_max_left _ _
  · rw [mul_right_comm, norm_mul, mul_comm y]; gcongr; exact le_max_of_le_right (norm_mul_le_mul_of_le_of_le (k _) le_rfl)
variable {s g : X.Au} {κ : MulAut Y.Q} (ga : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t)
include ga st
theorem exists_tendsto_nearbyPlacesFilter_smul (tg : A.IsProPGroupOfCurve₂) (e : s • V.1 = V.1) : ∃ φ : A.P → A.P, Tendsto φ (nearbyPlacesFilter V) (nearbyPlacesFilter V) ∧ ∀ᶠ W in nearbyPlacesFilter V, (φ W).1 = s • W.1 := by
  classical
  have k : ∀ T ∈ nearbyPlacesFilter V, ∀ᶠ W in nearbyPlacesFilter V, ∃ m : s • W.1 ∈ X.PP A.t A.Bᶜ, ⟨_, m⟩ ∈ T := fun T m => by
    obtain ⟨N₁, k⟩ := exists_small_sheets_of_nearbyPlacesFilter m
    obtain ⟨N, le, ch⟩ := ((galoisActionAndLayers_holds p X Y.odd _ A tg).2.2.1 N₁).2.1
    obtain ⟨ρ, b, h, -, k⟩ := k N le 1 one_pos
    have j : ∀ {s κ}, A.IsCompatibleAutomorphismPair s κ → ∀ a ∈ A.LayerAutomorphismSet N.toSubgroup, s * a * s⁻¹ ∈ A.LayerAutomorphismSet N.toSubgroup := fun y a m => ⟨(y.2 a m.1).1, (y.2 a m.1).2.2 ▸ (ch _ y.1 _).2 m.2⟩
    refine ⟨N, ρ, b, h, fun W w => ?_⟩
    have e0 := ev_smul_apply_eq_res_ev V.2.1 s V.2.2.1
    have e1 := ev_smul_apply_eq_res_ev W.2.1 s W.2.2.1
    rw [st] at e0 e1
    rw [e] at e0
    have := s0_sub Y.odd A.mp.rc.1 (sh_map_of_normalises h st e (j ga) (j (galois_action_graph_inv ga))) h (a := s • W.1) ⟨⟨Pl_smul_valuationSubring W.2.1 s, by simpa only [st] using (apply_mem_smul_valuationSubring_iff (s := s)).2 W.2.2.1, by
      rw [mem_closedBall_iff_norm, e1, e0, ← map_sub, norm_padicAbsGaloisGroup_apply]; exact mem_closedBall_iff_norm.1 w.1.2.2⟩, by
      rw [ev_smul_apply_eq_res_ev W.2.1 s (s0_val h W w.1).1, ← map_one (X.res s), ← map_sub, norm_padicAbsGaloisGroup_apply]; exact w.2⟩
    exact ⟨open_mem_unmarked_places_of_mem_sheet h this, k _ this⟩
  exact ⟨fun W => if m : s • W.1 ∈ X.PP A.t A.Bᶜ then ⟨_, m⟩ else W, fun T m => (k T m).mono fun W ⟨a, b⟩ => by simpa [a] using b, (k _ univ_mem).mono fun W ⟨a, _⟩ => by simp [a]⟩
variable (hg : g ∈ A.J) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ' c') (o : ∀ u, ψ' (κ u) = X.res s • ψ u ∧ c' (κ u) = X.res s • c u)
include hg z z' o
theorem form_galois_twist_eq {W W' : A.P} (e : s • W.1 = g • W'.1) : cyclotomicScalar (X.res s) * ψ' (A.π g) * A.bz ψ' c' W' = X.res s • A.bz ψ (ψ - 1) W * c' (A.π g) + X.res s • A.bz ψ c W ∧
    X.ev W' A.t = X.res s (X.ev W A.t) := by
  have r := representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z') ⊤
  have gt := mem_Fx_singleton_iff.1 (A.mp.ft hg)
  have k := (fieldNaturality_holds p X Y.odd _ _ _ 2 _ (representation_comp_of_isContinuousMatrixRep A (isRep_upperTriangular_cocycle z) ⊤) W.1 W.2).2.1 s
  have y : ∀ a : ℂ_[p], X.res s • a = galoisExtendCompletion (X.res s) a := fun _ => rfl
  rw [st, e, th_congr_germ (σ := fun s => !![ψ' (A.π s), c' (A.π s); 0, 1]) (gm_of_rc_of_forall_mem r fun a m => by
    have q := (ga.2 _ (ga.2 a m.1).2.1).2.2
    rw [show s * (s⁻¹ * a * s) * s⁻¹ = a by group] at q
    ext i j; fin_cases i <;> fin_cases j <;> simp [q, o, y])] at k
  have m := congrArg (zC p (X.χ s) • ·) (th_smul_mul_eq_mul_th fieldNaturality_holds Y.odd W'.2 r ⟨hg, trivial⟩ gt)
  simp only [← Matrix.smul_mul] at m
  rw [k, show th X A.t _ W.1 = _ from representationField_cocycle A Y.odd W z, show th X A.t _ W'.1 = _ from representationField_cocycle A Y.odd W' z'] at m
  replace m := congrFun (congrFun m 0) 1
  simp [Matrix.mul_apply] at m
  refine ⟨m.symm, ?_⟩
  rw [← ev_smul_apply_eq_res_ev W.2.1 s W.2.2.1, e, st, ← ev_smul_apply_of_fixes_c W'.2.1 (mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 hg)) W'.2.2.1, gt]
theorem isCoeffOfOrder_galois_twist (tg : A.IsProPGroupOfCurve₂) (e : s • V.1 = g • V.1) (t : isCoeffOfOrder V ψ (ψ - 1) j 0) (h : isCoeffOfOrder V ψ c j L) : isCoeffOfOrder V ψ' c' j (X.res s • L / (cyclotomicScalar (X.res s) * ψ' (A.π g))) := by
  have gi : A.IsCompatibleAutomorphismPair g (MulAut.conj (A.π g)) := ⟨show Continuous fun x => A.π g * x * (A.π g)⁻¹ by fun_prop, fun a m => ⟨mul_mem (mul_mem hg m) (inv_mem hg), mul_mem (mul_mem (inv_mem hg) m) hg, by
    rw [A.mp.mul _ (mul_mem hg m) _ (inv_mem hg), A.mp.mul _ hg _ m, co_inv A.mp hg]; rfl⟩⟩
  obtain ⟨φ, f1, f2⟩ := exists_tendsto_nearbyPlacesFilter_smul (V := V) (galois_action_graph_mul (galois_action_graph_inv ga) gi) (by
    rw [AlgEquiv.mul_apply, mem_Fx_singleton_iff.1 (A.mp.ft hg)]; exact (congrArg s.symm st).symm.trans (s.symm_apply_apply _)) tg (by rw [mul_smul, ← e, inv_smul_smul])
  have n : cyclotomicScalar (X.res s) * ψ' (A.π g) ≠ 0 := mul_ne_zero (cyclotomicScalar_ne_zero _) (right_ne_zero_of_mul_eq_one (dp_inv z' (q := A.π g) trivial).1)
  have y : ∀ a : ℂ_[p], X.res s • a = galoisExtendCompletion (X.res s) a := fun _ => rfl
  have i : ∀ {f f' : A.P → ℂ_[p]}, f =o[nearbyPlacesFilter V] f' → (fun W => X.res s • f (φ W)) =o[nearbyPlacesFilter V] fun W => X.res s • f' (φ W) := fun a =>
    isLittleO_norm_norm.1 (by simpa only [norm_padicAbsGalois_smul, Function.comp_apply] using (a.comp_tendsto f1).norm_norm)
  have f3 : ∀ᶠ W : A.P in nearbyPlacesFilter V, _ ∧ localParameterAt V W = X.res s • localParameterAt V (φ W) := f2.mono fun W w =>
    (form_galois_twist_eq ga st hg z z' o (W := φ W) (W' := W) (by rw [w, mul_smul, smul_inv_smul])).imp_right fun a => by
      rw [localParameterAt, localParameterAt, padicAbsGalois_smul_coe, map_sub, a, ← (form_galois_twist_eq ga st hg z z' o e).2]
  refine (isLittleO_const_mul_left_iff n).1 ((((i t).const_mul_left (c' (A.π g))).add (i h)).congr' (f3.mono fun W w => ?_) (f3.mono fun W w => ?_))
  · simp only [mul_sub, w.1, w.2, ← mul_assoc, mul_div_cancel₀ _ n]
    simp only [y, map_sub, map_mul, map_pow, map_zero]; ring
  · simp only [w.2, galois_smul_pow_complex]
end ProPGrothendieck.HyperbolicCurves
