import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonzeroRowStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

section
variable {I C : Type} [NormedField C] {U : Ultrafilter I}
theorem st_const (c : C) : Bd U fun _ => c := ⟨‖c‖, Eventually.of_forall fun _ => le_rfl⟩
theorem st_add {f g : I → C} (hf : Bd U f) (hg : Bd U g) : Bd U (f + g) := by
  obtain ⟨M, h⟩ := hf
  obtain ⟨N, h'⟩ := hg
  exact ⟨M + N, by filter_upwards [h, h'] with i a b using (norm_add_le _ _).trans (add_le_add a b)⟩
theorem st_sub {f g : I → C} (hf : Bd U f) (hg : Bd U g) : Bd U (f - g) := by
  obtain ⟨M, h⟩ := hf
  obtain ⟨N, h'⟩ := hg
  exact ⟨M + N, by filter_upwards [h, h'] with i a b using (norm_sub_le _ _).trans (add_le_add a b)⟩
theorem st_mul {f g : I → C} (hf : Bd U f) (hg : Bd U g) : Bd U (f * g) := by
  obtain ⟨M, h⟩ := hf
  obtain ⟨N, h'⟩ := hg
  exact ⟨M * N, by filter_upwards [h, h'] with i a b using (norm_mul_le _ _).trans (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a))⟩
variable {D : Type} [NormedField D] {l : (I → C) → D}
theorem st_dist (ha : ∀ f g, Bd U f → Bd U g → l (f + g) = l f + l g) (hn : ∀ f, Bd U f → Tendsto (fun i => ‖f i‖) U (𝓝 ‖l f‖)) {f g : I → C} (hf : Bd U f) (hg : Bd U g) :
    Tendsto (fun i => ‖f i - g i‖) U (𝓝 ‖l f - l g‖) := by
  have := ha _ _ (st_sub hf hg) hg
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]
  exact hn _ (st_sub hf hg)

theorem st_step (h : ProPGrothendieck.SeriesGrowthTranscendence.IsStandardPartMap U l) {f : I → C} (hf : Bd U f) (y : D) {ε : ℝ} (e : dist (l f) y < ε) : ∃ g, Bd U g ∧ l g = y ∧ ∀ i, dist (f i) (g i) ≤ ε := by
  obtain ⟨a, ha, rfl⟩ := h.sur y
  have h1 : ∀ᶠ i in U, ‖f i - a i‖ < ε := (st_dist h.add h.nrm hf ha).eventually (gt_mem_nhds (by rwa [← dist_eq_norm]))
  let g : I → C := fun i => if ‖f i - a i‖ < ε then a i else f i
  have h2 : ∀ᶠ i in U, g i = a i := h1.mono fun i hi => if_pos hi
  have hg : Bd U g := ha.imp fun M hM => by filter_upwards [hM, h2] with i p q using q ▸ p
  refine ⟨g, hg, ?_, fun i => ?_⟩
  · have := tendsto_nhds_unique (st_dist h.add h.nrm hg ha) (tendsto_const_nhds.congr' (h2.mono fun i hi => show (0 : ℝ) = ‖g i - a i‖ by simp [hi]))
    rwa [norm_eq_zero, sub_eq_zero] at this
  · simp only [g]
    split_ifs with p
    · rw [dist_eq_norm]; exact p.le
    · simpa using dist_nonneg.trans e.le

theorem st_complete [CompleteSpace C] (h : ProPGrothendieck.SeriesGrowthTranscendence.IsStandardPartMap U l) : CompleteSpace D := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 2 / 2 / 2 ^ n) (fun n => by positivity) fun y hy => ?_
  obtain ⟨a, ha, ha'⟩ := h.sur (y 0)
  have step : ∀ (n : ℕ) (f : {f // Bd U f ∧ l f = y n}), ∃ g : {f // Bd U f ∧ l f = y (n + 1)}, ∀ i, dist (f.1 i) (g.1 i) ≤ 2 / 2 / 2 ^ n := fun n f => by
    obtain ⟨g, p, q, r⟩ := st_step h f.2.1 (y (n + 1)) (f.2.2 ▸ hy n n (n + 1) le_rfl n.le_succ)
    exact ⟨⟨g, p, q⟩, r⟩
  choose s hs using step
  let F : ∀ n : ℕ, {f // Bd U f ∧ l f = y n} := fun n => Nat.rec ⟨a, ha, ha'⟩ s n
  have hF : ∀ i n, dist ((F n).1 i) ((F (n + 1)).1 i) ≤ 2 / 2 / 2 ^ n := fun i n => hs n (F n) i
  choose g hg using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hF i))
  have hd : ∀ n i, ‖(F n).1 i - g i‖ ≤ 2 / 2 ^ n := fun n i => by
    rw [← dist_eq_norm]; exact dist_le_of_le_geometric_two_of_tendsto (hF i) (hg i) n
  have hb : Bd U g := by
    have := st_sub (F 0).2.1 (g := (F 0).1 - g) ⟨_, Eventually.of_forall (hd 0)⟩
    rwa [sub_sub_cancel] at this
  refine ⟨l g, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (g := fun n => 2 / 2 ^ n) (fun n => ?_) ?_)⟩
  · rw [← (F n).2.2]
    exact le_of_tendsto' (st_dist h.add h.nrm (F n).2.1 hb) (hd n)
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
end

theorem st_holds : ProPGrothendieck.SeriesGrowthTranscendence.StandardPartFieldExists → ST := by
  intro H p _ C _ _ _ _ _ _ I U hn
  obtain ⟨⟨D, _, l, h⟩, H2⟩ := H I C U
  obtain ⟨_, _⟩ := H2 D l h
  have := st_complete h
  have hc : ∀ c : C, ‖l fun _ => c‖ = ‖c‖ := fun c => tendsto_nhds_unique (h.nrm _ (st_const c)) tendsto_const_nhds
  let φ : C →+* D := RingHom.mk'
    { toFun := fun c => l fun _ => c
      map_one' := by
        have e := h.mul _ _ (st_const 1) (st_const 1)
        have e0 : (l fun _ => 1) ≠ 0 := by rw [← norm_ne_zero_iff, hc]; simp
        have e1 : ((fun _ => 1) * fun _ => 1 : I → C) = fun _ => 1 := by ext; simp
        rw [e1] at e
        exact mul_left_cancel₀ e0 (by rw [← e, mul_one])
      map_mul' := fun a b => h.mul _ _ (st_const a) (st_const b) } fun a b => h.add _ _ (st_const a) (st_const b)
  let : Algebra C D := φ.toAlgebra
  let : NormedAlgebra C D := ⟨fun r x => by rw [Algebra.smul_def, norm_mul]; exact (congrArg (· * ‖x‖) (hc r)).le⟩
  refine ⟨D, inferInstance, this, inferInstance, inferInstance, inferInstance, l, ⟨hn, fun _ => rfl, fun f g a b => ⟨h.add f g a b, h.mul f g a b, h.nrm f a⟩⟩, h.sur, ?_⟩
  intro E _ _ χ ⟨_, c1, c2⟩
  have hd : ∀ f g, Bd U f → Bd U g → ‖χ f - χ g‖ = ‖l f - l g‖ := fun f g a b =>
    tendsto_nhds_unique (st_dist (fun f g a b => (c2 f g a b).1) (fun f a => (c2 f f a a).2.2) a b) (st_dist h.add h.nrm a b)
  choose s sb sl using h.sur
  have he : ∀ f, Bd U f → χ (s (l f)) = χ f := fun f a => by
    rw [← sub_eq_zero, ← norm_eq_zero, hd _ _ (sb _) a, sl, sub_self, norm_zero]
  have hk : ∀ c, χ (s (algebraMap C D c)) = algebraMap C E c := fun c => (he _ (st_const c)).trans (c1 c)
  let e : D →ₐ[C] E :=
    { toFun := fun y => χ (s y)
      map_one' := by simpa using hk 1
      map_zero' := by simpa using hk 0
      commutes' := hk
      map_mul' := fun x y => by rw [← (c2 _ _ (sb x) (sb y)).2.1, ← he _ (st_mul (sb x) (sb y)), h.mul _ _ (sb x) (sb y), sl, sl]
      map_add' := fun x y => by rw [← (c2 _ _ (sb x) (sb y)).1, ← he _ (st_add (sb x) (sb y)), h.add _ _ (sb x) (sb y), sl, sl] }
  refine ⟨e, Isometry.of_dist_eq fun x y => ?_, he⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (hd _ _ (sb x) (sb y)).trans (by rw [sl, sl])
end ProPGrothendieck.SurfaceActionLimitTower.A
