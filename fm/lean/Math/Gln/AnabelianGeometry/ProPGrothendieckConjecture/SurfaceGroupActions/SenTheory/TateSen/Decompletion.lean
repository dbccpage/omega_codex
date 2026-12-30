import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E] [IsUltrametricDist E]
private theorem norm_add_le_of_le₃ {x y : E} {M : ℝ} (a : ‖x‖ ≤ M) (b : ‖y‖ ≤ M) : ‖x + y‖ ≤ M := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
private theorem norm_sub_le_of_le₃ {x y : E} {M : ℝ} (a : ‖x‖ ≤ M) (b : ‖y‖ ≤ M) : ‖x - y‖ ≤ M := by rw [sub_eq_add_neg]; exact norm_add_le_of_le₃ a (by rwa [norm_neg])
omit [IsUltrametricDist E] in
private theorem norm_mul_le_of_le_of_mul_le₃ {x y : E} {A B M : ℝ} (a : ‖x‖ ≤ A) (b : ‖y‖ ≤ B) (h : A * B ≤ M) : ‖x * y‖ ≤ M :=
  (norm_mul_le x y).trans ((mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)).trans h)
omit [IsUltrametricDist E] in
private theorem eq_zero_of_fixed_of_eq_smul_sub {X : Subring E} {s : G} {c : ℝ} (h : KernelImageSplittingBound nb s (X : Set E) c) {a y : E} (hy : y ∈ X) (ha : s • a = a) (e : a = s • y - y) : a = 0 := by
  rw [e, sub_eq_zero]; exact h.2 y hy (by rw [← e, ha])
private theorem exists_decompletion_single [CompleteSpace E] (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) {X : Subring E} {s : G} {c δ : ℝ} (cl : IsClosed (X : Set E)) (st : ∀ x ∈ X, s • x ∈ X)
    (h : KernelImageSplittingBound nb s (X : Set E) c) (c1 : 1 ≤ c) (q1 : c ^ 2 * δ < 1) {w : E} (wX : w ∈ X) (hw : ‖w‖ ≤ δ) :
    ∃ y ∈ X, ∃ a ∈ X, ‖y‖ ≤ c * δ ∧ s • a = a ∧ w + s • y - y - a + w * s • y - y * a = 0 := by
  have d0 : 0 ≤ δ := (norm_nonneg _).trans hw
  set q := c ^ 2 * δ with hq
  have q0 : 0 ≤ q := by positivity
  let er : E × E → E := fun z => w + s • z.1 - z.1 - z.2 + w * s • z.1 - z.1 * z.2
  let I : ℕ → E × E → Prop := fun k z => z.1 ∈ X ∧ z.2 ∈ X ∧ ‖z.1‖ ≤ c * δ ∧ ‖z.2‖ ≤ c * δ ∧ s • z.2 = z.2 ∧ ‖er z‖ ≤ δ * q ^ k
  have step : ∀ k z, ∃ z', I k z → I (k + 1) z' ∧ dist z z' ≤ c * δ * q ^ k := by
    rintro k ⟨y, a⟩
    by_cases hz : I k (y, a)
    swap
    · exact ⟨0, fun h => absurd h hz⟩
    obtain ⟨yX, aX, hy, ha, sa, he⟩ := hz
    have eX : er (y, a) ∈ X := sub_mem (add_mem (sub_mem (sub_mem (add_mem wX (st _ yX)) yX) aX) (mul_mem wX (st _ yX))) (mul_mem yX aX)
    obtain ⟨a', aX', y', yX', sa', e, ha', hy'⟩ := h.1 _ eX _ he
    have t0 : 0 ≤ δ * q ^ k := by positivity
    have t1 : c * (δ * q ^ k) ≤ c * δ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right d0 (pow_le_one₀ q0 q1.le)) (by linarith)
    have aa : ‖a + a'‖ ≤ c * δ := norm_add_le_of_le₃ ha (le_trans ha' t1)
    have t2 : c * δ * (c * (δ * q ^ k)) = δ * q ^ (k + 1) := by rw [pow_succ, hq]; ring
    refine ⟨(y - y', a + a'), fun _ => ⟨⟨sub_mem yX yX', add_mem aX aX', norm_sub_le_of_le₃ hy (le_trans hy' t1), aa, by simp only [smul_add, sa'] ; rw [show s • a = a from sa], ?_⟩, ?_⟩⟩
    · have : er (y - y', a + a') = y' * (a + a') - w * s • y' - y * a' := by
        have e2 : er (y - y', a + a') = er (y, a) - (a' + (s • y' - y')) + (y' * (a + a') - w * s • y' - y * a') := by
          simp only [er, smul_sub]; noncomm_ring
        rw [e2, ← e, sub_self, zero_add]
      rw [this]
      refine norm_sub_le_of_le₃ (norm_sub_le_of_le₃ (norm_mul_le_of_le_of_mul_le₃ hy' aa (by rw [mul_comm, t2])) (norm_mul_le_of_le_of_mul_le₃ (hw.trans (le_mul_of_one_le_left d0 c1)) ((iso s y').trans_le hy') t2.le)) (norm_mul_le_of_le_of_mul_le₃ hy ha' t2.le)
    · rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, mul_assoc]
      exact max_le (by simpa [nb] using hy') (by simpa [nb] using ha')
  choose F hF using step
  let z : ℕ → E × E := fun k => Nat.rec (0, 0) (fun k x => F k x) k
  have hI : ∀ k, I k (z k) := fun k => by
    induction k with
    | zero => exact ⟨zero_mem _, zero_mem _, by simp [z]; positivity, by simp [z]; positivity, smul_zero _, by simpa [er, z] using hw⟩
    | succ k ih => exact (hF k _ ih).1
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (c * δ) q1 (f := z) fun k => (hF k _ (hI k)).2)
  have sc : Continuous fun x : E => s • x := AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom G E s) 1 fun x => by simp [iso]
  have h1 := (continuous_fst.tendsto l).comp hl
  have h2 := (continuous_snd.tendsto l).comp hl
  have ec : Continuous er := by
    have := sc.comp (continuous_fst (X := E) (Y := E))
    exact ((((continuous_const.add this).sub continuous_fst).sub continuous_snd).add (continuous_const.mul this)).sub (continuous_fst.mul continuous_snd)
  refine ⟨l.1, cl.mem_of_tendsto h1 (.of_forall fun k => (hI k).1), l.2, cl.mem_of_tendsto h2 (.of_forall fun k => (hI k).2.1), le_of_tendsto' h1.norm fun k => (hI k).2.2.1,
    tendsto_nhds_unique ((sc.tendsto _).comp h2) (h2.congr fun k => (hI k).2.2.2.2.1.symm), tendsto_nhds_unique ((ec.tendsto l).comp hl) ?_⟩
  exact squeeze_zero_norm (fun k => (hI k).2.2.2.2.2) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul δ)
end
theorem dc_holds₂ : Decompletion₂ := by
  intro G E _ _ _ _ _ _ iso X s c δ cl st h c1 q1
  refine ⟨fun u uX hu => ?_, fun u uX v vX b bX hu hv su sv e => ?_⟩
  · obtain ⟨y, yX, a, aX, hy, sa, e⟩ := exists_decompletion_single iso cl st h c1 q1 (sub_mem uX (one_mem X)) hu
    refine ⟨1 + y, add_mem (one_mem X) yX, 1 + a, add_mem (one_mem X) aX, by simpa using hy, by rw [smul_add, smul_one, sa], ?_⟩
    rw [← sub_eq_zero, ← e, smul_add, smul_one]; noncomm_ring
  · have d0 : 0 ≤ δ := (norm_nonneg _).trans hu
    set x := s • b - b with hx
    have xX : x ∈ X := sub_mem (st b bX) bX
    have ex : u * s • x = x * v := by
      have := congrArg (s • ·) e
      simp only [smul_mul', su, sv] at this
      rw [hx, smul_sub, mul_sub, sub_mul, this, e]
    have n1 : ‖s • x - x‖ ≤ δ * ‖x‖ := by
      rw [show s • x - x = x * (v - 1) - (u - 1) * s • x by rw [sub_mul u, ex, mul_sub x, mul_one, one_mul]; abel]
      exact norm_sub_le_of_le₃ (norm_mul_le_of_le_of_mul_le₃ le_rfl hv (mul_comm _ _).le) (norm_mul_le_of_le_of_mul_le₃ hu (iso s x).le le_rfl)
    obtain ⟨a, -, y, yX, sa, e1, -, hy⟩ := h.1 _ (sub_mem (st x xX) xX) _ n1
    have a0 : a = 0 := eq_zero_of_fixed_of_eq_smul_sub h (sub_mem xX yX) sa (by rw [smul_sub, sub_sub_sub_comm, e1]; abel)
    obtain ⟨a', -, y', yX', sa', e2, ha', -⟩ := h.1 y yX _ hy
    have f : s • (x - y) = x - y := by rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, e1, a0, zero_add]
    have z : x - y + a' = 0 := eq_zero_of_fixed_of_eq_smul_sub h (sub_mem bX yX') (by rw [smul_add, f, sa']) (by rw [smul_sub, sub_sub_sub_comm, ← hx]; nth_rewrite 1 [e2]; abel)
    have t : 0 ≤ c * (δ * ‖x‖) := by positivity
    have n2 : ‖x‖ ≤ c * (c * (δ * ‖x‖)) := by
      conv_lhs => rw [show x = y - a' by rw [← sub_eq_zero, ← z]; abel]
      exact norm_sub_le_of_le₃ (le_trans hy (le_mul_of_one_le_left t c1)) ha'
    have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    rwa [norm_eq_zero, hx, sub_eq_zero] at this
end ProPGrothendieck.SenTheoryCharts
