import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Products

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open NormedSpace Filter ProPGrothendieck.SenTheoryCharts
open scoped Topology
section
variable {G E : Type} [Group G] [NormedRing E] [MulSemiringAction G E] [IsUltrametricDist E]
theorem norm_add_le_of_le_of_le₂ {x y : E} {M : ℝ} (a : ‖x‖ ≤ M) (b : ‖y‖ ≤ M) : ‖x + y‖ ≤ M := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
theorem norm_sub_le_of_le_of_le {x y : E} {M : ℝ} (a : ‖x‖ ≤ M) (b : ‖y‖ ≤ M) : ‖x - y‖ ≤ M := by rw [sub_eq_add_neg]; exact norm_add_le_of_le_of_le₂ a (by rwa [norm_neg])
omit [IsUltrametricDist E] in
theorem norm_mul_le_of_le_of_mul_le₂ {x y : E} {A B M : ℝ} (a : ‖x‖ ≤ A) (b : ‖y‖ ≤ B) (h : A * B ≤ M) : ‖x * y‖ ≤ M :=
  (norm_mul_le x y).trans ((mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)).trans h)
theorem exists_unit_norm_le_one_of_norm_sub_one_lt [CompleteSpace E] (o : ‖(1 : E)‖ ≤ 1) {x : E} (h : ‖x - 1‖ < 1) : ∃ d : Eˣ, d.1 = x ∧ ‖d.1‖ ≤ 1 ∧ ‖d⁻¹.1‖ ≤ 1 := by
  obtain ⟨d, rfl⟩ : ∃ d : Eˣ, d.1 = x := ⟨Units.oneSub (1 - x) (by rwa [norm_sub_rev]), sub_sub_cancel _ _⟩
  refine ⟨d, rfl, by simpa using norm_add_le_of_le_of_le₂ h.le o, ?_⟩
  have := IsUltrametricDist.norm_add_le_max 1 (-((d.1 - 1) * d⁻¹.1))
  rw [norm_neg, show 1 + -((d.1 - 1) * d⁻¹.1) = d⁻¹.1 by simp [sub_mul], le_max_iff] at this
  rcases this with t | t
  · exact t.trans o
  · nlinarith [norm_mul_le (d.1 - 1) d⁻¹.1, norm_nonneg d⁻¹.1]
theorem exists_small_twisted_solution [CompleteSpace E] (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) {X Y : Subring E} {s : G} {c δ : ℝ} (cl : IsClosed (X : Set E)) (cl' : IsClosed (Y : Set E)) (le : Y ≤ X) (st : ∀ x ∈ X, s • x ∈ X)
    (h : ∀ f ∈ X, ∀ M, ‖f‖ ≤ M → ∃ a ∈ Y, ∃ y ∈ X, f = a + (s • y - y) ∧ ‖a‖ ≤ c * M ∧ ‖y‖ ≤ c * M) (c1 : 1 ≤ c) (q1 : c ^ 2 * δ < 1) {w : E} (wX : w ∈ X) (hw : ‖w‖ ≤ δ) :
    ∃ y ∈ X, ∃ a ∈ Y, ‖y‖ ≤ c * δ ∧ ‖a‖ ≤ c * δ ∧ w + s • y - y - a + w * s • y - y * a = 0 := by
  have d0 : 0 ≤ δ := (norm_nonneg _).trans hw
  set q := c ^ 2 * δ with hq
  have q0 : 0 ≤ q := by positivity
  let er : E × E → E := fun z => w + s • z.1 - z.1 - z.2 + w * s • z.1 - z.1 * z.2
  let I : ℕ → E × E → Prop := fun k z => z.1 ∈ X ∧ z.2 ∈ Y ∧ ‖z.1‖ ≤ c * δ ∧ ‖z.2‖ ≤ c * δ ∧ ‖er z‖ ≤ δ * q ^ k
  have step : ∀ k z, ∃ z', I k z → I (k + 1) z' ∧ dist z z' ≤ c * δ * q ^ k := by
    rintro k ⟨y, a⟩
    by_cases hz : I k (y, a)
    swap
    · exact ⟨0, fun h => absurd h hz⟩
    obtain ⟨yX, aX, hy, ha, he⟩ := hz
    have eX : er (y, a) ∈ X := sub_mem (add_mem (sub_mem (sub_mem (add_mem wX (st _ yX)) yX) (le aX)) (mul_mem wX (st _ yX))) (mul_mem yX (le aX))
    obtain ⟨a', aX', y', yX', e, ha', hy'⟩ := h _ eX _ he
    have t0 : 0 ≤ δ * q ^ k := by positivity
    have t1 : c * (δ * q ^ k) ≤ c * δ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right d0 (pow_le_one₀ q0 q1.le)) (by linarith)
    have aa : ‖a + a'‖ ≤ c * δ := norm_add_le_of_le_of_le₂ ha (le_trans ha' t1)
    have t2 : c * δ * (c * (δ * q ^ k)) = δ * q ^ (k + 1) := by rw [pow_succ, hq]; ring
    refine ⟨(y - y', a + a'), fun _ => ⟨⟨sub_mem yX yX', add_mem aX aX', norm_sub_le_of_le_of_le hy (le_trans hy' t1), aa, ?_⟩, ?_⟩⟩
    · have : er (y - y', a + a') = y' * (a + a') - w * s • y' - y * a' := by
        have e2 : er (y - y', a + a') = er (y, a) - (a' + (s • y' - y')) + (y' * (a + a') - w * s • y' - y * a') := by
          simp only [er, smul_sub]; noncomm_ring
        rw [e2, ← e, sub_self, zero_add]
      rw [this]
      refine norm_sub_le_of_le_of_le (norm_sub_le_of_le_of_le (norm_mul_le_of_le_of_mul_le₂ hy' aa (by rw [mul_comm, t2])) (norm_mul_le_of_le_of_mul_le₂ (hw.trans (le_mul_of_one_le_left d0 c1)) ((iso s y').trans_le hy') t2.le)) (norm_mul_le_of_le_of_mul_le₂ hy ha' t2.le)
    · rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, mul_assoc]
      exact max_le (by simpa using hy') (by simpa using ha')
  choose F hF using step
  let z : ℕ → E × E := fun k => Nat.rec (0, 0) (fun k x => F k x) k
  have hI : ∀ k, I k (z k) := fun k => by
    induction k with
    | zero => exact ⟨zero_mem _, zero_mem _, by simp [z]; positivity, by simp [z]; positivity, by simpa [er, z] using hw⟩
    | succ k ih => exact (hF k _ ih).1
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (c * δ) q1 (f := z) fun k => (hF k _ (hI k)).2)
  have sc : Continuous fun x : E => s • x := AddMonoidHomClass.continuous_of_bound (MulSemiringAction.toRingHom G E s) 1 fun x => by simp [iso]
  have h1 := (continuous_fst.tendsto l).comp hl
  have h2 := (continuous_snd.tendsto l).comp hl
  have ec : Continuous er := by
    have := sc.comp (continuous_fst (X := E) (Y := E))
    exact ((((continuous_const.add this).sub continuous_fst).sub continuous_snd).add (continuous_const.mul this)).sub (continuous_fst.mul continuous_snd)
  refine ⟨l.1, cl.mem_of_tendsto h1 (.of_forall fun k => (hI k).1), l.2, cl'.mem_of_tendsto h2 (.of_forall fun k => (hI k).2.1), le_of_tendsto' h1.norm fun k => (hI k).2.2.1,
    le_of_tendsto' h2.norm fun k => (hI k).2.2.2.1, tendsto_nhds_unique ((ec.tendsto l).comp hl) ?_⟩
  exact squeeze_zero_norm (fun k => (hI k).2.2.2.2) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul δ)
def normNonincreasingEndSubring (Y : Subring E) : Subring (AddMonoid.End E) where
  carrier := {f | ∀ x ∈ Y, f x ∈ Y ∧ ‖f x‖ ≤ ‖x‖}
  mul_mem' a b x hx := ⟨(a _ (b x hx).1).1, (a _ (b x hx).1).2.trans (b x hx).2⟩
  one_mem' _ hx := ⟨hx, le_rfl⟩
  add_mem' a b x hx := ⟨add_mem (a x hx).1 (b x hx).1, norm_add_le_of_le_of_le₂ (a x hx).2 (b x hx).2⟩
  zero_mem' x _ := ⟨zero_mem _, norm_zero.trans_le (norm_nonneg x)⟩
  neg_mem' a x hx := ⟨neg_mem (a x hx).1, (norm_neg _).trans_le (a x hx).2⟩
variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] E]
theorem frobenius_norm_add_one_pow_prime_pow_sub_le {Y : Subring E} {f : AddMonoid.End E} (h : f ∈ normNonincreasingEndSubring Y) (k : ℕ) {x : E} (hx : x ∈ Y) : ‖((f + 1) ^ p ^ k) x - x - (f ^ p ^ k) x‖ ≤ (p : ℝ)⁻¹ * ‖x‖ := by
  obtain ⟨r, hr⟩ := (Commute.one_right (⟨f, h⟩ : normNonincreasingEndSubring Y)).exists_add_pow_prime_pow_eq (Fact.out : p.Prime) k
  obtain ⟨r, hr⟩ : ∃ r : normNonincreasingEndSubring Y, ((⟨f, h⟩ : normNonincreasingEndSubring Y) + 1) ^ p ^ k = ⟨f, h⟩ ^ p ^ k + 1 + p • r := ⟨_, by rw [hr, one_pow, nsmul_eq_mul]; simp only [mul_assoc]; rfl⟩
  have e : ((f + 1) ^ p ^ k) x = (f ^ p ^ k) x + x + p • r.1 x := congrArg (fun g : normNonincreasingEndSubring Y => g.1 x) hr
  rw [e, show (f ^ p ^ k) x + x + p • r.1 x - x - (f ^ p ^ k) x = (p : ℚ_[p]) • r.1 x by rw [Nat.cast_smul_eq_nsmul]; abel]
  exact (norm_smul_le _ _).trans (mul_le_mul Padic.norm_p.le (r.2 x hx).2 (norm_nonneg _) (by positivity))
theorem cocycle_pow_mem_and_norm_sub_one_le (o : ‖(1 : E)‖ ≤ 1) (iso : ∀ (s : G) (x : E), ‖s • x‖ = ‖x‖) {Y : Subring E} {g : G} (st : ∀ x ∈ Y, g • x ∈ Y) {r : ℝ} (r1 : r ≤ 1) {k : ℕ} (rk : r ^ p ^ k ≤ (p : ℝ)⁻¹)
    (sm : ∀ x ∈ Y, ‖g • x - x‖ ≤ r * ‖x‖) {w : G → E} (hw : ∀ s t, w (s * t) = w s * s • w t) (w1 : w 1 = 1) (wY : w g ∈ Y) (n : ‖w g - 1‖ ≤ r) :
    w (g ^ p ^ k) ∈ Y ∧ ‖w (g ^ p ^ k) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have r0 : 0 ≤ r := (norm_nonneg _).trans n
  let φ : AddMonoid.End E := (AddMonoidHom.mulLeft (w g)).comp (DistribSMul.toAddMonoidHom E g)
  have b : ∀ x ∈ Y, (φ - 1) x ∈ Y ∧ ‖(φ - 1) x‖ ≤ r * ‖x‖ := fun x hx => ⟨sub_mem (mul_mem wY (st x hx)) hx, by
    rw [show (φ - 1) x = (w g - 1) * g • x + (g • x - x) by rw [sub_mul, one_mul, sub_add_sub_cancel]; rfl]
    exact norm_add_le_of_le_of_le₂ (norm_mul_le_of_le_of_mul_le₂ n (iso g x).le le_rfl) (sm x hx)⟩
  have c : ∀ j : ℕ, w (g ^ j) ∈ Y ∧ (φ ^ j) 1 = w (g ^ j) ∧ ((φ - 1) ^ j) 1 ∈ Y ∧ ‖((φ - 1) ^ j) 1‖ ≤ r ^ j := fun j => by
    induction j with
    | zero => simpa [w1] using o
    | succ j ih =>
      simp only [pow_succ', hw]
      exact ⟨mul_mem wY (st _ ih.1), ih.2.1 ▸ rfl, (b _ ih.2.2.1).1, (b _ ih.2.2.1).2.trans (mul_le_mul_of_nonneg_left ih.2.2.2 r0)⟩
  have := frobenius_norm_add_one_pow_prime_pow_sub_le (p := p) (Y := Y) (f := φ - 1) (fun x hx => ⟨(b x hx).1, (b x hx).2.trans (mul_le_of_le_one_left (norm_nonneg _) r1)⟩) k (one_mem Y)
  rw [sub_add_cancel, (c _).2.1] at this
  exact ⟨(c _).1, by simpa using norm_add_le_of_le_of_le₂ (this.trans (mul_le_of_le_one_right (by positivity) o)) ((c _).2.2.2.trans rk)⟩
end
end ProPGrothendieck.SurfaceGroupOuterActions.C
