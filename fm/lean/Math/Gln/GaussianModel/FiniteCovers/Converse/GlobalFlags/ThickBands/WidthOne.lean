import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.IndependentCylinderPairing

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)
open Probes.FlagTruncation (trunc trunc_lawSupportedIn_Icc dist_trunc_le)

theorem sum_le_of_groups {I : Type} {s : Finset I} {a d : I → ℝ} {η : ℝ} (p : ∀ i ∈ s, a i ∈ Icc 0 (1 / 2))
    (k : ∀ t ⊆ s, ∑ i ∈ t, a i ≤ 1 → ∑ i ∈ t, d i ≤ η) : ∑ i ∈ s, d i ≤ η * (2 * ∑ i ∈ s, a i + 1) := by
  classical
  have n : 0 ≤ η := by simpa using k ∅
  suffices ∃ t ⊆ s, ∑ i ∈ t, a i ≤ 1 / 2 ∧ ∑ i ∈ s, d i - ∑ i ∈ t, d i ≤ 2 * η * (∑ i ∈ s, a i - ∑ i ∈ t, a i) by
    obtain ⟨t, l, b, c⟩ := this
    linarith [k t l (by linarith), mul_nonneg n (Finset.sum_nonneg fun i m => (p i (l m)).1)]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s m ih =>
    obtain ⟨t, l, b, c⟩ := ih (fun _ x => p _ (by simp [x])) fun t x => k t (x.trans (by simp))
    have e (f : I → ℝ) := Finset.sum_insert (f := f) (mt (l ·) m)
    have l := Finset.insert_subset_insert i l
    simp only [Finset.sum_insert m]
    obtain x | x := le_total (a i + ∑ i ∈ t, a i) (1 / 2)
    · exact ⟨_, l, by rwa [e], by simpa [e] using c⟩
    · have := k _ l (by linarith [e a, (p i (by simp)).2])
      exact ⟨∅, by simp, by simp, by simp only [Finset.sum_empty]; linarith [e d, mul_le_mul_of_nonneg_left x n]⟩

variable {L : Lin} [World L] {η R r A ν h : ℝ} {X X₁ N : L.Sub Unit} {V W y y' z z' : L.SubspaceFlag} {w : ℕ}

theorem mean_sub_le (p : 0 ≤ R) (a : Upto R y) (b : Upto R y') (l : ∀ s, rk (y s) ≤ rk (y' s) + η) : y.mean - y'.mean ≤ 2 * R * η := by
  rw [mean_sub (by simp) (by simp) a b, ← levels_univ p, ← smul_eq_mul, ← integral_const]
  exact integral_mono ((integrable_rk ..).sub (integrable_rk ..)) (integrable_const _) fun s => sub_le_iff_le_add'.2 (l s)

theorem pair_sub_le (p : 0 ≤ R) (a : Upto R y) (b : Upto R z) (a' : Upto R y') (b' : Upto R z') (l : ∀ s t, exc (y' s) (z' t) - exc (y s) (z t) ≤ η) :
    pair y z - pair y' z' ≤ R * (y.mean - y'.mean) + R * (z'.mean - z.mean) + 4 * R ^ 2 * η := by
  rw [pair_sub (by simp) (by simp) a b a' b', add_le_add_iff_left, ← levels_prod p, ← smul_eq_mul, ← integral_const]
  exact integral_mono ((integral_excess_levels (by simp) a' b').1.sub (integral_excess_levels (by simp) a b).1) (integrable_const _) fun _ => l ..

variable [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {Ξ : Z → L.SubspaceFlag} {U : Set Z}

theorem fibred_one (p : 0 < h) (u : Part 0 U) (l : h * volume.real U ≤ 1 / 2) : Fibred (S.c.kernel 1) (constIndicatorProfile h U) (1 : ℕ) S.InGaussianSubspaces :=
  fibred S (u.profile p.le) (by rw [u.mass_eq, Nat.cast_one]; linarith)

theorem share_one (p : 0 ≤ η) (l : 1 ≤ h) (x : S.IsThinBoundedSubbundle 1 η ν X) :
    OnParts 0 (fun U => if h * volume.real U ≤ 1 / 2 then rk X - sh (S.c.kernel 1 (constIndicatorProfile h U)) X else 0) (3 * η) := fun I s U d u => by
  have h0 : 0 < h := by linarith
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  replace u i (m : i ∈ s.filter fun i => h * volume.real (U i) ≤ 1 / 2) := (Finset.mem_filter.1 m).imp_left (u i)
  replace d := d.subset (Finset.coe_subset.2 (s.filter_subset fun i => h * volume.real (U i) ≤ 1 / 2))
  generalize (s.filter fun i => h * volume.real (U i) ≤ 1 / 2) = s at *
  have k := sum_le_of_groups (s := s) (a := fun i => h * volume.real (U i)) (d := fun i => lack S 1 (rk X + η) X (constIndicatorProfile h (U i))) (η := η)
    (fun i m => ⟨by positivity, (u i m).2⟩) fun t le m => by
      have v i (m : i ∈ t) := (u i (le m)).1
      have o : IsOpen (⋃ i ∈ t, U i) := isOpen_biUnion fun i m => (v i m).isOpen
      have sub := iUnion₂_subset fun i m => (v i m).subset
      have q := (isOpenProfile_slab₂ h0.le o sub).profile
      have a := (sum_lack_le (lack_nonneg one_pos p x) q (fun i m => (v i m).isOpen.measurableSet) (d.subset le)).trans (lack_le_of_mass one_pos p x q
        (by rwa [mass_slab_eq_mul_volume o.measurableSet, measureReal_biUnion_finset (d.subset le) (fun i m => (v i m).isOpen.measurableSet)
          fun i m => ne_top_of_le_ne_top ENNReal.one_ne_top (v i m).volume_le, Finset.mul_sum, Nat.cast_one])
        fun z n => indicator_of_notMem (fun m => by linarith [(sub m).2]) _)
      refine le_trans (Finset.sum_le_sum fun i m => ?_) (a.trans (by simp))
      rw [constIndicatorProfile, constIndicatorProfile, indicator_indicator, inter_eq_left.2 (Finset.subset_set_biUnion_of_mem m)]
  have one := OnParts.const Z 0 zero_le_one I s U d fun i m => (u i m).1
  simp only [mul_one] at one
  grw [← Finset.mul_sum, one] at k
  refine le_of_mul_le_mul_left (le_trans ?_ (k.trans (by nlinarith))) h0
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i m => ?_
  rw [lack_eq (fibred_one h0 (u i m).1 (u i m).2), (u i m).1.mass_eq, mul_assoc]; gcongr; linarith

theorem excess_jet_width_one_le (l : S.Lifts w X₁ X) {φ} (f₁ : Fibred (S.c.kernel 1) φ (1 : ℕ) S.InGaussianSubspaces) (f : Fibred (S.c.kernel w) φ w S.InGaussianSubspaces) (m : 0 < mass φ)
    (c : CellIn S.InGaussianSubspaces Ξ) (t) : exc (jet _ X₁) (cellFlag (S.c.kernel 1) φ Ξ t) ≤ exc (jet _ X) (cellFlag (S.c.kernel w) φ Ξ t) := by
  have k : exc X₁ (cellwise (S.c.kernel 1) φ (Ξ · t)) ≤ w * exc X (cellwise (S.c.kernel w) φ (Ξ · t)) := by
    have s : Stepwise (rangeFactorization Ξ) :=
      have := c.stepwise.finite.to_subtype; ⟨toFinite _, c.stepwise.ae.mono fun _ e => e.mono fun _ => (Subtype.ext ·)⟩
    erw [f₁.cellwise_comp s (·.1 t) fun z => c.isIn z t, f.cellwise_comp s (·.1 t) fun z => c.isIn z t]
    simpa using l _ s.finite.toFinset (fun i => (cellOf (rangeFactorization Ξ) i).indicator φ) (·.1 t) ⊤ (fun ⟨_, z, e⟩ => by subst e; exact c.isIn z t) (isLat_inW S).top
  rw [← Probes.corank_mul_excess_jet (le_cellwise ..), ← Probes.corank_mul_excess_jet (le_cellwise (S.c.kernel w) ..), f.jetCorank_eq_mass_div₂, f₁.jetCorank_eq_mass_div₂, ← mul_assoc,
    mul_div_cancel₀ _ f.pos.ne', Nat.cast_one, div_one] at k
  rw [f.cellFlag_apply c, f₁.cellFlag_apply c]; exact le_of_mul_le_mul_left k m

theorem Band.Tight.narrow {B : Band S} (t : B.Tight η r V) (e : B.ξ = 0) (one : 1 ≤ B.h) (l : r ≤ R) (c : CellIn S.InGaussianSubspaces Ξ) (n : ∀ z, ‖Ξ z‖ ≤ A)
    (s : S.Spreads 1 η r ν W) (k : ∀ τ, S.Lifts B.w (W τ) (V τ) ∧ rk (V τ) ≤ rk (W τ) + η) :
    OnParts 0 (fun U => if B.h * volume.real U ≤ 1 / 2 then Flag.pair (B.on U V) (B.cylinderFlag U Ξ) -
      Flag.pair (W.map (jet _)) (cellFlag (S.c.kernel 1) (constIndicatorProfile B.h U) Ξ) else 0) (50 * R ^ 2 * η + 2 * r * (A ^ 2 / R)) := by
  have T := t.mono le_rfl l
  have ⟨r0, R0, p⟩ := And.intro t.pos (And.intro T.pos (t.good 0).pos)
  have M := T.mean
  rw [e] at M
  refine (((M.add (.integral (levels R) fun τ => share_one p.le one (s.slim τ))).mul R).add
    (.const Z 0 (show 0 ≤ 2 * R ^ 2 * η + 2 * r * (A ^ 2 / R) by positivity))).mono (by rw [levels_univ R0.le]; linarith) fun U u => ?_
  split_ifs with small
  swap; · simp only [integral_zero]; positivity
  have f₁ := fibred_one (S := S) B.wide.pos u small
  rw [← e] at u
  have ⟨f, m⟩ := And.intro (B.fibred u) (B.mass_pos u)
  have c' := cellIn_trunc c R
  have up := upto_mono s.lawSupportedSpread l
  have sc z := trunc_lawSupportedIn_Icc R0.le (Ξ z)
  have a := (pair_sub (B.rk_top u) (f₁.rk_jets_top m) (T.upto_on U) (f.cellFlag_lawSupportedIn c' sc) (LawSupportedIn.map (jet _) up) (f₁.cellFlag_lawSupportedIn c' sc)).trans_le
    (add_le_of_nonpos_right (integral_nonpos fun q => sub_nonpos.2 (excess_jet_width_one_le (k q.1).1 f₁ f m c' q.2)))
  rw [f.mean_cellFlag c', f₁.mean_cellFlag c'] at a
  have b := mean_sub (by simp) (f₁.rk_jets_top m) up (LawSupportedIn.map (jet _) up)
  simp only [Flag.map_apply, rk_jet] at b
  have x := (Probes.abs_pair_sub (t.upto_on U) ..).trans (mul_le_mul_of_nonneg_left (dist_cell_trunc f m c n R0) r0.le)
  have y := (Probes.abs_pair_sub (s.lawSupportedSpread.map (jet _)) ..).trans (mul_le_mul_of_nonneg_left (dist_cell_trunc f₁ m c n R0) r0.le)
  grw [← b, ← le_abs_self]
  linarith [(abs_le.1 x).2, (abs_le.1 y).1, mul_le_mul_of_nonneg_left (mean_sub_le R0.le T.upto up fun τ => (k τ).2) R0.le]

theorem Band.Tight.norm_add [S.Spreading] {B : Band S} (t : B.Tight η R V) (s : Upto R W) (k : ∀ τ, S.Lifts B.w (W τ) (V τ) ∧ rk (V τ) ≤ rk (W τ) + η)
    (c : y.In S.ConstW) (u : Upto R y) : Flag.pair W W + 2 * Flag.pair W y ≤ Flag.pair V V + 2 * Flag.pair V y + 28 * R ^ 2 * η := by
  have a {N} (c : S.ConstW N) τ : rk (W τ ⊓ N) ≤ rk (V τ ⊓ N) + η := by
    have o := (isOpen_bar (Z := Z) zero_le_one 0 1).profile
    have m : mass (bar Z 1 0 1) = 1 := by simp [mass_bar]
    have x := (k τ).1 Unit {()} (fun _ => bar Z 1 0 1) (fun _ => ⊥) N (fun _ => (isLat_inW S).bot) c.2
    have y := lack_nonneg B.w_pos (by simpa using (t.good τ).pos.le) (Scene.Spreading.inf B.w_pos (t.good τ).slim (slim_zero_of_const c _)) _ o
    simp only [glue, Finset.inf_singleton, bot_sup_eq, kernel_eq_bot S one_pos o (by simp [m]), excess_bot₂] at x
    rw [lack, m] at y; linarith
  have b τ : rk (W τ) ≤ rk (V τ) + η := by simpa using a (isLat_constW S).top τ
  have x := pair_sub_le (η := 2 * η) t.pos.le s u t.upto u fun s t => by simp only [excess_eq_rank_sub_rank_inf₂]; linarith [a (c t) s, (k s).2]
  have y := pair_sub_le (η := 2 * η) t.pos.le s s t.upto t.upto fun s t => by
    simp only [excess_eq_rank_sub_rank_inf₂, ← (Flag.antitone _).map_sup]; linarith [b (max s t), (k s).2]
  linarith [mul_le_mul_of_nonneg_left (mean_sub_le t.pos.le s t.upto b) t.pos.le]

end FiniteCoverTheory.Converse.Thick
