import Gln.GaussianModel.AllRanks.Values.Analysis.CountableQuotients
import Gln.GaussianModel.AllRanks.Chain.Blocks.Bounded
import Gln.GaussianModel.AllRanks.TestFunctions.Families

noncomputable section

namespace Grand.Value.Analysis
open MeasureTheory Filter Topology Set 𝔸 TopologicalSpace
open Chain (box shrink)
open scoped Pointwise

variable {n : ℕ} {E G : Test (Fin n) ℝ →ₗ[ℝ] ℝ} {f b B : Test (Fin n) ℝ} {x : Fin n → 𝔸} {K U : Set (Fin n → 𝔸)} {μ : ℝ → ℝ → Measure (Fin n → 𝔸)}

def off : Submodule ℝ (Test (Fin n) ℝ) where
  carrier := {f | HasCompactSupport f ∧ ∀ᶠ x in 𝓝 0, f x = 0}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, (a.2.and b.2).mono (by simp_all)⟩
  smul_mem' c _ a := ⟨a.1.mul_left (f := fun _ => c), a.2.mono (by simp_all)⟩

theorem mem_off (k : IsCompact K) (z : 0 ∉ K) (h : ∀ x, f x ≠ 0 → x ∈ K) : f ∈ off :=
  ⟨.of_support_subset_isCompact k h, (k.isClosed.isOpen_compl.eventually_mem z).mono fun x => not_imp_comm.1 (h x)⟩

theorem exists_margin (o : f ∈ off) : ∃ K, IsCompact K ∧ 0 ∉ K ∧ ∀ᶠ u in 𝓝 0, ∀ x, f x ≠ 0 → x + u ∈ K := by
  obtain ⟨U, m, s, k⟩ := local_compact_nhds <| continuous_neg.tendsto' _ _ neg_zero <| isClosed_closure.compl_mem_nhds (notMem_tsupport_iff_eventuallyEq.2 o.2)
  exact ⟨_, IsCompact.add o.1 k, fun ⟨x, a, u, b, e⟩ => s b (show -u ∈ _ from neg_eq_of_add_eq_zero_left e ▸ a), mem_of_superset m fun u m x z => add_mem_add (subset_closure z) m⟩

theorem shrink_mem_off (o : f ∈ off) : shrink 2 f ∈ off := ⟨by rw [shrink, dite_eq_right two_ne_zero]; exact compact_dilate o.1 _, by
  simpa only [Chain.shrink_apply two_ne_zero] using ((continuous_const_smul (2 : ℚ)).tendsto' _ _ (smul_zero _)).eventually o.2⟩

theorem translate_mem_off (h : ∀ x, b x ≠ 0 → x ∈ box 1 1) (l : 1 < ‖real x‖) : Test.translate x b ∈ off :=
  mem_off ((Homeomorph.subRight x).isCompact_preimage.2 (Chain.isCompact_box 1 1)) (fun m => l.not_ge (by simpa using m.1)) fun _ => h _

theorem mass_translate (x) (f : Test (Fin n) ℝ) : Test.mass (Test.translate x f) = Test.mass f := integral_sub_right_eq_self f x

theorem mass_shrink {q : ℚ} (z : q ≠ 0) (f : Test (Fin n) ℝ) : Test.mass (shrink q f) = Test.mass f := by simp [Chain.shrink_apply z, integral_rat_smul z f]

theorem mem_of_convolution_ne_zero (h : ∀ u, b u ≠ 0 → ∀ x, f x ≠ 0 → x + u ∈ K) (x) (z : cv f b x ≠ 0) : x ∈ K :=
  have ⟨_, a, _, b, e⟩ := exists_add_eq_of_convolution_ne_zero z; e ▸ h _ b _ a

def Reg (E : Test (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop := ∀ ⦃K⦄, IsCompact K → 0 ∉ K → ∃ S, Cont S ∧ ∀ f : Test (Fin n) ℝ, (∀ x, f x ≠ 0 → x ∈ K) → S f = E f

theorem Reg.continuousAt (r : Reg E) (o : Test.translate x f ∈ off) : ContinuousAt (fun u => E (Test.translate u f)) x ∧ ∀ᶠ u in 𝓝 x, Test.translate u f ∈ off := by
  obtain ⟨K, k, z, m⟩ := exists_margin o
  obtain ⟨S, c, e⟩ := r k z
  replace m : ∀ᶠ u in 𝓝 x, ∀ y, Test.translate u f y ≠ 0 → y ∈ K :=
    (((continuous_sub_right x).tendsto' _ _ (sub_self x)).eventually m).mono fun u m y z => by simpa using m (y - u + x) (by simpa)
  exact ⟨(c.continuous f).continuousAt.congr (m.mono fun _ => e _), m.mono fun _ => mem_off k z⟩

def small (n : ℕ) : Filter (ℕ × ℚˣ) := (𝓝 (0 : Fin n → 𝔸)).smallSets.comap fun p => box (2 ^ p.1)⁻¹ p.2

theorem eventually_small (m : U ∈ 𝓝 0) : ∀ᶠ p in small n, box (2 ^ p.1)⁻¹ p.2 ⊆ U := (eventually_smallSets_subset.2 m).comap _

instance : (small n).NeBot := comap_neBot fun _ m =>
  have ⟨_, m, h⟩ := eventually_smallSets.1 m
  have ⟨_, p, N, z, s⟩ := Chain.exists_box_subset m
  have ⟨j, l⟩ := exists_pow_lt_of_lt_one p two_inv_lt_one
  ⟨(j, .mk0 N (by simpa)), h _ fun _ m => s ⟨m.1.trans (by simpa using l.le), m.2⟩⟩

theorem Bump.small (h : Bump B 1 1) (j q) : Bump (Analysis.zoom (step j q) B) (2 ^ j)⁻¹ q := by simpa using h.zoom j q

theorem Reg.eq_zero (r : Reg E) (o : f ∈ off) (t : Bump B 1 1) (h : ∀ᶠ p in small n, E (cv f (zoom (step p.1 p.2) B)) = 0) : E f = 0 := by
  obtain ⟨K, k, z, m⟩ := exists_margin o
  obtain ⟨S, c, e⟩ := r k z
  by_contra w
  have v : S (Test.translate 0 f) = E f := (congrArg S (by ext; simp)).trans (e f (by simpa using m.self_of_nhds))
  obtain ⟨⟨j, q⟩, h, s⟩ := (h.and (eventually_small (m.and
    ((((c.continuous f).mul_const (E f)).tendsto 0).eventually_const_lt (u := 0) (by simpa [v]))))).exists
  replace t := t.small j q
  generalize zoom (step j q) B = b at h t
  rw [← e _ (mem_of_convolution_ne_zero fun _ z => (s (t.mem z)).1), convolution_comm₂, c.cv t.compact] at h
  obtain ⟨x, i⟩ := exists_ne_zero_of_integral_ne_zero (t.mass ▸ one_ne_zero : ∫ x, b x ≠ 0)
  refine ((b.continuous.mul ((c.continuous f).mul_const (E f))).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) t.compact.mul_right (fun u => ?_)
    (mul_ne_zero i (s (t.mem i)).2.ne')).ne' (by simp [← mul_assoc, integral_mul_const, h])
  by_cases z : b u = 0
  · simp [z]
  · exact mul_nonneg (t.nonneg u) (s (t.mem z)).2.le

theorem AdmissibleBump.second (t : AdmissibleBump μ G B) (r : Reg E) (h : ∀ f ∈ off, Test.mass f = 0 → Right μ G f → E f = 0) (a : f ∈ off) (b : Test.translate x f ∈ off)
    (z : Test.mass f = 0) : E (Test.translate x f) = E f := by
  obtain ⟨c, o⟩ := r.continuousAt b
  refine tendsto_nhds_unique_of_frequently_eq c tendsto_const_nhds (((mem_closure_iff_frequently.1 (denseRange_denseSeq _ x)).and_eventually o).mono ?_)
  rintro x ⟨⟨m, e⟩, b⟩
  obtain rfl | w := eq_or_ne 0 x
  · exact congrArg E (by ext; simp)
  obtain ⟨K, k, i, u⟩ := exists_margin (sub_mem a b)
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  refine r.eq_zero (sub_mem a b) t.1 ?_
  filter_upwards [eventually_small u, eventually_small (eventually_ne_nhds w), eventually_small (a.2.and b.2)] with ⟨j, q⟩ u w v
  have s := t.small j q
  refine h _ (mem_off k i (mem_of_convolution_ne_zero fun _ z => u (s.mem z))) ?_ ((t.out j q m (.inl e.symm) (w · rfl) f a.1 z).2 v)
  rw [Test.mass_apply, ← Test.mirror_apply_zero, mirror_convolution _ s.even, Test.mirror_apply_zero, ← Test.mass_apply, map_sub, mass_translate, sub_self, zero_mul]

theorem AdmissibleBump.const [NeZero n] (t : AdmissibleBump μ G B) (r : Reg E) (h : ∀ f ∈ off, Test.mass f = 0 → Right μ G f → E f = 0)
    (inv : ∀ f ∈ off, Test.mass f = 0 → E (shrink 2 f) = E f) : ∃ κ, ∀ f ∈ off, E f = κ * Test.mass f := by
  have far (x : Fin n → 𝔸) : ∃ b ∈ off, Test.mass b = (1 : ℝ) ∧ Test.translate x b ∈ off ∧ Test.translate x (Test.translate x b) ∈ off := by
    obtain ⟨y, l⟩ := NormedSpace.exists_lt_norm ℝ (Euc (Fin n)) (1 + 2 * ‖real x‖)
    have e (y) : Test.translate x (Test.translate y B) = Test.translate (y + x) B := by ext; simp [sub_sub, add_comm]
    have p := norm_le_add_norm_add y (real x)
    have q := norm_le_add_norm_add (y + real x) (real x)
    refine ⟨Test.translate (vec y 0) B, ?_, (mass_translate ..).trans t.mass, ?_, ?_⟩ <;> (try simp only [e]) <;>
      exact translate_mem_off @t.mem (by simp; linarith [norm_nonneg (real x)])
  have first {f x} (a : f ∈ off) (c : Test.translate x f ∈ off) : E (Test.translate x f) = E f := by
    obtain ⟨b, o, m, p, q⟩ := far x
    have e : Test.translate x (shrink 2 b) = shrink 2 (Test.translate x (Test.translate x b)) := by ext; simp [Chain.shrink_apply, two_smul]; abel_nf
    have u := t.second r h (x := x) (sub_mem a (off.smul_mem (Test.mass f) (sub_mem (add_mem o p) (shrink_mem_off o))))
      (by simpa only [map_sub, map_add, map_smul, e] using sub_mem c (off.smul_mem (Test.mass f) (sub_mem (add_mem p q) (shrink_mem_off q))))
      (by simp [-Test.mass_apply, mass_translate, mass_shrink, m])
    have v := inv _ (sub_mem q o) (by simp only [map_sub, mass_translate, sub_self])
    simp only [map_sub, map_add, map_smul, e, smul_eq_mul] at u v
    linear_combination u - Test.mass f * v
  suffices k : ∀ f ∈ off, Test.mass f = 0 → E f = 0 by
    obtain ⟨b, o, m, -⟩ := far 0
    exact ⟨E b, fun f a => by simpa [sub_eq_zero, mul_comm] using k _ (sub_mem a (off.smul_mem (Test.mass f) o)) (by simp [-Test.mass_apply, m])⟩
  intro f o z
  obtain rfl | w := eq_or_ne f 0
  · simp
  obtain ⟨y, w⟩ := DFunLike.ne_iff.1 w
  obtain ⟨K, k, i, m⟩ := exists_margin o
  obtain ⟨S, c, e⟩ := r k i
  refine r.eq_zero o t.1 ((eventually_small m).mono fun ⟨j, q⟩ s => ?_)
  have t := t.small j q
  generalize zoom (step j q) B = b at t
  have m {u} (z : f u ≠ 0) (x) (v : Test.translate u b x ≠ 0) : x ∈ K := by simpa using s (t.mem v) u z
  rw [← e _ (mem_of_convolution_ne_zero fun _ z => s (t.mem z)), c.cv o.1, ← mul_eq_zero_of_left z (E (Test.translate y b)), Test.mass_apply, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_))
  have d : Test.translate (u - y) (Test.translate y b) = Test.translate u b := by ext; simp [sub_sub]
  rw [e _ (m z), ← d, first (mem_off k i (m w)) (d ▸ mem_off k i (m z))]

theorem Cont.eq_zero (c : Cont E) (h : ∀ f : Test (Fin n) ℝ, HasCompactSupport f → E f = 0) (f) : E f = 0 := by
  obtain ⟨k, C, _, l⟩ := c.le f.level_ne_zero
  by_contra z
  obtain ⟨ε, p, o⟩ := exists_pos_mul_lt (abs_pos.2 z) C
  obtain ⟨ψ, a, d, b⟩ := Chain.Blocks.exists_compact_near f k p
  exact o.not_ge (by grw [← b, ← l _ d, map_sub, h ψ a, sub_zero])

theorem Cont.germ (c : Cont E) (h : ∀ f ∈ off, E f = 0) (z : ∀ᶠ x in 𝓝 0, f x = b x) : E f = E b := by
  obtain ⟨K, m, χ, o⟩ := Chain.exists_bump_nhds (univ_mem (f := 𝓝 (0 : Fin n → 𝔸)))
  let M : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℝ := ⟨⟨χ.mul, fun _ _ => Test.ext fun _ => mul_add ..⟩, fun _ _ => Test.ext fun _ => mul_left_comm ..⟩
  have d : Cont (E ∘ₗ M) := fun N z => by
    obtain ⟨k, C, _, l⟩ := c.le (mul_ne_zero χ.level_ne_zero z)
    exact ⟨k, C * (2 ^ k * χ.seminorm k), fun φ d => (l (χ.mul φ) (Test.level_mul_dvd (dvd_mul_right ..) (d.mul_left _))).trans (by grw [Test.seminorm_mul_le, ← mul_assoc])⟩
  rw [← sub_eq_zero, ← map_sub]
  exact (sub_eq_zero.1 <| (c.sub d).eq_zero (fun f k => (map_sub E ..).symm.trans (h (f - χ.mul f) ⟨k.sub k.mul_left, mem_of_superset m fun x m => by simp [o.eq_one m]⟩)) _).trans
    (h (χ.mul (f - b)) ⟨o.compact.mul_right, z.mono fun x e => by simp [e]⟩)

theorem Cont.origin (c : Cont E) (h : ∀ f ∈ off, E f = 0) (inv : ∀ φ : Exponent n, E (shrink 2 φ.val) = E φ.val) (φ : Exponent n) : E φ.val = 0 := by
  obtain ⟨f, z, m⟩ := φ
  have k (j : ℕ) : E (shrink (2 ^ j)⁻¹ f) = E f := by
    induction j with
    | zero => exact congrArg E (by ext; simp [Chain.shrink_apply])
    | succ j ih =>
      rw [← ih]
      exact (inv ⟨shrink (2 ^ (j + 1))⁻¹ f, by simp [Chain.shrink_apply, z], (mass_shrink (by simp) f).trans m⟩).symm.trans
        (congrArg E (by ext; simp [Chain.shrink_apply, smul_smul, pow_succ']))
  obtain ⟨K, u, χ, o⟩ := Chain.exists_bump_nhds (Chain.box_mem_nhds (ι := Fin n) (q := f.level) one_pos (by simp))
  let F (j : ℕ) := χ.mul (Test.dilate (step j 1)⁻¹ f)
  have e (j x) : F j x = χ x * f (vec ((2 ^ j : ℝ)⁻¹ • real x) (finite x)) := by simp [F]
  have s : Test.Steady F atTop (χ.level * (1 * f.level)) := by
    refine ⟨by simp, .of_forall fun j => Test.level_mul_dvd (dvd_mul_right ..) ((Test.level_dilate_dvd one_ne_zero (by simp [step]) (by simp [step]) f).mul_left _),
      fun k => ⟨2 ^ k * χ.seminorm k * f.seminorm k, .of_forall fun j => Test.Decays.le fun y => ?_⟩⟩
    simp only [e]
    refine (Schwartz.Bound.smul (χ.decays k y) ((f.decays k y).bound.comp ((2 ^ j : ℝ)⁻¹ • .id ℝ _) le_rfl ?_)).mono fun u => le_of_eq ?_
    · grw [norm_smul, ContinuousLinearMap.norm_id_le]; simp [inv_le_one_iff₀, one_le_pow₀]
    · ring
  refine tendsto_const_nhds_iff.1 ((map_zero E ▸ s.tendsto_apply (ψ := 0) (T := E) (fun x => ?_) (by simp) (c s.ne_zero)).congr fun j => (c.germ h ?_).trans (k j))
  · by_cases w : χ x = 0
    · simp [e, w]
    have i := (not_imp_comm.1 o.eq_zero w).2
    simp only [e]
    exact (Continuous.tendsto' (f := fun t : ℝ => χ x * f (vec (t • real x) (finite x))) (by fun_prop) 0 _
      (mul_eq_zero_of_right _ ((f.hasLevel.periodic (by simp) (by simpa)).trans z))).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
  · filter_upwards [u, Continuous.tendsto' (f := fun x : Fin n → 𝔸 => x - (2 ^ j : ℚ)⁻¹ • x) (by fun_prop) 0 0 (by simp)
      (Chain.box_mem_nhds (q := f.level) one_pos (by simp))] with x a b
    rw [e, o.eq_one a, one_mul, Chain.shrink_apply (by simp)]
    exact f.hasLevel.periodic (by simp [← Rat.cast_smul_eq_qsmul ℝ]) b.2

end Grand.Value.Analysis
