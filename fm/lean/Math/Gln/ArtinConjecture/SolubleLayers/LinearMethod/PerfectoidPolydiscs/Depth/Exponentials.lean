import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichSpectrum
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ_[p] R] (C : Set (Pt p R))

def DepthOfSections.dens : Submonoid R where
  carrier := {d | ∀ x ∈ C, x d ≠ 0}
  one_mem' := by simp
  mul_mem' a b x m := by simp [a x m, b x m]

def DepthOfSections.abs : R × DepthOfSections.dens C →* C(C, ℝ) where
  toFun a := ⟨fun x => x.1 a.1 / x.1 a.2, ((Pt.continuous_val _).comp continuous_subtype_val).div
    ((Pt.continuous_val _).comp continuous_subtype_val) fun x => a.2.2 x x.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_div_mul_comm]

structure Root (f : Pt p R → ℝ) : Prop where
  nonneg : ∀ x ∈ C, 0 ≤ f x
  mem : ∀ t > (0 : ℝ), ∃ g ∈ closure (.range (DepthOfSections.abs C)), ∀ x : C, g x = f x ^ t

namespace Root
variable {C} {f g : Pt p R → ℝ}

theorem continuousOn (h : Root C f) : ContinuousOn f C :=
  let ⟨g, _, e⟩ := h.mem 1 one_pos; continuousOn_iff_continuous_restrict.2 (g.continuous.congr fun x => (e x).trans (Real.rpow_one _))

theorem one : Root C 1 := ⟨by simp, fun _ _ => ⟨1, subset_closure ⟨1, map_one _⟩, by simp⟩⟩

theorem mul (hC : IsCompact C) (h : Root C f) (k : Root C g) : Root C fun x => f x * g x :=
  have := isCompact_iff_compactSpace.1 hC
  ⟨fun x m => mul_nonneg (h.1 x m) (k.1 x m), fun t ht => let ⟨_, a, e⟩ := h.mem t ht; let ⟨_, b, e'⟩ := k.mem t ht
    ⟨_, map_mem_closure₂ (f := (· * ·)) continuous_mul a b (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨_, map_mul _ a b⟩),
      fun x => by rw [Real.mul_rpow (h.1 x x.2) (k.1 x x.2), ← e, ← e']; rfl⟩⟩

theorem prod (hC : IsCompact C) {ι : Type} (s : Finset ι) {f : ι → Pt p R → ℝ} (h : ∀ i, Root C (f i)) : Root C fun x => ∏ i ∈ s, f i x :=
  Finset.prod_fn s f ▸ Finset.prod_induction _ _ (fun _ _ => mul hC) one fun i _ => h i

theorem rpow (h : Root C f) {s : ℝ} (hs : 0 ≤ s) : Root C fun x => f x ^ s := by
  obtain rfl | hs := hs.eq_or_lt; · simp only [Real.rpow_zero]; exact one
  exact ⟨fun x m => Real.rpow_nonneg (h.1 x m) _, fun t ht => (h.mem _ (mul_pos hs ht)).imp fun _ => .imp_right fun e x => by
    rw [e, Real.rpow_mul (h.1 x x.2)]⟩

variable (hC : IsCompact C)
include hC

theorem of_approx (h : ∀ n : ℕ, ∀ ε > 0, ∃ a : R × DepthOfSections.dens C, ∀ z ∈ C, |(z a.1 / z a.2) ^ p ^ n - f z| ≤ ε) : Root C f := by
  have := isCompact_iff_compactSpace.1 hC
  have p0 := hp.1.pos
  let F : C(C, ℝ) := ⟨(f ·), continuous_of_uniform_approx_of_continuous fun u hu => by
    obtain ⟨ε, hε, s⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 hu; obtain ⟨a, e⟩ := h 0 ε hε
    exact ⟨fun x => DepthOfSections.abs C a x ^ p ^ 0, (DepthOfSections.abs C a).continuous.pow _, fun x => s ((abs_sub_comm _ _).trans_le (e x x.2))⟩⟩
  let P : C(Set.Ioi (0 : ℝ), C(ℝ, ℝ)) := .curry ⟨fun x => x.2 ^ x.1.1, continuous_snd.rpow (by fun_prop) fun x => .inr x.1.2⟩
  refine ⟨fun x m => le_of_forall_pos_le_add fun ε hε => ?_, fun t ht => ⟨(P ⟨t, ht⟩).comp F, ?_, fun _ => rfl⟩⟩
  · obtain ⟨a, e⟩ := h 0 ε hε; linarith [(abs_le.1 (e x m)).2, pow_nonneg (div_nonneg (x.nonneg a.1) (x.nonneg a.2)) (p ^ 0)]
  let s (n : ℕ) : Set.Ioi (0 : ℝ) := ⟨⌈t * p ^ n⌉₊ / p ^ n, by rw [Set.mem_Ioi]; positivity⟩
  have lim : Tendsto s atTop (𝓝 ⟨t, ht⟩) := tendsto_subtype_rng.2
    ((tendsto_nat_ceil_mul_div_atTop ht.le).comp (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.1.one_lt)))
  refine isClosed_closure.mem_of_tendsto (((F.continuous_precomp.comp P.continuous).tendsto _).comp lim) (.of_forall fun n => ?_)
  refine map_mem_closure (x := F) (s := .range fun a => DepthOfSections.abs C a ^ p ^ n) (P (s n)).continuous_postcomp ?_ ?_
  · refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
    obtain ⟨a, e⟩ := h n ε hε; exact ⟨_, ⟨a, rfl⟩, (ContinuousMap.dist_le hε.le).2 fun x => e x x.2⟩
  rintro _ ⟨a, rfl⟩
  refine ⟨a ^ ⌈t * p ^ n⌉₊, ContinuousMap.ext fun x => ?_⟩
  change _ = (DepthOfSections.abs C a x ^ p ^ n) ^ (_ / _ : ℝ)
  rw [← Real.rpow_natCast_mul (x := DepthOfSections.abs C a x) (div_nonneg (x.1.nonneg _) (x.1.nonneg _)), Nat.cast_pow, mul_div_cancel₀ _ (by positivity)]; simp

theorem of_roots {a : R} (h : ∀ n : ℕ, ∃ b, b ^ p ^ n = a) : Root C (· a) :=
  of_approx hC fun n ε hε => (h n).elim fun b e => ⟨(b, 1), fun z _ => by simp [← e, hε.le]⟩

theorem const {c : ℝ} (h : 0 ≤ c) : Root C fun _ => c := by
  have key (z : ℂ_[p]) : Root C fun _ => ‖z‖ := by
    simpa using of_roots hC (a := algebraMap _ R z) fun n =>
      (IsAlgClosed.exists_pow_nat_eq z (pow_pos hp.1.pos n)).elim fun b e => ⟨algebraMap _ R b, by rw [← map_pow, e]⟩
  obtain rfl | h := h.eq_or_lt; · simpa using key 0
  have e := Real.rpow_logb (norm_pos_iff.2 (LF.p_ne p ℂ_[p])) (LF.norm_p_lt p _).ne h
  obtain l | l := le_total 0 (Real.logb ‖(p : ℂ_[p])‖ c)
  · exact e ▸ (key p).rpow l
  · simpa only [Real.rpow_neg_eq_inv_rpow, norm_inv, inv_inv, e] using (key (p : ℂ_[p])⁻¹).rpow (neg_nonneg.2 l)

theorem separate (hf : Root C f) (hg : Root C g) {D} (hD : IsCompact D) (sub : D ⊆ C) (lt : ∀ x ∈ D, f x < g x) {δ η : ℝ} (hδ : 0 < δ) (hη : 1 < η) :
    ∃ a b d : R, ∃ ε > 0, ∀ x ∈ C, ε < x d ∧ x a / x d < η ∧ x b / x d < η ∧ (x ∈ D → x a / x d < x b / x d) ∧
      (g x ≤ f x ∧ δ ≤ f x → x b / x d < x a / x d ∧ η⁻¹ < x a / x d) := by
  have := isCompact_iff_compactSpace.1 hC
  obtain ⟨ε, hε, le⟩ := hD.exists_forall_le' ((hg.continuousOn.sub hf.continuousOn).mono sub) fun x m => sub_pos.2 (lt x m)
  obtain ⟨M, hM⟩ := hC.bddAbove_image hf.continuousOn
  obtain ⟨l, l0, l1⟩ := exists_pos_mul_lt hε M
  have hl := hf.mul hC (const hC (c := 1 + l) (by positivity))
  obtain ⟨B, B1, hB⟩ := (hC.bddAbove_image (hl.continuousOn.sup hg.continuousOn)).exists_ge 1
  have T {c : ℝ} (h : 0 < c) : Tendsto (c ^ ·) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuousAt_const_rpow (b := 0) h.ne').tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨t1, t2⟩, (t0 : 0 < t)⟩ := ((((T (one_pos.trans_le B1)).eventually_lt_const hη).and
    ((T hδ).eventually_const_lt (inv_lt_one_of_one_lt₀ hη))).and eventually_mem_nhdsWithin).exists
  obtain ⟨F, F1, F2⟩ := hl.mem t t0; obtain ⟨G, G1, G2⟩ := hg.mem t t0
  have cf : Continuous fun x : C => f x := hf.continuousOn.restrict
  have op : IsOpen {z : (C(C, ℝ) × C(C, ℝ)) × C | z.1.1 z.2 < η ∧ z.1.2 z.2 < η ∧ (z.2.1 ∈ D → z.1.1 z.2 < z.1.2 z.2) ∧
      (g z.2 ≤ f z.2 ∧ δ ≤ f z.2 → z.1.2 z.2 < z.1.1 z.2 ∧ η⁻¹ < z.1.1 z.2)} := by
    simp only [imp_iff_not_or]
    have or {X : Type} [TopologicalSpace X] {P Q : X → Prop} (h : IsClosed {x | P x}) (k : IsOpen {x | Q x}) : IsOpen {x | ¬ P x ∨ Q x} := h.isOpen_compl.union k
    refine .and ?_ (.and ?_ (.and (or (hD.isClosed.preimage continuous_snd.subtype_val) ?_)
      (or (((isClosed_le hg.continuousOn.restrict cf).inter (isClosed_le continuous_const cf)).preimage continuous_snd) (.and ?_ ?_))))
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  have ev := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (F, G)) (P := fun y x => (y, x) ∈ (⟨_, op⟩ : TopologicalSpace.Opens _))
    fun x _ => op.mem_nhds (by
      obtain ⟨b1, b2⟩ := max_le_iff.1 (hB _ ⟨x, x.2, rfl⟩)
      simp only [Set.mem_setOf_eq, F2, G2]
      exact ⟨(Real.rpow_le_rpow (hl.1 x x.2) b1 t0.le).trans_lt t1, (Real.rpow_le_rpow (hg.1 x x.2) b2 t0.le).trans_lt t1,
        fun m => Real.rpow_lt_rpow (hl.1 x x.2) (by have : ε ≤ g x - f x := le x m; nlinarith [hM ⟨x, x.2, rfl⟩]) t0,
        fun m => ⟨Real.rpow_lt_rpow (hg.1 x x.2) (by nlinarith) t0, t2.trans_le (Real.rpow_le_rpow hδ.le (by nlinarith) t0.le)⟩⟩)
  obtain ⟨⟨_, _⟩, h, ⟨a, rfl⟩, b, rfl⟩ := mem_closure_iff_nhds.1 (closure_prod_eq.ge (Set.mk_mem_prod F1 G1)) _ ev
  obtain ⟨c, c0, le⟩ := hC.exists_forall_le' (Pt.continuous_val _).continuousOn fun x m => (x.nonneg _).lt_of_ne' ((a.2 * b.2).2 x m)
  refine ⟨a.1 * b.2, a.2 * b.1, a.2 * b.2, _, half_pos c0, fun x m => ⟨(half_lt_self c0).trans_le (le x m), ?_⟩⟩
  simp only [map_mul, mul_div_mul_right _ _ (b.2.2 x m), mul_div_mul_left _ _ (a.2.2 x m)]; exact h ⟨x, m⟩ trivial

end Root
end ArtinSoluble.L.BerkovichSpaces
