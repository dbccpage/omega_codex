import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Small
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.IntegerDimension

noncomputable section
namespace FormsAsCovers.Powers.Vol
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology
open Grand.Volume hiding tendsto_small
open Grand.Toric (points mem_points points_add points_lin)
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I E : Type} [AddCommGroup E] [Module ℚ E] {φ : Flow k}

variable (φ) in
def box (X : I → Sys Ω) (c : I → ℕ) (n : I) : Sys Ω := ∏ i ∈ .range (c n), φ.along (2 ^ (i + 1))⁻¹ X n

theorem tendsto_half : Tendsto (fun m : ℕ => ((2 : ℚ) ^ m)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem countable_points {P : Val E → ℝ} (p : IsPolytope P) : (points P).Countable := by
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  have : Countable (Submodule.span ℚ (s : Set E)) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  exact Toric.points_eq a b ▸ (Set.countable_coe_iff.1 this).mono (convexHull_min Submodule.subset_span (Submodule.convex _))

variable [Complete Ω] [Products Ω] [Exact k] {𝓣 : Smallness φ} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {W X Y : I → Sys Ω} {𝓢 : 𝓣.Stable 𝒰 W}
  (𝓜 : Monos E 𝓢.counter) {P : Val E → ℝ} {A B : Set E} {Λ : ℝ}

def Holds (X : I → Sys Ω) (A : Set E) : Prop := ∃ V, (∀ n, Rep k (X n) (V n)) ∧ 1 ≤ V ∧ 𝓜.Fills V A

def Fills (X : I → Sys Ω) (A : Set E) : Prop := ∀ t : ℚ, 0 < t → Holds 𝓜 (φ.along t X) (t • A)

structure Sized : Prop where
  ruler : 𝓣.IsRow 𝒰 W
  row {s : Finset E} : 0 ∈ s → ∃ X, Fills 𝓜 X s
  near {P : Val E → ℝ} {U} : IsPolytope P → U ∈ 𝓢.counter.small → ∀ᶠ t : ℚ in 𝓝[>] 0, ∀ s : Finset E, ↑s ⊆ t • points P → ∃ Z ∈ U, 𝓜.Above Z s

variable {𝓜}

omit [Module ℚ E] in
theorem Holds.mul : Holds 𝓜 X A → Holds 𝓜 Y B → Holds 𝓜 (X * Y) (A + B) := fun ⟨V, r, o, f⟩ ⟨W, s, e, l⟩ =>
  have ⟨g, a⟩ := exists_separatedFamilies_smul W V
  ⟨V * g • W, fun n => (r n).mul ((s n).copy _) (a.symm.1 n), o.trans (le_mul_of_one (one_le_copy e g) _), f.mul (l.copy g) a.symm⟩

omit [Module ℚ E] in
theorem Holds.prod {β : Type*} {s : Finset β} {X : β → I → Sys Ω} {A : β → Set E} (h : ∀ b, Holds 𝓜 (X b) (A b)) : Holds 𝓜 (∏ b ∈ s, X b) (∑ b ∈ s, A b) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, fun _ => .one, le_rfl, .one⟩
  | cons b s _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact (h b).mul ih

theorem fills_row {β : Type} [Fintype β] {ψ : β → E} {a : β → I → Op Ω} (p : ∀ t : ℚ, 0 < t → ∀ b, 𝓜.Mono (t • ψ b) (OpHom.ofFEmb (φ.emb t) ∘ a b)) {o} (e : a o = 1)
    (r : ∀ n, Rep k (X n) (.image (a · n) .univ)) : Fills 𝓜 X (.range ψ) := fun t z => by
  have f := Monos.Fills.finsetSup (𝓜 := 𝓜) (s := .univ) fun b _ => .of_mono (p t z b)
  rw [show ⋃ i ∈ Finset.univ, {t • ψ i} = t • Set.range ψ by ext; simp [Set.mem_smul_set]] at f
  refine ⟨_, fun n => ?_, ?_, f⟩
  swap; · exact Finset.le_sup_of_le (Finset.mem_univ o) fun n => Finset.one_subset.2 (by simp [e])
  convert (show Rep k (φ.along t X n) _ from rep_emb (φ.emb_mem (mod_cast z)) (r n)) using 1
  ext; simp [eq_comm]

namespace Sized
variable (S : Sized 𝓜)
include S

theorem exists_above {U} (p : IsPolytope P) (u : U ∈ 𝓢.counter.small) : ∀ᶠ t : ℚ in 𝓝[>] 0, ∃ Z ∈ U, 𝓜.Above Z (t • points P) := by
  classical
  obtain ⟨δ, q, mem⟩ := 𝓢.exists_tiny u
  filter_upwards [S.near p (one_le_small.and (eventually_sub (𝓢.eventually_tiny S.ruler q)))] with t h
  obtain ⟨e, eq⟩ := ((countable_points p).image (t • ·)).exists_eq_range (p.nonempty.image _)
  rw [Set.image_smul] at eq
  choose a mono using 𝓜.exists_mono
  let Z (c : ℕ) := 1 ⊔ (Finset.range c).sup fun i => single (a (e i))
  have tiny c : ∀ᶠ n in 𝒰, 𝓣.TinySet δ (Z c n : Finset (Op Ω)) := by
    obtain ⟨M, ⟨o, m⟩, above⟩ := h ((Finset.range c).image e) (by simp [eq])
    exact m (Z c) le_sup_left (.sup (.of_le o) (.finsetSup fun i m => above _ (Finset.mem_image_of_mem e m) _ (mono _)))
  obtain ⟨l, big, tiny⟩ := (slow_tendsto.and (slow_of_eventually (l := (𝒰 : Filter I)) (.of_forall tiny))).exists
  refine ⟨fun n => Z (l n) n, mem _ (fun n => (le_sup_left : 1 ≤ Z (l n)) n) tiny, eq ▸ Set.forall_mem_range.2 fun i b m => (𝓜.sub m (mono _)).trans ?_⟩
  exact .of_span ((big.eventually_gt_atTop i).mono fun n lt =>
    finsetSpan_mono ((le_sup_of_le_right (Finset.le_sup (f := fun i => single (a (e i))) (Finset.mem_range.2 lt)) : _ ≤ Z (l n)) n))

theorem eventually_mem {U} (p : IsPolytope P) (u : U ∈ 𝓢.counter.small) : ∀ᶠ t : ℚ in 𝓝[>] 0, ∀ Z, 1 ≤ Z → 𝓜.Below Z (t • points P) → Z ∈ U :=
  (S.exists_above p (eventually_sub u)).mono fun _ ⟨_, m, a⟩ Z o b => m Z o (b.sub a)

theorem tendsto_small {Z : ℕ → I → Finset (Op Ω)} {t : ℕ → ℚ} (lim : Tendsto t atTop (𝓝[>] 0)) (p : IsPolytope P) (o : ∀ m, 1 ≤ Z m)
    (b : ∀ m, 𝓜.Below (Z m) (t m • points P)) : Tendsto Z atTop 𝓢.counter.small :=
  fun _ u => (lim.eventually (S.eventually_mem p u)).mono fun m h => h _ (o m) (b m)

theorem holds_box (h : Fills 𝓜 X A) (p : IsPolytope P) (z : 0 ≤ P) (e : A + points P = (2 : ℚ) • points P) :
    ∀ᶠ l in slow (𝒰 : Filter I), Holds 𝓜 (box φ X l) (points P) := by
  obtain ⟨V, rep, one, fill, apart⟩ : ∃ V : ℕ → I → Finset (Op Ω), (∀ j n, Rep k (φ.along (2 ^ (j + 1))⁻¹ X n) (V j n)) ∧ (∀ j, 1 ≤ V j) ∧
      (∀ j, 𝓜.Fills (V j) (((2 : ℚ) ^ (j + 1))⁻¹ • A)) ∧ Pairwise fun i j => Apt (V i) (V j) := by
    choose V r o f using fun j : ℕ => h (2 ^ (j + 1))⁻¹ (by positivity)
    choose g s _ using fun n => QuaternionForms.exists_separate_copies (fun j => ((↑) : V j n → Op Ω)) ()
    exact ⟨fun j => (g · j) • V j, fun j n => (r j n).copy _, fun j => one_le_copy (o j) _, fun j => (f j).copy _,
      fun i j ne => ⟨fun n => Finset.forall_mem_image.2 fun x a => Finset.forall_mem_image.2 fun y b => ((((s n).pairwise ne).apply ⟨x, a⟩).symm.apply ⟨y, b⟩).symm⟩⟩
  let W a c := ((List.range' a c).map V).prod
  have succ a c : W a (c + 1) = W a c * V (a + c) := by simp [W, List.range'_concat]
  have apt {a c N} (h : ∀ j, a ≤ j → j < a + c → Apt (V j) N) : Apt (W a c) N :=
    List.prod_induction (Apt · N) (fun _ _ => .mul) .one (List.forall_mem_map.2 (by simpa using h))
  have last a c : Apt (W a c) (V (a + c)) := apt fun _ _ l => apart l.ne
  have ones a c : 1 ≤ W a c := List.prod_induction (1 ≤ ·) (fun _ _ h k => h.trans (le_mul_of_one k _)) le_rfl (List.forall_mem_map.2 fun _ _ => one _)
  have reps c n : Rep k (∏ i ∈ .range c, φ.along (2 ^ (i + 1))⁻¹ X n) (W 0 c n) := by
    induction c with
    | zero => simpa [W] using Rep.one
    | succ c ih => rw [succ, Finset.prod_range_succ]; simpa only [zero_add, Pi.mul_apply] using ih.mul (rep _ n) ((last 0 c).1 n)
  have fills a m : ∃ S, 𝓜.Fills (W a m) S ∧ S + ((2 : ℚ) ^ (a + m))⁻¹ • points P = ((2 : ℚ) ^ a)⁻¹ • points P := by
    induction m with
    | zero => exact ⟨0, .one, by simp⟩
    | succ m ih =>
      obtain ⟨S, f, s⟩ := ih
      exact ⟨_, succ a m ▸ f.mul (fill _) (last ..), by rw [← add_assoc a, add_assoc S, ← smul_add, e, smul_smul, pow_succ, mul_inv, inv_mul_cancel_right₀ two_ne_zero, s]⟩
  choose T fills sum using fills
  have zero (t : ℚ) : 0 ∈ t • points P := Set.zero_mem_smul_set (by simpa [mem_points])
  have below a m := (fills a m).1.mono ((Set.subset_add_left _ (zero _)).trans (sum a m).le)
  replace sum m : T 0 m + ((2 : ℚ) ^ m)⁻¹ • points P = points P := by simpa using sum 0 m
  have small : ∀ᶠ l in slow (𝒰 : Filter I), ∀ (m : ℕ) (δ : ℚ), (∀ c, ∀ᶠ n in 𝒰, 𝓣.TinySet δ (W m c n : Finset (Op Ω))) →
      ∀ᶠ n in 𝒰, 𝓣.TinySet δ (W m (l n - m) n : Finset (Op Ω)) :=
    eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun δ => eventually_imp_distrib_left.2 fun h => slow_of_eventually (.of_forall fun c => h (c - m))
  filter_upwards [small, slow_tendsto] with l small big
  have split m : ∀ᶠ n in 𝒰, W 0 (l n) n = W 0 m n * W m (l n - m) n := (big.eventually_ge_atTop m).mono fun n le => by
    rw [← Pi.mul_apply, ← List.prod_append, ← List.map_append]; nth_rw 2 [← zero_add m]; rw [List.range'_append_1, Nat.add_sub_cancel' le]
  refine ⟨fun n => W 0 (l n) n, fun n => reps (l n) n, fun n => ones _ _ n, .of_small (fun ψ mem a mono => .of_small ?_) ?_⟩
  · choose x left y right eq using fun m => (sum m).ge mem
    dsimp only at eq
    choose b mb c using fun m => 𝓜.exists_mono_separatedFamilies_single (y m) fun n => W 0 (l n) n
    refine (S.tendsto_small tendsto_half (Z := fun m => 1 ⊔ single (b m)) p (by simp) fun m =>
      .sup (.of_mono 𝓜.one (zero _)) (.of_mono (mb m) (right m))).frequently (.of_forall fun m => ⟨1, ?_⟩)
    obtain ⟨a', ma, c'⟩ := 𝓜.exists_mono_separatedFamilies_single (x m) (single (b m))
    rw [one_smul, mul_sup']
    have sub : 𝓢.counter.Sub (W 0 m) fun n => W 0 (l n) n := .of_span ((split m).mono fun n e => by rw [e]; exact finsetSpan_mono (le_mul_of_one (ones m _) (W 0 m) n))
    refine ⟨(Apt.one.sup (c m)).symm, (𝓜.sub mono (eq m ▸ 𝓜.mul ma (mb m))).trans ?_⟩
    rw [map_mul]
    exact ((((fills 0 m).2 _ (left m) _ ma).trans sub).mul_right c' (c m).symm).trans (.of_le le_sup_right)
  · refine (𝓢.small_of_tiny (l := atTop) (Z := fun m n => W m (l n - m) n) (.of_forall fun _ n => ones _ _ n) fun δ q => ?_).frequently (.of_forall fun m =>
      ⟨W 0 m, by simpa using below 0 m, ⟨fun n => (apt fun _ _ _ => (apt fun _ _ _ => apart (by omega)).symm).1 n⟩, .of_span ((split m).mono fun _ e => e ▸ le_rfl)⟩)
    obtain ⟨η, q, lt⟩ := exists_pos_rat_lt q
    filter_upwards [tendsto_half.eventually (S.eventually_mem p (𝓢.eventually_tiny S.ruler (Rat.cast_pos.2 q)))] with m h
    exact (small m η fun c => h _ (ones m c) (below m c)).mono fun _ => .mono lt.le

theorem fills_box (h : Fills 𝓜 X A) (p : IsPolytope P) (z : 0 ≤ P) (e : A + points P = (2 : ℚ) • points P) :
    ∀ᶠ l in slow (𝒰 : Filter I), Fills 𝓜 (box φ X l) (points P) := by
  refine eventually_countable_forall.2 fun t => eventually_imp_distrib_left.2 fun q => ?_
  have q' : (0 : ℝ) < t := mod_cast q
  have f : Fills 𝓜 (φ.along t X) (t • A) := fun s r => by rw [φ.along_along r q, smul_smul]; exact h _ (mul_pos r q)
  filter_upwards [S.holds_box f (p.ratCast_smul q.le) (smul_nonneg q'.le z) (by rw [points_smul q, ← smul_add, e, smul_comm])] with l h
  rw [points_smul q] at h
  convert h using 1
  ext1 n
  rw [Flow.along_apply, box, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [← Flow.along_apply, φ.along_along q (by positivity), φ.along_along (by positivity) q, mul_comm]

theorem exists_fills (p : IsPolytope P) (z : 0 ≤ P) : ∃ X, Fills 𝓜 X (points P) :=
  have ⟨_, o, e⟩ := exists_digits p z
  have ⟨_, f⟩ := S.row o
  ⟨_, (S.fills_box f p z e).exists.choose_spec⟩

theorem tendsto_hull (f : Fills 𝓜 X (points P)) (p : IsPolytope P) : Tendsto (fun Λ => 𝓢.hull X Λ / Λ) atTop (𝓝 0) := by
  refine (nhds_basis_Icc_pos _).tendsto_right_iff.2 fun ε e => ?_
  have z : 0 < 2 / ε := by positivity
  obtain ⟨t, h, (q : 0 < t)⟩ := ((S.eventually_mem p ((𝓢.counter.tendsto_small.1 tendsto_id).2 1 _ z _ (half_pos e))).and eventually_mem_nhdsWithin).exists
  have x : Systems k 𝒰 X := let ⟨_, r, o, _⟩ := f 1 one_pos; .of_forall fun n => by simpa using (r n).over (Finset.one_subset.1 (o n))
  obtain ⟨Z, r, o, f⟩ := f t q
  obtain ⟨V, r', o'⟩ := S.ruler.rep
  have few : 𝓢.counter.tail Z (2 / ε) ≤ ε := by
    have a := h Z o f.1 1 .one
    have b := ((𝓢.tail_eq r' o' z).trans (𝓢.ruler z.le)).trans_le (min_le_left ..)
    rw [← le_div_iff₀' z, one_div_div] at b
    simp only [one_smul, one_mul, id] at a
    linarith [𝓢.counter.tail_le_of_le z o']
  have c : 0 < (t : ℝ) ^ 𝓢.D := by positivity
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop c).eventually_ge_atTop (2 / ε)] with Λ l big
  have eq := 𝓢.tail_eq r o (mul_pos c l)
  rw [𝓢.flow x l.le q, mul_assoc, mul_right_inj' c.ne'] at eq
  rw [← eq, mul_div_cancel_left₀ _ l.ne', zero_add]
  obtain ⟨_, κ, b⟩ := 𝓢.counter.exists_reads [Z]
  exact ⟨by linarith [𝓢.counter.tail_nonneg (mul_pos c l) Z], few.trans' <| le_of_tendsto_of_tendsto' (b.tendsto (mul_pos c l)) (b.tendsto z) fun n =>
    Variety.excess_mono (mul_le_mul_of_nonneg_right big (b.pos n).le) subset_rfl subset_rfl⟩

theorem filled : Filled 𝓜 𝓢.D where
  fill {P} p := by
    obtain ⟨ψ, m⟩ := p.nonempty
    obtain ⟨X, f⟩ := S.exists_fills (p.sub_lin ψ) (sub_nonneg.2 m)
    have lim := S.tendsto_hull f (p.sub_lin ψ)
    have key (t : ℕ) (z : 0 < t) : ∃ W, 𝓜.Fills W (points (t • P)) ∧ (∀ n, tail (Op k.lin) 1 (W n) = 1) ∧ ∀ n, Rep k (φ.along t X n) (W n) := by
      obtain ⟨W, r, o, f⟩ := f t (mod_cast z)
      obtain ⟨a, mono⟩ := 𝓜.exists_mono (t • ψ)
      obtain ⟨b, -, e, e'⟩ := 𝓜.inv mono
      have i n : IsUnit (a n) := (Units.mk a b e e').isUnit.apply n
      refine ⟨_, by convert f.mono_mul mono; rw [← points_smul (mod_cast z), ← points_lin, ← points_add (by fun_prop) (by fun_prop)]; congr; ext; simp; ring,
        fun n => ?_, fun n => by simpa [Finset.singleton_mul] using (r n).unit_mul (i n)⟩
      exact (tail_one_eq (Submodule.subset_span (le_mul_of_one o _ n (Finset.mem_singleton_self _))) fun _ _ => (i n).dvd).trans (isUnit_iff_rank.1 (i n))
    obtain ⟨W, f, o, r⟩ := key 1 one_pos
    obtain ⟨W', f', o', r'⟩ := key 2 two_pos
    simp only [one_smul, Nat.cast_one, φ.along_one] at f r
    refine ⟨W, f, ⟨o, lim.congr' ((eventually_gt_atTop 0).mono fun Λ z => by rw [𝓢.stableTail_eq r z, share_eq_one o, one_mul])⟩, W', f', fun Λ z => ?_⟩
    simp only [Smallness.Stable.counter, 𝓢.stableTail_eq r z, 𝓢.stableTail_eq r' (show 0 < 2 ^ 𝓢.D * Λ by positivity), share_eq_one o, share_eq_one o', Nat.cast_ofNat]
    have := 𝓢.flow (systems_of_share r (by simp [share_eq_one o])) z.le two_pos
    rw [Rat.cast_ofNat] at this
    rw [this]; field_simp
  near {R} r := frequently_iff.2 fun u => by
    obtain ⟨m, Z, mem, a⟩ := (tendsto_half.eventually (S.exists_above r u)).exists
    refine ⟨Z, mem, m, fun Q l ψ mem => a ψ ?_⟩
    rw [Set.mem_inv_smul_set_iff₀ (by positivity), mem_points]
    norm_cast; grw [map_nsmul, mem_points.1 mem, l]

end Sized
end FormsAsCovers.Powers.Vol
