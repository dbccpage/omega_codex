import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.SingleVector
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.HammingBalls

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set
open Submodule (span subset_span span_le)

variable {F Q I : Type} [OpField F] [OpField Q] [Consts F Q] (x : F →ₒ Q)

def poly : Subring Q := .closure (range x ∪ range (emb F Q))

theorem x_mem (s) : x s ∈ poly x := Subring.subset_closure (.inl ⟨s, rfl⟩)

theorem y_mem (s) : emb F Q s ∈ poly x := Subring.subset_closure (.inr ⟨s, rfl⟩)

theorem span_le_poly {A : Set Q} (h : A ⊆ poly x) {a} (m : a ∈ span Fᵐᵒᵖ A) : a ∈ poly x :=
  Submodule.span_induction h (zero_mem _) (fun _ _ _ _ => add_mem) (fun _ _ _ k => mul_mem k (y_mem x _)) m

theorem move_mem (J) {a} (m : a ∈ poly x) : move J a ∈ poly x := (Subring.closure_le (t := (poly x).comap (moveHom J (A := Q)))).2
  (by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> simp [← hom_move, x_mem, y_mem]) m

structure Depths where
  ν : ℝ → Q → ℝ
  mono {s r : ℝ} {a : Q} : a ∈ poly x → s ≤ r → ν s a ≤ ν r a
  zero (s : ℝ) : ν s 0 ≤ 0
  copy (s : ℝ) (J : Site ↪ Site) {a : Q} : a ∈ poly x → ν s a ≤ ν s (move J a)
  add (s : ℝ) {a b : Q} : a ∈ poly x → b ∈ poly x → ν s (a + b) ≤ ν s a + ν s b
  left (s : ℝ) {h a : Q} : h ∈ poly x → a ∈ poly x → ν s (h * a) ≤ ν s a
  right (s : ℝ) {a h : Q} : a ∈ poly x → h ∈ poly x → ν s (a * h) ≤ ν s a
  cancel {p : F} {g a : Q} (s r : ℝ) : 0 ≤ r → g ∈ poly x → a ∈ poly x → p * p = p → p ⫫ g → emb F Q p ∣ a → ν s a ≤ ‖p‖ * (1 - ν r g) + ν (s + r) (g * a)

namespace Depths

variable {x} (D : Depths x) {ε δ ω r r' : ℝ} {A A' B B' C : Set Q} {v h : Q}

def IsSlight (γ : ℝ) (N : Set Q) : Prop := N ⊆ poly x ∧ ∀ (J : Site ↪ Site) (p : F), p * p = p → Lies (range J)ᶜ p →
  ∀ u ∈ multiples (poly x) ((move J · * emb F Q p) '' N), D.ν 1 u ≤ γ * ‖p‖

def Low (ω ε : ℝ) (g : Q) : Prop := g ∈ poly x ∧ D.ν (1 - ε) g ≤ ε * |ω|

def Near (ω ε r : ℝ) (A B : Set Q) : Prop := 0 ≤ ε ∧ 0 ≤ r ∧
  ∃ Z : Submodule Fᵐᵒᵖ Q, (∀ g ∈ Z, D.Low ω ε g) ∧ Rk (span Fᵐᵒᵖ A) (span Fᵐᵒᵖ B ⊔ Z) ≤ .ofReal r

variable {D}

theorem low_sup {Y Z : Submodule Fᵐᵒᵖ Q} (p : 0 ≤ ε) (q : 0 ≤ δ) (h : ∀ g ∈ Y, D.Low ω ε g) (k : ∀ g ∈ Z, D.Low ω δ g) : ∀ g ∈ Y ⊔ Z, D.Low ω (ε + δ) g :=
  (Y.forall_mem_sup Z).2 fun a m b n => by
    obtain ⟨⟨m, h⟩, n, k⟩ := And.intro (h a m) (k b n)
    exact ⟨add_mem m n, by grw [D.add _ m n, add_mul, ← h, ← k]; exact add_le_add (D.mono m (by linarith)) (D.mono n (by linarith))⟩

theorem near_of_rank (z : 0 ≤ r) (h : Rk (span Fᵐᵒᵖ A) (span Fᵐᵒᵖ B) ≤ .ofReal r) : D.Near ω 0 r A B := ⟨le_rfl, z, ⊥, by simpa [Low] using D.zero 1, by simpa⟩

namespace Near

theorem mono (l : ε ≤ δ) (k : r ≤ r') : D.Near ω ε r A B → D.Near ω δ r' A B
  | ⟨p, q, Z, a, b⟩ => ⟨p.trans l, q.trans k, Z, fun g m => ⟨(a g m).1, by grw [D.mono (a g m).1 (sub_le_sub_left l 1), (a g m).2, l]⟩, by grw [b, k]⟩

theorem subset (l : A' ⊆ span Fᵐᵒᵖ A) : D.Near ω ε r A B → D.Near ω ε r A' B | ⟨p, q, Z, a, b⟩ => ⟨p, q, Z, a, (Rk.mono_left (span_le.2 l)).trans b⟩

theorem trans : D.Near ω ε r A B → D.Near ω δ r' B C → D.Near ω (ε + δ) (r + r') A C
  | ⟨p, q, Y, a, b⟩, ⟨s, t, Z, c, d⟩ => ⟨add_nonneg p s, add_nonneg q t, _, low_sup p s a c, by
    rw [ENNReal.ofReal_add q t, sup_comm Y, ← sup_assoc]
    exact (Rk.triangle ..).trans (add_le_add b ((Rk.sup_sup ..).trans (by simpa)))⟩

theorem union : D.Near ω ε r A B → D.Near ω δ r' A' B → D.Near ω (ε + δ) (r + r') (A ∪ A') B
  | ⟨p, q, Y, a, b⟩, ⟨s, t, Z, c, d⟩ => ⟨add_nonneg p s, add_nonneg q t, _, low_sup p s a c, by
    grw [ENNReal.ofReal_add q t, Submodule.span_union, Rk.sup_le_add, ← b, ← d]; gcongr <;> simp⟩

theorem left (m : h ∈ poly x) : D.Near ω ε r A ∅ → D.Near ω ε r ((h * ·) '' A) ∅
  | ⟨p, q, Z, a, b⟩ => ⟨p, q, Z.map (lmul F h), fun _ ⟨g, k, e⟩ => e ▸ ⟨mul_mem m (a g k).1, (D.left _ m (a g k).1).trans (a g k).2⟩, by
    simpa [Submodule.map_span] using! (Rk.map_le (lmul F h) ..).trans b⟩

theorem exists_sub (l : r < r') : D.Near ω ε r {h} {v} → ∃ c, D.Near ω ε r' {h - v * emb F Q c} ∅
  | ⟨p, q, Z, a, b⟩ => by
    obtain ⟨e, n, m⟩ := exists_of_Rk_lt (b.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (q.trans_lt l)).2 l))
    obtain ⟨_, m, g, k, eq⟩ := Submodule.mem_sup.1 m
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
    obtain ⟨w, reg⟩ := OpField.regular e
    refine ⟨c.unop, p, q.trans l.le, Z, a, (Rk_span_le_norm (a := w * e) (Submodule.mem_sup_right ?_)).trans (by grw [rank_quasi_mul reg, n])⟩
    rw [show h - v * emb F Q c.unop = g + h * emb F Q e by rw [eq_sub_of_add_eq' eq]; simp; abel]
    convert Z.sub_mem k (Z.smul_mem (.op (w * e)) k) using 1
    simp only [smul_eq, MulOpposite.unop_op, add_mul, mul_assoc h, ← map_mul, ← mul_assoc e, reg]; abel

theorem source {π w : F} (h : D.Near ω ε r {v * emb F Q w} ∅) (e : v * emb F Q π = v) (k : π * w = w) : D.Near ω ε (‖π‖ - ‖w‖ + r) {v} ∅ := by
  obtain ⟨u, z, -⟩ := exists_coker w
  refine ((near_of_rank (norm_nonneg _) (Rk_span_le_norm (a := (1 - w * u) * π) (Submodule.mem_span_singleton.2 ⟨.op (u * π), ?_⟩))).trans h).mono (by simp) ?_
  · simp [sub_mul, mul_sub, e, mul_assoc]
  · have := rank_frobenius (1 - w * u) π w
    rw [mul_assoc _ π, k, z, norm_zero] at this; linarith

end Near

variable (D) in
structure Generator (U : Ultrafilter I) where
  (p π : I → F)
  v : I → Q
  ρ : ℝ
  pos : 0 < ρ
  mem (i) : v i ∈ poly x
  idem (i) : p i * p i = p i ∧ π i * π i = π i
  left (i) : emb F Q (p i) * v i = v i
  right (i) : v i * emb F Q (π i) = v i
  le : ∀ δ > 0, ∀ᶠ i in U, ‖π i‖ ≤ ρ + δ
  ge : ∀ δ > 0, ∃ ε > 0, ∀ᶠ i in U, ¬D.Near ‖p i‖ ε (ρ - δ) {v i} ∅
  keeps (s : F) : ∀ ε > 0, ∀ᶠ i in U, D.Near ‖p i‖ ε ε {x (ev s) * v i} {v i}

theorem exists_cyclic (f : A.Finite) (h : D.Near ω ε r A ∅) (l : r < r') (one : r ≤ 1) :
    ∃ v ∈ span Fᵐᵒᵖ A, ∃ π : F, π * π = π ∧ v * emb F Q π = v ∧ ‖π‖ ≤ r' ∧ D.Near ω ε 0 A {v} := by
  obtain ⟨p, q, Z, a, b⟩ := h
  rw [Submodule.span_empty, bot_sup_eq] at b
  obtain ⟨v, m, all⟩ := exists_generators (n := 1) (Submodule.fg_span f) one_pos (b.trans (by simpa))
  obtain ⟨e, n, k⟩ := exists_of_Rk_lt (((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 (m 0))).trans b).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (q.trans_lt l)).2 l))
  obtain ⟨w, reg⟩ := OpField.regular e
  have idem : w * e * (w * e) = w * e := by rw [mul_assoc, ← mul_assoc e, reg]
  refine ⟨v 0 * emb F Q (w * e), Submodule.smul_mem _ (.op _) (m 0), _, idem, by rw [mul_assoc, ← map_mul, idem], by grw [rank_quasi_mul reg, n], p, le_rfl, Z, a,
    (Rk.anti_right (sup_le (span_le.2 (range_subset_iff.2 (Fin.forall_fin_one.2 ?_))) le_sup_right)).trans (all.trans_le bot_le)⟩
  refine Submodule.mem_sup.2 ⟨_, subset_span rfl, _, Z.smul_mem (.op (1 - w * e)) k, ?_⟩
  simp only [smul_eq, MulOpposite.unop_op, map_sub, map_one, mul_one_sub, sub_mul, mul_assoc (v 0), ← map_mul, ← mul_assoc e, reg]; abel

theorem Near.cancel (h : D.Near ω ε r (A ∪ B) ∅) (k : ¬D.Near ω ε r' A ∅) : D.Near ω ε (r - r') B A := by
  obtain ⟨p, q, Z, a, b⟩ := h
  rw [Submodule.span_empty, bot_sup_eq, Submodule.span_union, Rk.sup_left] at b
  obtain ⟨f, g⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b)
  rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) q, ENNReal.toReal_add f g] at b
  have : r' < (Rk (span Fᵐᵒᵖ A) Z).toReal := lt_of_not_ge fun l => k (Near.mono le_rfl l ⟨p, by simp, Z, a, by simp [f]⟩)
  exact Near.mono (r := (Rk (span Fᵐᵒᵖ B) (span Fᵐᵒᵖ A ⊔ Z)).toReal) le_rfl (by linarith) ⟨p, by simp, Z, a, by simp [g]⟩

theorem nonempty_generator {p : ℕ → F} {z : ℕ → Q} (idem : ∀ m, p m * p m = p m) (mem : ∀ m, z m ∈ poly x) (left : ∀ m, emb F Q (p m) ∣ z m)
    (fin : ∀ S : Finset F, ∀ ε > 0, ∀ᶠ m in late, D.Near ‖p m‖ ε 1 (tens (x '' S) {z m}) ∅) {c} (c0 : 0 < c)
    (big : ∀ m, ¬D.Near ‖p m‖ c c {od (z m)} ∅) : Nonempty (D.Generator iteratedPairUltrafilter) := by
  classical
  let 𝓡 := {r | ∀ S : Finset F, ∀ ε > 0, ∀ᶠ m in late, D.Near ‖p m‖ ε r (tens (x '' S) {z m}) ∅}
  have bound : c ∈ lowerBounds 𝓡 := fun r h => le_of_not_ge fun l => let ⟨m, h⟩ := (h {1} c c0).exists
    big m (by simpa [tens] using h.mono le_rfl l)
  have up {δ : ℝ} (q : 0 < δ) : ∃ r ∈ 𝓡, r < sInf 𝓡 + δ ∧ r ≤ 1 := by
    obtain ⟨r, m, l⟩ := Real.lt_sInf_add_pos (s := 𝓡) ⟨1, fin⟩ q
    exact (le_total r 1).elim (⟨r, m, l, ·⟩) (⟨1, fin, ·.trans_lt l, le_rfl⟩)
  have down (j : ℕ) : ∃ S : Finset F, ∃ ε > 0, ∀ᶠ m in late, ¬D.Near ‖p m‖ ε (sInf 𝓡 - 1 / (j + 1)) (tens (x '' S) {z m}) ∅ := by
    simpa only [𝓡, mem_setOf, not_forall, ← Ultrafilter.eventually_not, exists_prop] using
      notMem_of_lt_csInf (sub_lt_self (sInf 𝓡) (Nat.one_div_pos_of_nat (n := j))) ⟨c, bound⟩
  choose S e e0 down using down
  let T (k : ℕ) := (Finset.range k).sup S
  have (q : ℕ × ℕ) : ∃ v ∈ span Fᵐᵒᵖ (tens (x '' T q.1) {z q.2}), ∃ π : F, π * π = π ∧ v * emb F Q π = v ∧
      ((∃ r, D.Near ‖p q.2‖ (1 / (q.1 + 1)) r (tens (x '' T q.1) {z q.2}) ∅ ∧ r < sInf 𝓡 + 1 / (q.1 + 1) ∧ r ≤ 1) →
        ‖π‖ ≤ sInf 𝓡 + 1 / (q.1 + 1) ∧ D.Near ‖p q.2‖ (1 / (q.1 + 1)) 0 (tens (x '' T q.1) {z q.2}) {v}) := by
    refine Classical.byCases (fun h => ?_) fun h => ⟨0, zero_mem _, 0, by simp, by simp, (absurd · h)⟩
    obtain ⟨r, h, l, o⟩ := h
    obtain ⟨v, m, π, a, b, h⟩ := exists_cyclic (finite_tens (toFinite _) (toFinite _)) h l o
    exact ⟨v, m, π, a, b, fun _ => h⟩
  choose v m π id right good using this
  replace good {δ : ℝ} (q : 0 < δ) (j) : ∀ᶠ q : ℕ × ℕ in iteratedPairUltrafilter, S j ⊆ T q.1 ∧ ‖π q‖ ≤ sInf 𝓡 + δ ∧ D.Near ‖p q.2‖ δ 0 (tens (x '' T q.1) {z q.2}) {v q} :=
    eventually_pair_iff_eventually_eventually.2 <| Eventually.mono (Nat.hyperfilter_le_atTop ((eventually_gt_atTop j).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q)))
      fun k l => let ⟨r, h, o⟩ := up (Nat.one_div_pos_of_nat (n := k)); (h (T k) _ (Nat.one_div_pos_of_nat (n := k))).mono fun i h =>
        ⟨Finset.le_sup (Finset.mem_range.2 l.1), (good (k, i) ⟨r, h, o⟩).imp (·.trans (add_le_add le_rfl l.2)) (·.mono l.2 le_rfl)⟩
  have ge (δ : ℝ) (q : 0 < δ) : ∃ ε > 0, ∀ᶠ q : ℕ × ℕ in iteratedPairUltrafilter, ¬D.Near ‖p q.2‖ ε (sInf 𝓡 - δ) {v q} ∅ := by
    obtain ⟨j, l⟩ := exists_nat_one_div_lt q
    refine ⟨_, half_pos (e0 j), ((good (half_pos (e0 j)) j).and (tendsto_snd_pairFilter.eventually (down j))).mono fun q h k => h.2 ?_⟩
    exact ((h.1.2.2.trans k).mono (by simp) (by linarith)).subset ((tens_mono (image_mono h.1.1) le_rfl).trans subset_span)
  refine ⟨(od <| p ·.2), π, v, sInf 𝓡, c0.trans_le (le_csInf ⟨1, fin⟩ bound), fun q => span_le_poly x (tens_subset.2 ?_) (m q),
    fun q => ⟨by rw [← map_mul, idem], id q⟩, fun q => ?_, right, fun δ q => (good q 0).mono fun _ h => h.2.1, by simpa only [norm_hom] using ge, fun s ε q => ?_⟩
  · rintro _ ⟨s, -, rfl⟩ _ rfl; exact mul_mem (move_mem x _ (x_mem x s)) (move_mem x _ (mem _))
  · obtain ⟨w, e⟩ := (map_dvd od (left q.2)).trans (Blur.ModuleRanks.Models.dvd_of_span (m q))
    rw [e, ← mul_assoc, show emb F Q (od _) = od _ from hom_move .., ← map_mul, ← map_mul, idem]
  obtain ⟨⟨η, η0, ge⟩, r, h, l, -⟩ := And.intro (ge _ (half_pos q)) (up (half_pos q))
  have pos := lt_min η0 q
  have all : ∀ᶠ q : ℕ × ℕ in iteratedPairUltrafilter, D.Near ‖p q.2‖ (min η ε) r (tens (x '' ↑(T q.1 ∪ (T q.1).image (s * ·))) {z q.2}) ∅ :=
    eventually_pair_iff_eventually_eventually.2 (.of_forall fun k => h (T k ∪ (T k).image (s * ·)) _ pos)
  filter_upwards [ge, all] with i ge h
  rw [norm_hom, show x (ev s) = ev (x s) from hom_move ..]
  refine ((h.subset (union_subset (singleton_subset_iff.2 ?_) (singleton_subset_iff.2 ?_))).cancel fun k => ge (k.mono (min_le_left ..) le_rfl)).mono
    (min_le_right ..) (by linarith)
  · exact Submodule.span_mono (tens_mono (image_mono (by simp)) le_rfl) (m i)
  · exact left_mem_tens (m i) (forall_mem_image.2 fun t j => ⟨s * t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j), map_mul ..⟩)

end Depths
end FormsAsCovers.Summit.Diagonal.True
