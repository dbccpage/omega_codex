import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.ProductAgreement

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Seeds FormsAsCovers.Summit.Diagonal.Pairing FormsAsCovers.Summit.Far.Line Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal

variable {P P' K Ψ α ι : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ]
  [Fintype α] [DecidableEq α] [Fintype ι] {list : Option α → Terms X X'} {H : (Summit.convex P).Convex} {g : Deg H} {U : P' → ℝ} {A : P → ℝ} {θ : ℝ}

theorem isLarge_majorant : IsLarge (majorant : P → ℝ) := ⟨1, one_pos, (one_smul ..).ge⟩

theorem majorant_mono {a b : ℝ} (l : a ≤ b) : a • (majorant : P → ℝ) ≤ b • majorant := smul_le_smul_of_nonneg_right l isLarge_majorant.nonneg

namespace Script
variable {S : Pairing X'} {f : Lined ι X X'} {Λ : Degrees K Ψ} {δ : f.link.Lowering S Λ} (s : Script list δ n g U)

def flat : Subring Ψ := .closure ({x | ∃ u v, ∃ y ∈ secs X (s.D v - s.D u), ∑ r, s.b.act (u, r) (v, r) y = x} ∪ .range (ev <| emb K Ψ ·))

theorem flat_le : s.flat ≤ s.b.frame.ring := Subring.closure_le.2 <| by
  rintro _ (⟨_, _, _, m, rfl⟩ | ⟨a, rfl⟩); exacts [sum_mem fun r _ => s.b.frame.mem (s.mem_cross m r), s.b.frame.const a]

def IsTied (κ : X.k →ₒ K) (θ : ℝ) : Prop := ∀ ⦃e⦄, .inr (.inr e) ∈ usedBy list → ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃𝒱 : I → _⦄ ⦃W : ∀ i, Words.Ops (WildSymbols X X' α ⊕ OwnSymbol X ⊕ Shared X) (𝒱 i)⦄ ⦃m ρ⦄,
  Far.Cross.Generic s.flat l m W ρ → (∀ i e, (W i).op (.inr e) = ρ i (s.letter e)) → (∀ i c, Lies s.Q c → (W i).op (.inl (.inr c)) = ρ i (ev (emb K Ψ (κ c)))) →
    ∃ n : Words.LetterIndexData _ _ _, n.s = e ∧ n.o = none ∧ ∀ᶠ i in l, n.Holds (W i) (θ * m i)

variable (A) in
structure Fits : Prop where
  nonneg : 0 ≤ s.a
  offset (i : Fin 6) : ∃ x ≥ (0 : ℝ), s.D i = A + x • majorant ∧ (i = 0 → x ≤ 1)
  full (v : Fin 6 × Fin (4 * n + 1)) : f.IsFull S (twists n s.D g v + 0)
  high : ∃ x ≥ 0, s.a • U ≤ f.up (s.D 1) x

def Finds {E : Diagonal.Base X'} {c} (𝓢 : S.Scene (B := E) c) (p : S.Rule) (Y Z : Submodule 𝓢.R 𝓢.N) (e : ℝ≥0∞) : Prop := ∀ r, ∀ τ : X.self.Cˣ,
  (∀ x ∈ entries s.q ∪ entries p, SemiconjBy (cst S f.link τ) (moveHom s.b.J x) x) → letI F := s.b.formula 𝓢 s.q s.lists (1, r) (0, r) (2, r); letI W := s.b.pull 𝓢 τ (0, r) (kernel 𝓢 p)
    F (s.b.rows 𝓢 Z) ≤ W ∧ 𝓢.G (s.b.rows 𝓢 Y ⊓ W) (F Z) ≤ .ofReal (s.b.n * ‖s.b.e‖) * e

end Script

def HasScripts {S : Pairing X'} {Λ : Degrees K Ψ} (f : Lined ι X X') (low : f.link.Lowering S Λ) (C : S.Contacts) (E : Diagonal.Base X') (const : X.k →ₒ K) (n : ℕ) (g : Deg H)
    (A : P → ℝ) (U : P' → ℝ) : Prop := ∃ κ > (0 : ℝ), ∀ θ > 0, ∃ ζ > 0, ∀ ν > 0, ∃ e > (0 : ℝ), ∃ M ≠ ∞, ∀ᶠ t : ℝ in atTop,
  ∀ ⦃c⦄ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene (B := E) c⦄ ⦃Z⦄, IsRows (𝓢 := 𝓢) U l Z → (∀ i, Contracts (𝓢 i)) → ∀ ε > 0, ∀ ⦃O : Set Site⦄, O.Countable → ∃ T ⊆ .range odd \ O, T.Countable ∧
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (list : Option α → Terms X X') (a : ℝ), ∃ μ > (0 : ℝ), ∀ δ > 0, ∃ s : Script list low n (t • g) U,
      (s.a = a ∧ μ ≤ s.b.n * ‖s.b.e‖ ∧ ∀ v, μ ≤ ‖s.b.act v v 1‖) ∧ s.Fits (t • A) ∧ s.IsTied const δ ∧ s.q.RuleLiesOnSites T ∧ C.Slight ν s.q.B ∧ ∀ᶠ i in l, ∀ r : S.Rule, r.RuleLiesOnSites Tᶜ → C.Slight ζ r.B →
        s.Finds (𝓢 i) (r * s.q) (Z 0 i) (Z s.a i) (θ * (𝓢 i).G (Z (κ * t) i) ⊥ + M * (𝓢 i).G (Z (κ * t + e) i) (Z (κ * t) i) + ε)

theorem norm_twist {I V : Type} [Fintype I] [Fintype V] {e : I × V → Ψ} (one : ∑ p, e p = 1) (le : ∑ p, ‖e p‖ ≤ 1) (i) : ‖∑ r, e (i, r)‖ = ∑ r, ‖e (i, r)‖ := by
  rw [Fintype.sum_prod_type] at one le
  have each i (_ : i ∈ Finset.univ) := norm_sum_le .univ fun r => e (i, r)
  exact (Finset.sum_eq_sum_iff_of_le each).1 ((Finset.sum_le_sum each).antisymm (le.trans (le_of_eq_of_le (by simp [one]) (norm_sum_le ..)))) i (Finset.mem_univ _)

variable {B₀ : Fibration X} {B : Fibration X'} (f : Along ι B₀ B) (Z₀ : B₀.Seed) (Sq : B.Square) {C : ((f.seed Z₀).pairing Sq).Contacts} (Θ : Thaws C)
  {Λ : Degrees K Ψ} (low : f.link.Lowering ((f.seed Z₀).pairing Sq) Λ) {const : X.k →ₒ K} (plain : ∀ c, ((f.seed Z₀).pairing Sq).ι (f.link.fn (ground X c)) = low.j (emb K Ψ (const c)))

include plain in
theorem Script.isTrue (s : Script list low n g U) : s.IsTrue const := ⟨s.b.lies, fun c _ =>
  have e : ground X c = emb X.self.C X.self.Fn (mk₂ fun _ => c) := (twice_mk (emb X.k X.F) fun _ => c).symm
  ((s.b.act_base (low.smul_basis s.b (y := ground X c) (e ▸ low.agree _) (plain c))).2 (one_mem_secs_of_nonneg (sub_self _).ge)).symm.trans (congrArg _ (mul_one _))⟩

include Θ

set_option maxHeartbeats 1600000 in
include plain in
theorem exists_tied {q Z T} (shape : IsShape f.link ((f.seed Z₀).pairing Sq) q list Z T) (cv : IsConvex A ∧ IsConvex g.1 ∧ IsConvex U) (A0 : 0 ≤ A) (large : IsLarge U)
    (thick : Rk ((f.link.under ((f.seed Z₀).pairing Sq)).gen A) ⊥ ≠ 0) {p : Index → Prop} (late : ∀ᶠ j in tripleUltrafilter, p j) (a₀ : ℝ) :
    ∃ a ≥ a₀, ∃ μ > (0 : ℝ), ∀ θ > 0, ∃ s : Script list low n g U, p s.j ∧ s.q = q s.j ∧ (s.a = a ∧ μ ≤ s.b.n * ‖s.b.e‖) ∧ s.Fits A ∧ s.IsTied const θ := by
  classical
  let I := (o : Option α) × {p // p ∈ list o}
  have mem (i : I) := shape.mem i.1 _ i.2.2
  choose G convex ties using fun i => exists_tie_sectionsOnSites (mem i).1 shape.large.1 fun c => shape.large.2 (c.mono fun _ => And.right)
  obtain ⟨a, le, a0, bound⟩ := ((eventually_ge_atTop a₀).and ((eventually_ge_atTop 0).and (eventually_all.2 fun i : I =>
    show ∀ᶠ a : ℝ in atTop, G i ≤ a • majorant ∧ ∀ j, i.2.1.1 j ∈ secs X (a • majorant) ∧ i.2.1.2 j ∈ secs X' (a • U) by
      obtain ⟨⟨⟨_, c, x⟩, -⟩, ⟨_, k, y⟩, -⟩ := mem i
      filter_upwards [isLarge_majorant.eventually_le (convex i), isLarge_majorant.eventually_le c, large.eventually_le k] with a u v w
        using ⟨u, fun j => ⟨sections_mono₂ v (x j), sections_mono₂ w (y j)⟩⟩))).exists
  obtain ⟨b, ab, high⟩ := ((eventually_ge_atTop a).and (isLarge_majorant.eventually_le (Divisors.smul_mem a0 cv.2.2))).exists
  have b0 := a0.trans ab
  have μ := ENNReal.toReal_pos thick (low.finite cv.1)
  have row {x : ℝ} (p : 0 ≤ x) (r : ℕ) : IsConvex (A + x • majorant + r • g.1) :=
    Divisors.add_mem (Divisors.add_mem cv.1 (Divisors.smul_mem p Divisors.majorant_mem)) (nsmul_mem (S := (Summit.convex P).Convex) cv.2.1 _)
  refine ⟨a, le, (∑ v : Fin 6 × Fin (4 * n + 1), (Rk ((f.link.under ((f.seed Z₀).pairing Sq)).gen (A + ((v.1.1 % 3 : ℕ) * b + 1) • majorant + v.2.1 • g.1)) ⊥).toReal + 1)⁻¹,
    inv_pos.2 (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) one_pos), fun θ pos => ?_⟩
  obtain ⟨σ, lt, full, near⟩ := exists_offsets f.toLined (f.agree Z₀ Sq) low Θ ((f.seed Z₀).isFree Sq)
    (fun v : Fin 6 × Fin (4 * n + 1) => row (mul_nonneg (v.1.1 % 3).cast_nonneg b0) v.2) (div_pos (mul_pos (div_pos pos three_pos) μ) (Nat.cast_pos.2 (4 * n).succ_pos))
  obtain ⟨κ, κ0, narrow⟩ : ∃ κ > (0 : ℝ), κ • X.first ≤ (σ true - σ false) • majorant := by
    obtain ⟨c, p, l⟩ := ((eventually_gt_atTop 0).and (isLarge_majorant.eventually_le X.isConvex_first)).exists
    have k := div_pos (sub_pos.2 lt) p
    exact ⟨_, k, (smul_le_smul_of_nonneg_left l k.le).trans_eq (by rw [smul_smul, div_mul_cancel₀ _ p.ne'])⟩
  obtain ⟨j, good, tie⟩ := (late.and (eventually_all.2 fun i => ties i κ κ0 _ (half_pos pos))).exists
  choose Q sub few names using fun i => exists_letterIndexData.{0} (Y := .range odd \ Z) (tie i).some (((mem i).2.2 j).1.mono (Set.subset_sdiff_union ..)) shape.large.2
  let x (k : Fin 6) := (k.1 % 3 : ℕ) * b + σ (k.1 < 3)
  have x0 k : 0 ≤ x k := add_nonneg (by positivity) (full _).1.1
  have eq (v : Fin 6 × Fin (4 * n + 1)) : twists n (A + x · • majorant) g v + 0 = A + ((v.1.1 % 3 : ℕ) * b) • majorant + v.2.1 • g.1 + σ (v.1.1 < 3) • majorant := by
    simp only [twists, x]; module
  have diff u v : A + x v • majorant - (A + x u • majorant) = (x v - x u) • majorant := by module
  have all (v : Fin 6 × Fin (4 * n + 1)) : IsConvex (twists n (A + x · • majorant) g v + 0) := by rw [add_zero]; exact row (x0 _) _
  have total : (Rk ((f.link.under ((f.seed Z₀).pairing Sq)).gen A) ⊥).toReal ≤ ∑ v, (low.lattices all).rank v :=
    le_trans (b := (low.lattices all).rank (0, 0))
      (by rw [Descent.rank_lattices]; exact ENNReal.toReal_mono (low.finite (all _)) (Rk.mono_left (gen_mono (by simpa [twists] using majorant_mono (x0 0)))))
      (Finset.single_le_sum (f := (low.lattices all).rank) (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (0, 0)))
  obtain ⟨basis⟩ := Lattices.nonempty_basis _ (μ.trans_le total)
  have gap (t : Fin 6) (l : t ≤ 1) : b ≤ x 2 - x t ∧ x t - x (t + 3) = σ true - σ false := by rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [x] <;> linarith
  let s : Script list low n g U := ⟨j, q j, a, _, all, basis, Z, T ∪ ⋃ i, Q i, shape.countable.union (Set.countable_iUnion few),
    shape.subset.imp_right (Set.union_subset · (Set.iUnion_subset sub)), shape.eq j,
    fun o p m => ⟨⟨((bound ⟨o, p, m⟩).2 j).1, ((mem ⟨o, p, m⟩).2.2 j).1⟩, ((bound ⟨o, p, m⟩).2 j).2, ((mem ⟨o, p, m⟩).2.2 j).2.mono Set.subset_union_left⟩,
    fun t l => (majorant_mono (ab.trans (gap t l).1)).trans (diff ..).ge⟩
  refine ⟨s, good, rfl, ⟨rfl, (inv_anti₀ (μ.trans_le total) (le_add_of_le_of_nonneg (Finset.sum_le_sum fun v _ => ?_) zero_le_one)).trans basis.rank.ge⟩,
    ⟨a0, fun i => ⟨_, x0 i, rfl, fun e => by simpa [e, x] using (full true).1.2⟩, fun v => (congrArg _ (eq v)).mpr ((full _).2 v), b, b0, high.trans ?_⟩, ?_⟩
  · rw [Descent.rank_lattices, add_zero]
    exact ENNReal.toReal_mono (low.finite (row (add_nonneg (mul_nonneg (v.1.1 % 3).cast_nonneg b0) zero_le_one) _))
      (Rk.mono_left (gen_mono (add_le_add (add_le_add le_rfl (majorant_mono (add_le_add le_rfl (full _).1.2))) le_rfl)))
  · refine le_trans (fun p => ?_) (f.up_mono (le_add_of_nonneg_of_le A0 (majorant_mono (a := b) (b := x 1) (by simpa [x] using (full true).1.1))) le_rfl)
    simp [Lined.up, f.major p, mul_add]
  intro e used J l 𝒱 W m ρ generic letters consts
  obtain ⟨t, first, o, p, k, rfl⟩ := used e rfl
  have rank : ∑ v, ‖basis.frame.act v v 1‖ ≤ 1 := (Finset.sum_congr rfl fun v _ => basis.norm_one v).trans_le (by rw [← Finset.sum_div]; exact div_self_le_one _)
  let real := Degrees.Frame.cross (D := s.D) (t := fun r : Fin (4 * n + 1) => r.1 • g.1) basis.frame rank fun p q s m => ⟨basis.le_norm (v := p) (w := q) m,
    basis.norm_le_of_mem_graph (u := p) (v := p) (w := q) (a := 0) (y := s) (Submodule.subset_span ⟨0, zero_mem _, s, m, by simp, Prod.ext (map_zero _) rfl⟩)⟩
  have act u v y : real.act u v y = ∑ r, basis.act (u, r) (v, r) y := AddMonoidHom.finsetSum_apply ..
  obtain ⟨c, act⟩ : ∃ c : Far.Cross X s.D s.flat, ∀ u v y, c.act u v y = ∑ r, basis.act (u, r) (v, r) y :=
    ⟨{ real with mem m := Subring.subset_closure (.inl ⟨_, _, _, m, (act ..).symm⟩) }, act⟩
  have cross {Y u v y} (m : y ∈ sectionsOnSites X Y (s.D v - s.D u)) : (s.cross Y u v y).1 = c.act u v y := by rw [Script.cross, dite_eq_left m, act]
  have thin : κ • X.first ≤ s.D t - s.D (t + 3) := narrow.trans ((diff ..).trans (congrArg (· • _) (gap t first).2)).ge
  have on : p.1 j ∈ sectionsOnSites X (.range odd) (s.D 2 - s.D t) := (s.mem o p k).1.imp_left (sections_mono₂ (s.gap t first) ·)
  refine names ⟨o, p, k⟩ c (u := t + 3) none _ generic on.1 (sub_nonneg.1 ((smul_nonneg κ0.le X.first_nonneg).trans thin)) thin
    ((add_le_add ((bound _).1.trans (s.gap t first)) thin).trans_eq (sub_add_sub_cancel ..)) ?_ (letters · _) (fun i => (letters i _).trans (congrArg _ (cross on)))
    (fun u v y m => ⟨some (u, v, y), fun i => (letters i _).trans (congrArg _ (cross m))⟩)
    (fun u v y m => ⟨(u, v, fun _ => y), fun i => (letters i _).trans (congrArg _ (cross ⟨m.1, m.2.mono (Set.union_subset Set.sdiff_subset shape.subset.1)⟩))⟩)
    fun y m => ⟨.inr y, _, Subring.subset_closure (.inr ⟨const y, rfl⟩), by rw [act, act, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (s.isTrue f Z₀ Sq low plain).const y _,
      fun i => consts i y (m.mono (Set.subset_union_of_subset_right (Set.subset_iUnion Q _) _))⟩
  have norm := norm_twist basis.frame.sum_one rank
  simp only [show ∀ v, ‖basis.frame.act v v 1‖ = _ from basis.norm_one, Descent.rank_lattices, ← Finset.sum_div] at norm total
  refine lt_of_le_of_lt (add_le_add (b := θ / 3) ?_ le_rfl) (by linarith only [pos])
  rw [act, act]; erw [norm, norm]
  rw [← sub_div, div_le_iff₀ (μ.trans_le total), ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_card_nsmul _ _ _ fun r _ => le_trans ?_ (sub_le_iff_le_add'.2 (near (t, r)).le)).trans
    (by rw [Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]; gcongr)
  obtain ⟨h₁, h₂, h₃⟩ := (by decide : ∀ t : Fin 6, t ≤ 1 → (t + 3).1 % 3 = t.1 % 3 ∧ t.1 < 3 ∧ ¬(t + 3).1 < 3) t first
  rw [eq, eq]; simp only [h₁, h₂, h₃, decide_true, decide_false]; exact le_rfl

omit [Serves K Ψ] in
include low in
theorem eventually_thick (large : IsLarge A) : ∀ᶠ t : ℝ in atTop, Rk ((f.link.under ((f.seed Z₀).pairing Sq)).gen (t • A)) ⊥ ≠ 0 := by
  obtain ⟨ε, pos, r, thick⟩ := C.thick
  have le := thick ⟨1, 1, ∅, Set.finite_empty, 0, convex_zero, one_mem_secs_of_nonneg le_rfl, one_mem_secs_of_nonneg le_rfl, Set.empty_subset _⟩ (C.mono pos.le le_rfl C.empty)
  filter_upwards [large.eventually_le (Divisors.add_mem (convex_first (X := X) (abs_nonneg r)) (convex_first (X := X) zero_le_one))] with t l
  refine ((ENNReal.ofReal_pos.2 pos).trans_le (le.trans ((Rk.anti_right bot_le).trans (le_trans (Rk.mono_left (gen_mono ((first_mono X' (le_abs_self r)).trans fun p => ?_)))
    ((f.Rk_gen_le (f.agree Z₀ Sq) low Θ ((f.seed Z₀).isFree Sq) (convex_first X (abs_nonneg r)) (abs_nonneg r) one_pos).trans (Rk.mono_left (gen_mono l))))))).ne'
  simp [Lined.up, f.first p, mul_add]

variable (n) in
set_option maxHeartbeats 800000 in
include plain in
theorem hasScripts_of_eventuallyExchanges (E : Diagonal.Base X') (cv : IsConvex A ∧ IsConvex g.1 ∧ IsConvex U) (g0 : 0 ≤ g.1) (big : IsLarge A) (large : IsLarge U) (halves : C.EventuallyExchanges X'.first 4⁻¹)
    (far : C.EventuallyExchanges majorant 1) : HasScripts f.toLined low C E const n g A U := by
  classical
  obtain ⟨κ, κ0, main⟩ := f.exists_words_seq (E := E) (f.agree Z₀ Sq) low Θ ((f.seed Z₀).isFree Sq) cv.2.2 large halves far
  obtain ⟨b, b0, wide⟩ := ((eventually_gt_atTop 0).and (isLarge_majorant.eventually_le
    (Divisors.add_mem (Divisors.add_mem cv.1 Divisors.majorant_mem) (nsmul_mem (S := (Summit.convex P).Convex) cv.2.1 (4 * n))))).exists
  refine ⟨_, mul_pos κ0 b0, fun θ p => (main θ p).imp fun ζ => .imp_right fun h ν p => (h ν p).imp fun e => .imp_right <| .imp fun M => .imp_right fun h => ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop b0).eventually h, eventually_ge_atTop 1, eventually_thick f Z₀ Sq Θ low big] with t h t1 thick c I l 𝓢 Z rows contracts ε p O count
  obtain ⟨T, q, shaped, sub, a₀, late⟩ := h rows contracts ε p count
  obtain ⟨α, _, list, _, _, shape⟩ := exists_shape f.toLined (f.agree Z₀ Sq) shaped (sub.trans Set.sdiff_subset)
  have fin := Fintype.ofFinite α; have t0 := zero_le_one.trans t1
  obtain ⟨a, le, μ, μ0, all⟩ := exists_tied (n := n) (g := t • g) f Z₀ Sq Θ low plain shape ⟨Divisors.smul_mem t0 cv.1, Divisors.smul_mem t0 cv.2.1, cv.2.2⟩
    (smul_nonneg t0 big.nonneg) large thick late a₀
  refine ⟨T, sub, shaped.1, α, fin, inferInstance, list, a, _, lt_min μ0 (mul_pos (ENNReal.toReal_pos thick (low.finite (Divisors.smul_mem t0 cv.1))) μ0), fun δ p => ?_⟩
  obtain ⟨s, good, same, bounds, fits, tied⟩ := all δ p
  rw [← same] at good
  refine ⟨s, ⟨bounds.1, inf_le_left.trans bounds.2, fun v => inf_le_right.trans (le_of_le_of_eq ?_ (s.b.norm_one v).symm)⟩, fits, tied,
    same ▸ shaped.2.1 _, good.1, ?_⟩
  · obtain ⟨x, x0, eq, -⟩ := fits.offset v.1
    have share := bounds.2.trans s.b.rank.le
    simp only [Descent.rank_lattices] at share ⊢
    refine mul_le_mul (ENNReal.toReal_mono (low.finite (s.convex v)) (Rk.mono_left (gen_mono ?_))) share μ0.le ENNReal.toReal_nonneg
    rw [add_zero, twists, eq]; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (smul_nonneg x0 isLarge_majorant.nonneg)) (nsmul_nonneg (smul_nonneg t0 g0) _)
  have each r := good.2 _ (le.trans bounds.1.ge) s.lists (by rw [entries, s.eq.1, s.eq.2]; exact Set.forall_mem_insert.2 ⟨s.total_lists none, Set.forall_mem_range.2 fun _ => s.total_lists _⟩)
    (fun _ _ => List.forall_mem_map.2 fun p m => (s.mem _ p m).1.1) s.b (1, r) (0, r) (2, r) fits.full
    (fits.high.imp fun _ => .imp_right (·.trans (f.up_mono (by rw [add_zero]; exact le_add_of_nonneg_right (nsmul_nonneg (smul_nonneg t0 g0) _)) le_rfl)))
    (by simp only [twists, add_sub_add_right_eq_sub]; exact le_inf (s.gap 1 le_rfl) (s.gap 0 (by decide))) fun p => by
      obtain ⟨x, -, eq, one⟩ := fits.offset 0
      have w := mul_le_mul_of_nonneg_left (wide p) t0
      simp only [twists, eq, Pi.add_apply, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, Pi.zero_apply, id] at w ⊢
      rw [nsmul_eq_mul] at w ⊢
      linarith only [w, mul_le_mul_of_nonneg_right ((one rfl).trans t1) (show 0 ≤ majorant p from isLarge_majorant.nonneg p),
        mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 r.is_le) (mul_nonneg t0 (show 0 ≤ g.1 p from g0 p))]
  filter_upwards [eventually_all.2 each] with i h r on slight k τ undo
  rw [s.b.rank, mul_assoc κ]; exact h k r on slight τ undo

end FormsAsCovers.Summit.Far.Subquotient₃
