import Gln.GaussianModel.AllRanks.Code.OneScaleCode

noncomputable section
namespace Grand.Code
open GaussianFoundations GaussianFoundations.Laurent Maass RamanujanBound Lin.Sub Finset Function
open scoped BigOperators

variable {L : Lin} [Tensor L] {c b σ : Type} [Fintype c] [Fintype b] [Fintype σ] {B B' : Finset c} {C C' : L.Sub c} {n s z D : ℕ}

theorem rankAt_le (h : C' ≤ C ⊔ axes (↑B)ᶜ) : rankAt B C' ≤ rankAt B C := by grw [rankAt, h, excess_sup_le₂, excess_self₃, add_zero, rankAt]
theorem rankAt_mono (h : B ⊆ B') : rankAt B C ≤ rankAt B' C := by unfold rankAt; gcongr

@[simp] theorem rankAt_top : rankAt B (⊤ : L.Sub c) = #B := by
  rw [rankAt, excess_of_ge₂ le_top, rk_top, ← Set.ncard_add_ncard_compl (B : Set c)]; simp

theorem mem_code {V : Finset (c → Op L)} {u} (m : u ∈ V) (a) : (fun v => u v a) ∈ code V := mem_mulBy m ⟨fun _ => a, trivial, by simp⟩

theorem code_le {V : Finset (c → Op L)} (h : ∀ u ∈ V, ∀ a, (fun v => u v a) ∈ C) : code V ≤ C :=
  mulBy_le.2 (by rintro u m _ ⟨a, -, rfl⟩; simpa using h u m _)

theorem exists_axis [Nonempty b] (get : c → b) (set : c → b → c) (gs : ∀ v y, get (set v y) = y) (sg : ∀ v, set v (get v) = v)
    (ss : ∀ v y y', set (set v y) y' = set v y') : ∃ X : L.Sub c, (∀ P : Class L, P X) ∧ ∀ (W V e), (∀ u ∈ W, ∀ v x, (fun y => u (set v y) x) ∈ code V) →
      (∀ u ∈ V, (fun v => u (get v)) ∈ W) → HasCodeGap e (code V) → ∀ w : c → ℝ, ∑ v, |w v - 𝔼 y, w (set v y)| ≤ e * gapOf (mulBy W X) w := by
  classical
  inhabit b
  obtain ⟨β, _, ρ, e1, e2⟩ : ∃ (β : Type) (_ : Fintype β) (ρ : β × b ≃ c), (∀ p, get (ρ p) = p.2) ∧ ∀ p y, set (ρ p) y = ρ (p.1, y) :=
    ⟨{v // get v = default}, inferInstance, ⟨fun p => set p.1 p.2, fun v => (⟨set v default, gs ..⟩, get v),
      fun ⟨⟨v, h⟩, y⟩ => by simp [ss, gs, ← h, sg], fun _ => by simp [ss, sg]⟩, fun _ => gs .., fun _ _ => ss ..⟩
  refine ⟨(⊤ : L.Sub β).map (.pull fun v => (ρ.symm v).1), fun P => P.map P.top, fun W V e into onto gap w => ?_⟩
  have : mulBy W ((⊤ : L.Sub β).map (.pull fun v => (ρ.symm v).1)) = ((code V).right β).reindex ρ := by
    refine le_antisymm (mulBy_le.2 ?_) fun x m => ?_
    · rintro u m _ ⟨x, -, rfl⟩; simpa [e2] using fun k => into u m (ρ (k, default)) (x k)
    have k (k) : code V ≤ (mulBy W ((⊤ : L.Sub β).map (.pull fun v => (ρ.symm v).1))).comap (.of fun f v => if (ρ.symm v).1 = k then f (get v) else 0) :=
      code_le fun u m a => by
        simpa [apply_ite (u _)] using mem_mulBy (onto u m) (X := (⊤ : L.Sub β).map (.pull fun v => (ρ.symm v).1)) ⟨fun j => if j = k then a else 0, trivial, rfl⟩
    convert sum_mem (t := univ) fun j _ => mem_comap.1 (k j (mem_right.1 (mem_reindex.1 m) j))
    exact funext (ρ.surjective.forall.2 (by simp [e1]))
  have pair := pair_of_pi (y := obs fun p => w (ρ p)) (y' := fun k => obs fun y => w (ρ (k, y))) (z := rep β (.ind (code V))) (z' := fun _ => .ind (code V))
    (fun _ => by ext; simp) fun _ => rfl
  rw [← pair_move _ _ ρ, move_observable] at pair; simp only [rep, move, Flag.map_ind, Flag.pair_ind, moveMap_apply, repMap_apply] at pair
  rw [← ρ.sum_comp, Fintype.sum_prod_type]; simp only [e2]; refine (sum_le_sum fun k _ => gap fun y => w (ρ (k, y))).trans_eq ?_
  rw [this, gapOf, pair, ← Fintype.expect_equiv ρ _ w fun _ => rfl, ← univ_product_univ, expect_product]
  simp only [gapOf, ← mul_sum, sum_sub_distrib, ← sum_mul, rk_reindex, rk_right, Nat.card_eq_fintype_card]; rw [← Fintype.card_mul_expect]; ring

theorem sum_abs_le_axes [DecidableEq σ] [Nonempty b] (w : c × (σ → b) → ℝ) :
    ∑ v, |w v - 𝔼 v, w v| ≤ 2 * (∑ v, |w v - 𝔼 y, w (y, v.2)| + ∑ i, ∑ v, |w v - 𝔼 y, w (v.1, update v.2 i y)|) := by
  have (S : Finset σ) : ∃ f : (σ → b) → ℝ, (∀ t t', (∀ i ∉ S, t i = t' i) → f t = f t') ∧
      ∑ v, |w v - f v.2| ≤ ∑ v, |w v - 𝔼 y, w (y, v.2)| + ∑ i ∈ S, ∑ v, |w v - 𝔼 y, w (v.1, update v.2 i y)| := by
    induction S using Finset.induction with
    | empty => exact ⟨fun t => 𝔼 y, w (y, t), fun t t' h => by rw [funext fun i => h i (by simp)], by simp⟩
    | insert i S n ih =>
      obtain ⟨f, same, le⟩ := ih
      refine ⟨fun t => 𝔼 y, f (update t i y), fun t t' h => expect_congr rfl fun _ _ => same _ _ (by grind), ?_⟩
      have : ∑ v : c × (σ → b), |𝔼 y, w (v.1, update v.2 i y) - 𝔼 y, f (update v.2 i y)| ≤ ∑ v, |w v - f v.2| := by
        simp only [← expect_sub_distrib, Fintype.sum_prod_type]; refine sum_le_sum fun v _ => ?_
        grw [abs_expect_le, ← Fintype.card_mul_expect, ← Fintype.card_mul_expect, Pigeon.expect_update (fun t => |w (v, t) - f t|) i]
      refine (sum_le_sum fun v _ => abs_sub_le _ (𝔼 y, w (v.1, update v.2 i y)) _).trans ?_
      rw [sum_add_distrib, sum_insert n]; linarith
  obtain ⟨f, same, le⟩ := this univ
  inhabit b
  simp only [fun t => same t default (by simp)] at le
  have : ∑ _ : c × (σ → b), |f default - 𝔼 v, w v| ≤ ∑ v, |w v - f default| := (abs_sum_le_sum_abs ..).trans_eq' (by
    rw [sum_sub_distrib, ← Fintype.card_mul_expect w]; simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sub, abs_mul, Nat.abs_cast, abs_sub_comm])
  grw [abs_sub_le _ (f default), sum_add_distrib]; linarith

theorem exists_lagrange {Γ : Finset (Fin z)} {t} (m : t ∈ Γ) (h : #Γ ≤ D + 1) : ∃ g : ℕ → ℤ, ∀ y ∈ Γ, ∑ m ∈ range (D + 1), g m * y.1 ^ m = 0 ↔ y ≠ t := by
  refine ⟨(∏ y ∈ Γ.erase t, (Polynomial.X - Polynomial.C (y.1 : ℤ))).coeff, fun y k => ?_⟩
  rw [← Polynomial.eval_eq_sum_range' (by rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem m]; omega)]
  simp [Polynomial.eval_prod, prod_eq_zero_iff, sub_eq_zero, Fin.val_inj, k]

theorem exists_clusters (n : ℕ) {N : ℕ} (p : 0 < N) : ∃ f : Fin n → Fin N, ∀ r, #{v | f v = r} ≤ n / N + 1 :=
  ⟨fun v => ⟨v % N, Nat.mod_lt _ p⟩, fun r => (card_le_card_of_injOn (t := range _) (fun v : Fin n => v / N)
    (fun v _ => mem_range_succ_iff.2 (Nat.div_le_div_right v.2.le)) fun v a w b e =>
      Fin.ext (Nat.ext_div_mod e (Fin.mk.inj ((mem_filter.1 a).2.trans (mem_filter.1 b).2.symm)))).trans_eq (card_range _)⟩

open Classical in
variable (L z D) in
def powers : Finset (Fin z → Op L) := (range (D + 1)).image fun m y => (y.1 ^ m : ℕ)

open Classical in
variable (s z D) in
def withPowers (V : Finset (c → Op L)) : Finset (c × (Fin s → Fin z) → Op L) :=
  (V ×ˢ Fintype.piFinset fun _ : Fin s => range (D + 1)).image fun f v => f.1 v.1 * (∏ i, (v.2 i).1 ^ f.2 i : ℕ)

variable {V : Finset (c → Op L)}

omit [Tensor L] in
theorem mem_withPowers {f} : f ∈ withPowers s z D V ↔
    ∃ u ∈ V, ∃ m : Fin s → ℕ, (∀ i, m i ≤ D) ∧ (fun v : c × (Fin s → Fin z) => u v.1 * (∏ i, (v.2 i).1 ^ m i : ℕ)) = f := by
  simp [withPowers, and_assoc, -Nat.cast_prod]

variable [Complete L] [Products L] [CharZero (Op L)]

theorem mem_of_zsmul {N : ℤ} (n : N ≠ 0) {x} (m : N • x ∈ C) : x ∈ C := by
  have := (algebraMap (Scalar (Op L)) (Op L)).charZero
  convert Op.apply_mem (x := algebraMap (Scalar (Op L)) _ (N : Scalar (Op L))⁻¹) (On.indep (on_univ _) (Op.lies_iff.1 (.of_fixed (S := ∅) (by simp))) (by simp)) m
  rw [Pi.smul_apply, ← Op.intCast_apply, ← Op.mul_apply, ← map_intCast (algebraMap (Scalar (Op L)) (Op L)), ← map_mul, inv_mul_cancel₀ (mod_cast n), _root_.map_one]; rfl

theorem mem_sup_axes {N : ℤ} (n : N ≠ 0) {x y} (m : y ∈ C) (e : ∀ v ∈ B, y v = N • x v) : x ∈ C ⊔ axes (↑B)ᶜ :=
  mem_of_zsmul n (Lin.Sub.mem_sup.2 ⟨y, m, _, by simp +contextual [e], add_sub_cancel ..⟩)

omit [Complete L] [Products L] [CharZero (Op L)] in
theorem rk_code_powers : rk (code (powers L z D)) ≤ D + 1 := by
  classical
  have := exc_finsetSup_le_sum (s := powers L z D) (a := fun u => (act u).image ((⊤ : L.Sub Unit).map (.pull fun _ => ()))) (b := fun _ => ⊥)
  simp only [sup_bot, excess_bot₂] at this; refine this.trans ?_
  grw [Lin.Map.rk_image_le, rk_map_le, rk_le_one, sum_const, powers, card_image_le]; simp

theorem rankAt_powers (B : Finset (Fin z)) : rankAt B (code (powers L z D)) = min #B (D + 1) := by
  refine le_antisymm (by push_cast; exact le_min ((excess_mono₃ le_top le_rfl).trans_eq rankAt_top) ((excess_le_rk₂ ..).trans rk_code_powers)) ?_
  obtain ⟨Γ, sub, e⟩ := exists_subset_card_eq (min_le_left #B (D + 1))
  rw [← e, ← rankAt_top (L := L)]; refine (rankAt_le fun x _ => ?_).trans (rankAt_mono sub)
  rw [← univ_sum_single x]; refine sum_mem fun t _ => ?_
  by_cases m : t ∈ Γ; swap; exact (le_sup_right : _ ≤ code (powers L z D) ⊔ axes _) (mem_axes.2 (by grind))
  obtain ⟨g, h⟩ := exists_lagrange m (e.trans_le (min_le_right ..))
  classical
  refine mem_sup_axes (mt (h t m).1 (by simp)) (sum_mem fun m k => mem_code (mem_image_of_mem _ k) (g m • x t)) fun y k => ?_
  trans (∑ m ∈ range (D + 1), g m * y.1 ^ m) • x t
  · rw [sum_smul, Finset.sum_apply]; congr! 1; rw [← Int.cast_natCast, Op.intCast_apply, smul_smul, mul_comm]; simp
  · by_cases e : y = t; exacts [by simp [e], by simp [e, (h y k).2 e]]

theorem rankAt_withPowers {Γ : Fin s → Finset (Fin z)} (small : ∀ i, #(Γ i) ≤ D + 1) :
    rankAt B (code V) * #(Fintype.piFinset Γ) ≤ rankAt (B ×ˢ Fintype.piFinset Γ) (code (withPowers s z D V)) := by
  refine le_trans (le_of_eq ?_) (rankAt_le (C' := columns fun t => if t ∈ Fintype.piFinset Γ then code V else ⊥) fun x m => ?_)
  · generalize Fintype.piFinset Γ = G
    have : (columns fun t => if t ∈ G then code V else ⊥) ⊓ axes (↑(B ×ˢ G))ᶜ = columns fun t => if t ∈ G then code V ⊓ axes (↑B)ᶜ else ⊥ := by
      have k (p) [Decidable p] (X Y : L.Sub c) (x) : x ∈ ite p X Y ↔ ite p (x ∈ X) (x ∈ Y) := by split <;> rfl
      ext x; simp [k, funext_iff]; clear k; grind
    simp only [rankAt, excess_eq_rank_sub_rank_inf₂, this, rk_columns, apply_ite rk]; simp; ring
  rw [show x = ∑ t ∈ Fintype.piFinset Γ, fun v => if v.2 = t then x (v.1, t) else 0 from funext fun v => by
    have := mem_columns.1 m v.2; rw [Finset.sum_apply, sum_ite_eq]; split <;> simp_all [funext_iff, -Fintype.mem_piFinset]]
  refine sum_mem fun t k => ?_
  replace m := mem_columns.1 m t; rw [ite_eq_left k] at m; rw [Fintype.mem_piFinset] at k
  suffices code V ≤ (code (withPowers s z D V) ⊔ axes (↑(B ×ˢ Fintype.piFinset Γ))ᶜ).comap (.of fun x v => if v.2 = t then x v.1 else 0) by simpa using this m
  choose g h using fun i => exists_lagrange (k i) (small i)
  refine code_le fun u m a => mem_comap.2 (mem_sup_axes (prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => mt (h i _ (k i)).1 (by simp))
    (sum_mem (t := Fintype.piFinset fun _ : Fin s => range (D + 1)) fun e k =>
      mem_code (mem_withPowers.2 ⟨u, m, e, by simpa using k, rfl⟩) ((∏ i, g i (e i)) • a)) fun v l => ?_)
  trans (∏ i, ∑ m ∈ range (D + 1), g i m * (v.2 i).1 ^ m) • u v.1 a
  · rw [prod_univ_sum, sum_smul, Finset.sum_apply]; congr! 1
    rw [Op.mul_apply, ← Int.cast_natCast, Op.intCast_apply, smul_smul, map_zsmul, mul_comm, prod_mul_distrib]; simp
  by_cases e : v.2 = t; simp [e]
  obtain ⟨i, n⟩ := ne_iff.1 e
  rw [prod_eq_zero (mem_univ i) ((h i _ (Fintype.mem_piFinset.1 (mem_product.1 l).2 i)).2 n)]; simp [e]

abbrev Factors (M : ℕ) := Σ l : Fin M, Fin (2 ^ l.1)

def degree {M : ℕ} (d : ℕ) (t : Finset (Factors M)) : ℕ := ∑ k ∈ t, d / 4 ^ (k.1.1 + 1)

theorem degree_le {M : ℕ} (d : ℕ) (t : Finset (Factors M)) : degree d t ≤ d := by
  grw [degree, subset_univ t, ← Nat.cast_le (α := ℝ), Nat.cast_sum, Nat.cast_div_le, Fintype.sum_sigma]
  refine le_trans (b := d / 4 * ∑ l ∈ range M, (1 / 2 : ℝ) ^ l) (le_of_eq ?_) (by grw [sum_geometric_two_le]; linarith [d.cast_nonneg (α := ℝ)])
  rw [sum_range, mul_sum]; congr! 1 with l
  simp [pow_succ, show (4 : ℝ) ^ l.1 = 2 ^ l.1 * 2 ^ l.1 by norm_num [← mul_pow]]; field_simp

structure AtPoints {M : ℕ} (e : ℕ) (V : Finset (Factors M) → Finset (Fin n → Op L)) : Prop where
  one_mem (t) : 1 ∈ V t
  mul {t t'} : Disjoint t t' → ∀ a ∈ V t, ∀ b ∈ V t', (∀ v w, a v ⫫ b w) ∧ a * b ∈ V (t ∪ t')
  rich (k) (B : Finset (Fin n)) : #B ≤ n / (2 ^ e) ^ (k.1.1 + 1) + 1 → (1 - 2 / 2 ^ k.1.1 : ℝ) * #B ≤ rankAt B (code (V {k}))
  few (t) : rk (code (V t)) ≤ n / 4
  even (t) (B B' : Finset (Fin n)) : #B = #B' → rankAt B (code (V t)) = rankAt B' (code (V t))

theorem AtPoints.rayValues [NeZero n] {M e E q d : ℕ} {V : Finset (Factors M) → Finset (Fin n → Op L)} (h : AtPoints e V) (q4 : 4 ≤ q) (big : 8 * q ≤ 2 ^ e)
    (M2 : 2 < M) (many : n * (q * (d + 1)) ^ s < 2 ^ M) (E1 : e * (s + 1) ≤ E) (E2 : 16 * (2 ^ e) ^ 3 * (s + 1) ≤ E) :
    ∃ X : Option (Fin s) → _, RayValues E (fun k : Factors M => k.1) (fun t => withPowers s (q * (d + 1)) (degree d t) (V t)) X := by
  classical
  have : NeZero q := ⟨by omega⟩
  obtain ⟨X, plain, first⟩ := exists_axis (L := L) (c := Fin n × (Fin s → Fin (q * (d + 1)))) Prod.fst (fun v y => (y, v.2)) (by simp) (by simp) (by simp)
  choose Y plain' other using fun i => exists_axis (L := L) (c := Fin n × (Fin s → Fin (q * (d + 1)))) (·.2 i) (fun v y => (v.1, update v.2 i y))
    (by simp) (by simp) (by simp)
  refine ⟨(·.elim X Y), fun t => mem_withPowers.2 ⟨1, h.one_mem t, 0, by simp, by simp; rfl⟩, fun k a x' b y' => ?_, fun l le => ?_, fun k => ?_,
    by rintro (_ | i); exacts [plain, plain' i], fun {t} all => ?_⟩
  · obtain ⟨⟨a, x, m, lm, rfl⟩, b, y, m', lm', rfl⟩ := And.intro (mem_withPowers.1 x') (mem_withPowers.1 y')
    have nat (N : ℕ) (x : Op L) : (N : Op L) ⫫ x := .of_fixed fun g => map_natCast (MulSemiringAction.toRingHom _ _ g) N
    refine ⟨fun v w => .mul (Apart.mul ((h.mul k a x b y).1 ..).symm (nat ..)).symm (nat ..),
      mem_withPowers.2 ⟨_, (h.mul k a x b y).2, m + m', fun i => (add_le_add (lm i) (lm' i)).trans (sum_union k).ge, funext fun v => ?_⟩⟩
    simp only [Pi.mul_apply, Pi.add_apply, pow_add, prod_mul_distrib, Nat.cast_mul]; exact (Nat.commute_cast ..).mul_mul_mul_comm ..
  · have lt : l < M := (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_le_of_lt (by simpa using le) many)
    simpa using card_le_card_of_injOn (s := univ) (t := {k : Factors M | k.1 = l}) (fun k : Fin (2 ^ l) => ⟨⟨l, lt⟩, k⟩) (by simp [Set.MapsTo]) (by simp [Injective])
  · obtain ⟨⟨f, a⟩, g, b⟩ := And.intro (exists_clusters n (N := (2 ^ e) ^ (k.1.1 + 1)) (by positivity))
      (exists_clusters (q * (d + 1)) (N := (2 ^ e) ^ (k.1.1 + 1)) (by positivity))
    refine ⟨fun v => Fintype.equivFin _ (f v.1, fun i => g (v.2 i)), fun v => (Fin.is_lt _).trans_le (by grw [← E1] <;> simp; exact le_of_eq (by ring)), fun r => ?_⟩
    by_cases! ex : ∀ p, (Fintype.equivFin (Fin ((2 ^ e) ^ (k.1.1 + 1)) × (Fin s → Fin ((2 ^ e) ^ (k.1.1 + 1)))) p).1 ≠ r; simp [ex, rankAt]
    obtain ⟨p, rfl⟩ := ex
    rw [show (filter _ univ : Finset (Fin n × _)) = ({v | f v = p.1} : Finset _) ×ˢ Fintype.piFinset fun i => {y | g y = p.2 i} by
      ext; simp [Fin.val_inj, Prod.ext_iff, funext_iff]]
    grw [← rankAt_withPowers fun i => (b _).trans (Nat.succ_le_succ ?_), ← h.rich k _ (a _), card_product, Nat.cast_mul, mul_assoc]
    have : q * (2 * 4 ^ (k.1.1 + 1)) ≤ (2 ^ e) ^ (k.1.1 + 1) := by
      grw [← big, ← mul_assoc, Nat.le_self_pow k.1.1.succ_ne_zero (q * 2), ← mul_pow]; gcongr 1; omega
    grw [← this, Nat.mul_div_mul_left _ _ (by omega), ← Nat.div_div_eq_div_mul, degree, sum_singleton]; gcongr; omega
  let k : Factors M := ⟨⟨2, M2⟩, 0, by simp⟩
  have sub : V {k} ⊆ V t := fun a m => by simpa [all k rfl] using (h.mul (disjoint_sdiff (t := t)) a m 1 (h.one_mem _)).2
  obtain ⟨B, -, size⟩ := exists_subset_card_eq (s := univ (α := Fin n)) (min_le_left _ (n / (2 ^ e) ^ 3 + 1))
  have a := first (withPowers s _ (degree d t) (V t)) (V t) _
    (fun f k v x => by obtain ⟨u, m, _, -, rfl⟩ := mem_withPowers.1 k; simp only [Op.mul_apply]; exact mem_code m _) (fun u m => mem_withPowers.2 ⟨u, m, 0, by simp⟩)
    (hasCodeGap_of_even (B₀ := B) (e := (2 ^ e) ^ 3) (h.even t) (by simpa using h.few t) (by positivity) (by
      norm_cast; rw [size, ← Nat.mul_min_mul_left]
      exact le_min (Nat.le_mul_of_pos_left _ (by positivity)) (by simpa using (Nat.lt_mul_div_succ n (b := (2 ^ e) ^ 3) (by positivity)).le))
      (le_trans (by norm_num [k]; linarith) ((h.rich k B (size.trans_le (min_le_right ..))).trans (excess_mono₃ (sup_mono sub) le_rfl))))
  have few : (degree d t + 1) * 4 ≤ q * (d + 1) := by grw [degree_le, q4, mul_comm]
  obtain ⟨B, -, size⟩ := exists_subset_card_eq (s := univ (α := Fin (q * (d + 1)))) (n := degree d t + 1) (by rw [card_fin]; omega)
  have b (i) := other i (withPowers s _ (degree d t) (V t)) (powers L _ (degree d t)) _
    (fun f k v x => by
      obtain ⟨u, -, m, le, rfl⟩ := mem_withPowers.1 k
      convert mem_code (V := powers L (q * (d + 1)) _) (mem_image_of_mem _ (mem_range_succ_iff.2 (le i))) ((u v.1 * (∏ j ∈ univ.erase i, (v.2 j).1 ^ m j : ℕ)) x) using 2 with y
      dsimp only; rw [← Op.mul_apply, ← mul_prod_erase _ _ (mem_univ i), update_self, Nat.cast_mul, (Nat.commute_cast (u v.1) _).left_comm]
      congr! 7 with j k; exact update_of_ne (ne_of_mem_erase k) ..)
    (fun u k => by
      obtain ⟨m, le, rfl⟩ := mem_image.1 k
      exact mem_withPowers.2 ⟨1, h.one_mem t, fun j => if j = i then m else 0, by clear * - le; grind, by simp⟩)
    (hasCodeGap_of_even (B₀ := B) (e := (2 ^ e) ^ 3) (by simp +contextual [rankAt_powers]) (by grw [rk_code_powers, Fintype.card_fin, ← few]; simp) (by positivity) (by
      have : d / 64 ≤ degree d t := single_le_sum (f := fun k : Factors M => d / 4 ^ (k.1.1 + 1)) (by simp) (all k rfl)
      norm_cast; grw [Fintype.card_fin, size, ← big, show d + 1 ≤ 8 ^ 3 * (degree d t + 1) by omega, mul_pow, ← Nat.le_self_pow three_ne_zero q]; linarith)
      (by rw [rankAt_powers, ← size, min_self]; exact half_le_self (by simp)))
  refine Gaps.mono (ε := 16 * (2 ^ e) ^ 3 * (s + 1)) (fun w => ?_) (by positivity) (mod_cast E2.trans E.le_succ)
  refine (sum_abs_le_axes w).trans ((mul_le_mul_of_nonneg_left (add_le_add (a w) (sum_le_sum fun i _ => b i w)) zero_le_two).trans_eq ?_)
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_option]; simp [← mul_sum]; field_simp; ring

end Grand.Code
