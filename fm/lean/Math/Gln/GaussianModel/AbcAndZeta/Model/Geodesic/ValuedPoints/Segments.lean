import Gln.ForMathlib.Convex.SecondOrder
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.ValuedPoints.AdelicLogBounds
import Gln.GaussianModel.AbcAndZeta.Model.Geodesic.Basic
later_mathlib

open Finset Filter Function Real BigOperators
open scoped Pointwise

namespace Tensor

namespace Weave

variable {B : Type} {R : Type*} [Fintype B] [DecidableEq B] [AddCommMonoid R] [Preorder R]
  [IsOrderedAddMonoid R]

variable (B) in
abbrev box (J : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ => range J

theorem sum_le_sum_add_nsmul_sum {X : Type} {r : X → X → R}
    (triangle : ∀ x y z, r x z ≤ r x y + r y z) (p : X) (y : (B → ℕ) → X) (b : B) (J : ℕ) :
    ∑ m ∈ box B J, r p (y (update m b J)) ≤ ∑ m ∈ box B J, r p (y (update m b 0)) +
      J • ∑ m ∈ box B J, r (y m) (y (m + Pi.single b 1)) := by
  let step (m) := r (y m) (y (m + Pi.single b 1))
  have line (m : B → ℕ) (t) : r p (y (update m b t)) ≤
      r p (y (update m b 0)) + ∑ i ∈ range t, step (update m b i) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have next : update m b (t + 1) = update m b t + Pi.single b 1 := by grind [Pi.add_apply]
      grw [sum_range_succ, ← add_assoc, ← ih, next, ← triangle]
  let swap (p : (B → ℕ) × ℕ) := (update p.1 b p.2, p.1 b)
  have mem (p) (hp : p ∈ box B J ×ˢ range J) : swap p ∈ box B J ×ˢ range J := by
    simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
    grind [update_apply]
  have resample : ∑ p ∈ box B J ×ˢ range J, step (update p.1 b p.2) =
      ∑ p ∈ box B J ×ˢ range J, step p.1 :=
    sum_nbij' swap swap mem mem (by simp [swap]) (by simp [swap]) fun _ _ => rfl
  grw [line]
  simp [sum_add_distrib, ← sum_product', resample, sum_product, smul_sum, step]

variable (B) in
abbrev Position (k : ℕ) : Type := Option (B × Fin k)

variable {Λ : Type} {k : ℕ} (e : B → Bool → Λ)

omit [DecidableEq B] in
theorem le_card_position [Nonempty B] : k ≤ Fintype.card (Position B k) := by
  simpa using (Nat.le_mul_of_pos_left k Fintype.card_pos).trans (Nat.le_succ _)

def word (m : B → ℕ) (q : Λ) : Position B k → Λ
  | none => q
  | some (b, i) => e b (i < m b)

omit [Fintype B] in
theorem word_comp_swap {m : B → ℕ} {b : B} (lt : m b < k) (s : Bool) :
    word e m (e b s) ∘ Equiv.swap none (some (b, ⟨m b, lt⟩)) =
      word e (m + Pi.single b s.toNat) (e b false) := by
  ext (_ | ⟨c, i⟩)
  · simp [word]
  obtain ⟨⟨⟩⟩ | ne := eq_or_ne (c, i) (b, ⟨m b, lt⟩)
  · cases s <;> simp [word]
  · have same : i < (m + Pi.single b s.toNat : B → ℕ) c ↔ i < m c := by
      cases s <;> grind [Pi.add_apply]
    simp [word, Equiv.swap_apply_of_ne_of_ne, ne, same, -Pi.add_apply]

theorem sum_word_add_sum_word_le {ρ : Λ → Λ → ℝ} {p q : Λ} {ℓ L : ℝ} {b : B}
    (through : ∀ c t, ρ p (e c t) + ρ (e c t) q ≤ ℓ)
    (jump : ρ p (e b false) + ρ (e b true) q ≤ ℓ - L) (m : B → ℕ) (σ : Equiv.Perm (Position B k)) :
    ∑ a, ρ p (word e (update m b 0) (e b false) (σ a)) +
      ∑ a, ρ (word e (update m b k) (e b false) (σ a)) q ≤
        (Fintype.card B * k + 1) * ℓ - k * L := by
  let way (a : Position B k) :=
    ρ p (word e (update m b 0) (e b false) a) + ρ (word e (update m b k) (e b false) a) q
  have letter (c i) : way (some (c, i)) ≤ ℓ - if b = c then L else 0 := by
    obtain rfl | ne := eq_or_ne b c <;> simp [way, word, ne_comm, *]
  calc _ = ∑ a, way a := sum_add_distrib.symm.trans (Equiv.sum_comp σ way)
    _ ≤ ℓ + ∑ c, ∑ _ : Fin k, (ℓ - if b = c then L else 0) := by
        grw [Fintype.sum_option, Fintype.sum_prod_type, letter]
        simpa using! through b false
    _ = _ := by simp; ring

theorem card_nsmul_le_sum_word {d : (Position B k → Λ) → (Position B k → Λ) → R}
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (symmetric : ∀ ω ω' (τ : Equiv.Perm _), d (ω ∘ τ) (ω' ∘ τ) = d ω ω') (p q) (b : B) :
    #(box B k) • d p q ≤ ∑ m ∈ box B k,
      (d p (word e (update m b 0) (e b false)) + d (word e (update m b k) (e b false)) q +
        k • d (word e m (e b false)) (word e m (e b true))) := by
  let w (m) : Position B k → Λ := word e m (e b false)
  have raise (m) (hm : m ∈ box B k) :
      d (w m) (w (m + Pi.single b 1)) = d (w m) (word e m (e b true)) := by
    have lt := mem_range.1 (Fintype.mem_piFinset.1 hm b)
    simpa [w, word_comp_swap _ lt] using
      symmetric (w m) (word e m (e b true)) (.swap none (some (b, ⟨m b, lt⟩)))
  grw [← sum_const, sum_le_sum fun m _ => triangle _ (w (update m b k)) _, sum_add_distrib,
    sum_le_sum_add_nsmul_sum triangle p w, sum_congr rfl raise]
  simp [w, sum_add_distrib, smul_sum, add_right_comm]

theorem mul_sum_single_none_le [Nonempty B] (a : Position B k) :
    k * ∑ σ : Equiv.Perm (Position B k), Pi.single (M := fun _ => ℕ) (σ none) 1 a ≤
      Fintype.card (Equiv.Perm (Position B k)) := by
  rw [← Equiv.Perm.decomposeOption.symm.sum_comp, Fintype.sum_prod_type_right]
  simpa [Pi.single_apply, Fintype.card_perm, Nat.factorial_succ, Nat.factorial_pos] using
    le_card_position (B := B)

end Weave

open Classes ProductsInHull AddSubmonoid

variable {O P A : Type} [NormedDomain O] [Fintype A] {𝒱 : WeightedValuedPoints O}
  {C : Set (Classes O P × ℝ)} {s : Classes O P} {x y : ℝ}

def positionwiseLogBounds (C : Set (Classes O P × ℝ)) (n : A → ℕ) : Set (Classes O (A → P) × ℝ) :=
  {q | ∃ x : A → ℝ, (∀ a, (.push (· a) q.1, x a) ≼ n a • insert 0 C) ∧ ∑ a, x a = q.2}

variable (𝒱 C A) in
noncomputable def wordBounds : AddSubmonoid (Classes O (A → P) × ℝ × (A → ℕ)) where
  carrier := {p | (p.1, p.2.1 * log 2) ≼ 𝒱.adelicLogBounds (positionwiseLogBounds C p.2.2)}
  zero_mem' := by
    have free : 0 ∈ positionwiseLogBounds C (0 : A → ℕ) :=
      ⟨0, fun _ => rel_of_mem (by simp), by simp⟩
    simpa using! rel_of_mem (𝒱.add_massCoeff_mul_mem_adelicLogBounds (h := 0) free (zero_mem _))
  add_mem' {p q} hp hq := by
    have sum : positionwiseLogBounds C p.2.2 + positionwiseLogBounds C q.2.2 ⊆
        positionwiseLogBounds C (p + q).2.2 := by
      rintro _ ⟨_, ⟨x, costs, eq⟩, _, ⟨x', costs', eq'⟩, rfl⟩
      exact ⟨x + x', fun a => by simpa [add_nsmul] using (costs a).add (costs' a),
        by simp [sum_add_distrib, eq, eq']⟩
    simpa [add_mul] using (hp.add hq).trans
      (Set.forall_mem_image2.2 fun _ hu _ hv => rel_of_mem (𝒱.add_mem_adelicLogBounds hu hv sum))

theorem mem_wordBounds_of_le {p q} (hp : p ∈ wordBounds A 𝒱 C) (le : q.1 ≤ p.1) (le' : p.2 ≤ q.2) :
    q ∈ wordBounds A 𝒱 C := by
  have more : positionwiseLogBounds C p.2.2 ⊆ positionwiseLogBounds C q.2.2 :=
    fun _ => .imp fun _ => .imp_left fun costs a => (costs a).trans fun _ mem =>
      rel_of_mem (Set.nsmul_subset_nsmul le_rfl (Set.mem_insert ..) (le'.2 a) mem)
  exact 𝒱.rel_adelicLogBounds_mono (rel_mono hp le (by simpa [log_pos] using le'.1)) more

theorem wire_identityTensor_mem_wordBounds {ω ω' : A → P} {ρ : P → P → ℝ}
    (h : ∀ a, (boolEdgeWire O (ω a) (ω' a), ρ (ω a) (ω' a) * log 2) ∈ C) :
    (boolEdgeWire O ω ω', ∑ a, ρ (ω a) (ω' a) + 𝒱.massCoeff, 1) ∈ wordBounds A 𝒱 C := by
  have priced : (boolEdgeWire O ω ω', (∑ a, ρ (ω a) (ω' a)) * log 2) ∈ positionwiseLogBounds C 1 :=
    ⟨_, fun a => rel_of_mem (by simp [h a]), (sum_mul ..).symm⟩
  have adelic := 𝒱.add_massCoeff_mul_mem_adelicLogBounds priced (wire_identityTensor_mem_logMassBounds ..)
  exact show _ ≼ _ from rel_of_mem (add_mul _ _ (log 2) ▸ adelic)

theorem push_update_mem_wordBounds [DecidableEq A] (cheap : (s, y * log 2) ≼ 𝒱.adelicLogBounds C)
    (ω : A → P) (a) : (.push (update ω a) s, y, Pi.single a 1) ∈ wordBounds A 𝒱 C := by
  have moved (q) (hq : q ∈ C) :
      (.push (update ω a) q.1, q.2) ∈ positionwiseLogBounds C (Pi.single a 1) := by
    refine ⟨Pi.single a q.2, fun a' => ?_, by simp⟩
    obtain rfl | ne := eq_or_ne a' a
    · simpa [push_push, comp_def, ← Function.id_def] using rel_of_mem (Set.mem_insert_of_mem 0 hq)
    · simpa [push_push, comp_def, ne] using! push_const_rel_scalar_one ..
  exact rel_push cheap fun _ priced => 𝒱.push_mem_adelicLogBounds priced moved

theorem rel_of_eventually_mem_wordBounds {A : ℕ → Type} [∀ k, Fintype (A k)] {m : ℕ} (hC : C.Finite)
    (long : ∀ k, k ≤ Fintype.card (A k)) (cost : ∀ᶠ k in atTop, ∃ T : ℕ, 0 < T ∧
      T • (.push (const _) s, Fintype.card (A k) * x, m • 1) ∈ wordBounds (A k) 𝒱 C) :
    (s, x * log 2) ≼ m • insert 0 C := by
  suffices ∀ ε > 0, ProductsInHull (ε + ε + ε) {(s, x * log 2)} (m • insert 0 C) from
    ⟨_, le_rfl, (hC.insert 0).nsmul m, fun ε hε => add_thirds ε ▸ this _ (by positivity)⟩
  intro ε hε
  obtain ⟨k, ⟨T, hT, cost⟩, hk, large⟩ := (cost.and ((eventually_gt_atTop 0).and
    (eventually_gt_atTop (𝒱.massCoeff / ε)).natCast_atTop)).exists
  have : Nonempty (A k) := Fintype.card_pos_iff.1 (hk.trans_le (long k))
  have small : 𝒱.massCoeff < Fintype.card (A k) * ε := by grw [(div_lt_iff₀ hε).1 large, long k]
  let t := (Fintype.card (A k) : ℝ)⁻¹
  obtain ⟨Z, sold, hZ, rel : _ ≼ 𝒱.adelicLogBounds Z⟩ := 𝒱.exists_finite_of_rel cost
  have truncated :
      ProductsInHull ε {(.push (const (A k)) (T • s), T * (x * log 2))}
        (scaleLogBound O _ t '' Z) := by
    simpa [t, mul_assoc, mul_left_comm (T : ℝ)] using
      𝒱.productsInHull_scaleLogBound_of_rel rel (by positivity)
        ((inv_mul_lt_iff₀ (by positivity)).2 small)
  choose! y costs sum_eq using fun q (hq : q ∈ Z) => sold hq
  let D := Set.image2 (fun q a => (Classes.push (· a) q.1, y q a)) Z .univ
  have cheapest (j : ℕ) : ∀ q ∈ j • Z, ∃ a, ∃ z ≤ t * q.2, (.push (· a) q.1, z) ∈ j • D := by
    simp only [Set.mem_nsmul_iff_sum]
    rintro _ ⟨q, mem, rfl⟩
    have total : ∑ a, ∑ l, y (q l) a = ∑ _ : A k, t * (∑ l, q l).2 := by
      simp [t, sum_comm (γ := A k), sum_eq, mem, Prod.snd_sum]
    obtain ⟨a, -, cheap⟩ := exists_le_of_sum_le univ_nonempty total.le
    exact ⟨a, _, cheap, fun l => (.push (· a) (q l).1, y (q l) a),
      fun l => Set.mem_image2_of_mem (mem l) (Set.mem_univ _), by simp [← prod_mk_sum, Prod.fst_sum]⟩
  have read : ProductsInHull ε {(.push id (T • s), T * (x * log 2))} D :=
    truncated.reposition fun j => by
      rw [← Set.image_nsmul]
      exact Set.forall_mem_image.2 fun q hq => (cheapest j q hq).elim fun a h => ⟨(· a), rfl, h⟩
  have bought : IsApproximated D (T • m • insert 0 C) := .of_forall (hZ.image2 _ Set.finite_univ)
    (Set.forall_mem_image2.2 fun q hq a _ => by simpa [mul_nsmul'] using! costs q hq a)
  have power : ProductsInHull (ε + ε) {T • (s, x * log 2)} (T • m • insert 0 C) := by
    simpa using read.trans (bought.productsInHull hε)
  exact power.of_nsmul hT (Set.zero_mem_nsmul (Set.mem_insert ..)) hε

section Long

open Weave

variable {B : Type} [Fintype B] [Nonempty B] {e : B → Bool → P} {start stop : B → P}
  {ℓ L : B → ℝ} {η : ℝ}

theorem eventually_mem_wordBounds {ρ : P → P → ℝ} (small : Fintype.card B * η < 1)
    (first : ∀ b c t, (boolEdgeWire O (start b) (e c t), ρ (start b) (e c t) * log 2) ∈ C)
    (last : ∀ b c t, (boolEdgeWire O (e c t) (stop b), ρ (e c t) (stop b) * log 2) ∈ C)
    (through : ∀ b c t, ρ (start b) (e c t) + ρ (e c t) (stop b) ≤ ℓ b)
    (jump : ∀ b, ρ (start b) (e b false) + ρ (e b true) (stop b) ≤ ℓ b - L b)
    (cheap : (∑ b, boolEdgeWire O (e b false) (e b true), (∑ b, (L b - 1)) * log 2) ≼ 𝒱.adelicLogBounds C) :
    ∀ᶠ k in atTop, ∃ T : ℕ, 0 < T ∧ T • (.push (const _) (∑ b, boolEdgeWire O (start b) (stop b)),
      Fintype.card (Position B k) * ∑ b, (ℓ b - η), (2 * Fintype.card B + 1) • 1) ∈
        wordBounds (Position B k) 𝒱 C := by
  classical
  filter_upwards [eventually_gt_atTop 0, (eventually_ge_atTop
    ((η + 2 * 𝒱.massCoeff) / (1 - Fintype.card B * η))).natCast_atTop] with k hk large
  have gain : (Fintype.card B * k + 1) * η ≤ k - 2 * 𝒱.massCoeff := by
    linarith [(div_le_iff₀ (sub_pos.2 small)).1 large]
  inhabit B
  let Γ := wordBounds (Position B k) 𝒱 C
  let Order := Equiv.Perm (Position B k)
  let w (σ : Order) (m q) := word e m q ∘ σ.symm
  let ends (σ m b) := boolEdgeWire O (const _ (start b)) (w σ (update m b 0) (e b false)) +
    boolEdgeWire O (w σ (update m b k) (e b false)) (const _ (stop b))
  have passes (σ m b) :
      (ends σ m b, (Fintype.card B * k + 1) * (ℓ b - η) - k * (L b - 1), 2 • 1) ∈ Γ := by
    have length : ∑ a, ρ (start b) (w σ (update m b 0) (e b false) a) +
        ∑ a, ρ (w σ (update m b k) (e b false) a) (stop b) ≤
          (Fintype.card B * k + 1) * ℓ b - k * L b :=
      sum_word_add_sum_word_le e (through b) (jump b) m σ.symm
    refine mem_wordBounds_of_le (add_mem (wire_identityTensor_mem_wordBounds (ρ := ρ) fun a => ?first)
      (wire_identityTensor_mem_wordBounds (ρ := ρ) fun a => ?last)) le_rfl ⟨?bound, (two_nsmul _).ge⟩
    case first => cases h : σ.symm a <;> simp [w, h, word, first]
    case last => cases h : σ.symm a <;> simp [w, h, word, last]
    case bound =>
      dsimp
      linarith only [length, gain]
  let steps (σ m) := ∑ b, boolEdgeWire O (w σ m (e b false)) (w σ m (e b true))
  have moves (σ m) : (steps σ m, ∑ b, (L b - 1), Pi.single (σ none) 1) ∈ Γ := by
    have blank (q) : update (w σ m (e default false)) (σ none) q = w σ m q := by
      ext a
      obtain ⟨_ | _, rfl⟩ := σ.surjective a <;> simp [w, word]
    simpa [blank] using push_update_mem_wordBounds cheap (w σ m (e default false)) (σ none)
  let T := Fintype.card Order * #(box B k)
  have joined : T • Classes.push (const _) (∑ b, boolEdgeWire O (start b) (stop b)) ≤
      ∑ m ∈ box B k, ∑ σ, (∑ b, ends σ m b + k • steps σ m) := by
    let d (ω ω' : Position B k → P) := ∑ σ : Order, boolEdgeWire O (ω ∘ σ.symm) (ω' ∘ σ.symm)
    have triangle (x y z) : d x z ≤ d x y + d y z := by grw [← sum_add_distrib, ← wire_le_wire_add_wire]
    have symmetric (ω ω') (τ : Order) : d (ω ∘ τ) (ω' ∘ τ) = d ω ω' :=
      Fintype.sum_equiv (.mulRight τ⁻¹) _ _ fun _ => rfl
    calc _ = ∑ b, #(box B k) • d (const _ (start b)) (const _ (stop b)) := by
          simp [T, d, smul_sum, mul_nsmul]
      _ ≤ _ := sum_le_sum fun b _ => card_nsmul_le_sum_word e triangle symmetric _ _ b
      _ = _ := by simp [d, ends, steps, w, sum_add_distrib, smul_sum, sum_comm (γ := B)]
  let x := (Fintype.card B * k + 1) * ∑ b, (ℓ b - η)
  let count (σ : Order) : Position B k → ℕ := Fintype.card B • 2 • 1 + k • Pi.single (σ none) 1
  have sweep (σ m) : (∑ b, ends σ m b + k • steps σ m, x, count σ) ∈ Γ := by
    simpa [x, count, ← prod_mk_sum, ← mul_sum] using
      add_mem (Γ.sum_mem (t := univ) fun b _ => passes σ m b) (nsmul_mem (moves σ m) k)
  have total : (∑ m ∈ box B k, ∑ σ, (∑ b, ends σ m b + k • steps σ m), T • x,
      #(box B k) • ∑ σ, count σ) ∈ Γ := by
    simpa only [← prod_mk_sum, sum_const, card_univ, T, mul_nsmul, Prod.smul_mk] using
      Γ.sum_mem (t := box B k) fun m _ => Γ.sum_mem (t := univ) fun σ _ => sweep σ m
  have few (a) : #(box B k) * ∑ σ, count σ a ≤ T * (2 * Fintype.card B + 1) :=
    calc _ = #(box B k) * (Fintype.card Order * (Fintype.card B * 2) +
            k * ∑ σ : Order, Pi.single (M := fun _ => ℕ) (σ none) 1 a) := by
          simp [count, sum_add_distrib, ← mul_sum]
      _ ≤ #(box B k) * (Fintype.card Order * (Fintype.card B * 2) + Fintype.card Order) := by
          grw [mul_sum_single_none_le a]
      _ = _ := by ring
  refine ⟨T, by simp [T, hk, Fintype.card_pos], mem_wordBounds_of_le total joined ⟨by simp [x], ?_⟩⟩
  exact fun a => by simpa [mul_add] using few a

end Long

theorem Functional.exists_le_logBounds_sum_dist {F : Functional O Plane} {ν : Seminorm ℝ Plane}
    (dist_eq : ∀ p q, F.dist p q = ν (q - p)) {B : Type} [Fintype B] [Nonempty B]
    (a v : B → Plane) : ∃ f : Functional O Plane,
      𝒱.adelicLogBounds (P := Plane) F.logBounds ⊆ f.logBounds ∧
      ∑ b, (ν (v b) - 1) ≤ ∑ b, f.dist (a b) (a b + v b) := by
  by_contra! short
  let U : AddSubmonoid (Classes O Plane × ℝ) :=
    { carrier := 𝒱.adelicLogBounds F.logBounds
      zero_mem' := by
        simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds
          (h := 0) F.logBounds.zero_mem (zero_mem _)
      add_mem' hq hq' := 𝒱.add_mem_adelicLogBounds hq hq' (by simp) }
  have wired (p) : ∃ z, (boolEdgeWire O 0 p, z) ∈ impliedBounds U :=
    ⟨_, le_impliedBounds
      (𝒱.add_massCoeff_mul_mem_adelicLogBounds (p := F.dist 0 p * log 2) (by simp)
      (wire_identityTensor_mem_logMassBounds ..))⟩
  have cost : (∑ b, boolEdgeWire O (a b) (a b + v b), (∑ b, (ν (v b) - 1)) * log 2) ∈
      impliedBounds U :=
    mem_impliedBounds_of_forall_lt (exists_mem_impliedBounds 0 wired) fun f below => by
      simpa [← exp_sum, ← sum_mul, log_pos] using short f below
  obtain ⟨η, pos, small⟩ : ∃ η > (0 : ℝ), Fintype.card B * η < 1 := exists_pos_mul_lt one_pos _
  let x (b t) := bif t then a b + v b else a b
  choose e e' straight using fun b =>
    ν.exists_nearly_straight_paths (v b) (Set.finite_range (uncurry x)) (half_pos pos)
  let ℓ (b) := F.dist (e b) (e' b) + η / 2
  have jump (b c t) : F.dist (e b) (x c t) + F.dist (x c t + v b) (e' b) ≤ ℓ b - ν (v b) := by
    simp only [ℓ, dist_eq]
    linarith! [straight b _ ⟨(c, t), rfl⟩]
  have through (b c t) : F.dist (e b) (x c t) + F.dist (x c t) (e' b) ≤ ℓ b := by
    grw [F.dist_triangle _ (x c t + v b) (e' b), dist_eq (x c t), add_sub_cancel_left]
    linarith [jump b c t]
  obtain ⟨goods, valued, finite, cheap : _ ≼ 𝒱.adelicLogBounds goods⟩ := 𝒱.exists_finite_of_rel cost
  let priced (p q) := (boolEdgeWire O p q, F.dist p q * log 2)
  let C := goods ∪ (.range (fun (b, c, t) => priced (e b) (x c t)) ∪
    .range fun (b, c, t) => priced (x c t) (e' b))
  have bounds : insert 0 C ⊆ F.logBounds := Set.insert_subset (zero_mem _)
    (Set.union_subset valued (by simp [priced, Set.range_subset_iff]))
  have woven := eventually_mem_wordBounds (C := C) small
    (fun b c t => .inr (.inl ⟨(b, c, t), rfl⟩)) (fun b c t => .inr (.inr ⟨(b, c, t), rfl⟩))
    through (fun b => jump b b false) (𝒱.rel_adelicLogBounds_mono cheap Set.subset_union_left)
  have read : (∑ b, boolEdgeWire O (e b) (e' b), (∑ b, (ℓ b - η)) * log 2) ≼
      (2 * Fintype.card B + 1) • insert 0 C :=
    rel_of_eventually_mem_wordBounds (finite.union (Set.toFinite _))
      (fun _ => Weave.le_card_position) woven
  have closer : ∑ b, F.dist (e b) (e' b) ≤ ∑ b, (ℓ b - η) := by
    simpa [← exp_sum, ← sum_mul, log_pos] using F.obeys.le_exp read (nsmul_subset bounds)
  refine closer.not_gt (sum_lt_sum_of_nonempty univ_nonempty fun b _ => ?_)
  linarith [show ℓ b = F.dist (e b) (e' b) + η / 2 from rfl]

end Tensor
