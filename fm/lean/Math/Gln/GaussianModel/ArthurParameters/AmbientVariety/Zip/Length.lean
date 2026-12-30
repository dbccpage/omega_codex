import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.CanonicalFiltration
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.Inversions

noncomputable section

namespace ArthurParameters.Ambient.Zip

open Matrix Finset

variable {K Q : Type} [Field K] {N : ℕ}

def stab (K : Type) [Field K] (A : Q → Finset (Fin N)) : Submodule K (Matrix (Fin N) (Fin N) K) := supp K fun i j => ∀ s, j ∈ A s → i ∈ A s

theorem mem_stab {A : Q → Finset (Fin N)} {X} : X ∈ stab K A ↔ ∀ s, Sends X (A s) (A s) :=
  ⟨fun h s i n j m => h i j fun k => n (k s m), fun h i j n => by push Not at n; obtain ⟨s, m, n⟩ := n; exact h s i n j m⟩

@[simps] def conj (g : GL (Fin N) K) : Module.End K (Matrix (Fin N) (Fin N) K) := ⟨⟨fun X => g.1 * X * g⁻¹.1, by simp [mul_add, add_mul]⟩, by simp⟩

theorem conj_conj (g h : GL (Fin N) K) (X) : conj g (conj h X) = conj (g * h) X := by simp [mul_assoc]

theorem conj_inv (g : GL (Fin N) K) (X) : conj g⁻¹ (conj g X) = X := by rw [conj_conj]; simp

namespace Shape.Kind

variable {𝔗 : Shape} (τ : 𝔗.Kind) {τ' : 𝔗.Kind} {x y : 𝔗.Point K}

def length : ℕ := ∑ l, pairs fun a b => (∀ s, b ∈ τ.J l s → a ∈ τ.J l s) ∧ b ∈ 𝔗.C l ∧ a ∉ 𝔗.C l

def Splits (x : 𝔗.Point K) : Prop := ∀ l s, Sends (x l).1 (τ.A l s) (τ.J l s)

def Kept (γ : 𝔗.Iso x y) : Prop := ∀ l s b, Sends (γ.h l).1 (cut (𝔗.C l) b (τ.J l s)) (cut (𝔗.C l) b (τ.J l s))

theorem sends_of_link {l X} {Y : Matrix _ _ K} (h : Link (𝔗.C l) (𝔗.p ^ 𝔗.e l) X Y)
    (k : ∀ s b, Sends X (cut (𝔗.C l) b (τ.J l s)) (cut (𝔗.C l) b (τ.J l s))) : ∀ s, Sends Y (τ.A (!l) s) (τ.A (!l) s) :=
  𝔗.M.induction (τ.start _ ▸ sends_empty) fun _ s _ => τ.next .. ▸ h.sends (k s _)

variable {τ}

theorem Kept.sends {γ : 𝔗.Iso x y} (k : τ.Kept γ) (l s) : Sends (γ.Φ l).1 (τ.A l s) (τ.A l s) := by
  simpa using τ.sends_of_link (γ.link (!l)) (k _) s

theorem Splits.has (h : τ.Splits x) : τ.Has x := fun l s => (h l s).weak (τ.card l s)

theorem Splits.ne (h : τ.Splits x) : τ.hasse x ≠ 0 := τ.hasse_ne.2 fun l s => (h l s).minor_ne_zero_of_sends (τ.card l s)

variable [CharP K 𝔗.p]

structure IsCut (x : 𝔗.Point K) (𝔞 𝔢 : Bool → Submodule K (Matrix (Fin 𝔗.N) (Fin 𝔗.N) K)) : Prop where
  sends {l X} : X ∈ 𝔢 l → Sends X (𝔗.C l) (𝔗.C l)
  mem {l X Y} : Link (𝔗.C l) (𝔗.p ^ 𝔗.e l) X Y → X ∈ 𝔢 l → conj (x (!l)) Y ∈ 𝔞 (!l)

theorem Splits.length_le_rel (h : τ.Splits x) {𝔞 𝔢} (c : IsCut x 𝔞 𝔢) : τ.length ≤ ∑ l, rel (𝔞 l) (𝔢 l) := by
  let 𝔭 (l) := stab K fun _ : Unit => 𝔗.C l
  have ne := 𝔗.prime.out.ne_zero
  suffices k : ∀ l, rel (stab K (τ.J l)) (𝔭 l) + rel (stab K (τ.J (!l))) (𝔞 (!l)) ≤ rel (stab K (τ.J l)) (𝔞 l) + rel (𝔞 l) (𝔢 l) by
    rw [show τ.length = ∑ l, rel (stab K (τ.J l)) (𝔭 l) by simp [length, 𝔭, stab, rel_supp]]
    have a := k true; have b := k false
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at a b ⊢; omega
  refine fun l => le_trans ?_ (rel_triangle ..)
  rw [rel_split (Q := 𝔢 l) (R := 𝔭 l) fun X m => mem_stab.2 fun _ => c.sends m]
  let f : Matrix (Fin 𝔗.N) (Fin 𝔗.N) K →ₛₗ[iterateFrobenius K 𝔗.p (𝔗.e l)] Matrix (Fin 𝔗.N) (Fin 𝔗.N) K :=
    { toFun X := (levi (𝔗.C l) X).map (· ^ 𝔗.p ^ 𝔗.e l)
      map_add' X Y := by ext i j; by_cases e : i ∈ 𝔗.C l ↔ j ∈ 𝔗.C l <;> simp [levi_apply, e, ne, add_pow_char_pow]
      map_smul' c X := by ext i j; simp [levi_apply, ne, mul_pow, iterateFrobenius_def] }
  refine Nat.add_le_add_left (rel_semi ((conj (x (!l))).comp f) (fun X m => c.mem (c.sends m).link m) fun R a b Z mZ => ?_) _
  obtain ⟨Y, m, rfl⟩ : ∃ Y ∈ stab K (τ.A (!l)), conj (x (!l)) Y = Z :=
    ⟨conj (x (!l))⁻¹ Z, mem_stab.2 fun s => (((h _ s).inv (τ.card ..).symm).mul (mem_stab.1 mZ s)).mul (h _ s), conj_inv (x (!l))⁻¹ Z⟩
  change Y ∈ R.comap (conj _)
  rw [matrix_eq_sum_single Y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  by_cases le : ∀ s, j ∈ τ.A (!l) s → i ∈ τ.A (!l) s
  swap; simp [m i j le]
  rw [← mul_one (Y i j), ← smul_eq_mul, ← smul_single]
  refine Submodule.smul_mem _ _ ?_
  replace le (b s) := le (𝔗.M.next b s)
  simp only [τ.next, Bool.forall_bool, cut_true, cut_false, mem_union, mem_inter, mem_compl] at le
  by_cases e : i ∈ 𝔗.C l ↔ j ∈ 𝔗.C l
  · have k : f (single i j 1) = single i j 1 := by ext u v; simp [f, levi_apply, single_apply, ne]; grind
    refine k ▸ b ⟨mem_stab.2 fun s u n v m => ite_eq_right ?_, mem_stab.2 fun _ u n v m => ite_eq_right ?_⟩ <;> rintro ⟨rfl, rfl⟩
    exacts [by have := le.1 s; have := le.2 s; tauto, n (e.2 m)]
  · have := le.2 𝔗.M.start
    simp only [τ.J_start, notMem_empty, false_or] at this
    refine a (c.mem (X := 0) ⟨by simp [Sends], fun u n v m => ite_eq_right ?_, fun u v k => (ite_eq_right ?_).trans (by simp [ne])⟩ (zero_mem _)) <;>
      rintro ⟨rfl, rfl⟩
    exacts [n (mem_compl.2 (this (mem_compl.1 m))), e k]

theorem Splits.length_le_cut (h : τ.Splits x) (γ : 𝔗.Iso x y) {𝔞 𝔢} (c : IsCut y 𝔞 𝔢) : τ.length ≤ ∑ l, rel (𝔞 l) (𝔢 l) := by
  refine (h.length_le_rel (𝔞 := fun l => (𝔞 l).comap (conj (γ.h l))) (𝔢 := fun l => (𝔢 l).comap (conj (γ.h l)))
    ⟨fun {l X} m => ?_, fun {l X Y} k m => ?_⟩).trans (sum_le_sum fun l _ => rel_semi (conj (γ.h l)⁻¹) (fun X m => ?_) fun R _ k X m => ?_)
  · rw [← conj_inv (γ.h l) X]; exact ((γ.link l).left.inv.mul (c.sends m)).mul (γ.link l).left
  · rw [Submodule.mem_comap, conj_conj, ← γ.eq, ← conj_conj]; exact c.mem (((γ.link l).mul k).mul (γ.link l).inv) m
  · rwa [← conj_inv (γ.h l)⁻¹ X] at m
  · rw [← conj_inv (γ.h l) X]; exact k m

theorem Has.exists_bruhat (h : τ.Has x) : ∃ y, Nonempty (𝔗.Iso x y) ∧ ∃ B : Bool → 𝔗.M.Q → Finset (Fin 𝔗.N),
    (∀ l s t, τ.A l s ⊆ τ.A l t → B l s ⊆ B l t) ∧ (∀ l s, Sends (y l).1 (τ.A l s) (B l s)) ∧ (∀ l s, Moves (𝔗.C l) (B l s) (τ.J l s)) ∧
      (τ.hasse x ≠ 0 ↔ B = τ.J) := by
  choose g B tri mono sends card using fun l => exists_triangular (place_injective (𝔗.C l)) (x l) fun s t => (τ.lower l s).chain (τ.lower l t)
  have low {l A} (k : Lower (𝔗.C l) A) : Sends (g l)⁻¹.1 A A := .inv fun i n j m => tri l i j (not_le.1 (n <| k i j · m))
  obtain ⟨y, γ, e⟩ := exists_iso x (h := fun l => (g l)⁻¹) fun l => low lower_self
  have kept : τ.Kept γ := fun l s b => e ▸ low ((τ.std l s).lower b)
  have eq (l) := eq_mul_inv_of_mul_eq (γ.eq l)
  have has : τ.Has y := fun l s => eq l ▸ ((h l s).mul_left (kept l s)).mul_right (kept.sends l s).inv
  replace sends (l s) : Sends (y l).1 (τ.A l s) (B l s) := by rw [eq, e]; exact (sends l s).mul (kept.sends l s).inv
  have back (l s) := (sends l s).inv (card l s).symm
  have sub {l A B} (k : Sends ((y l).1 * (y l)⁻¹.1) A B) : A ⊆ B := fun i m => by_contra fun n => by simpa using k i n i m
  refine ⟨y, ⟨γ⟩, B, mono, sends, fun l s => ⟨sub ((sends l s).mul (has l s).lower), sub ((has l s).upper.mul (back l s)), by rw [card, τ.card]⟩,
    fun ne => funext₂ fun l s => eq_of_subset_of_card_le (fun i m => by_contra fun n => ?_) (by rw [card, τ.card]), ?_⟩
  · have k := (Meets.mk ((h l s).mul_left (kept l s)) ((h l s).ne_mul (kept l s) (γ.link l).left (τ.hasse_ne.1 ne l s)) (τ.std l s)).mul_right
      (kept.sends l s).inv
    rw [← eq] at k
    simpa using k.ne_iff.1 k.ne _ ((back l s).mulVec (within_single m))
      (within_single ((mem_union.1 (sub (k.upper.mul (back l s)) m)).resolve_left n)) i (by simp [n])
  · rintro rfl
    refine τ.hasse_ne.2 fun l s => ?_
    have := (Meets.mk (has l s) ((sends l s).minor_ne_zero_of_sends (card l s)) (τ.std l s)).mul_right (kept.sends l s)
    simpa only [γ.eq, inv_mul_cancel_left] using this.ne_mul (fun b => (kept l s b).inv) (γ.link l).left.inv this.ne

theorem Has.exists_splits (h : τ.Has x) (n : τ.hasse x ≠ 0) : ∃ y, Nonempty (𝔗.Iso y x) ∧ τ.Splits y := by
  obtain ⟨y, ⟨γ⟩, B, -, s, -, e⟩ := h.exists_bruhat
  obtain rfl := e.1 n
  exact ⟨y, ⟨γ.symm⟩, s⟩

theorem Splits.length_lt (h : τ.Splits x) (γ : 𝔗.Iso x y) (has : τ'.Has y) (zero : τ'.hasse y = 0) : τ.length < τ'.length := by
  obtain ⟨z, ⟨δ⟩, B, mono, sends, moves, e⟩ := has.exists_bruhat
  let E (l) (s : 𝔗.M.Q × Bool) := cut (𝔗.C l) s.2 (τ'.J l s.1)
  have mid (l) : E l (𝔗.M.start, true) = 𝔗.C l := by simp [E, τ'.J_start]
  refine (h.length_le_cut (γ.trans δ) (𝔞 := fun l => stab K (B l)) (𝔢 := fun l => stab K (E l)) ⟨fun {l X} m => mid l ▸ mem_stab.1 m _,
    fun k m => mem_stab.2 fun s => ((sends _ s).mul (τ'.sends_of_link k (fun s b => mem_stab.1 m (s, b)) s)).mul
      ((sends _ s).inv (by rw [(moves ..).card, τ'.card]))⟩).trans_lt ?_
  have key (l) := pairs_le (n := fun s => #(τ'.A l s)) (r := fun a b => ¬∀ s, b ∈ E l s → a ∈ E l s)
    (fun s t k => have := (τ'.lower l s).subset (τ'.lower l t) (by simpa using k); ⟨mono l s t this, τ'.mono this⟩) (moves l) (by simp)
    (fun a n b m k => n (mid l ▸ k _ ((mid l).symm ▸ m))) fun a m b k => by_contra fun n => k (by simp [E, m, n])
  obtain ⟨l, ne⟩ := Function.ne_iff.1 (e.2 · zero)
  simp only [stab, rel_supp]
  refine lt_of_lt_of_le (b := ∑ l, pairs fun a b => (∀ s, b ∈ τ'.J l s → a ∈ τ'.J l s) ∧ ¬∀ s, b ∈ E l s → a ∈ E l s)
    (sum_lt_sum (fun l _ => (key l).elim le_of_lt fun e => by rw [e]) ⟨l, mem_univ _, (key l).resolve_right ne⟩)
    (sum_le_sum fun l _ => pairs_mono fun a b ⟨u, v⟩ => ⟨u, ?_⟩)
  push Not at v
  obtain ⟨⟨s, _ | _⟩, v⟩ := v <;> specialize u s <;> simp [E] at v <;> tauto

end Shape.Kind

end ArthurParameters.Ambient.Zip
