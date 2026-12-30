import Gln.GaussianModel.Arakelov.FlagBundles.ProjectiveBundles

noncomputable section
namespace Arakelov.Flag
open GaussianVarieties GaussianVarieties.Statement Submodule Function
open Module (finrank)
open Weil (space)
variable {X Y : Factor} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {r s : ℕ} {S T U : System X} {E F G : Family X J} {m n : Multiset (System X × System X)}
  {φ : X.points Qbar → (I → Qbar) →ₗ[Qbar] J → Qbar}

structure Step (E F : Family X J) (S T : System X) : Prop where
  left : Free S
  right : Free T
  sub : ∃ r, IsSub E r ∧ IsSub F (r + 1)
  out : ∃ (K : Type) (_ : Fintype K) (φ : _) (v : _ → K → _), ent v = T ∧ Over S φ ∧ ∀ x, F x ⊓ (φ x).ker = E x ∧ (F x).map (φ x) = Qbar ∙ v x

inductive Chain (E : Family X J) : Family X J → Multiset (System X × System X) → Prop
  | refl : Chain E E 0
  | step {F G : Family X J} {m : Multiset _} {S T : System X} : Chain E F m → Step F G S T → Chain E G ((S, T) ::ₘ m)

theorem IsSub.exists_step (h : IsSub E r) (k : IsSub F (r + 1)) (l : E ≤ F) : ∃ (n : ℕ) (T : _), Step E F (linear X ^ n) T := by
  obtain ⟨K, _, Q, ker⟩ := h.exists_ker
  have inf (x) : F x ⊓ (Q.at x).ker = E x := by rw [ker, inf_eq_right.2 (l x)]
  obtain ⟨v, f, e⟩ := (k.map (s := 1) Q.over .pow fun x => by have := finrank_parts (F x) (Q.at x); rw [inf, h.1, k.1] at this; omega).exists_line
  exact ⟨_, _, Free.linear.pow _, f, ⟨r, h, k⟩, K, ‹_›, _, v, rfl, Q.over, fun x => ⟨inf x, e x⟩⟩

namespace Step
variable (h : Step E F S T)
include h

theorem le : E ≤ F := have ⟨_, _, _, _, _, _, e⟩ := h.out; fun x => (e x).1.ge.trans inf_le_left

theorem back (g : Morphism Y X) : Step (E <| g ·) (F <| g ·) (back g S) (back g T) := have ⟨K, _, _, v, e, o, k⟩ := h.out
  ⟨h.left.back g, h.right.back g, h.sub.imp fun _ => And.imp (·.back g) (·.back g), K, ‹_›, _, _, e ▸ (back_ent (v := v) g).symm, o.back g, fun _ => k _⟩

theorem comap {G : Family X I} (b : IsSub G r) (o : Over U φ) (f : Free U) (l : ∀ x, F x ≤ (G x).map (φ x)) (rank : ∀ x, finrank Qbar (G x ⊓ (φ x).ker :) = s) :
    Step (fun x => G x ⊓ (E x).comap (φ x)) (fun x => G x ⊓ (F x).comap (φ x)) (S * U) T := by
  obtain ⟨n, p, q⟩ := h.sub; obtain ⟨K, _, ψ, v, e, o', k⟩ := h.out
  refine ⟨h.left.mul f, h.right, ⟨s + n, b.comap p o f (fun x => (h.le x).trans (l x)) rank, (b.comap q o f l rank :)⟩, K, ‹_›, _, v, e, o'.comp o, fun x => ⟨?_, ?_⟩⟩
  · rw [← (k x).1, inf_assoc]; rfl
  rw [map_comp, ← map_inf_eq_map_inf_comap, inf_eq_right.2 (l x), (k x).2]

end Step

namespace Chain
variable (h : Chain E F m)
include h

theorem trans (k : Chain F G n) : Chain E G (n + m) := by
  induction k with
  | refl => simpa
  | step _ s ih => simpa using ih.step s

theorem exists_plain : ∃ n, Chain E F n ∧ ∀ p ∈ n, ∃ n : ℕ, p.1 = linear X ^ n := by
  induction h with
  | refl => exact ⟨0, .refl, by simp⟩
  | step _ s ih =>
    obtain ⟨n, c, p⟩ := ih; obtain ⟨_, a, b⟩ := s.sub; obtain ⟨k, _, t⟩ := a.exists_step b s.le
    exact ⟨_, c.step t, Multiset.forall_mem_cons.2 ⟨⟨k, rfl⟩, p⟩⟩

theorem free : ∀ p ∈ m, Free p.1 ∧ Free p.2 := by
  induction h with
  | refl => simp
  | step _ s ih => exact Multiset.forall_mem_cons.2 ⟨⟨s.left, s.right⟩, ih⟩

theorem back (g : Morphism Y X) : Chain (E <| g ·) (F <| g ·) (m.map (.map (back g) (back g))) := by
  induction h with
  | refl => exact refl
  | step _ s ih => simpa using ih.step (s.back g)

theorem comap {G : Family X I} (b : IsSub G r) (o : Over U φ) (f : Free U) (l : ∀ x, F x ≤ (G x).map (φ x)) (rank : ∀ x, finrank Qbar (G x ⊓ (φ x).ker :) = s) :
    Chain (fun x => G x ⊓ (E x).comap (φ x)) (fun x => G x ⊓ (F x).comap (φ x)) (m.map (.map (· * U) id)) := by
  induction h with
  | refl => exact refl
  | step _ s ih => simpa using (ih fun x => (s.le x).trans (l x)).step (s.comap b o f l rank)

end Chain

theorem IsSub.exists_chain (h : IsSub E r) (k : IsSub F s) (l : E ≤ F) : ∃ (Y : _) (π : Morphism Y X) (m : _), Surjective π ∧ Chain (E <| π ·) (F <| π ·) m := by
  induction e : s - r generalizing X r with
  | zero =>
    obtain rfl : E = F := funext fun x => eq_of_le_of_finrank_le (l x) (by rw [h.1, k.1]; omega)
    exact ⟨X, Weil.ident X, 0, surjective_id, .refl⟩
  | succ n ih =>
    obtain ⟨Y, π, G, onto, b, le, -⟩ := h.exists_steps (s := n) (by convert k; omega) l
    obtain ⟨Z, g, m, onto', c⟩ := ih b (k.back π) (le · |>.2) (by omega)
    obtain ⟨_, _, s⟩ := (h.back π).exists_step b (le · |>.1)
    exact ⟨Z, Weil.comp π g, _, onto.comp onto', (Chain.refl.step (s.back g)).trans c⟩

theorem exists_chains {α : Type} (s : Finset α) {J : α → Type} [∀ a, Fintype (J a)] (E : ∀ a, Family X (J a)) :
    ∃ (Y : _) (π : Morphism Y X), Surjective π ∧ ∀ a ∈ s, ∀ r, IsSub (E a) r → ∃ m, Chain ⊥ (E a <| π ·) m := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨X, Weil.ident X, surjective_id, by simp⟩
  | insert a s _ ih =>
    obtain ⟨Y, π, onto, h⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases! b : ∀ r, ¬IsSub (E a) r; · exact ⟨Y, π, onto, by simp [b], h⟩
    obtain ⟨Z, g, m, onto', c⟩ := IsSub.bot.exists_chain (b.choose_spec.back π) bot_le
    exact ⟨Z, Weil.comp π g, onto.comp onto', fun _ _ => ⟨m, c⟩, fun a i r b => ⟨_, (h a i r b).choose_spec.back g⟩⟩

open Statement in
theorem aeval_mem_prod {σ ι : Type} [Fintype ι] {b : σ → ι} {v : X.points Qbar → σ → Qbar} {S : ι → System X} (mem : ∀ s, (v · s) ∈ S (b s)) {a f} (h : f ∈ forms b ℚ a) :
    (fun x => MvPolynomial.aeval (v x) f) ∈ ∏ i, S i ^ (a i).toNat := by
  classical
  refine forms.induction (p := fun a f => (fun x => MvPolynomial.aeval (v x) f) ∈ ∏ i, S i ^ (a i).toNat) h (by simpa using! fun _ => zero_mem _)
    (fun t => by simpa using ⟨t, rfl⟩) (fun _ _ _ p q => by simpa using! add_mem p q) fun a s f d p => ?_
  obtain rfl | z := eq_or_ne f 0; · simpa using! zero_mem _
  have : ∏ i, S i ^ ((a + hyper (b s)) i).toNat = (∏ i, S i ^ (a i).toNat) * ∏ i, if i = b s then S i else 1 :=
    .trans (Finset.prod_congr rfl fun i _ => by split_ifs with e <;> simp [hyper, e, Int.toNat_add (forms.nonneg d z _), pow_succ]) Finset.prod_mul_distrib
  rw [this]; simpa using! mul_mem_mul p (mem s)

theorem cellular_space (n) : Cellular (space n) := ⟨∑ i ∈ .range (n + 1), .X ^ i, .of_forall fun _ K _ _ _ => by
  rw [show (space n).points K = .univ from Set.eq_univ_of_forall fun _ _ => False.elim, Set.ncard_univ, Projectivization.card_of_finrank K _ (n := n + 1) (by simp)]; simp⟩

end Arakelov.Flag
