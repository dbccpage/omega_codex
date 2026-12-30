import Aleph.«1.2.0.0.43.RetentionAndRefusal»
namespace LggrFiniteDecoderRecovery
open OmegaCodex.RetentionAndRefusal
 def CollisionOn {X A B : Type} (H : List X) (p : X → A) (q : X → B) : Prop :=
  ∃ x ∈ H, ∃ y ∈ H, p x = p y ∧ q x ≠ q y
 theorem recover_finite_decoder_or_collision {X A B : Type} [DecidableEq A] [DecidableEq B]
    (H : List X) (p : X → A) (q : X → B) :
    ((∀ x ∈ H, decodeFin H p (fun x => some (q x)) none (p x) = some (q x)) ∧
     (∀ a, decodeFin H p (fun x => some (q x)) none a ≠ none ↔ ∃ x ∈ H, p x = a)) ∨
      CollisionOn H p q := by
  letI : Decidable (CollisionOn H p q) := inferInstanceAs (Decidable (∃ x ∈ H, ∃ y ∈ H, p x = p y ∧ q x ≠ q y))
  if hc : CollisionOn H p q then exact Or.inr hc else
   apply Or.inl
   have hf : ∀ x ∈ H, ∀ y ∈ H, p x = p y → some (q x) = some (q y) := by
    intro x hx y hy hp
    by_cases hq : q x = q y
    · exact congrArg some hq
    · exact False.elim (hc ⟨x,hx,y,hy,hp,hq⟩)
   have exactOn := fiber_const_implies_decodeFin_exact H p (fun x => some (q x)) none hf
   refine ⟨exactOn, ?_⟩
   intro a
   constructor
   · intro hn
     if ha : ∃ x ∈ H, p x = a then exact ha else
      apply False.elim
      exact hn (rt10_decodeFin_off_image_eq_default H p (fun x => some (q x)) none a (fun x hx eq => ha ⟨x,hx,eq⟩))
   · rintro ⟨x,hx,rfl⟩
     rw [exactOn x hx]
     exact Option.some_ne_none _
 theorem decoder_excludes_collision {X A B : Type} (H : List X) (p : X → A) (q : X → B)
    (d : A → Option B) (hd : ∀ x ∈ H, d (p x) = some (q x)) : ¬ CollisionOn H p q := by
  rintro ⟨x,hx,y,hy,hp,hq⟩
  have eq := decode_implies_fiber_const H p (fun x => some (q x)) ⟨d,hd⟩ x hx y hy hp
  exact hq (Option.some.inj eq)
#print axioms recover_finite_decoder_or_collision
#print axioms decoder_excludes_collision
end LggrFiniteDecoderRecovery
