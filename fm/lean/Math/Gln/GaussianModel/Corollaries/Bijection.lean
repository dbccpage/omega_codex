import Gln.GaussianModel.Corollaries.Irreducible
import Gln.GaussianModel.AllRanks.CuspForms.RankOne

namespace ModelCorollaries.Statement

open GaussianFoundations Filter LanglandsGroupTheory Matrix
open GaussianFoundations.Ideles (Place)
open Automorphic (IsChar)

theorem exists_equiv_quot {A B : Type} {r : A → A → Prop} {s : B → B → Prop} {R : A → B → Prop} (total : ∀ a, ∃ b, R a b) (onto : ∀ b, ∃ a, R a b)
    (left : ∀ {a a' b}, R a b → (r a a' ↔ R a' b)) (right : ∀ {a b b'}, R a b → (s b b' ↔ R a b')) :
    ∃ e : Quot r ≃ Quot s, ∀ a b, e (Quot.mk _ a) = Quot.mk _ b ↔ R a b := by
  choose f p using total
  choose g q using onto
  have back {a b b'} (h : s b b') (k : R a b') : R a b := (left (q b)).1 ((left ((right (q b)).1 h)).2 k)
  exact ⟨⟨Quot.map f fun a a' h => (right ((left (p a)).1 h)).2 (p a'), Quot.map g fun b b' h => (left ((right (q b)).1 h)).2 (q b'),
    Quot.ind fun a => Quot.sound ((left (q _)).2 (p a)), Quot.ind fun b => Quot.sound ((right (p _)).2 (q b))⟩, fun a b =>
    ⟨fun e => (congrArg (Quot.lift (R a) fun _ _ h => propext ⟨fun k => (right k).1 h, back h⟩) e).mp (p a), fun h => Quot.sound ((right (p a)).2 h)⟩⟩

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z}
  {Λ : Labels K E} {n : ℕ} {ρ : Rep Λ.group n} {l : Multiset (CuspFormAnyRank E)}

theorem Corresponds.rank (c : Corresponds Λ ρ fun v => l.bind (·.params v)) : (l.map CuspFormAnyRank.n).sum = n :=
  c.card.exists.elim fun v e => by simpa [CuspFormAnyRank.params, Function.comp_def] using e

variable [Integers.Large L] (forward : Forward E) (h : Equipped L) (a : IsAbsolute K)
include forward h a

theorem Forward.nonempty : Nonempty (Labels K E) := (forward 1 le_rfl (Grand.Cusp.eigenformsExist E 1).some L Θ Z K h a).1

variable (Λ) in
theorem Forward.exists_rep (π : CuspFormAnyRank E) : ∃ ρ : Rep Λ.group π.n, Corresponds Λ ρ π.params ∧ IsIrreducible fun g => (ρ g).1 :=
  ((forward _ π.pos π.form L Θ Z K h a).2 Λ).imp fun _ => .imp_right (.intro π.pos)

variable (Λ l) in
theorem Forward.exists_char :
    ∃ f, IsChar (l.map CuspFormAnyRank.n).sum f ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → f u = (l.bind (·.params v)).sum := by
  induction l using Multiset.induction with
  | empty => exact ⟨_, Automorphic.isChar_const 0, by simp⟩
  | cons π l ih =>
    obtain ⟨f, c, e⟩ := ih
    obtain ⟨σ, k, -⟩ := forward.exists_rep Λ h a π
    refine ⟨_, by rw [Multiset.map_cons, Multiset.sum_cons]; exact (isChar_mat σ).add c, (e.and k).mono fun v e u fr => ?_⟩
    rw [Multiset.cons_bind, Multiset.sum_add, ← e.1 u fr, ← e.2.2 u fr, ← trace_eq_sum_roots_charpoly]; rfl

theorem Corresponds.card_eq_one (c : Corresponds Λ ρ fun v => l.bind (·.params v)) : l.card = 1 ↔ IsIrreducible fun g => (ρ g).1 := by
  refine ⟨fun one => ?_, fun i => ?_⟩
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 one
    obtain rfl : π.n = n := by simpa using c.rank
    obtain ⟨σ, k, i⟩ := forward.exists_rep Λ h a π
    obtain ⟨U, e⟩ := i.iso (c.trace_eq k (by simp))
    exact i.of_semiconj (Unitary.toUnits U) fun g => congrArg Subtype.val (eq_mul_inv_iff_mul_eq.1 (e g)).symm
  induction l using Multiset.induction with
  | empty => exact absurd c.rank i.1.ne
  | cons π s =>
    obtain ⟨f, p, x⟩ := forward.exists_char Λ {π} h a
    obtain ⟨f', q, y⟩ := forward.exists_char Λ s h a
    have := (i.not_sum p q (chebotarev (isChar_mat ρ) (p.add q) (by
      filter_upwards [c, x, y] with v c x y u fr
      simp [trace_eq_sum_roots_charpoly, c.2 u fr, x u fr, y u fr]))).resolve_left (by simpa using π.pos.ne')
    simp [show s = 0 from Multiset.eq_zero_of_forall_notMem fun τ m => τ.pos.ne' (Multiset.sum_eq_zero_iff.1 this _ (Multiset.mem_map_of_mem _ m))]

variable (Λ) in
theorem bijection_of_converse (converse : Converse E) : TheoremB Λ := fun n pos => by
  refine exists_equiv_quot (fun f => ?_) (fun ρ => ?_) (fun c => ⟨c.congr, c.unique⟩) fun {f ρ σ} c => ⟨fun ⟨U, e⟩ => ?_, fun k => ?_⟩
  · obtain ⟨ρ, c, i⟩ := forward.exists_rep Λ h a ⟨n, pos, f⟩
    exact ⟨⟨ρ, i⟩, c⟩
  · obtain ⟨α, c⟩ := exists_corresponds ρ.1
    obtain ⟨l, e⟩ := converse h c.represents
    replace c := c.congr e
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 ((c.card_eq_one forward h a).2 ρ.2)
    obtain rfl : π.n = n := by simpa using c.rank
    exact ⟨π.form, c.congr (.of_forall fun _ => Multiset.singleton_bind ..)⟩
  · exact c.mono fun v c => ⟨c.1, fun u fr =>
      (roots_of_isConj ⟨Unitary.toUnits U, congrArg Subtype.val (eq_mul_inv_iff_mul_eq.1 (e u)).symm⟩).symm.trans (c.2 u fr)⟩
  · exact ρ.2.iso (k.trace_eq c (by simp))

end ModelCorollaries.Statement
