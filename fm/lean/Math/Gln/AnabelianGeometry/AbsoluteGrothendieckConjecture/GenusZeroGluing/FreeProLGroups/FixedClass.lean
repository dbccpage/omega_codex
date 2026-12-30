import Mathlib

namespace AbsoluteGrothendieck.GenusZeroProLGluing
section
variable {P : Type} [Group P] {A : Type} [AddCommGroup A]

def rightTranslationHom₃ (a : P) : (P → A) →+ (P → A) where
  toFun w x := w (x * a)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rightTranslationHom_apply (a : P) (w : P → A) (x : P) : rightTranslationHom₃ a w x = w (x * a) := rfl

def translationDiff (a : P) (w : P → A) : P → A := fun x => w (x * a) - w x

def quotientRightTranslation (W : AddSubgroup (P → A)) (hW : ∀ (a : P) (w : P → A), w ∈ W → rightTranslationHom₃ a w ∈ W) :
    MulAction P ((P → A) ⧸ W) where
  smul a := QuotientAddGroup.map W W (rightTranslationHom₃ a) (fun w hw => AddSubgroup.mem_comap.2 (hW a w hw))
  one_smul q := by
    induction q using QuotientAddGroup.induction_on with
    | H w =>
      show QuotientAddGroup.map W W (rightTranslationHom₃ 1) _ (w : (P → A) ⧸ W) = w
      rw [QuotientAddGroup.map_mk]
      congr 1
      funext x; simp [rightTranslationHom_apply]
  mul_smul a b q := by
    induction q using QuotientAddGroup.induction_on with
    | H w =>
      show QuotientAddGroup.map W W (rightTranslationHom₃ (a * b)) _ (w : (P → A) ⧸ W) =
        QuotientAddGroup.map W W (rightTranslationHom₃ a) _ (QuotientAddGroup.map W W (rightTranslationHom₃ b) _ (w : (P → A) ⧸ W))
      rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk]
      congr 1
      funext x; simp [rightTranslationHom_apply, mul_assoc]

theorem exists_not_mem_translationDiff_mem (l : ℕ) [Fact l.Prime] [Finite P] (hP : IsPGroup l P) [Finite A] {e : ℕ}
    (hA : Nat.card A = l ^ e) (W : AddSubgroup (P → A))
    (hW : ∀ (a : P) (w : P → A), w ∈ W → rightTranslationHom₃ a w ∈ W) (hne : W ≠ ⊤) :
    ∃ w : P → A, w ∉ W ∧ ∀ a : P, translationDiff a w ∈ W := by
  letI := quotientRightTranslation W hW
  have hl : l.Prime := Fact.out
  have hcV : Nat.card (P → A) = l ^ (e * Nat.card P) := by rw [Nat.card_fun, hA, pow_mul]
  have hdvd : Nat.card ((P → A) ⧸ W) ∣ l ^ (e * Nat.card P) := by
    rw [← hcV, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W]
    exact dvd_mul_right _ _
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hne
    rw [pow_zero] at hm
    have hs : Subsingleton ((P → A) ⧸ W) := (Nat.card_eq_one_iff_unique.1 hm).1
    refine eq_top_iff.2 fun w _ => ?_
    have : ((w : (P → A) ⧸ W)) = ((0 : P → A) : (P → A) ⧸ W) := Subsingleton.elim _ _
    simpa using (QuotientAddGroup.eq_zero_iff w).1 (this.trans (QuotientAddGroup.mk_zero W))
  have hmod := hP.card_modEq_card_fixedPoints ((P → A) ⧸ W)
  have hl1 : l ∣ Nat.card (MulAction.fixedPoints P ((P → A) ⧸ W)) := by
    refine (Nat.ModEq.dvd_iff hmod (dvd_refl l)).1 ?_
    rw [hm]; exact dvd_pow_self l hm0
  by_contra hno
  push_neg at hno
  have hfix : MulAction.fixedPoints P ((P → A) ⧸ W) = {0} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨fun a => ?_, fun q hq => ?_⟩
    · show QuotientAddGroup.map W W (rightTranslationHom₃ a) _ (0 : (P → A) ⧸ W) = 0
      exact map_zero _
    · induction q using QuotientAddGroup.induction_on with
      | H w =>
        by_contra h0
        have hw : w ∉ W := fun h => h0 ((QuotientAddGroup.eq_zero_iff w).2 h)
        obtain ⟨a, ha⟩ := hno w hw
        apply ha
        have h1 : QuotientAddGroup.map W W (rightTranslationHom₃ a) _ (w : (P → A) ⧸ W) = w := hq a
        rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq] at h1
        have e2 : translationDiff a w = -(-(rightTranslationHom₃ a w) + w) := by
          funext x; simp only [translationDiff, rightTranslationHom_apply, Pi.add_apply, Pi.neg_apply]; abel
        rw [e2]; exact neg_mem h1
  rw [hfix, Nat.card_unique] at hl1
  exact hl.one_lt.ne' (Nat.dvd_one.1 hl1)

end
end AbsoluteGrothendieck.GenusZeroProLGluing
