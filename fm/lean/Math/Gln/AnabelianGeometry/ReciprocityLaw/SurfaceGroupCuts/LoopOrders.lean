import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Gluing

def word {G : Type} [Group G] (h : List (G × G)) (c : List G) : G :=
  (h.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod * c.prod

def LoopOrders : Prop :=
  ∀ g n N : ℕ, 0 < N → 0 < n → 2 < 2 * g + n → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
    (a b : Fin g → Q) (c : Fin n → Q), surfaceWord a b c = 1 ∧ ∀ i, orderOf (c i) = N

variable {P : Type} [Group P] [Finite P]

theorem exists_equiv_cycles {x : P} {N : ℕ} (hx : orderOf x = N) :
    ∃ e : ZMod N × Fin (Nat.card P / N) ≃ P, ∀ k i, e (k + 1, i) = x * e (k, i) := by
  subst hx
  have pos := orderOf_pos x
  have : NeZero (orderOf x) := ⟨pos.ne'⟩
  obtain ⟨T, hT, -⟩ := (Subgroup.zpowers x).exists_isComplement_right 1
  have card : Nat.card T = Nat.card P / orderOf x := by
    rw [← hT.card_mul_card, SetLike.coe_sort_coe, Nat.card_zpowers, Nat.mul_div_cancel_left _ pos]
  let f (k : ZMod (orderOf x)) : Subgroup.zpowers x := ⟨x ^ k.val, Subgroup.npow_mem_zpowers ..⟩
  have hf : f.Bijective := (Nat.bijective_iff_injective_and_card f).2
    ⟨fun k l h => ZMod.val_injective _
      (pow_injOn_Iio_orderOf k.val_lt l.val_lt (congrArg Subtype.val h)),
      by rw [Nat.card_zmod, Nat.card_zpowers]⟩
  refine ⟨((Equiv.ofBijective f hf).prodCongr (Finite.equivFinOfCardEq card).symm).trans
    (.ofBijective _ hT), fun k i => ?_⟩
  have : x ^ (k + 1).val = x * x ^ k.val := by
    rw [← pow_succ', pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]
    simp
  exact (congrArg (· * _) this).trans (mul_assoc ..)

theorem isConj_toPermHom {x y : P} (h : orderOf x = orderOf y) :
    IsConj (MulAction.toPermHom P P x) (MulAction.toPermHom P P y) := by
  obtain ⟨e, he⟩ := exists_equiv_cycles h
  obtain ⟨f, hf⟩ := exists_equiv_cycles (x := y) rfl
  refine isConj_iff.2 ⟨e.symm.trans f, mul_inv_eq_of_eq_mul (Equiv.ext fun z => ?_)⟩
  obtain ⟨⟨k, i⟩, rfl⟩ := e.surjective z
  simp [← he, hf]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Gluing
