import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

open PadicSections.G.FiniteLevelTraceDefs

section Act

variable (R Q ι : Type) [CommRing R] [Group Q]

def leftTranslationMulAut : Q →* MulAut (Multiplicative (Q × ι → R)) where
  toFun q := AddEquiv.toMultiplicative
    { toFun := leftTranslationProdRep R Q ι q
      invFun := leftTranslationProdRep R Q ι q⁻¹
      left_inv := fun p => by ext c; simp
      right_inv := fun p => by ext c; simp
      map_add' := fun p p' => by simp }
  map_one' := by ext p c; simp [AddEquiv.toMultiplicative]
  map_mul' q q' := by ext p c; simp [AddEquiv.toMultiplicative]

lemma toAdd_leftTranslationMulAut (q : Q) (p : Multiplicative (Q × ι → R)) :
    Multiplicative.toAdd (leftTranslationMulAut R Q ι q p) = leftTranslationProdRep R Q ι q (Multiplicative.toAdd p) := rfl

abbrev GroupRingSemidirectProduct := Multiplicative (Q × ι → R) ⋊[leftTranslationMulAut R Q ι] Q

instance [Finite Q] [Finite ι] [Finite R] : Finite (GroupRingSemidirectProduct R Q ι) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

lemma card_groupRingSemidirectProduct [Finite Q] [Finite ι] [Finite R] :
    Nat.card (GroupRingSemidirectProduct R Q ι) = Nat.card R ^ (Nat.card Q * Nat.card ι) * Nat.card Q := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_prod]

end Act

section Lvl

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

open Classical in
theorem lvl_exists (l : ℕ) (hl : l.Prime) {d : ℕ} (x : Fin d → D) (hP : CgProL l D)
    (hF : CgFreeOn l x) (U : Subgroup D) [hN : U.Normal] (hU : IsOpen (U : Set D))
    [Finite (D ⧸ U)] (m : ℕ) :
    ∃ z : D → ((D ⧸ U) × Fin d → ZMod (l ^ m)),
      (∀ g h, z (g * h) = z g + quotientTranslationRep (ZMod (l ^ m)) U d g (z h)) ∧
      (∀ i, z (x i) = Pi.single ((1 : D ⧸ U), i) 1) ∧
      ∃ V : Subgroup D, IsOpen (V : Set D) ∧ ∀ v ∈ V, z v = 0 := by
  classical
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨k, hk⟩ := hP U hN hU
  have hQ : Nat.card (D ⧸ U) = l ^ k := hk
  have hp : IsPGroup l (GroupRingSemidirectProduct (ZMod (l ^ m)) (D ⧸ U) (Fin d)) := by
    apply IsPGroup.of_card (n := m * (l ^ k * d) + k)
    rw [card_groupRingSemidirectProduct, hQ, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul,
      ← pow_add]
  obtain ⟨φ, hker, hφx⟩ := hF.2 (GroupRingSemidirectProduct (ZMod (l ^ m)) (D ⧸ U) (Fin d)) hp
    (fun i => ⟨Multiplicative.ofAdd (Pi.single ((1 : D ⧸ U), i) 1), (x i : D ⧸ U)⟩)
  have hright : (SemidirectProduct.rightHom).comp φ = QuotientGroup.mk' U := by
    apply hom_eq hF.1
    · apply Subgroup.isOpen_mono _ hker
      intro v hv
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at hv ⊢
      rw [hv, map_one]
    · rw [QuotientGroup.ker_mk']; exact hU
    · intro i
      simp [hφx]
  have hr : ∀ g, (φ g).right = (g : D ⧸ U) := fun g => by
    have := congrArg (fun f => f g) hright
    simpa using this
  refine ⟨fun g => Multiplicative.toAdd (φ g).left, ?_, ?_, φ.ker, hker, ?_⟩
  · intro g h
    simp only [map_mul, SemidirectProduct.mul_left, toAdd_mul, toAdd_leftTranslationMulAut, hr]
    rfl
  · intro i
    simp [hφx]
  · intro v hv
    rw [MonoidHom.mem_ker] at hv
    simp [hv]

end Lvl

end SemidirectIntRepresentation
end G
end PadicSections
