import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.DifferenceUniqueness

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable (l : ℕ) [Fact l.Prime]

def zmodFunTranslation (k : ℕ) (P : Type) [Group P] : P →* MulAut (P → Multiplicative (ZMod (l ^ k))) where
  toFun h :=
    { toFun := fun a q => a (q * h)
      invFun := fun a q => a (q * h⁻¹)
      left_inv := fun a => by funext q; simp
      right_inv := fun a => by funext q; simp
      map_mul' := fun a b => rfl }
  map_one' := by ext a q; simp
  map_mul' h h' := by ext a q; simp [mul_assoc]

theorem zmodFunTranslation_apply (k : ℕ) (P : Type) [Group P] (h : P) (a : P → Multiplicative (ZMod (l ^ k)))
    (q : P) : zmodFunTranslation l k P h a q = a (q * h) := rfl

abbrev zmodWreathProduct₃ (k : ℕ) (P : Type) [Group P] :=
  SemidirectProduct (P → Multiplicative (ZMod (l ^ k))) P (zmodFunTranslation l k P)

theorem finite_and_isPGroup_wreathProduct (k : ℕ) (P : Type) [Group P] [Finite P] (hP : IsPGroup l P) :
    Finite (zmodWreathProduct₃ l k P) ∧ IsPGroup l (zmodWreathProduct₃ l k P) := by
  haveI : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  refine ⟨Finite.of_equiv _ SemidirectProduct.equivProd.symm, ?_⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := l) (G := P)).1 hP
  apply IsPGroup.of_card (n := k * Nat.card P + n)
  rw [SemidirectProduct.card, Nat.card_fun, hn, pow_add, pow_mul]
  congr 2
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (l ^ k)) ≃ ZMod (l ^ k)),
    Nat.card_zmod]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_locallyConstant_basis_diff {r : ℕ} {b : Fin r → F} (hF : Fre l b) (k : ℕ) (h : Fin r → F → ZMod (l ^ k))
    (hh : ∀ i, IsLocallyConstant (h i)) :
    ∃ c : F → ZMod (l ^ k), IsLocallyConstant c ∧ c 1 = 0 ∧ ∀ i y, c (y * b i) = c y + h i y := by
  obtain ⟨U, hUn, hUo, hU⟩ := exists_open_normal_invariant h hh
  have := hUn
  obtain ⟨hfin, hpg, hlc⟩ := open_normal_quotient_isPGroup l hF.1 U hUo
  obtain ⟨hWf, hWp⟩ := finite_and_isPGroup_wreathProduct l k (F ⧸ U) hpg
  let φ : Fin r → F ⧸ U → Multiplicative (ZMod (l ^ k)) :=
    fun i q => Multiplicative.ofAdd (h i (Quotient.out q))
  have hφ : ∀ i (y : F), φ i (y : F ⧸ U) = Multiplicative.ofAdd (h i y) := fun i y => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U y
    simp only [φ]
    congr 1
    rw [show Quotient.out (y : F ⧸ U) = y * u from hu, hU i y u u.2]
  obtain ⟨t, ⟨htlc, htb⟩, -⟩ := hF.2 (zmodWreathProduct₃ l k (F ⧸ U)) hWp fun i => ⟨φ i, (b i : F ⧸ U)⟩
  have hr : (SemidirectProduct.rightHom).comp t = QuotientGroup.mk' U :=
    locallyConstant_hom_ext_of_basis l hF _ hpg _ _ (by rw [MonoidHom.coe_comp]; exact htlc.comp _) hlc fun i => by simp [htb]
  refine ⟨fun y => Multiplicative.toAdd ((t y).left 1),
    htlc.comp (fun w : zmodWreathProduct₃ l k (F ⧸ U) => Multiplicative.toAdd (w.left 1)), by simp, fun i y => ?_⟩
  have hy : (t y).right = (y : F ⧸ U) := DFunLike.congr_fun hr y
  simp only [map_mul, SemidirectProduct.mul_left, htb i, Pi.mul_apply, toAdd_mul]
  congr 1
  rw [zmodFunTranslation_apply, hy, one_mul, hφ, toAdd_ofAdd]

end
end AbsoluteGrothendieck.GenusZeroProLGluing
