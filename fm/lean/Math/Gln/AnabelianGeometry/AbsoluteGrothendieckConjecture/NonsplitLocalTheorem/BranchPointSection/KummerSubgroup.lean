import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.RootsAtPlace

namespace AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.GA Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (O : Place (Qb p) T.KK)

def spK (e : T.E) : Prop := ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1

def spP (s : ℕ → T.KK) (e : T.E) : Prop :=
  spK T O e ∧ ∀ k, congruentToConstant O.1 (T.act e (s k) / s k) (1 : Qb p)

theorem tower_act_inv_act₂ (e : T.E) (z : T.KK) : T.act e⁻¹ (T.act e z) = z := by
  rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem tower_act_mul_apply (e e' : T.E) (z : T.KK) : T.act (e * e') z = T.act e (T.act e' z) := by
  rw [map_mul]; rfl

theorem preservesPlace_mul {e e' : T.E} (h : spK T O e) (h' : spK T O e') : spK T O (e * e') := fun z => by
  rw [tower_act_mul_apply, h', h]

theorem preservesPlace_inv {e : T.E} (h : spK T O e) : spK T O e⁻¹ := fun z => by
  rw [h (T.act e⁻¹ z), ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

theorem preservesPlace_one : spK T O 1 := fun z => by rw [map_one]; rfl

variable {s : ℕ → T.KK}

theorem fixesRoots_mul₂ (hs : ∀ k, s k ≠ 0) {e e' : T.E} (h : spP T O s e) (h' : spP T O s e') : spP T O s (e * e') := by
  refine ⟨preservesPlace_mul T O h.1 h'.1, fun k => ?_⟩
  have h1 := congruentToConstant_mul O.2.1 (congruentToConstant_act_one₂ T O h.1 (h'.2 k)) (h.2 k)
  have h2 : T.act e (T.act e' (s k) / s k) * (T.act e (s k) / s k) = T.act (e * e') (s k) / s k := by
    have : T.act e (s k) ≠ 0 := (map_ne_zero_iff _ (T.act e).injective).2 (hs k)
    rw [map_div₀, tower_act_mul_apply, div_mul_div_cancel₀ this]
  rwa [h2, mul_one] at h1

theorem fixesRoots_inv₂ (hs : ∀ k, s k ≠ 0) {e : T.E} (h : spP T O s e) : spP T O s e⁻¹ := by
  refine ⟨preservesPlace_inv T O h.1, fun k => ?_⟩
  have h1 := congruentToConstant_act_one₂ T O (preservesPlace_inv T O h.1) (h.2 k)
  rw [map_div₀, tower_act_inv_act₂] at h1
  have h2 := (congruentToConstant_inv O.2.1 one_ne_zero h1).2
  rwa [inv_div, inv_one] at h2

theorem fixesRoots_one₂ (hs : ∀ k, s k ≠ 0) : spP T O s 1 := by
  refine ⟨preservesPlace_one T O, fun k => ?_⟩
  have : T.act 1 (s k) = s k := by rw [map_one]; rfl
  rw [this, div_self (hs k)]; exact congruentToConstant_one

def spH (hs : ∀ k, s k ≠ 0) : Subgroup T.E where
  carrier := {e | spP T O s e}
  mul_mem' ha hb := fixesRoots_mul₂ T O hs ha hb
  one_mem' := fixesRoots_one₂ T O hs
  inv_mem' ha := fixesRoots_inv₂ T O hs ha

theorem eq_one_of_fixesRoots_of_right_eq_one₂ {t : T.M ⊤} (ht : IsUnif (placeBelow₅ T ⊤ O) t)
    (hsv : ∀ k, O.1.valuation (s k) ^ p ^ k = O.1.valuation (t : T.KK))
    {e : T.E} (he : (e : GroupCrossedProduct A).right = 1) (hP : spP T O s e) : e = 1 := by
  haveI := finiteDimensional_fixedField_top₅ T
  haveI := isGalois_over_fixedField₂ T ⊤
  have hp : p.Prime := Fact.out
  have hinl : GroupCrossedProduct.inl (e : GroupCrossedProduct A).left = (e : GroupCrossedProduct A) := (GroupCrossedProduct.eq_inl _ he).symm
  have hD : (e : GroupCrossedProduct A).left ∈ T.D := by change GroupCrossedProduct.inl _ ∈ T.E; rw [hinl]; exact e.2
  have hact : ∀ z, T.a (e : GroupCrossedProduct A).left z = T.act e z := fun z => by
    have h1 : (⟨GroupCrossedProduct.inl (e : GroupCrossedProduct A).left, (hD : GroupCrossedProduct.inl _ ∈ T.E)⟩ : T.E) = e := Subtype.ext hinl
    rw [action_eq_act_of_inl_mem T hD, h1]
  let σ := infToGaloisGroup T ⊤ ⟨_, hD, trivial⟩
  have hσ : ∀ z, σ z = T.act e z := fun z => by rw [infToGaloisGroup_apply]; exact hact z
  have hst : stabilisesValuationRing O.1 σ := fun z => by rw [hσ]; exact hP.1 z
  have hvt : O.1.valuation (t : T.KK) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 fun h => ht.1 (Subtype.ext h)
  have hfix : ∀ z, σ z = z := by
    intro z
    let E := FiniteGaloisIntermediateField.adjoin (T.M ⊤) ({z} : Set T.KK)
    obtain ⟨sE, n, -, sE0, -, h1, h2, -, -, -, h4, -⟩ := stabiliser_action_finite_level (k := Qb p) (O := O.1)
      (placeBelow_val T ⊤ O).symm ht E.toIntermediateField
    obtain ⟨m, hm⟩ := exists_finrank_eq_prime_pow T ⊤ isOpen_univ E.toIntermediateField
    rw [hm] at h1
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp h1
    have hsj0 : s j ≠ 0 := fun h => hvt (by rw [← hsv j, h, map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)])
    have hu : O.1.valuation (sE / s j) = 1 := by
      refine valuation_eq_one_of_pow_eq_one₁₄ T O (pow_ne_zero j hp.ne_zero) ?_
      have h2' : O.1.valuation (t : T.KK) = O.1.valuation sE ^ p ^ j := h2
      rw [map_div₀, div_pow, hsv j, h2', div_self (h2' ▸ hvt)]
    obtain ⟨c, hc0, hcu⟩ := exists_congruentToConstant_of_valuation_eq_one₂ T O _ hu
    have a1 := acts_unit O.2.1 hst hc0 hcu
    have a2 : actsByConstant O.1 σ (s j) (1 : Qb p) := by unfold actsByConstant; rw [hσ]; exact hP.2 j
    have a3 := actsByConstant_mul O.2.1 a1 a2
    rw [div_mul_cancel₀ _ hsj0, mul_one] at a3
    exact h4 σ hst a3 z (FiniteGaloisIntermediateField.subset_adjoin _ _ rfl)
  have h1 : σ = infToGaloisGroup T ⊤ 1 := by rw [map_one]; exact AlgEquiv.ext hfix
  have h2 := congrArg Subtype.val (infToGaloisGroup_injective T ⊤ h1)
  apply Subtype.ext
  rw [← hinl]
  change GroupCrossedProduct.inl (e : GroupCrossedProduct A).left = GroupCrossedProduct.inl 1
  rw [show (e : GroupCrossedProduct A).left = 1 from h2]

end
end AbsoluteGrothendieck.CrossedProductExtension.BranchPointSection
