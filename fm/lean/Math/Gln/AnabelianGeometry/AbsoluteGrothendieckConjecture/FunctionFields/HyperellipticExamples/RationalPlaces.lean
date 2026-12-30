import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.PolynomialOrders

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem in_X_trans : Transcendental k (RatFunc.X : RatFunc k) := RatFunc.transcendental_X

theorem in_finrank_top {f : RatFunc k} (h : k⟮f⟯ = ⊤) : Module.finrank k⟮f⟯ (RatFunc k) = 1 := by
  rw [h]; exact IntermediateField.finrank_top

theorem in_sum_one {f : RatFunc k} (hf : Transcendental k f) (h : k⟮f⟯ = ⊤) :
    ∑ᶠ V : Place k (RatFunc k), max 0 (-ord V f) = 1 := by
  rw [← (poleDivisorDegree_holds₂ (k := k) (F := RatFunc k) f hf).2, in_finrank_top h]; simp

theorem in_le_finsum {α : Type} {g : α → ℤ} (hg : (Function.support g).Finite) (h0 : ∀ a, 0 ≤ g a)
    (a : α) : g a ≤ ∑ᶠ x, g x := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := insert a hg.toFinset) (by
    intro x hx; simp only [Finset.coe_insert, Set.Finite.coe_toFinset]; exact Or.inr hx)]
  exact Finset.single_le_sum (fun x _ => h0 x) (Finset.mem_insert_self _ _)

theorem in_two_le_finsum {α : Type} {g : α → ℤ} (hg : (Function.support g).Finite)
    (h0 : ∀ a, 0 ≤ g a) {a b : α} (hab : a ≠ b) : g a + g b ≤ ∑ᶠ x, g x := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := insert a (insert b hg.toFinset)) (by
    intro x hx; simp only [Finset.coe_insert, Set.Finite.coe_toFinset]; exact Or.inr (Or.inr hx)),
    ← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
    (fun x _ _ => h0 x)

theorem in_unique {f : RatFunc k} (hf : Transcendental k f) (h : k⟮f⟯ = ⊤)
    {V : Place k (RatFunc k)} (hV : ord V f < 0) : ord V f = -1 ∧ ∀ W, W ≠ V → 0 ≤ ord W f := by
  have hs := in_sum_one hf h
  have hfin := finite_support_pole_order₂ (k := k) f
  have h0 : ∀ W : Place k (RatFunc k), 0 ≤ max 0 (-ord W f) := fun W => le_max_left _ _
  have h1 := in_le_finsum hfin h0 V
  rw [hs] at h1
  have h3 : max 0 (-ord V f) = -ord V f := max_eq_right (by omega)
  refine ⟨by omega, fun W hW => ?_⟩
  have h2 := in_two_le_finsum hfin h0 hW.symm
  rw [hs] at h2
  by_contra hneg
  push Not at hneg
  have h4 : max 0 (-ord W f) = -ord W f := max_eq_right (by omega)
  omega

theorem in_exists_pole {f : RatFunc k} (hf : Transcendental k f) (h : k⟮f⟯ = ⊤) :
    ∃ V : Place k (RatFunc k), ord V f < 0 := by
  by_contra hne
  push Not at hne
  have hs := in_sum_one hf h
  have : (fun V : Place k (RatFunc k) => max 0 (-ord V f)) = fun _ => 0 :=
    funext fun V => max_eq_left (by linarith [hne V])
  rw [this, finsum_zero] at hs
  exact absurd hs (by norm_num)

theorem in_top_u (c : k) : k⟮(RatFunc.X - algebraMap k (RatFunc k) c)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_simple_le_iff]
  have h1 := inv_mem (IntermediateField.mem_adjoin_simple_self k (RatFunc.X - algebraMap k (RatFunc k) c)⁻¹)
  rw [inv_inv] at h1
  have h2 := add_mem h1 (IntermediateField.algebraMap_mem k⟮(RatFunc.X - algebraMap k (RatFunc k) c)⁻¹⟯ c)
  simpa using h2

theorem in_trans_u (c : k) : Transcendental k (RatFunc.X - algebraMap k (RatFunc k) c)⁻¹ := by
  intro h
  have h1 := IsAlgebraic.inv_iff.1 h
  obtain ⟨d, hd⟩ := const_of_algebraic (F := RatFunc k) h1
  apply in_X_trans (k := k)
  have : (RatFunc.X : RatFunc k) = algebraMap k (RatFunc k) (d + c) := by
    rw [map_add, ← hd]; ring
  rw [this]; exact isAlgebraic_algebraMap _

theorem in_pole {V : Place k (RatFunc k)} (hV : ord V (RatFunc.X : RatFunc k) < 0) :
    ord V (RatFunc.X : RatFunc k) = -1 ∧ ∀ W, W ≠ V → 0 ≤ ord W (RatFunc.X : RatFunc k) :=
  in_unique in_X_trans RatFunc.adjoin_X hV

theorem in_zero {c : k} {V : Place k (RatFunc k)} (hV : 0 < ord V (RatFunc.X - algebraMap k (RatFunc k) c)) :
    ord V (RatFunc.X - algebraMap k (RatFunc k) c) = 1 ∧
      ∀ W, W ≠ V → ord W (RatFunc.X - algebraMap k (RatFunc k) c) ≤ 0 := by
  have hpos : ord V (RatFunc.X - algebraMap k (RatFunc k) c)⁻¹ < 0 := by rw [ord_inv]; omega
  obtain ⟨h1, h2⟩ := in_unique (in_trans_u c) (in_top_u c) hpos
  rw [ord_inv] at h1
  refine ⟨by omega, fun W hW => ?_⟩
  have := h2 W hW; rw [ord_inv] at this; omega

theorem in_exists_zero (c : k) : ∃ V : Place k (RatFunc k), 0 < ord V (RatFunc.X - algebraMap k (RatFunc k) c) := by
  obtain ⟨V, hV⟩ := in_exists_pole (in_trans_u c) (in_top_u c)
  rw [ord_inv] at hV
  exact ⟨V, by omega⟩

theorem in_value (V : Place k (RatFunc k)) (hV : 0 ≤ ord V (RatFunc.X : RatFunc k)) :
    ∃ c : k, 0 < ord V (RatFunc.X - algebraMap k (RatFunc k) c) := by
  obtain ⟨c, hc⟩ := ord_value V (f := RatFunc.X) (g := 1) one_ne_zero (ord_one V) (Or.inr hV)
  rw [← Algebra.algebraMap_eq_smul_one c] at hc
  refine ⟨c, ?_⟩
  rcases hc with h | h
  · exfalso; apply in_X_trans (k := k); rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap _
  · omega

theorem in_aeval_X (q : Polynomial k) :
    Polynomial.aeval (RatFunc.X : RatFunc k) q = algebraMap (Polynomial k) (RatFunc k) q := by
  rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
