import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.SupportClosed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.FormOfPoints

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section

theorem dim_gen {n : ℕ} {k Ω : Type} [Field k] [Infinite k] [Field Ω] [Algebra k Ω]
    (G : MvPolynomial (Fin n ⊕ Fin n) k) {y : Fin n → Ω} (hy : y ≠ 0)
    (hz : ∀ t w : Fin n → Ω, ∑ i, t i * y i = 0 → ∑ i, w i * y i = 0 → aeval (Sum.elim t w) G = 0)
    (hex : ∃ t w : Fin n → Ω, ∑ i, t i * y i = 0 ∧ aeval (Sum.elim t w) G ≠ 0) :
    Algebra.trdeg k (IntermediateField.adjoin k {r | ∃ j l, r = y j / y l}) ≤ 1 := by
  obtain ⟨k0, hk⟩ := Function.ne_iff.mp hy
  replace hk : y k0 ≠ 0 := hk
  let r : Fin n → Ω := fun i => (y k0)⁻¹ * y i
  have hr : r k0 = 1 := inv_mul_cancel₀ hk
  have hperp : ∀ t : Fin n → Ω, ∑ i, t i * r i = (y k0)⁻¹ * ∑ i, t i * y i := fun t => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  let Q : MvPolynomial (Fin n ⊕ Fin n) Ω :=
    aeval (Sum.elim (chT k0 (fun j => C (r j)) fun j => X (Sum.inl j)) fun j => X (Sum.inr j)) G
  have hQ : ∀ x : Fin n ⊕ Fin n → Ω, aeval x Q =
      aeval (Sum.elim (chT k0 r fun j => x (Sum.inl j)) fun j => x (Sum.inr j)) G := by
    intro x
    have := algHom_aeval_sum_elim ((aeval (R := Ω) x).restrictScalars k) _ (fun j => X (Sum.inr j)) _ _
      (map_chT _ k0 (fun j => C (r j)) fun j => X (Sum.inl j)) (fun _ => rfl) G
    simpa only [AlgHom.restrictScalars_apply, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] using this
  obtain ⟨a, ha⟩ : ∃ a : Fin n ⊕ Fin n → k, aeval (fun v => algebraMap k Ω (a v)) Q ≠ 0 := by
    by_contra hc
    have hQ0 := eq_zero_of_aeval_algebraMap_eq_zero (k := k) Q fun a => not_not.mp fun h => hc ⟨a, h⟩
    obtain ⟨t, w, ht, hne⟩ := hex
    have := hQ (Sum.elim (fun i => (r k0)⁻¹ * t i) w)
    simp only [Sum.elim_inl, Sum.elim_inr] at this
    rw [chT_inv_mul_self (hr ▸ one_ne_zero) (by rw [hperp, ht, mul_zero]), hQ0, map_zero] at this
    exact hne this.symm
  rw [hQ] at ha
  set t := chT k0 r fun j => algebraMap k Ω (a (Sum.inl j)) with htd
  have hty : ∑ i, t i * y i = 0 :=
    (mul_eq_zero.mp ((hperp t).symm.trans (T_perp _ _ _))).resolve_left (inv_ne_zero hk)
  set β := ∑ i, algebraMap k Ω (a (Sum.inr i)) * y i with hβd
  have hβ : β ≠ 0 := fun h => ha (hz _ _ hty h)
  refine trdeg_le_one_of_isAlgebraic_adjoin_singleton _ (Set.range fun j => β / y j) (t k0) (IntermediateField.adjoin_le_iff.mpr ?_) ?_
  · rintro x ⟨j, l, rfl⟩
    have : y j / y l = (β / y l) / (β / y j) := by
      rw [div_div_div_cancel_left' _ _ hβ]
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  rintro x ⟨j, rfl⟩
  by_cases hj : y j = 0
  · simp only [hj, div_zero]; exact isAlgebraic_zero
  set L := IntermediateField.adjoin k {t k0}
  have htL : ∀ i, t i ∈ L := by
    intro i
    by_cases hi : i = k0
    · rw [hi]; exact IntermediateField.mem_adjoin_simple_self _ _
    · simp only [htd, chT, hr, one_mul, if_neg hi, sub_zero]; exact L.algebraMap_mem _
  let g : Polynomial L := aeval (Sum.elim (fun i => Polynomial.C (⟨t i, htL i⟩ : L))
    fun l => Polynomial.C (algebraMap k L (a (Sum.inr l))) - if l = j then Polynomial.X else 0) G
  have hg : ∀ x : Ω, Polynomial.aeval x g =
      aeval (Sum.elim t fun l => algebraMap k Ω (a (Sum.inr l)) - if l = j then x else 0) G := fun x =>
    algHom_aeval_sum_elim ((Polynomial.aeval (R := L) x).restrictScalars k) _ _ _ _ (fun i => by simp)
      (fun l => by split_ifs <;> simp) G
  refine ⟨g, fun h => ha ?_, ?_⟩
  · have := hg 0
    rw [h, map_zero] at this
    simpa using this.symm
  · rw [hg]
    refine hz _ _ hty ?_
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [div_mul_cancel₀ _ hj, sub_self]

variable (p : ℕ) [Fact p.Prime]

theorem isHomogeneous_of_isBihomogeneous {n δ : ℕ} {Ch : BigradedPolynomial p n} (h : IsBihomogeneous₂ p δ Ch) : Ch.IsHomogeneous (δ + δ) := by
  intro m hm
  have := congrArg (fun q : ℕ × ℕ => q.1 + q.2) (h hm)
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib] at this ⊢
  rw [← this]
  exact Finset.sum_congr rfl fun x _ => by cases x <;> simp

theorem chowFormSupportDimLeOne_holds : ChowFormSupportDimLeOne p := by
  intro Ω _ _ _ _ _ n δ Ch y hF hS
  have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
  have hy : y ≠ 0 := by
    rintro rfl
    obtain ⟨t, w, h⟩ := exists_aeval_bigraded_ne_zero (Ω := Ω) hF.1
    exact h (hS t w (by simp) (by simp))
  have hex : ∃ t w : Fin n → Ω, ∑ i, t i * y i = 0 ∧ aeval (Sum.elim t w) Ch ≠ 0 := by
    obtain ⟨t, ht, hne⟩ := exists_hyperplane_chAt_ne_zero hF.1 hF.2.2.1 (fun t ht => by
      obtain ⟨c, y, he, hi⟩ := hF.2.2.2 t ht; exact ⟨c, y, he, fun i => (hi i).1⟩) hy
    by_contra hc
    refine hne (MvPolynomial.funext fun w => ?_)
    rw [map_zero, eval_chAt₂]
    exact not_not.mp fun h => hc ⟨t, w, ht, h⟩
  have hh := isHomogeneous_of_isBihomogeneous p hF.2.1
  have hK : HasAlgebraicCoefficients p Ch → ∃ G : MvPolynomial (Fin n ⊕ Fin n) (PadicAlgCl p),
      MvPolynomial.map (algebraMap (PadicAlgCl p) ℂ_[p]) G = Ch := by
    intro h
    choose a ha using h
    refine ⟨∑ m ∈ Ch.support, monomial m (a m), ?_⟩
    simp only [map_sum, map_monomial, ← ha]
    exact support_sum_monomial_coeff Ch
  refine ⟨dim_gen Ch hy hS hex, fun h => ?_, fun Ω' _ _ _ _ y' hy' =>
    ⟨fun H => aeval_sum_elim_eq_zero_of_specialization hh hS H hy', fun h H => ?_⟩⟩
  · obtain ⟨G, rfl⟩ := hK h
    simp only [Supp, aeval_map_algebraMap] at hS hex
    exact dim_gen G hy hS hex
  · obtain ⟨G, rfl⟩ := hK h
    simp only [Supp, aeval_map_algebraMap] at hS ⊢
    exact aeval_sum_elim_eq_zero_of_specialization (hh.of_map (algebraMap (PadicAlgCl p) ℂ_[p]).injective) hS H hy'

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
