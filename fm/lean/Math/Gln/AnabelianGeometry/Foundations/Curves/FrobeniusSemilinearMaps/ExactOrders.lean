import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.ImageOfDivisorSpaces

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem exists_const_valuation_sub_lt_one_of_deg_one₂ {k F : Type} [Field k] [Field F] [Algebra k F] (V : B.HPlace k F) (hd : V.deg = 1)
    (u : F) (hu : u ∈ V.1) : ∃ c : k, V.1.valuation (u - algebraMap k F c) < 1 := by
  unfold B.HPlace.deg at hd
  set M := (V.max).comap V.ring.subtype with hM
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have h1 : Submodule.Quotient.mk (p := M) one ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    change V.1.valuation (1 : F) < 1 at h
    simp at h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hd (Submodule.Quotient.mk ⟨u, hu⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  change V.1.valuation ((c • one - ⟨u, hu⟩ : V.ring) : F) < 1 at hc
  have e : ((c • one - ⟨u, hu⟩ : V.ring) : F) = -(u - algebraMap k F c) := by
    simp [one, Algebra.smul_def]
  rwa [e, Valuation.map_neg] at hc

theorem ordEq_psi_of_ceilOrderStep (p : ℕ) [Fact p.Prime] [NeZero p] [Finite k0] [CharP k0 p]
    (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p)
    (hsi : ∀ x, Dp.si x = x ^ p) (hC : ∀ c ∈ C, PsiSemilinearData.psi Dp c ∈ C) (hFC : B.IsFunField k0 C)
    (P : B.HPlace k0 C) (hdeg : P.deg = 1) (ka m m' : ℤ) (hk : KaP p C Dp P ka)
    (h0 : ceilOrderStep p ka m = m') (h1 : m' + 1 ≤ ceilOrderStep p ka (m + 1)) (c : C) (hc : OrdEq P.1 c m) :
    OrdEq P.1 (⟨PsiSemilinearData.psi Dp c, hC c c.2⟩ : C) m' := by
  obtain ⟨t0, ht0⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hFC P
  have ht : OrdOne P.1 t0 := ht0
  have hne : P.1.valuation t0 ≠ 0 := B.Voc_unif_ne_zero P ht0
  have hpos : 0 < P.1.valuation t0 := zero_lt_iff.2 hne
  set c' : C := ⟨PsiSemilinearData.psi Dp c, hC c c.2⟩ with hc'd
  have himg : ∀ j : ℤ, ∀ x : C, OrderAtLeast₃ P.1 x j → ∃ x' : C, (x' : Kt) = PsiSemilinearData.psi Dp x ∧
      OrderAtLeast₃ P.1 x' (ceilOrderStep p ka j) := by
    intro j x hx
    obtain ⟨x', e, hx'⟩ := (Set.ext_iff.1 (hk j) (PsiSemilinearData.psi Dp x)).1 ⟨x, ⟨x, rfl, hx⟩, rfl⟩
    exact ⟨x', e, hx'⟩
  have hcge : OrderAtLeast₃ P.1 c m := fun t ht' => (hc t ht').le
  have hlow : OrderAtLeast₃ P.1 c' m' := by
    obtain ⟨x', e, hx'⟩ := himg m c hcge
    rw [h0] at hx'
    rwa [show x' = c' from Subtype.ext e] at hx'
  suffices hv : P.1.valuation c' = P.1.valuation t0 ^ m' by
    intro t ht'
    rw [hv, KappaUniquenessOrders.unif_eq P.1 ht ht']
  by_contra hv
  have hlt : P.1.valuation c' < P.1.valuation t0 ^ m' := lt_of_le_of_ne (hlow t0 ht) hv
  have hc1 : OrderAtLeast₃ P.1 c' (m' + 1) := by
    rw [DiscretePlaceValuationBounds.orderAtLeast_iff_valuation_le P.1 ht]
    by_cases hz : c' = 0
    · rw [hz, map_zero]; exact zero_le
    obtain ⟨k, hkk⟩ := KappaExistenceDiscretePlaces.disc hFC P ht0 c' hz
    rw [hkk] at hlt ⊢
    have : m' < k := by
      by_contra hh; push Not at hh
      exact absurd hlt (not_lt.2 ((zpow_le_zpow_iff_right_of_lt_one₀ hpos ht.1).2 hh))
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hpos ht.1).2 (by omega)
  have hcv : P.1.valuation c = P.1.valuation t0 ^ m := hc t0 ht
  have hc0 : c ≠ 0 := by
    intro hz; rw [hz, map_zero] at hcv; exact zpow_ne_zero m hne hcv.symm
  have hall : ∀ x : C, OrderAtLeast₃ P.1 x m → OrderAtLeast₃ P.1 (⟨PsiSemilinearData.psi Dp x, hC x x.2⟩ : C) (m' + 1) := by
    intro x hx
    have hu : P.1.valuation (x / c) ≤ 1 := by
      rw [map_div₀, hcv, div_le_one₀ (zpow_pos hpos m)]; exact hx t0 ht
    obtain ⟨la, hla⟩ := exists_const_valuation_sub_lt_one_of_deg_one₂ P hdeg (x / c) ((P.1.valuation_le_one_iff _).1 hu)
    obtain ⟨mu, hmu⟩ := Finite.surjective_of_injective (frobenius k0 p).injective la
    rw [frobenius_def] at hmu
    set r : C := x - algebraMap k0 C la * c with hr
    have hrv : OrderAtLeast₃ P.1 r (m + 1) := by
      rw [DiscretePlaceValuationBounds.orderAtLeast_iff_valuation_le P.1 ht]
      have : r = (x / c - algebraMap k0 C la) * c := by rw [hr, sub_mul, div_mul_cancel₀ _ hc0]
      rw [this, map_mul, hcv, zpow_add₀ hne, zpow_one, mul_comm (P.1.valuation t0 ^ m)]
      exact mul_le_mul' (ht.2 _ hla) le_rfl
    obtain ⟨r', er, hr'⟩ := himg (m + 1) r hrv
    have hxe : (x : Kt) = Dp.si (algebraMap k0 Kt mu) * (c : Kt) + (r : Kt) := by
      rw [hsi, ← map_pow, hmu, hr]
      have e1 : ((algebraMap k0 C la : C) : Kt) = algebraMap k0 Kt la := rfl
      push_cast [e1]; ring
    have hpx : PsiSemilinearData.psi Dp (x : Kt) = algebraMap k0 Kt mu * PsiSemilinearData.psi Dp (c : Kt) + (r' : Kt) := by
      rw [hxe, (SemilinearSection.semi_holds Kt p Dp _ _ 0).1, (SemilinearSection.semi_holds Kt p Dp (c : Kt) 0 _).2, er]
    have e2 : (⟨PsiSemilinearData.psi Dp x, hC x x.2⟩ : C) = algebraMap k0 C mu * c' + r' := by
      apply Subtype.ext
      show PsiSemilinearData.psi Dp (x : Kt) = ((algebraMap k0 C mu : C) : Kt) * PsiSemilinearData.psi Dp (c : Kt) + (r' : Kt)
      rw [hpx]; rfl
    rw [e2]
    rw [DiscretePlaceValuationBounds.orderAtLeast_iff_valuation_le P.1 ht]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left' ((P.1.valuation_le_one_iff _).2 (P.2.1 mu))).trans (hc1 t0 ht)
    · exact (absP_mono P.2.2 hr' h1) t0 ht
  have hmem : OrderAtLeast₃ P.1 (t0 ^ m' : C) (ceilOrderStep p ka m) := by
    rw [h0]; exact (KappaUniquenessOrders.orderAtLeast_zpow_iff P.1 ht hne m' m').2 le_rfl
  obtain ⟨x0, ⟨x1, rfl, hx1⟩, ex⟩ := (Set.ext_iff.1 (hk m) ((t0 ^ m' : C) : Kt)).2 ⟨t0 ^ m', rfl, hmem⟩
  have := hall x1 hx1
  rw [show (⟨PsiSemilinearData.psi Dp x1, hC x1 x1.2⟩ : C) = t0 ^ m' from Subtype.ext ex] at this
  have := (KappaUniquenessOrders.orderAtLeast_zpow_iff P.1 ht hne m' (m' + 1)).1 this
  omega

end InverseFrobeniusLinearOrders
end G
end PadicSections
