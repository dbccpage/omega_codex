import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DistinctPlaces
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.CartierBasic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem jetDet_divisor_bounds [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (hK : IsFunField k K₁) (hRes : ResidueMatrixKernelVector)
    {C : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p C) {t : F}
    (Dt Kt : HDiv k F)
    (hDt : ∀ (w : HPlace k F) (π : F), IsUnif w π → w.1.valuation t = w.1.valuation π ^ (Dt w))
    (hKt : ∀ (w : HPlace k F) (π μ : F), IsUnif w π → dd (k := k) t = μ • dd (k := k) π →
        w.1.valuation μ = w.1.valuation π ^ (Kt w))
    (hμex : ∀ (w : HPlace k F) (π : F), IsUnif w π → ∃ μ : F, dd (k := k) t = μ • dd (k := k) π)
    (cdiv : HDiv k F) (hcdiv : ∀ w, cdiv w = Kt w + max 0 (-(Dt w)))
    (E : HDiv k F) {N : ℕ} (ω : Fin N × Fin (p - 1) → KaehlerDifferential k F)
    (hind : LinearIndependent k ω) (hform : ∀ i, FormIn ((p : ℤ) • E) (ω i))
    (a : Fin N × Fin (p - 1) → Fin p → F)
    (ha : ∀ i, ω i = (∑ j : Fin p, a i j ^ p * t ^ (j : ℕ)) • dd (k := k) t)
    (ha0 : ∀ i (j : Fin p), (j : ℕ) = p - 1 → a i j = 0)
    (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F)
    (hzP1 : ∀ j P, (zP j P).1 = VBs (z j) P)
    (S : Finset (HPlace k K₁))
    (hSgood : ∀ P, P ∉ S → ∀ j, Kt (zP j P) = 0 ∧ Dt (zP j P) = 0)
    (hSinj : ∀ P, P ∉ S → Function.Injective (fun j => zP j P))
    (hSth : ∀ P, P ∉ S → ¬ HasExactFormDivisorGe (k := k) ((p : ℤ) • ((∑ j, Finsupp.single (zP j P) (1 : ℤ)) - E)))
    (Dz Bz Cz : Fin N → HDiv k K₁) (de B0 : HDiv k F)
    (hDw : ∀ w, -(E w) = de w + B0 w) (hDz : ∀ j, IsDivisorPullback (z j) de (Dz j))
    (hBz : ∀ j, IsDivisorPullback (z j) B0 (Bz j)) (hCz : ∀ j, IsDivisorPullback (z j) cdiv (Cz j)) :
    ∃ Ddet : HDiv k K₁, Ddet ∈ Prin k K₁ ∧
      (∀ P, (((p - 1 : ℕ) : ℤ) • ∑ j, (Dz j + Bz j - Cz j)) P ≤ Ddet P) ∧
      (∀ P, P ∉ S → Ddet P ≤ (((p - 1 : ℕ) : ℤ) • ∑ j, (Dz j + Bz j - Cz j)) P) := by
  set L : HDiv k K₁ := ((p - 1 : ℕ) : ℤ) • ∑ j, (Dz j + Bz j - Cz j)
  set M : Matrix (Fin N × Fin (p - 1)) (Fin N × Fin (p - 1)) K₁ :=
    fun i c => z c.1 (a i (JetColumnIndex c.2))
  have hunifF := (PadicSections.V.CBaseT_base k F hF).2.1
  have hunifK := (PadicSections.V.CBaseT_base k K₁ hK).2.1
  have hdisc := PadicSections.K.valueZPowUniformizer_holds p k K₁ hp hK
  have hwB : ∀ j P, VBelow (z j) P (zP j P) := fun j P => hzP1 j P
  have hexp : ∀ (P : HPlace k K₁) (T : K₁), IsUnif P T → ∀ (πs : Fin N → F)
      (hπs : ∀ j, IsUnif (zP j P) (πs j)) (e : Fin N → ℤ)
      (he : ∀ j, P.1.valuation (z j (πs j)) = P.1.valuation T ^ (e j)),
      (∑ j, ((p - 1 : ℕ) : ℤ) * (e j * (-(E (zP j P)) - cdiv (zP j P)))) = L P := by
    intro P T hT πs hπs e he
    simp only [L, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.sub_apply, Finsupp.add_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pullback_apply_eq_ramification_mul (z j) (hDz j) (hwB j P) (hπs j) hT (e j) (he j),
      pullback_apply_eq_ramification_mul (z j) (hBz j) (hwB j P) (hπs j) hT (e j) (he j),
      pullback_apply_eq_ramification_mul (z j) (hCz j) (hwB j P) (hπs j) hT (e j) (he j), hDw]
    ring
  have hue : ∀ (P : HPlace k K₁) (T : K₁), IsUnif P T → ∀ (πs : Fin N → F),
      (∀ j, IsUnif (zP j P) (πs j)) → ∃ e : Fin N → ℤ,
        ∀ j, P.1.valuation (z j (πs j)) = P.1.valuation T ^ (e j) := by
    intro P T hT πs hπs
    choose e he using fun j => hdisc P T hT (z j (πs j)) ((map_ne_zero (z j)).2 (VDetLoc_unif_ne (hπs j)))
    exact ⟨e, he⟩
  have hLow : ∀ (P : HPlace k K₁) (T : K₁), IsUnif P T →
      P.1.valuation M.det ≤ P.1.valuation T ^ (L P) := by
    intro P T hT
    choose πs hπs using fun j => hunifF (zP j P)
    obtain ⟨e, he⟩ := hue P T hT πs hπs
    have h1 := valuation_det_le_zpow_sum z P (fun j => zP j P) (fun j => hwB j P) πs hπs T hT e he
      (fun j => -(E (zP j P)) - cdiv (zP j P)) (fun i c => a i (JetColumnIndex c.2))
      (fun i c => by
        rw [hcdiv]
        exact VDetG_lowF hp hF hC Dt Kt hDt hKt hμex E (ω i) (hform i) (a i) (ha i) _ _ (hπs c.1) _)
    rw [← hexp P T hT πs hπs e he]
    exact h1
  have hUp : ∀ P, P ∉ S → ∀ (T : K₁), IsUnif P T →
      P.1.valuation T ^ (L P) ≤ P.1.valuation M.det := by
    intro P hPS T hT
    by_contra hlt
    push_neg at hlt
    choose πs hπs using fun j => hunifF (zP j P)
    obtain ⟨e, he⟩ := hue P T hT πs hπs
    have hL : L P = ∑ j, ((p - 1 : ℕ) : ℤ) * (e j * (-(E (zP j P)))) := by
      rw [← hexp P T hT πs hπs e he]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hcdiv, (hSgood P hPS j).1, (hSgood P hPS j).2]
      simp
    rw [hL] at hlt
    exact hSth P hPS (jetDet_below_bound_at_distinct_places hp hF hK hRes hC Dt Kt hDt hKt hμex E ω hind hform a ha ha0 z P
      (fun j => zP j P) (fun j => hwB j P) (hSinj P hPS) (hSgood P hPS) πs hπs T hT e he hlt)
  haveI : Infinite (HPlace k K₁) := (PadicSections.V.CBaseT_base k K₁ hK).2.2.2.2.1
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨T₀, hT₀⟩ := hunifK P₀
  have hdet0 : M.det ≠ 0 := by
    intro h0
    have := hUp P₀ hP₀ T₀ hT₀
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (Voc_unif_ne_zero P₀ hT₀) (le_antisymm this zero_le')
  obtain ⟨Ddet, hDdet⟩ := (PadicSections.V.CBaseT_base k K₁ hK).2.2.1 M.det hdet0
  refine ⟨Ddet, ⟨M.det, hdet0, hDdet⟩, fun P => ?_, fun P hPS => ?_⟩
  · obtain ⟨T, hT⟩ := hunifK P
    have := hLow P T hT
    rw [hDdet P T hT] at this
    exact le_of_zpow_le_zpow_of_lt_one₄ (Voc_unif_ne_zero P hT) hT.1 this
  · obtain ⟨T, hT⟩ := hunifK P
    have := hUp P hPS T hT
    rw [hDdet P T hT] at this
    exact le_of_zpow_le_zpow_of_lt_one₄ (Voc_unif_ne_zero P hT) hT.1 this

end G
end PadicSections
