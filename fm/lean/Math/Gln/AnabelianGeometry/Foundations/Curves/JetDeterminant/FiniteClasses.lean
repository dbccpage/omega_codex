import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.Divisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

open Classical in
theorem pullback_sum_class_finite [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (hK : IsFunField k K₁) (hRes : ResidueMatrixKernelVector)
    {C : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p C)
    {V₀ : HPlace k F} {t : F} (ht : IsUnif V₀ t) (Dt Kt : HDiv k F)
    (hDt : ∀ (w : HPlace k F) (π : F), IsUnif w π → w.1.valuation t = w.1.valuation π ^ (Dt w))
    (hKt : ∀ (w : HPlace k F) (π μ : F), IsUnif w π → dd (k := k) t = μ • dd (k := k) π →
        w.1.valuation μ = w.1.valuation π ^ (Kt w))
    (hμex : ∀ (w : HPlace k F) (π : F), IsUnif w π → ∃ μ : F, dd (k := k) t = μ • dd (k := k) π)
    (cdiv : HDiv k F) (hcdiv : ∀ w, cdiv w = Kt w + max 0 (-(Dt w)))
    {N : ℕ} (hNpos : 0 < N) (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F)
    (hzP1 : ∀ j P, (zP j P).1 = VBs (z j) P)
    (hzP2 : ∀ j P, VPt (z j) P = Finsupp.single (zP j P) 1)
    (Bdw : Finset (HPlace k F)) (hBdw : ∀ w, w ∉ Bdw → Kt w = 0 ∧ Dt w = 0)
    (hfin : {P : HPlace k K₁ | ∃ j, zP j P ∈ Bdw}.Finite) (bad Ph' : Finset (HPlace k K₁))
    (hdist : ∀ P, P ∉ bad → ∀ i j, i ≠ j → VBs (z i) P ≠ VBs (z j) P)
    (c₀ W₁ : HDiv k F) (Bz Cz : Fin N → HDiv k K₁) (hBz : ∀ j, IsDivisorPullback (z j) (c₀ - W₁) (Bz j))
    (hCz : ∀ j, IsDivisorPullback (z j) cdiv (Cz j)) (hc₀ : c₀.deg = 0) (hW : W₁.deg = N)
    (de : HDiv k F) (hde : de.deg = 0)
    (hTh : ∀ P : HPlace k K₁, P ∉ Ph' → ¬ WTh (k := k) p (c₀ + de + ∑ j, VPt (z j) P - W₁))
    (Dz : Fin N → HDiv k K₁) (hDz : ∀ j, IsDivisorPullback (z j) de (Dz j)) (hDzdeg : ∀ j, (Dz j).deg = 0) :
    (QuotientAddGroup.mk (((p - 1 : ℕ) : ℤ) • ∑ j, Dz j) : Pic k K₁) ∈
      (fun X : HDiv k K₁ => (QuotientAddGroup.mk (-(((p - 1 : ℕ) : ℤ) • ∑ j, (Bz j - Cz j)) - X) : Pic k K₁)) ''
        {X | 0 ≤ X ∧ (∀ P, P ∉ bad ∪ hfin.toFinset ∪ Ph' → X P = 0) ∧
          X.deg = -((((p - 1 : ℕ) : ℤ) • ∑ j, (Bz j - Cz j)).deg)} := by
  set S := bad ∪ hfin.toFinset ∪ Ph'
  set E : HDiv k F := W₁ - (c₀ + de)
  have hdegF : ∀ D : HDiv k F, D.deg = degHom k F D := fun D => rfl
  have hdegK : ∀ D : HDiv k K₁, D.deg = degHom k K₁ D := fun D => rfl
  have hEdeg : E.deg = N := by
    rw [hdegF]
    simp only [E, map_sub, map_add]
    rw [← hdegF, ← hdegF, ← hdegF, hW, hc₀, hde]
    ring
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨ω, hind, hform⟩ := VDetDim_ex hp hF C hC E (by rw [hEdeg]; exact_mod_cast hNpos)
    (Fin N × Fin (p - 1)) (by
      rw [hEdeg, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast [Nat.cast_sub hp1]
      ring_nf
      exact le_rfl)
  choose a ha using fun i => VDetLoc_coefs hp hF ht (ω i)
  have ha0 := fun i => VDetLoc_top_zero hp hF hC ht (ω i) (hform i).2 (a i) (ha i)
  have hS1 : ∀ P, P ∉ S → P ∉ bad ∧ P ∉ hfin.toFinset ∧ P ∉ Ph' := by
    intro P hP
    simp only [S, Finset.mem_union, not_or] at hP
    exact ⟨hP.1.1, hP.1.2, hP.2⟩
  have hSgood : ∀ P, P ∉ S → ∀ j, Kt (zP j P) = 0 ∧ Dt (zP j P) = 0 := by
    intro P hP j
    refine hBdw _ (fun hm => (hS1 P hP).2.1 ?_)
    rw [Set.Finite.mem_toFinset]
    exact ⟨j, hm⟩
  have hSinj : ∀ P, P ∉ S → Function.Injective (fun j => zP j P) := by
    intro P hP i j hij
    by_contra hne
    apply hdist P (hS1 P hP).1 i j hne
    rw [← hzP1 i P, ← hzP1 j P]
    exact congrArg Subtype.val hij
  have hSth : ∀ P, P ∉ S →
      ¬ HasExactFormDivisorGe (k := k) ((p : ℤ) • ((∑ j, Finsupp.single (zP j P) (1 : ℤ)) - E)) := by
    intro P hP hW'
    apply hTh P (hS1 P hP).2.2
    have h1 : c₀ + de + ∑ j, VPt (z j) P - W₁ = (∑ j, Finsupp.single (zP j P) (1 : ℤ)) - E := by
      rw [Finset.sum_congr rfl (fun j _ => hzP2 j P)]
      simp only [E]
      abel
    unfold WTh
    rw [h1]
    exact hW'
  obtain ⟨Ddet, hprin, hge, hle⟩ := jetDet_divisor_bounds hp hF hK hRes hC Dt Kt hDt hKt hμex cdiv hcdiv E ω
    hind (fun i => (hform i).1) a ha ha0 z zP hzP1 S hSgood hSinj hSth Dz Bz Cz de (c₀ - W₁)
    (fun w => by simp only [E, Finsupp.sub_apply, Finsupp.add_apply]; ring) hDz hBz hCz
  set L : HDiv k K₁ := ((p - 1 : ℕ) : ℤ) • ∑ j, (Dz j + Bz j - Cz j)
  set Y₀ : HDiv k K₁ := ((p - 1 : ℕ) : ℤ) • ∑ j, (Bz j - Cz j)
  refine ⟨Ddet - L, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply]
    linarith [hge P]
  · intro P hP
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    linarith [hge P, hle P hP]
  · have hD0 : Ddet.deg = 0 := PadicSections.K.deg_principal_eq_zero k K₁ hK Ddet hprin
    have hLdeg : (degHom k K₁) L = (degHom k K₁) Y₀ := by
      simp only [L, Y₀, map_zsmul, map_sum, map_sub, map_add]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← hdegK (Dz j), hDzdeg]
      ring
    rw [hdegK, hdegK, map_sub, ← hdegK Ddet, hD0, hLdeg]
    ring
  · show (QuotientAddGroup.mk (-Y₀ - (Ddet - L)) : Pic k K₁) = _
    rw [QuotientAddGroup.eq]
    have h1 : -(-Y₀ - (Ddet - L)) + ((p - 1 : ℕ) : ℤ) • ∑ j, Dz j = Ddet := by
      simp only [L, Y₀, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
      abel
    rw [h1]
    exact hprin

end G
end PadicSections
