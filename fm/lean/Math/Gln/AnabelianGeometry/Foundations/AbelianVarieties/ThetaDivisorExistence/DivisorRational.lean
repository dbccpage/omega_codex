import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.GeneratingSections

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaDivisor_rational_of_sections (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (a : T.M) (D : C.Dv) (e : T.M → C.F) (c : C.CurvePlace₂ → T.M → Ωˣ)
    (hK : Kvc C T π a D e c) (Bs : Finset T.M) (hBk : ∀ β ∈ Bs, T.IsFixedOverSubfield (k0 K k Ω) β)
    (hBw : ∀ β ∈ Bs, ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + β) ≠ 0 ∧
      T.ϑ (y + (a + β)) ≠ 0)
    (hBc : ∀ V : C.CurvePlace₂, ∃ β ∈ Bs, ∀ y : T.M, π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β) ≠ 0 ∧
      T.ϑ (y + (a + β)) ≠ 0)
    (hrat : ∀ β ∈ Bs, ∃ κ : Ω, κ ≠ 0 ∧ κ • e β ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a)) :
    D ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl a) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hfam : ∀ β : Bs, ∃ Z : C.Dv, 0 ≤ Z ∧ ∀ N : ℤ, 2 * (C.g : ℤ) + Z.deg ≤ N →
      ∃ (n : ℕ) (x : Fin n → C.F),
        (∀ i, x i ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a) ∧ x i ∈ B.LSp (D + C.nInf N)) ∧
        ∀ V : C.CurvePlace₂, (∀ y : T.M, π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β.1) ≠ 0 ∧
          T.ϑ (y + (a + β.1)) ≠ 0) → ∃ i, x i ∉ B.LSp (D + C.nInf N - C.pnt V) := by
    intro β
    obtain ⟨κ, hκ0, hκ⟩ := hrat β.1 β.2
    exact exists_generating_sections p K k Ω hp hU C hC h T hT π hπ a D e c hK β.1 (hBk β.1 β.2) (hBw β.1 β.2) κ hκ0 hκ
  choose Z hZ0 hZfam using hfam
  set N₀ : ℤ := 2 * (C.g : ℤ) + ∑ β : Bs, (Z β).deg with hN₀d
  have hN₀ : ∀ β : Bs, 2 * (C.g : ℤ) + (Z β).deg ≤ N₀ := by
    intro β
    have := Finset.single_le_sum (f := fun β : Bs => (Z β).deg)
      (fun β _ => DivisorDegreeRank.divisor_deg_nonneg_of_nonneg₅ hC.1 (hZ0 β)) (Finset.mem_univ β)
    linarith
  obtain ⟨G, hGmem, -, -⟩ := JacobianConstruction.ra p K k Ω hp hU C hC (k0 K k Ω ⊔ T.fl a)
  have hnD : -D ∈ G := by
    refine (hGmem (-D)).2 fun M => ?_
    have hx := fun β : Bs => hZfam β N₀ (hN₀ β)
    choose n x hxm hxb using hx
    let eqv := Fintype.equivFin (Σ β : Bs, Fin (n β))
    have hR := rationalDivisorDifference_holds p K k Ω hp hU C hC (k0 K k Ω ⊔ T.fl a) (C.nInf (M + N₀)) (D + C.nInf N₀)
      (Fintype.card (Σ β : Bs, Fin (n β))) (fun j => x (eqv.symm j).1 (eqv.symm j).2)
      (fun j => hxm _ _) (by
        intro V
        obtain ⟨β, hβ, hgood⟩ := hBc V
        obtain ⟨i, hi⟩ := hxb ⟨β, hβ⟩ V hgood
        refine ⟨eqv ⟨⟨β, hβ⟩, i⟩, ?_⟩
        show x (eqv.symm (eqv ⟨⟨β, hβ⟩, i⟩)).1 (eqv.symm (eqv ⟨⟨β, hβ⟩, i⟩)).2 ∉ _
        rw [Equiv.symm_apply_apply]
        exact hi) (ovr_riemannRochSpace_nInf C hC _ _)
    have e1 : C.nInf (M + N₀) - (D + C.nInf N₀) = -D + C.nInf M := by
      simp only [Cv.nInf, add_smul]; abel
    rw [e1] at hR
    exact hR
  have hD : D ∈ G := by simpa using G.neg_mem hnD
  exact (hGmem D).1 hD

end PadicSections.G.Mv
