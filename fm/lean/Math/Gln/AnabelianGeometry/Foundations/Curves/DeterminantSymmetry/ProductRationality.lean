import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.ClosedSubfields
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.FixedDivisorSupport
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.Degrees
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem unitDivisorProduct_mem_of_fixed (hJh : PlaceDivisorSeventhStatement) (hJL : CurveWithFormSecondStatement) (hAv : PlaceDivisorSixthStatement) (hPv : PlaceDivisorSecondStatement) (hPc : GaloisActionFirstClause)
    {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Φ : C.Frm) (d : C.Dv → Ω) (hΦ : C.IsRationalFrame (k0 K k Ω) Φ) (hd : Cv.IsThetaDeterminant Φ d)
    (u : C.CurvePlace₂ → Ωˣ) (a : Ωˣ)
    (hJ : ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → d (2 • C.κ - D) * (UnitDivisorProduct u D : Ω) = a * d D)
    (hs : ((a * (UnitDivisorProduct u C.κ)⁻¹ : Ωˣ) : Ω) * ((a * (UnitDivisorProduct u C.κ)⁻¹ : Ωˣ) : Ω) = 1)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (X : C.Dv) (hX0 : X ∈ B.DegreeZeroDivisors Ω C.F)
    (hFx : C.IsGaloisFixedDivisor L X) : (UnitDivisorProduct u X : Ω) ∈ L := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.2.1
  have hk0 := k0_le_of_isAlgClosedFiniteTrdeg hU L hL
  have hPvC := hPv p K k Ω hp hU C hC
  have mono : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), M ≤ L → C.IsRationalPointOver M V → C.IsRationalPointOver L V :=
    fun M V hML hV => (hPvC L V).2 fun f hf hfV => hML ((hPvC M V).1 hV f hf hfV)
  have hinf : C.IsRationalPointOver L C.inf := mono ⊥ C.inf bot_le hC.2.2.2.2.2.2.2.1
  have hκ : ∀ V ∈ C.κ.support, C.IsRationalPointOver L V := fun V hV =>
    mono ⊥ V bot_le (hC.2.2.2.2.2.2.2.2.1 V hV)
  have dκ : B.degHom Ω C.F C.κ = (C.g : ℤ) - 1 := hC.2.2.2.2.2.2.2.2.2.1
  have hD0 : ∀ V ∈ Φ.D₀.support, C.IsRationalPointOver L V := fun V hV => mono _ V hk0 (hΦ.1 V hV)
  have hXs : ∀ V ∈ X.support, C.IsRationalPointOver L V :=
    pt_of_mem_support_of_fx L (fun V => (hPc p K k Ω hp hU C hC L V hL).2)
      (fun V => (hPc p K k Ω hp hU C hC L V hL).1.1) X hFx
  obtain ⟨Q, -, hQ, hℓ⟩ := hAv p K k Ω hp hU C hC {C.κ + C.nInf C.g, C.κ + C.nInf C.g - X} ∅
  have hSs : ∀ V ∈ (∑ i ∈ Finset.range C.g, C.pnt (Q i)).support, C.IsRationalPointOver L V :=
    forall_mem_support_sum_pnt (C.IsRationalPointOver L) Q (fun i => mono _ _ hk0 (hQ i).1) C.g
  have hX₀s : ∀ V ∈ (∑ i ∈ Finset.range C.g, C.pnt (Q i) - C.nInf C.g).support, C.IsRationalPointOver L V :=
    forall_mem_support_divisor_sub _ hSs (supp_nInf _ hinf _)
  have hXd : B.degHom Ω C.F X = 0 := hX0
  have dX₀ : B.degHom Ω C.F (∑ i ∈ Finset.range C.g, C.pnt (Q i) - C.nInf C.g) = 0 := by
    rw [map_sub, degHom_sum_pnt hdeg1, degHom_nInf hdeg1]; ring
  have hℓ1 : C.ℓ (C.κ + C.nInf C.g) = C.g := by
    have h := PadicSections.G.RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := C.κ + C.nInf C.g) (by
      change 2 * (C.g : ℤ) - 2 < B.degHom Ω C.F _
      rw [map_add, dκ, degHom_nInf hdeg1]; omega)
    change ((C.ℓ _ : ℕ) : ℤ) = B.degHom Ω C.F _ + 1 - C.g at h
    rw [map_add, dκ, degHom_nInf hdeg1] at h
    omega
  have hℓ2 : C.ℓ (C.κ + C.nInf C.g - X) = C.g := by
    have h := PadicSections.G.RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := C.κ + C.nInf C.g - X) (by
      change 2 * (C.g : ℤ) - 2 < B.degHom Ω C.F _
      rw [map_sub, map_add, dκ, degHom_nInf hdeg1, hXd]; omega)
    change ((C.ℓ _ : ℕ) : ℤ) = B.degHom Ω C.F _ + 1 - C.g at h
    rw [map_sub, map_add, dκ, degHom_nInf hdeg1, hXd] at h
    omega
  have hz1 : C.ℓ (C.κ - (∑ i ∈ Finset.range C.g, C.pnt (Q i) - C.nInf C.g)) = 0 := by
    have h := hℓ (C.κ + C.nInf C.g) (Finset.mem_insert_self _ _) C.g
    rw [hℓ1, Nat.sub_self] at h
    rw [← h]; congr 1; abel
  have hz2 : C.ℓ (C.κ - (∑ i ∈ Finset.range C.g, C.pnt (Q i) - C.nInf C.g + X)) = 0 := by
    have h := hℓ (C.κ + C.nInf C.g - X)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) C.g
    rw [hℓ2, Nat.sub_self] at h
    rw [← h]; congr 1; abel
  obtain ⟨-, hz0, -⟩ := hJh p K k Ω hp hU C hC Φ d hd
  have hdL : ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → (∀ V ∈ D.support, C.IsRationalPointOver L V) → d D ∈ L :=
    fun D hD hsD => hJL p K k Ω hp hU C hC Φ d L D hd hD (fun V hV => by
      have hPt : C.IsRationalPointOver L V := by
        rcases Finset.mem_union.1 hV with h | h
        exacts [hsD V h, hD0 V h]
      exact ⟨hPt, hΦ.2 L V hPt hk0⟩) (hΦ.2 L C.inf hinf hk0)
  have haL := mem_intermediateField_of_mul_self_eq_one L _ hs
  have hY : ∀ Y : C.Dv, B.degHom Ω C.F Y = 0 → (∀ V ∈ Y.support, C.IsRationalPointOver L V) →
      C.ℓ (C.κ - Y) = 0 → (UnitDivisorProduct u Y : Ω) ∈ L := by
    intro Y hY0 hYs hYℓ
    have dp : (C.κ + Y).deg = (C.g : ℤ) - 1 := by
      change B.degHom Ω C.F _ = _; rw [map_add, dκ, hY0, add_zero]
    have dm : (C.κ - Y).deg = (C.g : ℤ) - 1 := by
      change B.degHom Ω C.F _ = _; rw [map_sub, dκ, hY0, sub_zero]
    exact unitDivisorProduct_mem_of_values_mem u a d L Y (hJ _ dp) (fun h0 => (hz0 _ dm).1 h0 hYℓ)
      (hdL _ dm (forall_mem_support_divisor_sub _ hκ hYs)) (hdL _ dp (forall_mem_support_divisor_add _ hκ hYs)) haL
  have h1 := hY _ dX₀ hX₀s hz1
  have h2 := hY _ (by rw [map_add, dX₀, hXd, add_zero]) (forall_mem_support_divisor_add _ hX₀s hXs) hz2
  have e : UnitDivisorProduct u X = (UnitDivisorProduct u (∑ i ∈ Finset.range C.g, C.pnt (Q i) - C.nInf C.g))⁻¹ *
      UnitDivisorProduct u (∑ i ∈ Finset.range C.g, C.pnt (Q i) - C.nInf C.g + X) := by
    rw [unitDivisorProduct_add, inv_mul_cancel_left]
  rw [e, Units.val_mul, Units.val_inv_eq_inv_val]
  exact mul_mem (inv_mem h1) h2

end PadicSections.G.ThetaVarieties
