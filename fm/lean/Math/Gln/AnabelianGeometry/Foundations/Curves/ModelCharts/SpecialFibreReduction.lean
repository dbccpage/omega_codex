import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.PolynomialValuation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXF1
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem gs_param_V (i : Fin M.n) : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 _).2 ⟨i, rfl⟩
theorem const_mem_partValuationRing (i : Fin M.n) (c : b.O) : ArtinSchreierPicard.up b.O c ∈ M.V i := ((gs_param_V M i).1 c).2 c.2
theorem param_mem_partValuationRing (i : Fin M.n) : M.t ∈ M.V i := by
  have h := (gs_param_V M i).2 0 b.O.zero_mem
  simp only [map_zero, sub_zero] at h
  exact (ValuationSubring.valuation_le_one_iff _ _).1 h.le
theorem residue_eval_param_eq_aeval (i : Fin M.n) (m : Polynomial b.O) :
    ∃ h : m.eval₂ (ArtinSchreierPicard.up b.O) M.t ∈ M.V i, M.R i ⟨_, h⟩ = Polynomial.aeval (M.R i ⟨M.t, param_mem_partValuationRing M i⟩) (m.map b.r) := by
  let u : b.O →+* M.V i := (ArtinSchreierPicard.up b.O).codRestrict (M.V i) (const_mem_partValuationRing M i)
  have e1 : ((m.eval₂ u ⟨M.t, param_mem_partValuationRing M i⟩ : M.V i) : F) = m.eval₂ (ArtinSchreierPicard.up b.O) M.t := by
    have := Polynomial.hom_eval₂ m u (M.V i).toSubring.subtype ⟨M.t, param_mem_partValuationRing M i⟩
    exact this
  refine ⟨e1 ▸ (m.eval₂ u ⟨M.t, param_mem_partValuationRing M i⟩).2, ?_⟩
  have e2 : (⟨_, e1 ▸ (m.eval₂ u ⟨M.t, param_mem_partValuationRing M i⟩).2⟩ : M.V i) = m.eval₂ u ⟨M.t, param_mem_partValuationRing M i⟩ := Subtype.ext e1.symm
  rw [e2, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  ext c
  exact (M.rd i).2.2.2 c _
theorem aeval_reduced_param_ne_zero (i : Fin M.n) (p : Polynomial κ) (hp : p ≠ 0) :
    Polynomial.aeval (M.R i ⟨M.t, param_mem_partValuationRing M i⟩) p ≠ 0 := by
  intro h0
  have halg : IsAlgebraic κ (M.R i ⟨M.t, param_mem_partValuationRing M i⟩) := ⟨p, hp, h0⟩
  obtain ⟨e, he⟩ := (M.rd i).1.2.2 _ halg
  obtain ⟨c, rfl⟩ := b.ok.2.1 e
  have hc' : algebraMap Ω F (c : Ω) ∈ M.V i := const_mem_partValuationRing M i c
  have hmem : M.t - algebraMap Ω F c ∈ M.V i := (M.V i).sub_mem (param_mem_partValuationRing M i) hc'
  have hunit : IsUnit (⟨M.t - algebraMap Ω F c, hmem⟩ : M.V i) :=
    ((M.V i).valuation_eq_one_iff _).2 ((gs_param_V M i).2 (c : Ω) c.2)
  have hR : M.R i ⟨M.t - algebraMap Ω F c, hmem⟩ = 0 := by
    have : (⟨M.t - algebraMap Ω F c, hmem⟩ : M.V i) = ⟨M.t, param_mem_partValuationRing M i⟩ - ⟨algebraMap Ω F c, hc'⟩ := rfl
    rw [this, map_sub, (M.rd i).2.2.2 c, he, sub_self]
  exact (hunit.map (M.R i)).ne_zero hR
theorem residue_inv_eval_param_eq_inv_aeval (i : Fin M.n) (m : Polynomial b.O) (hm : m.Monic) :
    ∃ h : (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ ∈ M.V i, M.R i ⟨_, h⟩ = (Polynomial.aeval (M.R i ⟨M.t, param_mem_partValuationRing M i⟩) (m.map b.r))⁻¹ := by
  obtain ⟨h, e⟩ := residue_eval_param_eq_aeval M i m
  have hne : Polynomial.aeval (M.R i ⟨M.t, param_mem_partValuationRing M i⟩) (m.map b.r) ≠ 0 := aeval_reduced_param_ne_zero M i _ (hm.map b.r).ne_zero
  have hu : IsUnit (⟨_, h⟩ : M.V i) := by
    have := (M.rd i).2.1
    exact isUnit_of_map_unit (M.R i) _ (by rw [e]; exact hne.isUnit)
  obtain ⟨u, hu'⟩ := hu
  have hinv : (((u⁻¹ : (M.V i)ˣ) : M.V i) : F) = (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ :=
    (map_units_inv (M.V i).toSubring.subtype u).trans (by rw [hu']; rfl)
  refine ⟨hinv ▸ ((u⁻¹ : (M.V i)ˣ) : M.V i).2, ?_⟩
  have e3 : (⟨_, hinv ▸ ((u⁻¹ : (M.V i)ˣ) : M.V i).2⟩ : M.V i) = ((u⁻¹ : (M.V i)ˣ) : M.V i) := Subtype.ext hinv.symm
  rw [e3, map_units_inv (M.R i) u, hu', e]
theorem red_eq_residue_of_mem₃ (i : Fin M.n) (a : F) (h : a ∈ M.V i) : M.red i a = M.R i ⟨a, h⟩ := dif_pos h
end PXF1
theorem specialFibreParamValues_holds (h2 : M2) : SpecialFibreParamValues := by
  intro l _ Ω κ F _ _ _ _ b M m hm _ w
  obtain ⟨i, W⟩ := w
  obtain ⟨hI, eI⟩ := residue_inv_eval_param_eq_inv_aeval M i m hm
  have rt : M.red i M.t = M.R i ⟨M.t, param_mem_partValuationRing M i⟩ := red_eq_residue_of_mem₃ M i _ _
  have ri : M.red i (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ = (Polynomial.aeval (M.R i ⟨M.t, param_mem_partValuationRing M i⟩) (m.map b.r))⁻¹ := by
    rw [red_eq_residue_of_mem₃ M i _ hI, eI]
  refine ⟨fun ht => ?_, fun ht => ?_, fun c hc => ?_⟩
  · obtain ⟨Q, hQ⟩ := ((h2 l Ω κ F b M).2.2 ⟨i, W⟩).1
    have hch : M.ch ⟨i, W⟩ = M.t := if_pos ht
    have hint : M.t ∈ IntegralOverChart b (M.ch ⟨i, W⟩) := by
      rw [hch]
      exact isIntegral_algebraMap (R := Subring.closure (insert M.t (algebraMap Ω F '' (b.O : Set Ω))))
        (x := ⟨M.t, Subring.subset_closure (Set.mem_insert _ _)⟩)
    obtain ⟨c, -, hc⟩ := hQ M.t hint
    exact ⟨_, hc⟩
  · show M.red i _ ∈ W.1
    rw [ri]
    rw [rt] at ht
    exact inv_aeval_monic_mem_of_not_mem W _ (hm.map b.r) _ ht
  · show (M.red i _ ∈ W.1 ↔ _)
    rw [ri]
    change ArtinSchreierPicard.Val W (M.red i M.t) c at hc
    rw [rt] at hc
    exact inv_aeval_mem_iff_eval_ne_zero W _ _ c hc (aeval_reduced_param_ne_zero M i _ (hm.map b.r).ne_zero)
end PadicSections.G.LocalCurveModels
