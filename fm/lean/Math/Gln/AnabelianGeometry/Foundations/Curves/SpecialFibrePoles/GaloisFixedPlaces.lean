import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace GaloisFixesSpecialFibrePoles
theorem unit_iff {L : Type} [Field L] (A : ValuationSubring L) (x : A) : IsUnit x ↔ x.1 ≠ 0 ∧ x.1⁻¹ ∈ A := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : A) : L) * ((u⁻¹ : Aˣ) : A) = 1 := congrArg Subtype.val u.mul_inv
    refine ⟨fun h => ?_, ?_⟩
    · rw [h, zero_mul] at h1
      exact zero_ne_one h1
    · rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((u⁻¹ : Aˣ) : A).2
  · rintro ⟨h0, h1⟩
    exact ⟨⟨x, ⟨x.1⁻¹, h1⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
theorem sep {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (hF : IsFunField K L)
    (S : Finset (HPlace K L)) (w : HPlace K L) :
    ∃ g : L, g ∈ w.1 ∧ g⁻¹ ∉ w.1 ∧ ∀ w' ∈ S, w' ≠ w → g ∈ w'.1 ∧ g⁻¹ ∈ w'.1 := by
  obtain ⟨h, E, -, hE, hS⟩ := PadicSections.K.moving_lemma_curve K L hF (-(Finsupp.single w 1)) (insert w S)
  have hw : E w = 1 := by
    have h1 := hS w (Finset.mem_insert_self _ _)
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_eq_same] at h1
    omega
  obtain ⟨s, hs⟩ := PadicSections.V.Sec4RUnifB_unif.{0} K L hF w
  have hv := hE w s hs
  rw [hw, zpow_one] at hv
  refine ⟨h, ?_, ?_, fun w' hw' hne => ?_⟩
  · rw [← ValuationSubring.valuation_le_one_iff, hv]
    exact hs.1.le
  · intro hmem
    have hs0 : w.1.valuation s ≠ 0 := Voc_unif_ne_zero w hs
    have hh : h ∈ w.1 := by rw [← ValuationSubring.valuation_le_one_iff, hv]; exact hs.1.le
    have hh0 : h ≠ 0 := fun h0 => hs0 (by rw [← hv, h0, map_zero])
    have hu : IsUnit (⟨h, hh⟩ : w.1) := (unit_iff _ _).2 ⟨hh0, hmem⟩
    have h1 := (ValuationSubring.valuation_eq_one_iff _ _).1 hu
    have h2 : w.1.valuation h = 1 := h1
    rw [hv] at h2
    exact absurd hs.1 (by rw [h2]; exact lt_irrefl 1)
  · have hz : E w' = 0 := by
      have h1 := hS w' (Finset.mem_insert_of_mem hw')
      simpa [Finsupp.single_apply, Ne.symm hne] using h1
    obtain ⟨s', hs'⟩ := PadicSections.V.Sec4RUnifB_unif.{0} K L hF w'
    have hv' := hE w' s' hs'
    rw [hz, zpow_zero] at hv'
    exact ⟨(ValuationSubring.valuation_le_one_iff _ _).1 hv'.le,
      (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hv', inv_one])⟩
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
private lemma fixes_subfield_of_fixes_field {l : ℕ} [Fact l.Prime] {k1 k2 : FinitePadicSubfield l} (h : k1.1 ≤ k2.1) {σ : Au l} (hσ : IsIsometryFixingField k2 σ) : IsIsometryFixingField k1 σ :=
  ⟨hσ.1, fun a ha => hσ.2 a (h ha)⟩
end GaloisFixesSpecialFibrePoles
theorem galoisFixesSpecialFibrePoles_holds (h0 : M0) : GaloisFixesSpecialFibrePoles := by
  intro l _ Ω κ F _ _ _ _ b M k τ hRa w hw _
  have hfun : IsFunField κ (M.Fb w.1) := (M.rd w.1).1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have hfinS : {W : HPlace κ (M.Fb w.1) | M.red w.1 M.t ∉ W.1}.Finite :=
    ((specialFibrePolesFinite_holds h0 l Ω κ F b M).1.preimage (sigma_mk_injective.injOn)).subset (fun W hW => hW)
  obtain ⟨g, -, hg2, hg3⟩ := GaloisFixesSpecialFibrePoles.sep hfun hfinS.toFinset w.2
  obtain ⟨a0, ha0⟩ := (M.rd w.1).2.2.1 g
  obtain ⟨k1, hk1⟩ := hRa.1.smooth₅ a0.1
  refine ⟨GaloisFixesSpecialFibrePoles.sup k k1, fun σ hσ => ?_⟩
  have hσk : IsIsometryFixingField k σ := GaloisFixesSpecialFibrePoles.fixes_subfield_of_fixes_field le_sup_left hσ
  have hsa : (τ σ).σ a0.1 = a0.1 := hk1 σ (GaloisFixesSpecialFibrePoles.fixes_subfield_of_fixes_field le_sup_right hσ)
  obtain ⟨hst, hsV, -⟩ := hRa.2 σ hσk
  have hV : ∀ x, (τ σ).σ x ∈ M.V w.1 ↔ x ∈ M.V w.1 := hsV w.1
  let sA : M.V w.1 →+* M.V w.1 :=
    { toFun := fun x => ⟨(τ σ).σ x.1, (hV x.1).2 x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hsAv : ∀ x, (sA x).1 = (τ σ).σ x.1 := fun x => rfl
  have hLH := (M.rd w.1).2.1
  have hker : ∀ x : M.V w.1, M.R w.1 x = 0 ↔ ¬ IsUnit x := by
    intro x
    constructor
    · intro h hu
      exact (hu.map (M.R w.1)).ne_zero h
    · intro hu
      by_contra h
      exact hu (isUnit_of_map_unit (M.R w.1) x (isUnit_iff_ne_zero.2 h))
  have hunit : ∀ x : M.V w.1, IsUnit (sA x) ↔ IsUnit x := by
    intro x
    rw [GaloisFixesSpecialFibrePoles.unit_iff, GaloisFixesSpecialFibrePoles.unit_iff, hsAv, ← map_inv₀, hV]
    simp only [ne_eq, EmbeddingLike.map_eq_zero_iff]
  have hK : ∀ x ∈ RingHom.ker (M.R w.1), ((M.R w.1).comp sA) x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    rw [RingHom.comp_apply, hker, hunit, ← hker]
    exact hx
  let e := RingHom.quotientKerEquivOfSurjective (M.rd w.1).2.2.1
  let φ : M.Fb w.1 →+* M.Fb w.1 :=
    (Ideal.Quotient.lift (RingHom.ker (M.R w.1)) ((M.R w.1).comp sA) hK).comp e.symm.toRingHom
  have hφ : ∀ x, φ (M.R w.1 x) = M.R w.1 (sA x) := by
    intro x
    show Ideal.Quotient.lift _ _ hK (e.symm (M.R w.1 x)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  have hred : ∀ x (hx : x ∈ M.V w.1), M.red w.1 x = M.R w.1 ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hGs : LiesOverGaussPoint₂ b M.t (M.V w.1) := (M.ff.2.2.2 _).2 ⟨w.1, rfl⟩
  have ht : M.t ∈ M.V w.1 := by
    have h1 := hGs.2 0 b.O.zero_mem
    simp only [map_zero, sub_zero] at h1
    exact (ValuationSubring.valuation_le_one_iff _ _).1 h1.le
  have hκ : ∀ y : κ, algebraMap κ (M.Fb w.1) y ∈ w.2.1.comap φ := by
    intro y
    obtain ⟨c, rfl⟩ := b.ok.2.1 y
    have hc : algebraMap Ω F c ∈ M.V w.1 := (hGs.1 c).2 c.2
    rw [ValuationSubring.mem_comap, ← (M.rd w.1).2.2.2 c hc, hφ]
    obtain ⟨c', hc'1, -⟩ := hRa.1.cst σ hσk c
    have hc'V : algebraMap Ω F c' ∈ M.V w.1 := by rw [← hc'1]; exact (hV _).2 hc
    have hc'O : c' ∈ b.O := (hGs.1 c').1 hc'V
    have hsc : sA ⟨algebraMap Ω F c, hc⟩ = ⟨algebraMap Ω F ((⟨c', hc'O⟩ : b.O) : Ω), hc'V⟩ := Subtype.ext hc'1
    rw [hsc, (M.rd w.1).2.2.2 ⟨c', hc'O⟩]
    exact w.2.2.1 _
  have hφt : φ (M.red w.1 M.t) = M.red w.1 M.t := by
    rw [hred _ ht, hφ]
    congr 1
    exact Subtype.ext hst
  have hnt : M.red w.1 M.t ∉ w.2.1.comap φ := by
    rw [ValuationSubring.mem_comap, hφt]
    exact hw
  let W'' : HPlace κ (M.Fb w.1) := ⟨w.2.1.comap φ, hκ, fun h => hnt (by rw [h]; exact ValuationSubring.mem_top _)⟩
  have hga : φ g = g := by
    rw [← ha0, hφ]
    congr 1
    exact Subtype.ext hsa
  have hW : W'' = w.2 := by
    by_contra hne
    have hmem : W'' ∈ hfinS.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact hnt
    have h2 : g⁻¹ ∈ w.2.1.comap φ := (hg3 W'' hmem hne).2
    apply hg2
    rwa [ValuationSubring.mem_comap, map_inv₀, hga] at h2
  have hcm : w.2.1.comap φ = w.2.1 := congrArg Subtype.val hW
  intro a
  by_cases ha : a ∈ M.V w.1
  · have hsa' := (hV a).2 ha
    rw [hred _ hsa', hred _ ha]
    have h3 : M.R w.1 ⟨(τ σ).σ a, hsa'⟩ = φ (M.R w.1 ⟨a, ha⟩) := by rw [hφ]; rfl
    rw [h3, ← ValuationSubring.mem_comap, hcm]
  · have hsa' : (τ σ).σ a ∉ M.V w.1 := fun h => ha ((hV a).1 h)
    simp only [GaussModel.red, dif_neg ha, dif_neg hsa']
end PadicSections.G.LocalCurveModels
