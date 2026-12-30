import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.TranslateCover
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.SeventhCondition

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_generating_sections (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (a : T.M) (D : C.Dv) (e : T.M → C.F) (c : C.CurvePlace₂ → T.M → Ωˣ)
    (hK : Kvc C T π a D e c) (β : T.M) (hβk : T.IsFixedOverSubfield (k0 K k Ω) β)
    (hw : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + β) ≠ 0 ∧ T.ϑ (y + (a + β)) ≠ 0)
    (κ : Ω) (hκ0 : κ ≠ 0) (hκ : κ • e β ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a)) :
    ∃ Z : C.Dv, 0 ≤ Z ∧ ∀ N : ℤ, 2 * (C.g : ℤ) + Z.deg ≤ N → ∃ (n : ℕ) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a) ∧ x i ∈ B.LSp (D + C.nInf N)) ∧
      ∀ V : C.CurvePlace₂, (∀ y : T.M, π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β) ≠ 0 ∧ T.ϑ (y + (a + β)) ≠ 0) →
        ∃ i, x i ∉ B.LSp (D + C.nInf N - C.pnt V) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  have hex : ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β) ≠ 0 →
      T.ϑ (y + (a + β)) ≠ 0 → V.1.valuation (e β) = V.1.valuation (un C V) ^ (-D V) := by
    intro V y hV h1 h2
    obtain ⟨hle, hcfe⟩ := hK V y β (un C V) hV rfl h1
    have hc0 : C.cf V (un C V) (D V) (e β) ≠ 0 := by
      rw [hcfe]
      refine mul_ne_zero (c V y).ne_zero (div_ne_zero ?_ h1)
      rw [add_assoc]; exact h2
    exact valuation_eq_of_coeff_ne_zero C (hu V) (hcf V).2.2.1 hdiv hle hc0
  have he0 : e β ≠ 0 := by
    obtain ⟨V, y, hV, h1, h2⟩ := hw
    intro h0
    have := hex V y hV h1 h2
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero V (hu V)) this.symm
  obtain ⟨Dβ, hDβ⟩ := hdiv _ he0
  obtain ⟨V₀, y₀, hV₀, h01, -⟩ := hw
  have hfin := thetaVanishingPlaces_finite p K k Ω hp hU C hC h T hT π hπ β V₀ y₀ hV₀ h01
  obtain ⟨Z, hZ0, hZout, hZin⟩ := exists_effective_supported_inL_add (un C) hu (e β) Dβ hDβ D hfin.toFinset (by
    intro V hV
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
    have h1 : T.ϑ (y + β) ≠ 0 := fun hz => hV (hfin.mem_toFinset.2 ⟨y, hy.symm, hz⟩)
    exact (hK V y β (un C V) hy.symm rfl h1).1)
  refine ⟨Z, hZ0, fun N hN => ?_⟩
  set X : C.Dv := C.nInf N - Z with hX
  have hXdeg : 2 * (C.g : ℤ) ≤ X.deg := by
    rw [hX, DivisorDegreeRank.divisor_deg_sub₁₀, deg_multiple_infinity C hF]; linarith
  have hpt : ∀ V ∈ X.support, C.IsRationalPointOver (k0 K k Ω) V := by
    intro V hV
    by_cases hVi : V = C.inf
    · subst hVi; exact infinityRationalBaseChange_of_coefficients laurentExpansion_Cf_holds p K k Ω hp hU C hC (k0 K k Ω)
    · have hXV : X V ≠ 0 := Finsupp.mem_support_iff.1 hV
      have hZV : Z V ≠ 0 := by
        intro hz; apply hXV
        rw [hX, Finsupp.sub_apply, hz, sub_zero]
        simp [Cv.nInf, Finsupp.single_apply, Ne.symm hVi]
      have hVb : V ∈ ThetaVanishingPlaces C T π β := by
        by_contra hn; exact hZV (hZout V (fun hm => hn (hfin.mem_toFinset.1 hm)))
      exact rational_of_mem_thetaVanishingPlaces p K k Ω hp hU C hC h T hT π hπ β hβk hfin V hVb
  have hjp := (JacobianConstruction.jp p K k Ω hp hU C hC (k0 K k Ω) X hpt).1
  have : FiniteDimensional Ω (B.LSp X) := (hg.1 X).1
  obtain ⟨n, x', hx'S, hx'V⟩ := FiniteAvoidingFamily.fin_family (B.LSp X)
    ((B.LSp X : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) hjp.symm (fun V => B.LSp (X - Finsupp.single V 1))
    (fun V => DivisorClassFieldPart01.bpf hF hg hXdeg V)
  refine ⟨n, fun i => κ • (e β * x' i), fun i => ⟨?_, ?_⟩, fun V hVg => ?_⟩
  · show κ • (e β * x' i) ∈ _
    rw [← smul_mul_assoc]
    exact (C.FunctionSubfieldOver _).mul_mem hκ (FL_le_FL_of_le₂ C le_sup_left (hx'S i).2)
  · apply Submodule.smul_mem
    have h3 := inL_add_mul hZin (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 (hx'S i).1)
    have e3 : D + Z + X = D + C.nInf N := by rw [hX]; abel
    rw [e3] at h3
    exact RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.2 h3
  · obtain ⟨i, hi⟩ := hx'V V
    refine ⟨i, fun hin => ?_⟩
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
    obtain ⟨g1, g2⟩ := hVg y hy.symm
    have hZV : Z V = 0 := hZout V (fun hm => by
      obtain ⟨y', hy', hz⟩ := hfin.mem_toFinset.1 hm
      exact (hVg y' hy').1 hz)
    have hfe : V.1.valuation (e β) = V.1.valuation (un C V) ^ (-(D + Z) V) := by
      rw [Finsupp.add_apply, hZV, add_zero]; exact hex V y hy.symm g1 g2
    have hx0 : x' i ≠ 0 := fun h0 => hi (h0 ▸ Submodule.zero_mem _)
    obtain ⟨Dx, hDx⟩ := hdiv _ hx0
    have hnot := not_inL_sub_single_mul (hu V) hfe hDx (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 (hx'S i).1)
      (fun h => hi (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.2 h))
    have e3 : D + Z + X - Finsupp.single V 1 = D + C.nInf N - C.pnt V := by
      rw [hX]; simp only [Cv.pnt]; abel
    rw [e3] at hnot
    apply hnot
    have e4 : e β * x' i = κ⁻¹ • (κ • (e β * x' i)) := by
      rw [smul_smul, inv_mul_cancel₀ hκ0, one_smul]
    rw [e4]
    exact RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 (Submodule.smul_mem _ _ hin)

end PadicSections.G.Mv
