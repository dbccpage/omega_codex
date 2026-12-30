import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.CoefficientLemmas

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem nonspecial_walk_step (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (Ψ Φ₁ : C.Frm) (Q : C.Dv → Ωˣ) (dΨ dB : C.Dv → Ω) (hKey : KeyReductionAlongFramePair C s rp Ψ Φ₁ Q)
    (hΨ3 : ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, Cv.IsLeadingCoeffRepresentative Ψ dΨ Z h)
    (hB2 : ∀ D : C.Dv, D.deg = (C.g : ℤ) - 1 → (dB D = 0 ↔ C.ℓ D ≠ 0))
    (hB3 : ∀ Z : C.Dv, Z.deg = (C.g : ℤ) → ∃ h : C.F, Cv.IsLeadingCoeffRepresentative Φ₁ dB Z h)
    (Z : C.Dv) (V V' : C.CurvePlace₂) (hZ : Z.deg = (C.g : ℤ))
    (hl : C.ℓ (Finsupp.mapDomain rp (Z - C.pnt V)) = 0)
    (hl' : C.ℓ (Finsupp.mapDomain rp (Z - C.pnt V')) = 0)
    (hP : s.SpecializesTo₂ (dΨ (Z - C.pnt V) / (Q (Z - C.pnt V) : Ω)) (dB (Finsupp.mapDomain rp (Z - C.pnt V)))) :
    s.SpecializesTo₂ (dΨ (Z - C.pnt V') / (Q (Z - C.pnt V') : Ω)) (dB (Finsupp.mapDomain rp (Z - C.pnt V'))) := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hdE : B.HDiv.deg (Finsupp.mapDomain rp Z) = (C.g : ℤ) := by rw [deg_mapDomain_divisor hC.1]; exact hZ
  have hdsub : ∀ x : C.CurvePlace₂, (Z - C.pnt x).deg = (C.g : ℤ) - 1 := fun x => by
    rw [DivisorDegreeRank.divisor_deg_sub₁₀, Cv.pnt, DivisorDegreeRank.divisor_deg_single_eq_coeff hC.1, hZ]
  have hdmd : ∀ x : C.CurvePlace₂, B.HDiv.deg (Finsupp.mapDomain rp (Z - C.pnt x)) = (C.g : ℤ) - 1 :=
    fun x => by rw [deg_mapDomain_divisor hC.1]; exact hdsub x
  have hBV : dB (Finsupp.mapDomain rp (Z - C.pnt V)) ≠ 0 := fun h0 =>
    ((hB2 _ (hdmd V)).1 h0) hl
  have hAV : dΨ (Z - C.pnt V) / (Q (Z - C.pnt V) : Ω) ≠ 0 := ne_zero_of_specializesTo s hP hBV
  obtain ⟨h, hRr⟩ := hΨ3 Z hZ
  have hh0 : h ≠ 0 := by
    rintro rfl
    apply hAV
    rw [hRr.2 V, laurentCoeff_zero_of_Md0 p K k Ω hp hU C hC (Ψ.ht V)]
    simp
  obtain ⟨μ, hμ, h'', hh''0, hh''L, hto⟩ := hKey dΨ Z h hZ hRr hh0
  obtain ⟨h', hRr'⟩ := hB3 (Finsupp.mapDomain rp Z) hdE
  have eV : Finsupp.mapDomain rp (Z - C.pnt V) = (Finsupp.mapDomain rp Z) - C.pnt (rp V) := mapDomain_sub_pnt rp Z V
  set c' := C.cf (rp V) (Φ₁.t (rp V)) ((Finsupp.mapDomain rp Z) (rp V)) h' with hc'
  set c'' := C.cf (rp V) (Φ₁.t (rp V)) ((Finsupp.mapDomain rp Z) (rp V)) h'' with hc''
  have hc'0 : c' ≠ 0 := by
    intro h0; apply hBV; rw [eV, hRr'.2 (rp V), ← hc', h0, mul_zero]
  have hbot : B.LSp ((Finsupp.mapDomain rp Z) - C.pnt (rp V)) = ⊥ := riemannRochSpace_eq_bot_of_finrank_eq_zero hC.2.1 _ (by rw [← eV]; exact hl)
  have hcomb : c' • h'' + (-c'') • h' = 0 := by
    have hm : c' • h'' + (-c'') • h' ∈ B.LSp (Finsupp.mapDomain rp Z) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hh''L) (Submodule.smul_mem _ _ hRr'.1)
    have hk : C.cf (rp V) (Φ₁.t (rp V)) ((Finsupp.mapDomain rp Z) (rp V)) (c' • h'' + (-c'') • h') = 0 := by
      rw [laurentCoeff_smul_add_smul p K k Ω hp hU C hC (Φ₁.ht (rp V)), ← hc', ← hc'']; ring
    have := (mem_sub_point_iff_laurentCoeff_eq_zero p K k Ω hp hU C hC (Φ₁.ht (rp V)) hm).2 hk
    rw [hbot] at this
    exact (Submodule.mem_bot _).1 this
  set lam := c'' / c' with hlam
  have hh''eq : h'' = lam • h' + (0 : Ω) • h' := by
    rw [zero_smul, add_zero, hlam]
    have e1 : c' • h'' = c'' • h' := by
      have := hcomb; rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at this; exact this
    rw [div_eq_inv_mul, mul_smul, ← e1, ← mul_smul, inv_mul_cancel₀ hc'0, one_smul]
  have hlam0 : lam ≠ 0 := by
    intro h0; apply hh''0; rw [hh''eq, h0]; simp
  have hR : ∀ x : C.CurvePlace₂, Cv.sg Φ₁ (Finsupp.mapDomain rp Z) (rp x) * C.cf (rp x) (Φ₁.t (rp x)) ((Finsupp.mapDomain rp Z) (rp x)) h'' =
      lam * dB (Finsupp.mapDomain rp (Z - C.pnt x)) := by
    intro x
    rw [mapDomain_sub_pnt rp Z x, hRr'.2 (rp x), hh''eq,
      laurentCoeff_smul_add_smul p K k Ω hp hU C hC (Φ₁.ht (rp x))]
    ring
  have t1 := hto V
  rw [hR V] at t1
  have tμ : s.SpecializesTo₂ μ lam := by
    have := specializesTo_div s t1 hP hBV
    rwa [mul_div_assoc, div_self hAV, mul_one, mul_div_assoc, div_self hBV, mul_one] at this
  have t2 := hto V'
  rw [hR V'] at t2
  have := specializesTo_div s t2 tμ hlam0
  rwa [mul_div_cancel_left₀ _ hμ, mul_div_cancel_left₀ _ hlam0] at this

end PadicSections.G.ThetaVarieties
