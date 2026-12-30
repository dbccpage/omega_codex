import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaZeroPlaces
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.Main
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_placeValue_eq_thetaRatio (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (x₁ x₂ z₁ z₂ : T.M) (hs : x₁ + x₂ = z₁ + z₂)
    (hw : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + z₁) * T.ϑ (y + z₂) ≠ 0) :
    ∃ φ : C.F, ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + z₁) * T.ϑ (y + z₂) ≠ 0 →
      φ ∈ V.1 ∧ C.vl V φ = T.ϑ (y + x₁) * T.ϑ (y + x₂) / (T.ϑ (y + z₁) * T.ϑ (y + z₂)) := by
  have hH1 := thetaRatioIsValue_of_hypotheses₂ (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L
  obtain ⟨V₀, y₀, hV₀, hw₀⟩ := hw
  obtain ⟨φ, hφ⟩ := hH1 p K k Ω hp hU C hC h T hT π hπ 2 ![x₁, x₂] ![z₁, z₂]
    (by simp [Fin.sum_univ_two, hs])
    ⟨V₀, y₀, hV₀, by
      simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      exact hw₀⟩
  refine ⟨φ, fun V y hV hd => ?_⟩
  have hd' : T.ThetaTranslateProduct ![z₁, z₂] y ≠ 0 := by
    simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    exact hd
  obtain ⟨hm, hv⟩ := hφ V y hV hd'
  refine ⟨hm, ?_⟩
  rw [hv]
  simp only [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]

theorem theta_add_ne_zero_of_cl_eq (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {V : C.CurvePlace₂} {y y' : T.M} (hy : π V = ZarhinThetaJacobians.cl T y)
    (hy' : π V = ZarhinThetaJacobians.cl T y') (x : T.M) (hx : T.ϑ (y + x) ≠ 0) : T.ϑ (y' + x) ≠ 0 := by
  have hl : -y + y' ∈ T.Λ := QuotientAddGroup.eq.1 (hy.symm.trans hy')
  have h1 := denominator_add_lattice_eq_zero_iff hT ![x] y (-y + y') hl
  have e : y + (-y + y') = y' := by abel
  rw [e] at h1
  simp only [ThetaVarietyData.ThetaTranslateProduct, Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_zero,
    Finset.prod_singleton] at h1
  exact fun h0 => hx (h1.1 h0)

theorem thetaVanishingPlaces_finite (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (x : T.M) (V : C.CurvePlace₂) (y : T.M) (hV : π V = ZarhinThetaJacobians.cl T y)
    (hx : T.ϑ (y + x) ≠ 0) : (ThetaVanishingPlaces C T π x).Finite :=
  thetaZeroPlacesFinite_of_hypotheses (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L
    p K k Ω hp hU C hC h T hT π hπ x ⟨V, y, hV, hx⟩

theorem exists_forall_theta_add_ne_zero (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (F : Finset T.M) : ∃ β, ∀ X ∈ F, T.ϑ (X + β) ≠ 0 := by
  obtain ⟨A, -, hA⟩ := hT.o11 F {1} (by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact fun hd => hp.not_dvd_one (by exact_mod_cast hd))
  exact ⟨A, fun X hX => by simpa using hA X hX 1 (Finset.mem_singleton_self 1)⟩

theorem exists_place_notMem_finite₂ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {S : Set C.CurvePlace₂} (hS : S.Finite) :
    ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ V ∉ S := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hinf : Infinite C.CurvePlace₂ := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.2.2.1
  obtain ⟨V, hV⟩ := hS.infinite_compl.nonempty
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
  exact ⟨V, y, hy.symm, hV⟩

end PadicSections.G.Mv
