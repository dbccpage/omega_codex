import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MonotoneEnumeration

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

def laurentCoeffLinearMap₂ (hc : C.HasLaurentCoefficients) (Φ : C.Frm) (A B' : C.Dv) : B.LSp B' →ₗ[Ω] (C.I A B' → Ω) where
  toFun f := fun x => C.cf x.1.1 (Φ.t x.1.1) x.1.2 (f : C.F)
  map_add' f g := by
    funext x
    have h := (hc _ _ (Φ.ht x.1.1)).2.1 x.1.2 1 f g
    simp only [one_smul, one_mul] at h
    simp only [Submodule.coe_add, Pi.add_apply, h]
  map_smul' b f := by
    funext x
    have h := (hc _ _ (Φ.ht x.1.1)).2.1 x.1.2 b f 0
    simp only [add_zero, laurentCoeff_zero hc (Φ.ht x.1.1)] at h
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h]

theorem finrank_riemannRochSpace_eq_card_poleIndex (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {B' : C.Dv} (h : Φ.D₀ ≤ B') :
    (Module.finrank Ω (B.LSp B') : ℤ) = Nat.card (C.I Φ.D₀ B') := by
  have hd := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  obtain ⟨hfin, hcard⟩ := finite_poleIndex_and_card_eq_deg_sub_deg hd h
  haveI := Fintype.ofFinite (C.I Φ.D₀ B')
  haveI : FiniteDimensional Ω (B.LSp B') := (hC.2.1.1 B').1
  haveI : FiniteDimensional Ω (B.LSp Φ.D₀) := (hC.2.1.1 Φ.D₀).1
  have hbot : B.LSp Φ.D₀ = ⊥ := Submodule.finrank_eq_zero.1 Φ.hℓ
  have hinj : Function.Injective (laurentCoeffLinearMap₂ hc Φ Φ.D₀ B') := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    have hm : (f : C.F) ∈ B.LSp Φ.D₀ :=
      (forall_coeff_eq_zero_iff_mem_riemannRochSpace hc Φ f.2).1 fun x => congrFun hf x
    rw [hbot, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact Subtype.ext hm
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hle
  have hR := (hC.2.1.1 B').2
  have hdeg0 := Φ.hdeg
  apply le_antisymm
  · exact_mod_cast hle
  · linarith

theorem exists_determinantComparisonData (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {D : C.Dv}
    (hdeg : D.deg = (C.g : ℤ) - 1) (E : C.Dv) (hD : D ≤ 2 • E) (hD₀ : Φ.D₀ ≤ 2 • E) :
    ∃ X : DeterminantComparisonData Φ D, X.E = E := by
  have hd := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  obtain ⟨hf1, hc1⟩ := finite_poleIndex_and_card_eq_deg_sub_deg hd hD
  obtain ⟨hf2, hc2⟩ := finite_poleIndex_and_card_eq_deg_sub_deg hd hD₀
  have hdeg0 := Φ.hdeg
  have hcard : Nat.card (C.I Φ.D₀ (2 • E)) = Nat.card (C.I D (2 • E)) := by
    have : (Nat.card (C.I Φ.D₀ (2 • E)) : ℤ) = Nat.card (C.I D (2 • E)) := by linarith
    exact_mod_cast this
  have hrank : Module.finrank Ω (B.LSp (2 • E)) = Nat.card (C.I D (2 • E)) := by
    have := finrank_riemannRochSpace_eq_card_poleIndex hC hc Φ hD₀
    rw [hcard] at this
    exact_mod_cast this
  haveI : FiniteDimensional Ω (B.LSp (2 • E)) := (hC.2.1.1 _).1
  obtain ⟨e, me⟩ := exists_monotone_equiv_poleIndex Φ D (2 • E)
  obtain ⟨e₀, me₀⟩ := exists_monotone_equiv_poleIndex Φ Φ.D₀ (2 • E)
  let e₀' : Fin (Nat.card (C.I D (2 • E))) ≃ C.I Φ.D₀ (2 • E) := (finCongr hcard.symm).trans e₀
  refine ⟨⟨E, _, Module.finBasisOfFinrankEq Ω _ hrank, e, e₀', me, ?_, hD, hD₀⟩, rfl⟩
  intro i i' h
  exact me₀ _ _ h

theorem determinantDataExist_holds : DeterminantDataExist := by
  intro K Ω _ _ _ C hC hc Φ D hdeg
  let E : C.Dv := D.mapRange abs abs_zero + Φ.D₀.mapRange abs abs_zero
  have hD : D ≤ 2 • E := by
    intro V
    simp only [E, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.mapRange_apply, nsmul_eq_mul, Nat.cast_ofNat]
    linarith [le_abs_self (D V), abs_nonneg (Φ.D₀ V), abs_nonneg (D V)]
  have hD₀ : Φ.D₀ ≤ 2 • E := by
    intro V
    simp only [E, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.mapRange_apply, nsmul_eq_mul, Nat.cast_ofNat]
    linarith [le_abs_self (Φ.D₀ V), abs_nonneg (Φ.D₀ V), abs_nonneg (D V)]
  exact ⟨(exists_determinantComparisonData hC hc Φ hdeg E hD hD₀).choose⟩

end Cv

end PadicSections.G.ThetaVarieties
