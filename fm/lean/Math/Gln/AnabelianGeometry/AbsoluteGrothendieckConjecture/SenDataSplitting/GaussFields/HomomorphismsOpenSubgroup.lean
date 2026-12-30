import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.HomomorphismsFiniteExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.GeneratorChange

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)

theorem exists_finiteExtension_hom_of_gHom (hE : GaussFieldAbelConverse.ExtensionStatement) (hD : GaussFieldAbelConverse.IntegralGeneratorDifferentBound) {h : ℕ} (P : G.De → Fin h → ℤ_[p])
    (hP : G.IsContinuousHomOnOpenSubgroup P) : ∃ (L : Subfield G.CC) (x : G.CC) (F : Polynomial G.CC)
      (hL : GaussFieldAbelConverse.GenOver G.FF L x F), ∃ T : Finset G.CC, finsetAlgebraicOver G.FF T ∧
      (∀ σ : G.De, (∀ s ∈ T, σ.1 s = s) → ∀ a ∈ L, σ.1 a = a) ∧
      ∀ i, GaussFieldAbelConverse.Hom L fun σ => P (isometricAutFixingInclusion G (FF_le_of_genOver G hL) σ) i := by
  obtain ⟨T, hT, hadd, hcont⟩ := hP
  obtain ⟨L, x, F, hL, hfix⟩ := exists_genOver_fixes_iff_fixes_finset G hE hD T hT
  have hFL := FF_le_of_genOver G hL
  have hiT : ∀ σ : isometricAutFixing L, ∀ s ∈ T, (isometricAutFixingInclusion G hFL σ).1 s = s := fun σ =>
    (hfix (isometricAutFixingInclusion G hFL σ)).1 (fun a ha => σ.2.2 a ha)
  have hmul : ∀ σ τ : isometricAutFixing L, isometricAutFixingInclusion G hFL (σ * τ) = isometricAutFixingInclusion G hFL σ * isometricAutFixingInclusion G hFL τ :=
    fun σ τ => Subtype.ext rfl
  refine ⟨L, x, F, hL, T, hT, fun σ hσ => (hfix σ).2 hσ, fun i => ⟨fun σ τ => ?_, fun k => ?_⟩⟩
  · show P (isometricAutFixingInclusion G hFL (σ * τ)) i = P (isometricAutFixingInclusion G hFL σ) i + P (isometricAutFixingInclusion G hFL τ) i
    rw [hmul, hadd _ _ (hiT σ) (hiT τ)]; rfl
  · obtain ⟨Tk, hTk, hk⟩ := hcont k
    refine ⟨Tk, fun s hs => GaussFieldAbelConverse.ArithmeticForms₂.ho_Alg_mono hFL (hTk s hs), fun σ τ hστ => ?_⟩
    have e1 : σ = τ * (τ⁻¹ * σ) := by group
    have hfixk : ∀ s ∈ Tk, (isometricAutFixingInclusion G hFL (τ⁻¹ * σ)).1 s = s := fun s hs => by
      show τ.1.symm (σ.1 s) = s
      rw [hστ s hs]; exact τ.1.symm_apply_apply s
    have e2 : P (isometricAutFixingInclusion G hFL σ) i = P (isometricAutFixingInclusion G hFL τ) i + P (isometricAutFixingInclusion G hFL (τ⁻¹ * σ)) i := by
      conv_lhs => rw [e1]
      rw [hmul, hadd _ _ (hiT τ) (hiT _)]; rfl
    have e3 := (toZModPow_eq_zero_iff_pow_dvd k _).2 (hk _ hfixk i)
    change PadicInt.toZModPow k (P (isometricAutFixingInclusion G hFL σ) i) = PadicInt.toZModPow k (P (isometricAutFixingInclusion G hFL τ) i)
    rw [e2, map_add, e3, add_zero]

theorem isEtaFormOf_eta_div_theta (hEta : GaussFieldAbelConverse.EtaFormProperties) {L : Subfield G.CC} {x : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x F) (T : Finset G.CC) (hT : finsetAlgebraicOver G.FF T)
    (hTL : ∀ σ : G.De, (∀ s ∈ T, σ.1 s = s) → ∀ a ∈ L, σ.1 a = a) {h : ℕ} (P : G.De → Fin h → ℤ_[p])
    (j : isometricAutFixing L → G.De) (hj : ∀ σ, (j σ).1 = σ.1) (hP : ∀ i, GaussFieldAbelConverse.Hom L fun σ => P (j σ) i)
    (D : Fin g → G.CC → G.CC) (hDD : isLogDerivations (G.ext hL) D) :
    G.IsEtaFormOf P (fun i k => GaussFieldAbelConverse.eta (G.ext hL) (fun n => G.io (eps p n)) D (fun σ => P (j σ) i) k / G.θ k) := by
  have hE := fun i => (hEta p G.CC (G.ext hL) _ G.rt _ D (isKummerData_ext_of_genOver G hL) hDD).1 _ (hP i)
  choose u hu using fun i => (hE i).2.2.2.1
  have hFL := FF_le_of_genOver G hL
  refine ⟨u, T, hT, fun σ hσ => ⟨fun i k => ?_, fun i => ?_⟩⟩
  · refine hTL σ hσ _ (L.div_mem ((hE i).2.2.1 k) (hFL (gaussField_theta_mem_FF₂ G k)))
  · let σ' : isometricAutFixing L := ⟨σ.1, σ.2.1, hTL σ hσ⟩
    have hjσ : j σ' = σ := Subtype.ext (hj σ')
    have hiσ : isometricAutFixingInclusion G hFL σ' = σ := Subtype.ext rfl
    have e : G.zp (P (j σ') i) - ∑ k, GaussFieldAbelConverse.eta (G.ext hL) (fun n => G.io (eps p n)) D
        (fun σ => P (j σ) i) k * G.zp (G.κ k (isometricAutFixingInclusion G hFL σ')) = σ.1 (u i) - u i := hu i σ'
    rw [hjσ, hiσ] at e
    rw [← e]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [div_mul_cancel₀ _ (gaussField_theta_ne_zero₃ G k)]

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
