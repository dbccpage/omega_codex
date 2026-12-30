import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.ComplexWeilWeights
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AdaptedCharacters.IdeleNormCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.CentralCharacterDeterminant
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.FinitePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.IdeleDensity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CriticalFormFunctionalEquation₂
variable {F : Type} [Field F] [NumberField F]

open ArtinGaloisProofs.HeckeCharacterOfForm in
theorem loc_eq (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) : ArtinGaloisProofs.F8B_cen.loc v x = uF v x := by
  refine Units.ext (ArtinGaloisProofs.F8B_cen.ad_ext (fun w => ?_) fun w => ?_)
  · show ArtinGaloisProofs.F8B_cen.evF w (ArtinGaloisProofs.F8B_cen.localToAdele v (x : v.adicCompletion F)) = _
    rw [ArtinGaloisProofs.F8B_cen.evalFinite_localToAdele]
    refine Eq.trans ?_ (ArtinGaloisProofs.HeckeCharacterApproximation₂.finiteLocalIdele_snd_eq_one_add_single v w x).symm
    by_cases h : w = v
    · subst h
      rw [RestrictedProduct.mulSingle_eq_same, RestrictedProduct.single_eq_same]
      ring
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h, RestrictedProduct.single_eq_of_ne' _ _ (Ne.symm h), add_zero]
  · exact (ArtinGaloisProofs.HeckeCharacterApproximation₂.finiteLocalIdele_fst_apply v x w).symm

theorem norm_pow (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) :
    ∃ d : ℤ, ‖(x : v.adicCompletion F)‖ = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ d := by
  have hx : Valued.v (x : v.adicCompletion F) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  refine ⟨(WithZero.unzero hx).toAdd, ?_⟩
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hx]
  simp

theorem chi_eq {χ : (RamanujanSelberg.Ad F)ˣ →* Circle} (hk : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ χ) (t : ℝ) {ρ : AutomorphicRepresentation.Rep F 1} (hc : ρ.Cuspidal)
    (hχ : ArtinGaloisProofs.e_comp.IsCentralCharacterOf ρ χ) (h : ∀ᶠ v in cofinite, ρ.HasSatakeParameters v {((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I)})
    (z : (RamanujanSelberg.Ad F)ˣ) : χ z = ArtinGaloisProofs.IdeleNormCharacters₂.chi t z := by
  let H : Subgroup (RamanujanSelberg.Ad F)ˣ := (χ * (ArtinGaloisProofs.IdeleNormCharacters₂.chi t)⁻¹).ker
  have hH : ∀ y, y ∈ H ↔ χ y = ArtinGaloisProofs.IdeleNormCharacters₂.chi t y := fun y => by
    show χ y * (ArtinGaloisProofs.IdeleNormCharacters₂.chi t y)⁻¹ = 1 ↔ _
    rw [mul_inv_eq_one]
  have hp := ArtinGaloisProofs.IdeleNormCharacters₂.isHeckeCharacter_chi (F := F) t
  refine (hH z).1 (ArtinGaloisProofs.F8B_cen.rigid H ?_ (fun γ => (hH _).2 ((hk.2 γ).trans (hp.2 γ).symm))
    (eventually_cofinite.1 h).toFinset (fun v hv x => ?_) z)
  · have e : (H : Set (RamanujanSelberg.Ad F)ˣ) = {y | χ y = ArtinGaloisProofs.IdeleNormCharacters₂.chi t y} := Set.ext hH
    rw [e]
    exact isClosed_eq hk.1 hp.1
  · have hv' : ρ.HasSatakeParameters v {((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I)} := by
      by_contra hne
      exact hv ((eventually_cofinite.1 h).mem_toFinset.2 hne)
    obtain ⟨-, φ, hφ, hne, hK, hh⟩ := hv'
    rw [hc.2.1, Submodule.mem_bot] at hne
    obtain ⟨g₀, hg₀⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 hne
    have hK' : ∀ k ∈ RamanujanSelberg.KO v 1, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g := fun k hk' g => congrFun (hK k hk') g
    have hval : ∀ y : (v.adicCompletion F)ˣ,
        φ (g₀ * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal 1 y)) = (χ (ArtinGaloisProofs.HeckeCharacterOfForm.uF v y) : ℂ) * φ g₀ := fun y => by
      rw [ArtinGaloisProofs.e_comp.jFin_scalar₃, hχ φ hφ]
    let ψ : (v.adicCompletion F)ˣ →* Circle := (χ * (ArtinGaloisProofs.IdeleNormCharacters₂.chi t)⁻¹).comp (ArtinGaloisProofs.HeckeCharacterApproximation₂.finitePlaceIdeleHom v)
    have hψ : ∀ y, ψ y = χ (ArtinGaloisProofs.HeckeCharacterOfForm.uF v y) * (ArtinGaloisProofs.IdeleNormCharacters₂.chi t (ArtinGaloisProofs.HeckeCharacterOfForm.uF v y))⁻¹ := fun y => rfl
    have h1 : ∀ k : (v.adicCompletionIntegers F)ˣ,
        ψ (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k) = 1 := fun k => by
      rw [hψ, mul_inv_eq_one]
      refine Circle.ext ?_
      erw [ArtinGaloisProofs.IdeleNormCharacters₂.chi_local_unit_eq_norm_cpow, ArtinGaloisProofs.IdeleNormCharacters₂.norm_unit]
      rw [Complex.ofReal_one, one_cpow]
      refine mul_right_cancel₀ hg₀ ?_
      rw [one_mul, ← hval]
      refine hK' _ ⟨Units.map (MonoidHom.id _) (RamanujanSelberg.blockScalarDiagonal 1 k), ?_⟩ g₀
      refine Units.ext ?_
      ext i j
      fin_cases i; fin_cases j
      simp [ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_val]
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.HeckeCharacterApproximation₂.unifEx v
    have h2 : ψ ϖ = 1 := by
      rw [hψ, mul_inv_eq_one]
      refine Circle.ext ?_
      erw [ArtinGaloisProofs.IdeleNormCharacters₂.chi_local_unit_eq_norm_cpow, ArtinGaloisProofs.IdeleNormCharacters₂.norm_unif v ϖ hϖ, ArtinGaloisProofs.IdeleNormCharacters₂.cpow_inv_q]
      refine mul_right_cancel₀ hg₀ ?_
      rw [← hval]
      have e := hh ϖ hϖ 1 le_rfl
      rw [hc.2.1, Submodule.mem_bot, sub_eq_zero] at e
      have e' := congrFun e g₀
      rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆ _) _ hK'] at e'
      rw [e']
      simp [Multiset.esymm, Multiset.powersetCard_one]
    obtain ⟨d, hd⟩ := norm_pow v x
    refine (hH _).2 (mul_inv_eq_one.1 ?_)
    rw [loc_eq, ← hψ, ArtinGaloisProofs.HeckeCharacterApproximation₂.fin_part ψ h1 hϖ x d hd, h2, _root_.one_zpow]

theorem nA_uI_eq_one (w : InfinitePlace F) (e : w.Completion ≃+* ℂ) (he : Continuous e) (x : ℂˣ) (hx : ‖(x : ℂ)‖ = 1)
    (hn : ∀ y, ‖e y‖ = ‖y‖) : ArtinGaloisProofs.IdeleNormCharacters₂.nA (ArtinGaloisProofs.HeckeCharacterApproximation₂.uI w e x) = 1 := by
  rw [ArtinGaloisProofs.IdeleNormCharacters₂.nA, AutomorphicRepresentationsGL.abF, finprod_eq_one_of_forall_eq_one fun v => ?_, mul_one]
  · refine Finset.prod_eq_one fun w' _ => ?_
    by_cases h : w' = w
    · subst h
      rw [← hn, show e (((ArtinGaloisProofs.HeckeCharacterApproximation₂.uI w' e x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).1 w') = x from
        ArtinGaloisProofs.HeckeCharacterApproximation₂.infiniteComponent_infiniteLocalIdele_self w' e x, hx, one_pow]
    · rw [ArtinGaloisProofs.HeckeCharacterApproximation₂.uI_infinite_component, Pi.single_eq_of_ne h, add_zero, norm_one, one_pow]
  · show ‖((ArtinGaloisProofs.HeckeCharacterApproximation₂.uI w e x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 v‖ = 1
    rw [ArtinGaloisProofs.HeckeCharacterApproximation₂.infiniteLocalIdele_snd_apply, norm_one]

theorem exists_iso_equiv {τ : F →+* ℂ} (hτ : ¬ ComplexEmbedding.IsReal τ) :
    ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ (∀ y, ‖e y‖ = ‖y‖) ∧
      ∀ y : F, e (algebraMap F _ y) = τ y := by
  have hw : (InfinitePlace.mk τ).IsComplex := InfinitePlace.isComplex_mk_iff.2 hτ
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding (InfinitePlace.mk τ)
  have he : ∀ y : F, e (algebraMap F _ y) = (InfinitePlace.mk τ).embedding y := fun y =>
    (InfinitePlace.Completion.extensionEmbedding_coe _ _).trans (congrArg _ rfl)
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · exact ⟨e, hi.continuous, fun y => hi.norm_map_of_map_zero (map_zero _) y, fun y => by rw [he, h]⟩
  · refine ⟨e.trans (starRingAut : ℂ ≃+* ℂ), Complex.continuous_conj.comp hi.continuous,
      fun y => (Complex.norm_conj _).trans (hi.norm_map_of_map_zero (map_zero _) y), fun y => ?_⟩
    show (starRingEnd ℂ) (e (algebraMap F _ y)) = τ y
    rw [he, h]
    exact Complex.conj_conj _

theorem abs_wt (hfl : AutomorphicRepresentation.FormLink) {r : LocalCorrespondence.Rec} {n : ℕ} {ρ : AutomorphicRepresentation.Rep F n} {φ : AutomorphicRepresentation.Fam F n} (hc : ρ.Cuspidal)
    (hu : ρ.Unitary) (hr : ρ.Rec r φ) {t : ℝ} (h : CompletedLFunctionResults.IsAbs ρ t) {τ : F →+* ℂ}
    (hτ : ¬ ComplexEmbedding.IsReal τ) :
    n = 1 ∧ ∀ L U, Module.finrank ℂ (CompletedLFunctionResults.wt (φ.inf τ) L U) ≠ 0 → L = 0 := by
  have hn : n = 1 := by
    obtain ⟨v, hv⟩ := (h : ∀ᶠ v in cofinite, ρ.HasSatakeParameters v (CompletedLFunctionResults.contra t (fun _ => {1}) v)).exists
    simpa [CompletedLFunctionResults.contra] using hv.1.symm
  subst hn
  refine ⟨rfl, fun L U hne => ?_⟩
  obtain ⟨χ, hk, hcc⟩ := ArtinGaloisProofs.e_comp.cc_exists hfl hc hu
  have hsat : ∀ᶠ v in cofinite, ρ.HasSatakeParameters v {((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I)} :=
    (h : ∀ᶠ v in cofinite, ρ.HasSatakeParameters v (CompletedLFunctionResults.contra t (fun _ => {1}) v)).mono fun v hv => by
      simpa [CompletedLFunctionResults.contra] using hv
  obtain ⟨e, ce, ne, he⟩ := exists_iso_equiv hτ
  obtain ⟨b, l, u, hW, hR⟩ := (hr.2 τ).2 e ce he
  have hd : Diag (φ.inf τ) b l u := fun x z i => hW.1 x z i
  rw [finrank_wt hd] at hne
  obtain ⟨i, hi, -⟩ := Set.nonempty_of_ncard_ne_zero hne
  have key : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → (x : ℂ) ^ (l i) = 1 := by
    intro x hx
    have h1 := ArtinGaloisProofs.e_comp.det_complex hc hcc e ce he (hr.2 τ) (ArtinGaloisProofs.e_comp.isC_of_weights hW) x
    rw [chi_eq hk t hc hcc hsat, show ArtinGaloisProofs.e_comp.uI _ e x = ArtinGaloisProofs.HeckeCharacterApproximation₂.uI _ e x from rfl,
      ArtinGaloisProofs.IdeleNormCharacters₂.chi_val, nA_uI_eq_one _ e ce x hx ne, Complex.ofReal_one, one_cpow] at h1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa [ArtinGalois.Par.detComplex, ArchimedeanLanglandsParameter.complexQuasiCharacter, hx] using h1.symm
  rw [← hi]
  by_contra hl
  have hx : ‖Complex.exp (((Real.pi / (l i : ℝ) : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h1 := key (Units.mk0 _ (Complex.exp_ne_zero _)) hx
  rw [Units.val_mk0, ← Complex.exp_int_mul,
    show ((l i : ℤ) : ℂ) * (((Real.pi / (l i : ℝ) : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I by
      have : (l i : ℂ) ≠ 0 := by exact_mod_cast hl
      push_cast; field_simp, Complex.exp_pi_mul_I] at h1
  norm_num at h1

end ArtinGaloisProofs.CriticalFormFunctionalEquation₂
