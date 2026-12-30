import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.CompletionExtension
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.FrobeniusLift

noncomputable section
open Classical UniformSpace

namespace PadicSections.G.PeriodRingConstruction
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.IdealPowerFiltration PadicSections.G.FiltrationRingNorm PadicSections.G.ThetaNormBound PadicSections.G.FiltrationNormScalars PadicSections.G.ResiduesGaloisFixed
  PadicSections.G.UltrametricCompletionExtension PadicSections.G.TiltAutomorphismLift

theorem Core_of : PadicSections.G.PeriodRingExistenceStatement.Core := by
  intro l _ B _ _ O sh θ₀ k ϖ q R0 _ al A pr te θ hT hU hS
  obtain ⟨t, ht⟩ := ex_t hT hU
  have h := hyp hS hT hU t ht
  have hr := r_pos hU
  have hr1 := hU.2.1
  letI inst : NormedCommRing R0 := { (rn h hr hr1).toNormedRing with mul_comm := mul_comm }
  have hn : ∀ y : R0, ‖y‖ = N ‖(ϖ : ℂ_[l])‖ A (Ideal.span {πA hS hU, te t}) (πA hS hU) y := fun y => rfl
  have hu : ∀ x y : R0, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => N_add h hr hr1 x y
  haveI := ultra hu
  let cR : R0 →+* Completion R0 := Completion.coeRingHom
  have hcR : ∀ x : R0, cR x = (x : Completion R0) := fun x => rfl
  have hinj : Function.Injective cR := Completion.coe_injective R0
  let A' : Subring (Completion R0) := A.map cR
  let eA : A ≃+* A' := Subring.equivMapOfInjective A cR hinj
  have heA : ∀ a : A, ((eA a : A') : Completion R0) = cR a := fun a => rfl
  have hmm : ∀ {x : R0}, x ∈ A → cR x ∈ A' := fun hx => Subring.mem_map.mpr ⟨_, hx, rfl⟩
  have hsymm : ∀ a : A, eA.symm ⟨cR a, hmm a.2⟩ = a := by
    intro a; apply eA.injective; rw [RingEquiv.apply_symm_apply]; exact Subtype.ext (heA a).symm
  have hcoe : ∀ a' : A', (a' : Completion R0) = cR (eA.symm a') := by
    intro a'; rw [← heA, RingEquiv.apply_symm_apply]
  let pr' : A' →+* O := pr.comp eA.symm.toRingHom
  have hpr' : ∀ a' : A', pr' a' = pr (eA.symm a') := fun a' => rfl
  let te' : O →* A' := eA.toMonoidHom.comp te
  let al' : k.1 →+* Completion R0 := cR.comp al
  have hθ : ∀ y, ‖θ y‖ ≤ ‖y‖ := th_le hS hT hU t ht
  let θ' : Completion R0 →+* ℂ_[l] := Completion.extensionHom θ (cont_of_le'' θ hθ)
  have hθ' : ∀ x : R0, θ' (cR x) = θ x := fun x => Completion.extensionHom_coe θ _ x
  have hact := fun (σ : Au l) (hσ : IsIsometryFixingField k σ) => hT.act σ hσ.1
  choose gB hgB using hact
  have hlift := fun (σ : Au l) (hσ : IsIsometryFixingField k σ) => lift_σ hS hT hU t ht σ hσ (gB σ hσ) (hgB σ hσ)
  choose Gσ hG1 hG2 hG3 using hlift
  obtain ⟨GΦ, hΦ1, hΦ2, hΦ3⟩ := lift_Φ hS hT hU t ht
  let ac : Au l → Completion R0 →+* Completion R0 := fun σ =>
    if hσ : IsIsometryFixingField k σ then Completion.mapRingHom (Gσ σ hσ) (cont_of_le _ (hG3 σ hσ)) else RingHom.id _
  have hac : ∀ σ (hσ : IsIsometryFixingField k σ), ac σ = Completion.mapRingHom (Gσ σ hσ) (cont_of_le _ (hG3 σ hσ)) :=
    fun σ hσ => dif_pos hσ
  let Φ' : Completion R0 →+* Completion R0 := Completion.mapRingHom GΦ (cont_of_le _ hΦ3)
  refine ⟨Completion R0, inferInstance, ⟨al', A', pr', ac, Φ', ?uf, ?nr, ?cst, ?str, ?idl, ?act, ?frb⟩, te', θ', ?bt⟩

  case uf => exact ⟨hU, ⟨θ₀, hT⟩, inferInstance, ultra hu⟩
  case nr =>
    intro y
    refine ⟨fun c => ?_, fun hy => ?_, fun ε hε => ?_⟩
    · induction y using Completion.induction_on with
      | hp => exact isClosed_eq (continuous_const.mul continuous_id).norm (continuous_const.mul continuous_norm)
      | ih a =>
        show ‖cR (al c) * cR a‖ = _
        rw [← map_mul, hcR, Completion.norm_coe, Completion.norm_coe, hn, hn]
        exact adicNorm_scalar_mul hS hT hU t ht c a
    · obtain ⟨x, hx⟩ := norm_eq_near hu hy
      have hx0 : x ≠ 0 := by
        rintro rfl; apply hy; rw [← norm_eq_zero, ← hx]; simp
      exact ⟨_, by rw [← hx, Completion.norm_coe, hn]; exact N_ne h hx0⟩
    · obtain ⟨x, hx⟩ := near hu y ε hε
      obtain ⟨a, ha, c, rfl⟩ := hS.gen.1 x
      refine ⟨cR a, hmm ha, c, ?_⟩
      show ‖y - cR (al c) * cR a‖ ≤ ε
      rw [← map_mul]; exact hx.le
  case cst =>
    intro c hc
    refine ⟨hmm ((hS.cst c).2 hc), ?_⟩
    rw [hpr']
    rw [show (⟨al' c, hmm ((hS.cst c).2 hc)⟩ : A') = ⟨cR (al c), hmm ((hS.cst c).2 hc)⟩ from rfl, hsymm ⟨al c, (hS.cst c).2 hc⟩]
    exact norm_sharp_proj_sub_lt_one hS hU c _
  case str =>
    refine ⟨fun b => ⟨te' b, ?_⟩, fun a' => ?_, fun a' => ?_⟩
    · show pr (eA.symm (eA (te b))) = b
      rw [RingEquiv.symm_apply_apply]; exact (hS.str.1 b).1
    · rw [hpr', (hS.str.2.1 (eA.symm a')).2, hcoe a']
      constructor
      · rintro ⟨b, hb, he⟩; exact ⟨cR b, hmm hb, by rw [he, map_mul]; rfl⟩
      · rintro ⟨b', hb', he⟩
        obtain ⟨b, hb, rfl⟩ := Subring.mem_map.mp hb'
        refine ⟨b, hb, hinj ?_⟩
        rw [he, map_mul]; rfl
    · obtain ⟨s, hs⟩ := hS.str.2.2 (fun n => eA.symm (a' n))
      refine ⟨cR s, fun M => ?_⟩
      obtain ⟨b, hb, he⟩ := hs M
      refine ⟨cR b, hmm hb, ?_⟩
      rw [he, map_add, map_sum]
      simp only [map_mul, map_pow, hcoe]
      rfl
  case idl =>
    intro a' n
    have hJ : Ideal.span {b : A' | ‖sh (pr' b)‖ ≤ ‖(ϖ : ℂ_[l])‖} =
        (Ideal.span {b : A | ‖sh (pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖}).map (eA : A →+* A') := by
      rw [Ideal.map_span]
      congr 1
      ext b'
      constructor
      · intro hb'; exact ⟨eA.symm b', hb', eA.apply_symm_apply b'⟩
      · rintro ⟨b, hb, rfl⟩
        simp only [Set.mem_ofPred_eq, hpr', RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at hb ⊢
        exact hb
    rw [hJ, ← Ideal.map_pow, Ideal.map_comap_of_equiv, Ideal.mem_comap, J_eq hS hT hU t ht,
      ← adicNorm_le_pow_iff_mem_pow h hr hr1, ← hn, hcoe a', hcR, Completion.norm_coe]
  case act =>
    intro σ hσ
    refine ⟨?_, fun c => ?_, gB σ hσ, hgB σ hσ, fun a' => ?_⟩
    · rw [hac σ hσ, Completion.coe_mapRingHom]; exact Completion.continuous_map
    · rw [hac σ hσ]
      show Completion.mapRingHom _ _ (cR (al c)) = cR (al c)
      rw [hcR, map_coe', hG1 σ hσ c]
    · have hx := hcoe a'
      have hm2 := (hG2 σ hσ (eA.symm a')).1
      have hmem : ac σ a' ∈ A' := by
        rw [hx, hac σ hσ, hcR, map_coe']; exact hmm hm2
      refine ⟨hmem, ?_⟩
      have : (⟨ac σ a', hmem⟩ : A') = ⟨cR (Gσ σ hσ (eA.symm a')), hmm hm2⟩ :=
        Subtype.ext (by show ac σ (a' : Completion R0) = cR _; rw [hx, hac σ hσ]; exact map_coe' _ _ _)
      rw [this, hpr', hsymm ⟨_, hm2⟩, (hG2 σ hσ (eA.symm a')).2, hpr']
      rfl
  case frb =>
    refine ⟨?_, fun c => ?_, fun a' => ?_⟩
    · show Continuous (Completion.mapRingHom GΦ _)
      rw [Completion.coe_mapRingHom]; exact Completion.continuous_map
    · show Completion.mapRingHom _ _ (cR (al c)) = cR (al c)
      rw [hcR, map_coe', hΦ1 c]
    · have hx := hcoe a'
      have hm2 := (hΦ2 (eA.symm a')).1
      have hmem : Φ' a' ∈ A' := by
        show Completion.mapRingHom _ _ (a' : Completion R0) ∈ A'
        rw [hx, hcR, map_coe']; exact hmm hm2
      refine ⟨hmem, ?_⟩
      have : (⟨Φ' a', hmem⟩ : A') = ⟨cR (GΦ (eA.symm a')), hmm hm2⟩ := Subtype.ext (by
        show Completion.mapRingHom _ _ (a' : Completion R0) = _
        rw [hx, hcR, map_coe']; rfl)
      rw [this, hpr', hsymm ⟨_, hm2⟩, (hΦ2 (eA.symm a')).2, hpr']
  case bt =>
    refine ⟨fun b => ⟨?_, ?_⟩, fun c => ?_, fun y => ?_⟩
    · show pr (eA.symm (eA (te b))) = b
      rw [RingEquiv.symm_apply_apply]; exact (hS.str.1 b).1
    · show θ' (cR (te b)) = sh b
      rw [hθ']; exact (hS.str.1 b).2
    · show θ' (cR (al c)) = c
      rw [hθ']; exact (hS.cst c).1
    · exact ext_le θ hθ y

end PadicSections.G.PeriodRingConstruction
