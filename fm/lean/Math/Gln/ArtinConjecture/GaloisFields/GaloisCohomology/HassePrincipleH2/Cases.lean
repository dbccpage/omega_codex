import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.OddPrime
set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.RestrictionInjectiveH2
open Matrix ArtinGalois.Data DworkFamily.St

theorem odd_case : ArtinGalois.BNodes9.HassePrincipleH2Odd := by
  intro F hF l hl h2 d ρ hρ hρ1 hcop z hz hloc
  haveI := hF
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨F1, hyp157, hF1⟩ := hρ1
  haveI := hyp157
  have h1 : ρ 1 = 1 := hF1 1 ⟨(Gal F1).one_mem, (Gal F).one_mem⟩
  obtain ⟨y, V, hVo, hyV, hy⟩ := hasse_odd h2 F ρ hρ h1 F1 hF1 z hz
    (fun P hP => hloc (.inl P) (fun P' e => Sum.inl_injective e ▸ hP))
  exact descend F ρ hρ ⟨F1, hyp157, hF1⟩ z hz (TrivializingSubgroup F ρ hρ h1) (fun g hg => hg.1) (isOpen_trivializingSubgroup F ρ hρ h1 F1 hF1)
    (idx F ρ hρ h1 hcop) y V hVo hyV hy

theorem decompositionGroup_mono {F F' : Fld} (h : Gal F' ≤ Gal F) (v : PlaceOfAlgebraicClosure) : DecompositionGroupAt₂ F' v ≤ DecompositionGroupAt₂ F v := by
  cases v with
  | inl P => exact inf_le_inf_left _ h
  | inr φ => exact inf_le_inf_left _ h

theorem two_case (hH : ArtinGalois.BNodes9.Hasse2) : ArtinGalois.BNodes7.HassePrincipleH2 := by
  intro F hF l hl d ρ hρ hρ1 hcop z hz hloc
  by_cases h2 : l ≠ 2
  · exact odd_case F hF l hl h2 d ρ hρ hρ1 hcop z hz hloc
  push_neg at h2
  subst h2
  haveI := hF
  haveI : Fact (Nat.Prime 2) := ⟨hl⟩
  obtain ⟨F1, hyp157, hF1⟩ := hρ1
  haveI := hyp157
  have h1 : ρ 1 = 1 := hF1 1 ⟨(Gal F1).one_mem, (Gal F).one_mem⟩
  set U := TrivializingSubgroup F ρ hρ h1 with hUd
  have hUo : IsOpen (U : Set AbsGaloisRat) := isOpen_trivializingSubgroup F ρ hρ h1 F1 hF1
  obtain ⟨F', hF'fd, hF'U⟩ := exists_fld hUo
  have hUρ : ∀ g ∈ Gal F', ρ g = 1 := fun g hg => (hF'U ▸ hg : g ∈ U).2.1
  have hUF : ∀ g ∈ Gal F', g ∈ Gal F := fun g hg => (hF'U ▸ hg : g ∈ U).1
  obtain ⟨F2, hF2, hzF2⟩ := hz.2
  have key : ∀ i : Fin d, IsContinuousTwoCoboundary (d := 1) (fun _ => 1) (Gal F') (fun a b _ => z a b i) := fun i => by
    refine hH F' hF'fd (fun a b _ => z a b i) ⟨fun a ha b hb e he => ?_, F2, hF2, fun a ha b hb h hh h' hh' => ?_⟩ ?_
    · funext k
      have := congrFun (hz.1 a (hUF a ha) b (hUF b hb) e (hUF e he)) i
      rw [hUρ a ha, one_mulVec] at this
      simpa [one_mulVec] using this
    · funext k; simp only [hzF2 a (hUF a ha) b (hUF b hb) h hh h' hh']
    · intro v hv
      obtain ⟨y, ⟨K, hK, hyK⟩, hy⟩ := hloc v hv
      have hle := decompositionGroup_mono (fun g hg => hUF g hg) v
      have hD : ∀ g ∈ DecompositionGroupAt₂ F' v, g ∈ Gal F' := fun g hg => by
        cases v with
        | inl P => exact hg.2
        | inr φ => exact hg.2
      refine ⟨fun a _ => y a i, ⟨K, hK, fun a ha h hh => ?_⟩, fun a ha b hb => ?_⟩
      · funext k; simp only [hyK a (hle ha) h ⟨hle hh.1, hh.2⟩]
      · funext k
        have := congrFun (hy a (hle ha) b (hle hb)) i
        rw [hUρ a (hD a ha), one_mulVec] at this
        simpa [one_mulVec] using this
  choose w hw using key
  choose K hK hwK using fun i => (hw i).1
  have hwz : ∀ i, ∀ a ∈ Gal F', ∀ b ∈ Gal F', z a b i = w i b 0 - w i (a * b) 0 + w i a 0 := fun i a ha b hb => by
    have := congrFun ((hw i).2 a ha b hb) 0
    simpa [one_mulVec] using this
  have hVo : IsOpen ((U ⊓ ⨅ i, Gal (K i) : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hUo.inter (isOpen_iInter_of_finite fun i => by haveI := hK i; exact isOpen_gal (K i))
  refine descend F ρ hρ ⟨F1, hyp157, hF1⟩ z hz U (fun g hg => hg.1) hUo (idx F ρ hρ h1 hcop)
    (fun a i => w i a 0) _ hVo (fun a ha h hh => ?_) (fun a ha b hb => ?_)
  · funext i
    have hh' : h ∈ ⨅ i, Gal (K i) := hh.2
    rw [Subgroup.mem_iInf] at hh'
    have ha' : a ∈ Gal F' := hF'U ▸ ha
    have hh2 : h ∈ Gal F' := hF'U ▸ hh.1
    exact congrFun (hwK i a ha' h ⟨hh2, hh' i⟩) 0
  · funext i
    have ha' : a ∈ Gal F' := hF'U ▸ ha
    have hb' : b ∈ Gal F' := hF'U ▸ hb
    rw [hwz i a ha' b hb']
    simp only [dd, hUρ a ha', one_mulVec, Pi.add_apply, Pi.sub_apply]

end ArtinGaloisProofs.RestrictionInjectiveH2
