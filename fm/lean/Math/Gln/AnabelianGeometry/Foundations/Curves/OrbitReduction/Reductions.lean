import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrbitReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.ActionOnPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.TrivialOfContainsSubfield

noncomputable section

open Classical

namespace PadicSections.G.OrbitPointReductionProof

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence PadicSections.G.OrbitReductionCount PadicSections.G.ValuationReductionCriterion PadicSections.G.GaloisLiftValuation

theorem orbitPointReduction_holds : OrbitPointReduction := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e j' e'
    hMd hMd' hJd hJd' hF' hF'' hL hL' P hP Q O hO hQ E _ _ a b ι hE q s hs w rd rp hR hq v rv rp' hR'
    σ hσ
  obtain ⟨-, -, hFL, hcm, -⟩ := hL
  obtain ⟨hc', -, hFL', hcm', -⟩ := hL'
  have hj : ∀ f, j f ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun f => by rw [hFL]; exact ⟨f, rfl⟩
  have hj' : ∀ f, j' f ∈ C'.FunctionSubfieldOver (k0 K k Ω) := fun f => by rw [hFL']; exact ⟨f, rfl⟩
  have hσa : ∀ f, σ (ι (a f)) = ι (a f) := by
    intro f
    apply hσ
    have h1 : ι (a f) ∈ C.ptF (k0 K k Ω) P := by
      rw [(hE.2.2.1 f).2]
      exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨j f, hj f, (hE.2.2.1 f).1, rfl⟩)
    exact IntermediateField.subset_adjoin _ _ h1
  have hσk : ∀ c ∈ k0 K k Ω, σ c = c := by
    rintro _ ⟨x, rfl⟩
    apply hσ
    exact IntermediateField.algebraMap_mem _ x
  have hpart1 : ∀ f : Fk, a f ∈ s.w.comap ((σ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) ↔ f ∈ q.1 := by
    intro f
    rw [ValuationSubring.mem_comap]
    change σ (ι (a f)) ∈ s.w ↔ _
    rw [hσa f]
    have hv : (rp P).1.comap j = q.1 := by rw [hq]; exact (hcm q (e q)).mp rfl
    exact red_iff C hR j hj P q.1 hv (ι.toRingHom.comp a.toRingHom) (fun f => hE.2.2.1 f) f
  refine ⟨hpart1, ?_⟩
  have hl1 := (hMd'.1.2.2.2.2.2.2.1 σ).1
  have hfix : ∀ f, (C'.lift σ).σ (j' f) = j' f := fun f => lift_fix C' hMd'.1 _ σ hσk _ (hj' f)
  have hφ' : ∀ f, j' f ∈ (C'.gp σ Q).1 ∧ σ (ι (b f)) = C'.vl (C'.gp σ Q) (j' f) := by
    intro f
    refine ⟨(mem_galoisPlaceAction_iff_of_fixed C' σ Q (hfix f)).mpr (hE.2.2.2.1 f).1, ?_⟩
    rw [vl_gp_eq_of_lift_fixed C' σ hl1 Q (hfix f), (hE.2.2.2.1 f).2]
  have h6' := hR'.2.2.2.2.2.1
  have hA : ∃ v' : HPlace k Fk', rp' (C'.gp σ Q) = e' v' := by
    by_contra hno
    push_neg at hno
    have htop : (rp' (C'.gp σ Q)).1.comap j' = ⊤ := by
      by_contra hne
      let v0 : HPlace k Fk' := ⟨(rp' (C'.gp σ Q)).1.comap j', fun c => by
        rw [ValuationSubring.mem_comap, hc']; exact (rp' (C'.gp σ Q)).2.1 _, hne⟩
      exact hno v0 ((hcm' v0 _).mpr rfl)
    have hR0 : s.w.comap ((σ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) = ⊤ := by
      apply PadicSections.G.TopOfRange.top_of_range hE.1 hF'' b
      intro f
      rw [ValuationSubring.mem_comap]
      change σ (ι (b f)) ∈ s.w
      rw [(hφ' f).2]
      have hm : j' f ∈ (rp' (C'.gp σ Q)).1 := by
        have : f ∈ (rp' (C'.gp σ Q)).1.comap j' := by rw [htop]; exact ValuationSubring.mem_top _
        exact this
      exact (h6' _ _ (hj' f) hm).2
    obtain ⟨f, hf⟩ : ∃ f : Fk, f ∉ q.1 := by
      by_contra hall
      push_neg at hall
      exact q.2.2 (eq_top_iff.mpr fun x _ => hall x)
    apply hf
    rw [← hpart1 f, hR0]
    exact ValuationSubring.mem_top _
  obtain ⟨v', hv'⟩ := hA
  refine ⟨v', hv', ?_⟩
  have hvv : (rp' (C'.gp σ Q)).1.comap j' = v'.1 := (hcm' v' _).mp hv'
  intro f
  rw [ValuationSubring.mem_comap]
  change σ (ι (b f)) ∈ s.w ↔ _
  exact red_iff C' hR' j' hj' (C'.gp σ Q) v'.1 hvv
    ((σ : Ω ≃+* Ω).toRingHom.comp (ι.toRingHom.comp b.toRingHom)) hφ' f

end PadicSections.G.OrbitPointReductionProof
