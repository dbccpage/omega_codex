import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.CrystallineConverse
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.DomainDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem dom_b (𝒦' : PField p) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (hR : Realises 𝒦' k P j)
    (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) (V V' : PadicHodge.LRep p (n + 1)) (σ σ' : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p))
    (hC : Carries j 𝒦'.fixingSubgroup V σ) (hC' : Carries j 𝒦'.fixingSubgroup V' σ')
    (hV : IsCrys 𝒦' m V) (hD : DomConn k P σ σ') : Connects 𝒦' m V V' := by
  obtain ⟨h, hσ, hall⟩ := hD
  have hmem : ∀ s ∈ 𝒦'.fixingSubgroup, DworkFamily.St.res j s ∈ AutomorphyLiftingStatement.loc k P := by
    intro s hs
    rw [← hR.loc] at hs
    exact hs
  intro E₀ hE₀
  obtain ⟨E, hE, B, τ, hτ, hpts, hends⟩ := hall E₀ hE₀
  let f : 𝒦'.fixingSubgroup → AutomorphyLiftingStatement.loc k P := fun s => ⟨DworkFamily.St.res j s, hmem s s.2⟩
  have hf : Continuous f :=
    Continuous.subtype_mk ((LarsenPink.res_cont j).comp continuous_subtype_val) _
  refine ⟨E, hE, B, fun s => τ (DworkFamily.St.res j s), ⟨fun s t => ?_, ?_, fun s => hτ.res (f s)⟩, fun b => ?_, ?_⟩
  · have hst := hτ.mul (f s) (f t)
    have e : ((f s * f t : AutomorphyLiftingStatement.loc k P) : CharactersWithLocalConditions.G) = DworkFamily.St.res j (s * t : 𝒦'.fixingSubgroup) := by
      simp only [f, Subgroup.coe_mul, map_mul]
    rw [e] at hst
    exact hst
  · exact hτ.cont.comp hf
  · obtain ⟨σb, hσb, hb⟩ := hpts b
    obtain ⟨hcr, hht⟩ := crys_inv 𝒦' k P j hR V σ σb h (fun γ => Finset.univ.val.map (m γ)) hC hV.2 hσ hσb
    exact ⟨PadicHodge.localPullbackRep j σb, ⟨hcr, hht⟩, fun s => hb _ (hmem s s.2)⟩
  · intro U hU
    have key : ∀ (W : PadicHodge.LRep p (n + 1)) (ω : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p)), Carries j 𝒦'.fixingSubgroup W ω →
        ω ∈ ({σ, σ'} : Set (AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p))) →
        ∃ b : B.Pt, ∀ s : 𝒦'.fixingSubgroup, (τ (DworkFamily.St.res j s)).map b.f = (W s).val := by
      intro W ω hW hω
      obtain ⟨b, hb⟩ := hends ω hω
      refine ⟨b, fun s => ?_⟩
      rw [hb _ (hmem s s.2), ← hW s s.2]
    rcases hU with rfl | hU
    · exact key _ σ hC (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at hU
      subst hU
      exact key _ σ' hC' (Set.mem_insert_of_mem _ rfl)

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
