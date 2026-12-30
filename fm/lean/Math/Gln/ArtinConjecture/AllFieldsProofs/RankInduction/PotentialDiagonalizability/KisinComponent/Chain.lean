import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.Globalisation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.Crystalline
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.ChangeOfBasis
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.FamilyStep
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Transitivity
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.HodgeTateBasisChange.ChangeOfBasis
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem chain (𝒦' : PField p) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (hR : Realises 𝒦' k P j)
    (Mw : PadicHodge.Γ p → Multiset ℤ) (hMw : ∀ γ, (Mw γ).Nodup) (V V' : PadicHodge.LRep p n) (σ σ' : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p))
    (hC : Carries j 𝒦'.fixingSubgroup V σ) (hC' : Carries j 𝒦'.fixingSubgroup V' σ')
    (hV : PadicHodge.Crys 𝒦'.fixingSubgroup V ∧ PadicHodge.DeR 𝒦'.fixingSubgroup V ∧ ∀ γ, PadicHodge.HasHT 𝒦'.fixingSubgroup V γ (Mw γ))
    (rV : ResOn 𝒦'.fixingSubgroup V) (rV' : ResOn 𝒦'.fixingSubgroup V')
    (hRel : RelOn 𝒦'.fixingSubgroup V V') : ArtinGalois.Loc.Connect k P σ σ' := by
  classical
  have key : ∀ ρ, Relation.ReflTransGen
      (fun a b => ConjStepOn 𝒦'.fixingSubgroup a b ∨ FamStepOn 𝒦'.fixingSubgroup a b) V ρ →
      (ResOn 𝒦'.fixingSubgroup ρ ∧ PadicHodge.DeR 𝒦'.fixingSubgroup ρ ∧
        ∀ γ M, PadicHodge.HasHT 𝒦'.fixingSubgroup ρ γ M → M.Nodup) ∧
      ∀ τ, Carries j 𝒦'.fixingSubgroup ρ τ → ArtinGalois.Loc.Connect k P σ τ := by
    intro ρ hρ
    induction hρ with
    | refl =>
      have hreg : ∀ γ M, PadicHodge.HasHT 𝒦'.fixingSubgroup V γ M → M.Nodup := fun γ M hM =>
        (ArtinAllFieldsProofs.HodgeTateUniqueness.hodgeTate_multiset_unique hM (hV.2.2 γ)) ▸ hMw γ
      refine ⟨⟨rV, hV.2.1, hreg⟩, fun τ hτ => ?_⟩
      exact conj 𝒦' k P j hR V V σ τ hC hτ ⟨1, hV.1, rV, rV, fun g _ => by simp⟩ hV.2.1 hreg
    | @tail b c _ hs ih =>
      obtain ⟨⟨hres, hdR, hreg⟩, ih⟩ := ih
      obtain ⟨σb, hσb, -⟩ := carry 𝒦' k P j hR b hres
      have hb := ih σb hσb
      rcases hs with hs | hs
      · have hs0 := hs
        obtain ⟨X, hcr, -, hres', e⟩ := hs
        have hk := ArtinAllFieldsProofs.HodgeTateUniqueness.conj_keep X hcr e hdR
        refine ⟨⟨hres', hk.1, fun γ M hM => hreg γ M (hk.2 γ M hM)⟩, fun τ hτ => ?_⟩
        exact trans k P hR.at' σ σb τ hb (conj 𝒦' k P j hR b c σb τ hσb hτ hs0 hdR hreg)
      · have hs0 := hs
        obtain ⟨X, 𝒜, r, Mw', x, y, -, -, -, ⟨cc, hc1, hcb⟩, -, exists_place_above₆, hx, hy⟩ := hs
        have hres' : ResOn 𝒦'.fixingSubgroup c := fun g hg i i' => by
          subst hy
          exact lt_of_le_of_lt (hcb y g hg i i') hc1
        have hdR' : PadicHodge.DeR 𝒦'.fixingSubgroup c := hy ▸ (exists_place_above₆ y).2.1
        have hreg' : ∀ γ M, PadicHodge.HasHT 𝒦'.fixingSubgroup c γ M → M.Nodup := fun γ M hM => by
          have h1 : M = Mw' γ := ArtinAllFieldsProofs.HodgeTateUniqueness.hodgeTate_multiset_unique hM (hy ▸ (exists_place_above₆ y).2.2 γ)
          exact hreg γ M (h1 ▸ hx ▸ (exists_place_above₆ x).2.2 γ)
        refine ⟨⟨hres', hdR', hreg'⟩, fun τ hτ => ?_⟩
        exact trans k P hR.at' σ σb τ hb (fam 𝒦' k P j hR b c σb τ hσb hτ hs0 hreg)
  exact (key V' hRel).2 σ' hC'

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
