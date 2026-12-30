import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.Globalisation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.Crystalline
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamFamilies.DecompositionGroupRestriction
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamFamilies.DomainPullback
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamFamilies.RegularWeights
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DeRhamFamilies.ClosedCriterion
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem fam (𝒦' : PField p) (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (hR : Realises 𝒦' k P j)
    (ρ ρ' : PadicHodge.LRep p n) (σ σ' : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (hC : Carries j 𝒦'.fixingSubgroup ρ σ)
    (hC' : Carries j 𝒦'.fixingSubgroup ρ' σ') (hS : FamStepOn 𝒦'.fixingSubgroup ρ ρ')
    (hreg : ∀ γ M, PadicHodge.HasHT 𝒦'.fixingSubgroup ρ γ M → M.Nodup) : ArtinGalois.Loc.Connect k P σ σ' := by
  classical
  obtain ⟨X, 𝒜, r, Mw, x, y, hD, hCl, hA, ⟨c, hc1, hc⟩, hE, hr, rfl, rfl⟩ := hS
  have hH : PadicHodge.localGaloisComap j k P = 𝒦'.fixingSubgroup := hR.loc
  have hHm : ∀ s, s ∈ PadicHodge.localGaloisComap j k P ↔ s ∈ 𝒦'.fixingSubgroup := fun s => by rw [hH]
  have hj : PadicHodge.Ind j P := hR.ind
  have hat : LocalLiftingRing.At p k P := hR.at'
  have : FiniteDimensional ℚ k := hR.at'.1
  have hu : ∀ a b : PadicHodge.Qp p, ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  have hres : ∀ z, ResOn 𝒦'.fixingSubgroup (r z) := fun z g hg i i' => lt_of_le_of_lt (hc z g hg i i') hc1
  choose σc hσc using fun z => carry 𝒦' k P j hR (r z) (hres z)
  let π : Option X → X := fun o => o.elim y id
  have hπ : Function.Surjective π := fun z => ⟨some z, rfl⟩
  let σf : Option X → AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p) := fun o => o.elim σ' fun z => if z = x then σ else σc z
  have e1 : σf (some x) = σ := by simp [σf]
  have e2 : σf none = σ' := rfl
  have hCf : ∀ o, Carries j 𝒦'.fixingSubgroup (r (π o)) (σf o) := by
    rintro (_ | z)
    · exact hC'
    · by_cases h : z = x
      · subst h
        rw [e1]
        exact hC
      · have : σf (some z) = σc z := by simp [σf, h]
        rw [this]
        exact (hσc z).1
  have hgen : ∀ o, ∀ s ∈ 𝒦'.fixingSubgroup, AutomorphyLiftingStatement.gen (σf o) (PadicHodge.res j s) = r (π o) s := fun o s hs => hCf o s hs
  have hred : ∀ o, ∀ g ∈ AutomorphyLiftingStatement.loc k P, AutomorphyLiftingStatement.red (σf o) g = 1 := by
    intro o g hg
    obtain ⟨s, hs, rfl⟩ := ArtinAllFieldsProofs.ClosedDeRhamCriterion.res_onto hj hg
    refine ArtinGaloisProofs.ConnectingCharacterSums.red_of_near fun i i' => ?_
    rw [hgen o s ((hHm s).1 hs)]
    exact lt_of_le_of_lt (hc _ s ((hHm s).1 hs) i i') hc1
  obtain ⟨𝒜', hD', hCl', hmem⟩ := ArtinAllFieldsProofs.ClosedDeRhamCriterion.pull_alg π hπ 𝒜 hD hCl
  obtain ⟨h, hh⟩ := crys 𝒦' k P j hR (Option X) (fun o => r (π o)) σf Mw hCf fun o => hr (π o)
  have hfam : LocalLiftingRing.Fam (AutomorphyLiftingStatement.loc k P) (1 : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.kl p)) σf := by
    refine ⟨fun o => ⟨(hh o).2.1.2.2.2, fun g hg => hred o g hg⟩, ⟨c, hc1, fun o o' g hg i i' => ?_⟩, fun ε hε => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := ArtinAllFieldsProofs.ClosedDeRhamCriterion.res_onto hj hg
      have hs' := (hHm s).1 hs
      rw [hgen o s hs', hgen o' s hs']
      have e : ((r (π o) s : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - (r (π o') s : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))) i i' =
          ((r (π o) s : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i i' - ((r (π o') s : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) i i' := by
        simp [Matrix.sub_apply]
      rw [e]
      exact (hu _ _).trans (max_le (hc _ s hs' i i') (hc _ s hs' i i'))
    · obtain ⟨U, hU, hUb⟩ := hE ε hε
      obtain ⟨V, hV, hVU⟩ := ArtinAllFieldsProofs.ClosedDeRhamCriterion.res_nhds hj (k := k) U hU
      refine ⟨V, hV, fun g hgV hg o i i' => ?_⟩
      obtain ⟨s, hs, hsU, rfl⟩ := hVU g hgV hg
      rw [hgen o s ((hHm s).1 hs)]
      exact hUb s hsU ((hHm s).1 hs) (π o) i i'
  have hent : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ i i' : Fin n,
      (fun o => (((AutomorphyLiftingStatement.gen (σf o) g : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ql p)) i i' : AutomorphyLiftingStatement.Ql p) : ℂ_[p])) ∈ 𝒜' := by
    intro g hg i i'
    obtain ⟨s, hs, rfl⟩ := ArtinAllFieldsProofs.ClosedDeRhamCriterion.res_onto hj hg
    have hs' := (hHm s).1 hs
    have e : (fun o => (((AutomorphyLiftingStatement.gen (σf o) (PadicHodge.res j s) : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ql p)) i i' : AutomorphyLiftingStatement.Ql p) : ℂ_[p])) =
        fun o => (fun z => (((r z s : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) i i' : PadicHodge.Qp p) : ℂ_[p])) (π o) :=
      funext fun o => by rw [hgen o s hs']
    rw [e]
    exact hmem _ (hA s hs' i i')
  have hsim := ArtinAllFieldsProofs.ClosedDeRhamCriterion.crit n p k k P h (Option X) 𝒜' 1 σf hat le_rfl inferInstance hD' hCl' hfam hent
    (fun o => hh o) (some x) none
  rw [e1, e2] at hsim
  have hcris : PadicHodge.D.cris n p k P σ := by
    have := (hh (some x)).2
    rw [e1] at this
    exact this
  have hredσ : ∀ g ∈ AutomorphyLiftingStatement.loc k P, AutomorphyLiftingStatement.red σ g = 1 := fun g hg => by rw [← e1]; exact hred _ g hg
  have hredσ' : ∀ g ∈ AutomorphyLiftingStatement.loc k P, AutomorphyLiftingStatement.red σ' g = 1 := fun g hg => by rw [← e2]; exact hred _ g hg
  have hregw := ArtinAllFieldsProofs.ClosedDeRhamCriterion.regular hj (r x) σ (fun s hs => hC s ((hHm s).1 hs)) (by rw [hH]; exact (hr x).2.1)
    (fun γ M hM => hreg γ M (by rw [← hH]; exact hM))
  exact ArtinGaloisProofs.ConnectingCharacterSums.connect_of_similar_of_regular hat hsim hcris hredσ hredσ' hregw

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
