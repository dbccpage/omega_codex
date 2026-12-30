import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CongruenceEigenvector
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

theorem ell_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (σ : LocalCorrespondence.Irr x n) {e : ℕ} (h' : ArtinGalois.EllipticPrimeRank.Ell e σ) :
    ArtinGalois.EllipticPrimeRank.Ell e (h ▸ σ : LocalCorrespondence.Irr x m) := by
  subst h; exact h'

theorem compEll : ArtinGalois.AutomorphicHeckeAnalysis.CompEllP := by
  intro pr k _ _ hk Tw e t f hf hm w hw σ hl
  refine ⟨?_, ⟨_, isCentralCharacter_cast hf σ (isCentralCharacter_local_component f w σ hl)⟩⟩
  obtain ⟨he, ϖ, ψ₀, β, φ', hϖ, hψ, hβ, ⟨s, c, hs⟩, hne, hlaw⟩ := hm.2.2.2.1 w hw
  have hsp := mem_space_of_sum_right_translates pr.sphericalCuspFormTranslate_holds (member_sph hm) f.cusp s c hs
  have hopen : IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := by
    have : ((fixSub w φ' : Subgroup _) : Set _) = {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h} := rfl
    rw [← this]
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (cong_nhds (ϖ ^ e)) ?_)
    intro g hg
    exact cong_fix hϖ he ψ₀ β φ' hlaw g hg
  obtain ⟨a, ha, hact⟩ := pr.spanLoc k f w σ (eigSub w φ' hne) (eigVal w φ') φ' hl hsp hne hopen
    (fun g hg h => eigVal_spec w φ' hne g hg h)
  have hell : ArtinGalois.EllipticPrimeRank.Ell e σ := ⟨he, ϖ, ψ₀, β, a, hϖ, hψ, hβ, ha, fun X g hg => by
    have hin : g ∈ eigSub w φ' hne := ⟨_, hlaw X g hg⟩
    rw [hact g hin, eigVal_eq w φ' hne g (hlaw X g hg)]⟩
  exact ell_cast hf σ hell

end ArtinGaloisProofs.FamilyCount
