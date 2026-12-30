import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.LocalExistence
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AlmostSquareIntegrable
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.LocalComponentExistence₂

theorem irr_of {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ H V}
    (h : SymplecticTransfer.Irred π) : π.IsIrreducible := by
  have := h.1
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e : (⊥ : Submodule ℂ V) = ⊤)
  · rcases h.2 W.toSubmodule fun g v hv => W.apply_mem_toSubmodule g hv with e | e
    · exact .inl (Subrepresentation.toSubmodule_injective e)
    · exact .inr (Subrepresentation.toSubmodule_injective e)

variable {F : Type} [Field F] [NumberField F]

theorem loc_ex (f : RamanujanSelberg.Form F) (hf : ArtinGalois.Aut.Sph f.φ) (v : RamanujanSelberg.Pl F) :
    ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n, ArtinGalois.Aut.Loc v f.φ σ := by
  obtain ⟨π, hU, hL⟩ := RamanujanSelberg.down F f
  obtain ⟨ρ, j, hg, -, hjf, hji, hinj⟩ := RamanujanSelberg.FlathPullbackForm.flath_j π v
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F f.n
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB F f.n e he
  let σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n := ⟨ρ.Y, ρ.π, hg.1, irr_of hg.2⟩
  let T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F f.n → ℂ) := (LinearMap.funLeft ℂ ℂ e) ∘ₗ j
  have hT : ∀ y x, T y x = j y (e x) := fun y x => rfl
  have hne : ∀ y, T y ≠ 0 → j y ≠ 0 := fun y h c => h (by funext x; rw [hT, c]; rfl)
  refine ⟨σ, hf, T, ?_, ?_, ?_⟩
  · have := hg.2.1
    obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
    intro c
    apply hy; apply hinj; rw [map_zero]
    funext x
    have := congrArg (fun t => t (e.symm x)) (LinearMap.congr_fun c y)
    simpa [hT] using this
  · intro g y x
    show j (ρ.π g y) (e x) = j y (e (x * RamanujanSelberg.finitePlaceEmbedding v g))
    rw [hji, map_mul, hjF]; rfl
  · intro y hy
    have hj := hne y hy
    have hcb := RamanujanSelberg.bdd F f.n π f.pos hU (j y) (hjf y) hj
    refine ⟨RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom F f.n e (j y) he hcb, ?_⟩
    filter_upwards [RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix π (hjf y)] with u hu a ha
    obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL F f.n u
    obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π u
    obtain ⟨hs, hsr⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F f.n f.φ π u hL).1 a ha
    obtain ⟨α, hα⟩ := hsph.1 hs
    show RamanujanSelberg.Sat u (fun g => j y (e g)) a
    rw [← hsr]
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [hsat α hα]; simp
    · intro k hk' g
      show j y (e (g * RamanujanSelberg.finitePlaceEmbedding u k)) = j y (e g)
      rw [map_mul, hjF]
      exact congrFun (hu k (hK ▸ hk')) (e g)
    · intro ϖ hϖ i hi g
      have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π u α hα (j y) (hjf y) hu ϖ hϖ i hi (e g)
      rw [hsat α hα]
      simp only [RamanujanSelberg.hecke, map_mul, hjF]
      exact h

theorem loc_ex' (f : RamanujanSelberg.Form F) {N : ℕ} (hn : f.n = N) (hf : ArtinGalois.Aut.Sph f.φ) (v : RamanujanSelberg.Pl F) :
    ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) N, ArtinGalois.Aut.Loc v (hn ▸ f.φ) σ := by
  subst hn
  exact loc_ex f hf v

end ArtinGaloisProofs.LocalComponentExistence₂

theorem ArtinGalois.CuspidalOccurrence.locEx_holds : ArtinGalois.CuspidalOccurrence.LocEx := by
  unfold ArtinGalois.CuspidalOccurrence.LocEx
  intro B D f hn hf w
  exact ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' f hn hf w
