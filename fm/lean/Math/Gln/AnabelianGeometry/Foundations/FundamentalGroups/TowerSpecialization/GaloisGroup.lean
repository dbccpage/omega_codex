import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueAutomorphism.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.FiniteLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.TopologicalIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.DirectedLayers

noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open PadicSections.B PadicSections.V

theorem towerGaloisGroupResidueIso_of_unramified (hD : UnramifiedLTowerHasGoodReduction) (hU : TrivialInertiaIffUnramified) : TowerGaloisGroupResidueIso := by
  intro l k F A Fb Ab _ _ _ _ _ _ _ O _ _ S R hS hb hb' V hV r hrs hrk hra
  have hBc : V.comap (algebraMap F (twT k F A l S)) = R.Gr.A := (hV V).2 rfl
  have hB : ∀ (σ : towerGaloisGroup₂ k F A l S) (x : twT k F A l S), σ x ∈ V ↔ x ∈ V := by
    intro σ x
    have h := (hV (V.comap (σ : twT k F A l S →+* twT k F A l S))).1 (by
      rw [ValuationSubring.comap_comap]
      have : (σ : twT k F A l S →+* twT k F A l S).comp (algebraMap F _) = algebraMap F _ :=
        RingHom.ext σ.commutes
      rw [this]; exact hBc)
    constructor
    · intro hx
      have : x ∈ V.comap (σ : twT k F A l S →+* twT k F A l S) := hx
      rwa [h] at this
    · intro hx
      rw [← h] at hx
      exact hx
  have hra' : ∀ (a : F) (h : algebraMap F (twT k F A l S) a ∈ V),
      r ⟨_, h⟩ = algebraMap Fb (twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet) (R.Gr.red a) :=
    fun a h => hra a ⟨_, h⟩ rfl
  have hrL : ∀ c : Fb, ∃ a : F, ∃ h : algebraMap F (twT k F A l S) a ∈ V,
      r ⟨_, h⟩ = algebraMap Fb (twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet) c := by
    intro c
    obtain ⟨⟨a, ha⟩, rfl⟩ := R.Gr.res_surj c
    have h : algebraMap F (twT k F A l S) a ∈ V := by
      have : a ∈ V.comap (algebraMap F (twT k F A l S)) := by rw [hBc]; exact ha
      exact this
    exact ⟨a, h, by rw [hra' a h, PadicSections.V.Defs_red_mem _ ha]⟩
  let ρ := ResidueFieldAutHom V r hB hrk hrs hrL
  have hρ : ∀ (σ : towerGaloisGroup₂ k F A l S) (b c : V), (c : twT k F A l S) = σ b → ρ σ (r b) = r c := by
    intro σ b c h
    rw [residueFieldAutHom_r]
    exact congrArg r (Subtype.ext h.symm)
  have hfix : ∀ (σ : towerGaloisGroup₂ k F A l S) (b : V), σ b = b → ρ σ (r b) = r b :=
    fun σ b h => hρ σ b b h.symm
  have := isGalois_proLTower k F A l S
  have := isGalois_proLTower (IsLocalRing.ResidueField O) Fb Ab l
    R.redSet
  have := (compact_totallyDisconnected_towerGroup k F A l S).1
  have : T2Space (towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb Ab l R.redSet) := krullTopology_t2
  have hLay : ∀ s : Finset (twT k F A l S),
      ∃ E : IntermediateField F (twT k F A l S), (∀ x ∈ s, x ∈ E) ∧
        (∀ σ : towerGaloisGroup₂ k F A l S, (∀ b : V, (b : twT k F A l S) ∈ E → ρ σ (r b) = r b) →
          ∀ x ∈ E, σ x = x) ∧
        ∀ τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb Ab l R.redSet, ∃ σ : towerGaloisGroup₂ k F A l S,
          ∀ b : V, (b : twT k F A l S) ∈ E → ρ σ (r b) = τ (r b) := by
    intro s
    obtain ⟨E0, hfd, hgal, hdeg, hunr, hsE⟩ := towerLayersDirected_main k F A l hb S
      (Finset.image (fun x : twT k F A l S => (x : A)) s) (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
        exact y.2)
    have hle : E0 ≤ twT k F A l S :=
      le_iSup_of_le (ι := {E : IntermediateField F A // FiniteDimensional F E ∧ IsGalois F E ∧
        (∃ a : ℕ, Module.finrank F E = l ^ a) ∧ twUnramOff k F A S E})
        (f := fun E => E.1) ⟨E0, hfd, hgal, hdeg, hunr⟩ le_rfl
    have := hfd
    have := hgal
    obtain ⟨hi, hsu⟩ := towerGalois_layer hD hU R hS hb hb' V hBc r hrk hra' hB ρ hρ E0 hdeg
      hunr hle
    refine ⟨E0.comap (twT k F A l S).val,
      fun x hx => hsE _ (Finset.mem_image_of_mem (fun x : twT k F A l S => (x : A)) hx),
      fun σ h x hx => hi σ h x hx, fun τ => hsu τ⟩
  obtain ⟨red, hred⟩ := exists_continuousMulEquiv_eq_residueAction V r hrs ρ hLay hfix
  refine ⟨red, fun τ b b' h => ?_⟩
  rw [hred]
  exact (hρ τ b b' h).symm

end PadicSections.G.FunctionFieldLanglands
