import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GaloisCompactness

noncomputable section

namespace PadicSections
namespace G

open ConstantFixingAutomorphisms OpenImageFiniteLevel GaloisOpenImageEqualizerField

theorem openImageGaloisPart_holds : OpenImageGaloisPart := by
  intro p _ K' _ th hcont hk0 T _ s hs hfix
  have : CompactSpace (HE.GK K') := absoluteGaloisCompact_holds K'
  have hk : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g c = c :=
    fun g hg => hk0 g hg.2
  set M := MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set (HE.Cl (RatFunc (ZMod p)))) with hM
  have hbot : HE.kz (F := ZMod p) p ≤ M := kz_le_of_set _
  let I := {E : IntermediateField (HE.kz (F := ZMod p) p) (HE.Cl (RatFunc (ZMod p))) //
    FiniteDimensional (HE.kz (F := ZMod p) p) E ∧ IsGalois (HE.kz (F := ZMod p) p) E ∧
    E ≤ IntermediateField.extendScalars hbot}
  let C : I → Set (HE.GK K') := fun E =>
    {g | (∀ c ∈ HE.kSet (K := K') p, g c = c) ∧ ∀ y ∈ E.1, th g y = s y}
  have hCcl : ∀ E, IsClosed (C E) := by
    intro E
    have e : C E = (⋂ c ∈ HE.kSet (K := K') p, {g : HE.GK K' | g c = c}) ∩
        ⋂ y ∈ (E.1 : Set (HE.Cl (RatFunc (ZMod p)))), th ⁻¹' {σ | σ y = s y} := by
      ext g
      simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        SetLike.mem_coe]
    rw [e]
    refine IsClosed.inter (isClosed_biInter fun c _ => isClosed_eval c c)
      (isClosed_biInter fun y _ => (isClosed_eval y (s y)).preimage hcont)
  have hCne : ∀ E, (C E).Nonempty := by
    intro E
    obtain ⟨E, hfd, hgal, hle⟩ := E
    obtain ⟨g, hg, hgy⟩ := finStep th hk E s hs (fun y hy hy2 => hfix y (hle hy) hy2)
    exact ⟨g, hg.2, hgy⟩
  have hdir : Directed (· ⊇ ·) C := by
    intro E₁ E₂
    obtain ⟨E₁, h1f, h1g, h1l⟩ := E₁
    obtain ⟨E₂, h2f, h2g, h2l⟩ := E₂
    refine ⟨⟨E₁ ⊔ E₂, inferInstance, inferInstance, sup_le h1l h2l⟩, ?_, ?_⟩
    · rintro g ⟨hg1, hg2⟩
      exact ⟨hg1, fun y hy => hg2 y (le_sup_left (a := E₁) (b := E₂) hy)⟩
    · rintro g ⟨hg1, hg2⟩
      exact ⟨hg1, fun y hy => hg2 y (le_sup_right (a := E₁) (b := E₂) hy)⟩
  have : Nonempty I := ⟨⟨⊥, inferInstance, inferInstance, bot_le⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hCne
    (fun E => (hCcl E).isCompact) hCcl
  rw [Set.mem_iInter] at hg
  have hg0 : g ∈ HE.barPart (K := K') p ⊤ := ⟨Subgroup.mem_top _, (hg ⟨⊥, inferInstance, inferInstance, bot_le⟩).1⟩
  refine ⟨g, hg0, fun x hx => ?_⟩
  have hle : M ≤ eqF (th g) s := by
    rw [hM, MaximalSolvablePrimeToPExtension]
    refine iSup_le fun E => ?_
    obtain ⟨E, hfd, hgal, h3, h4, h5⟩ := E
    intro y hy
    rw [mem_eqF]
    have hEM : E ≤ IntermediateField.extendScalars hbot := by
      rw [IntermediateField.le_extendScalars_iff, hM, MaximalSolvablePrimeToPExtension]
      exact le_iSup_of_le ⟨E, hfd, hgal, h3, h4, h5⟩ le_rfl
    exact (hg ⟨E, hfd, hgal, hEM⟩).2 y hy
  exact (mem_eqF _ _ _).mp (hle hx)

end G
end PadicSections
