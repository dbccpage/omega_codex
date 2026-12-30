import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.FixedFieldOfComplex
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Lift
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.SupercuspidalConjugation
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open DefiniteUnitaryGroup (IsConjugateRep cjR isConjugateRep_conjugate)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ClozelConjugateForm
section misc
variable {H : Type} [Group H] {s : ℂ ≃+* ℂ}
theorem conj_iso {σ σ' σ'' : Rp H} (h : IsConjugateRep s σ σ') (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ' σ'') : IsConjugateRep s σ σ'' := by
  obtain ⟨e1, a, b⟩ := h
  obtain ⟨e2, c⟩ := e
  exact ⟨e1.trans e2.toAddEquiv, fun z y => by simp [a], fun g y => by simp [b, c]⟩
theorem admis_iso [TopologicalSpace H] {σ σ' : Rp H} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') (a : SymplecticTransfer.Admis σ.π) : SymplecticTransfer.Admis σ'.π :=
  admis_aut (s := RingEquiv.refl ℂ) (DefiniteUnitaryGroup.isConjugateRep_refl_of_iso e) a
theorem multiset_comp_eq_map (α : Fin n → ℂ) : AutomorphicRepresentationsGL.ms (fun i => s (α i)) = (AutomorphicRepresentationsGL.ms α).map s := by
  simp [AutomorphicRepresentationsGL.ms, Multiset.map_map, Function.comp_def]
theorem esymm_map (m : Multiset ℂ) (j : ℕ) : s (m.esymm j) = (m.map s).esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def]
  rw [map_multiset_sum s, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
  simp [map_multiset_prod]
theorem sc_aut {F : Type} [Field F] [NumberField F] {w : Pl F} {n : ℕ} {σ σ' : Rp (GLv (Fin n) w)} (h : IsConjugateRep s σ σ')
    (a : AutomorphicRepresentationsGL.SC σ) : AutomorphicRepresentationsGL.SC σ' := ⟨a.1, DefiniteUnitaryGroup.good_aut h a.2.1, DefiniteUnitaryGroup.supercuspidal_of_isConjugateRep h a.2.2⟩
end misc
theorem sEig {n : ℕ} (s : ℂ ≃+* ℂ) (z : Fin n → ℂˣ) :
    (fun i => s (uEig z i)) = uEig fun i => Units.map s.toRingHom.toMonoidHom (z i) := by
  funext i
  simp only [uEig, Function.comp]
  generalize (UnitaryLift.ixE n).symm i = x
  rcases x with (x | x) | x <;> simp [UnitaryLift.symplecticEigenvalues]
section rel
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
variable {M M' : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {s : ℂ ≃+* ℂ} (b : M.Y ≃+ M'.Y) (b1 : ∀ (z : ℂ) y, b (z • y) = s z • b y)
  (b2 : ∀ g y, b (M.π g y) = M'.π g (b y))
theorem isConjugateRep_pull {w : Pl E} (hw : w ∉ Z.SB) (σ : Rp (GLv (Fin (2 * n + 1)) w)) :
    IsConjugateRep s (Z.pull hw σ) (Z.pull hw (cjR s σ)) := by
  obtain ⟨e, e1, e2⟩ := isConjugateRep_conjugate s σ
  exact ⟨e, e1, fun g y => e2 (Z.gl hw g) y⟩
theorem conj_isoOfPullbackFstId {w : Pl E} (hw : w ∉ Z.SB) {σ σ' : Rp (GLv (Fin (2 * n + 1)) w)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep (Z.pull hw (cjR s σ)) (Z.pull hw σ')) :
    IsConjugateRep s σ σ' := conj_iso (isConjugateRep_conjugate s σ) (UnitaryLiftFromAscent.pull_iso Z hw h)
include b2 in
theorem conjugate_local_components (A : Arc (E := E) 𝔅 (2 * n + 1)) (inp : LocalGlobalInputs₂) (loc : LocalComponentProperty) (sqc : SubquotientConjugation) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (hS : ∀ w, w ∉ Z.SB)
    {a a' : EmbeddingWeights E n} {N : Submodule ℂ M.Y} {Pi Pi' : Cusp E (Fin (2 * n + 1))} (hM : IsSmoothAdmissibleUnitarisable M) (hM' : IsSmoothAdmissibleUnitarisable M') (iN : IsIrreducibleSubrepresentation M N)
    (R : IsBaseChangeOfConstituent Z a M N Pi) (sp : IsSphericalAtNonsplitPlaces Z M N) (R' : IsBaseChangeOfConstituent Z a' M' (cjS b b1 N) Pi') :
    IsSphericalAtNonsplitPlaces Z M' (cjS b b1 N) ∧ (∀ w, cP w ≠ w → IsConjugateRep s (Pi.loc w) (Pi'.loc w)) ∧
    ∀ v (_ : ¬ Split v) α, AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v).1) α → AutomorphicRepresentationsGL.HeckeM (Pi'.loc (chosenPlaceAbove₂ v).1) fun i => s (α i) := by
  have iN' := irreducible_conjSubmodule b b1 b2 iN
  have L := (loc inp.1 E n 𝔅 A Z hE hn).1 M N hM iN
  have L' := (loc inp.1 E n 𝔅 A Z hE hn).1 M' _ hM' iN'
  refine ⟨fun v hv => ?_, fun w hw => ?_, fun v hv α hα => ?_⟩
  · obtain ⟨σ, li, fx⟩ := sp v hv
    exact ⟨cjR s σ, locI_conjSubmodule Z b b1 b2 (isConjugateRep_conjugate s σ) li, DefiniteUnitaryGroup.fixes_aut (isConjugateRep_conjugate s σ) fx⟩
  · have c1 := locG_conjSubmodule b b1 b2 (isConjugateRep_pull Z (hS w) (Pi.loc w)) (R.split w (hS w) hw)
    exact conj_isoOfPullbackFstId Z (hS w) ((L'.1 w hw).2 _ _ c1 (R'.split w (hS w) hw))
  · obtain ⟨σ, li, fx⟩ := sp v hv
    have sj := isConjugateRep_conjugate s σ
    have li' := locI_conjSubmodule Z b b1 b2 sj li
    have fx' := DefiniteUnitaryGroup.fixes_aut sj fx
    obtain ⟨z, sq, hz⟩ := R.unr v hv σ li fx
    obtain ⟨z', sq', hz'⟩ := R'.unr v hv _ li' fx'
    obtain ⟨⟨σ₀, l₀, ad₀⟩, un⟩ := L.2 v hv
    have ad : SymplecticTransfer.Admis σ.π := admis_iso (un _ _ l₀ li) ad₀
    obtain ⟨-, z₁, -, -, -, u⟩ := (inp.2.2.2.2.1 E n v hE hv hn _ li'.1 li'.2.1 (admis_aut sj ad)).1 fx'
    have e1 := u _ (sqc E n v z _ _ s sj sq)
    have e2 := u _ sq'
    refine hz' _ ?_
    have h0 := RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM hα (hz _ rfl)
    rw [multiset_comp_eq_map, h0, ← multiset_comp_eq_map, sEig, e1, e2]
theorem inert_orb {w : Pl E} (hw : cP w = w) : ¬ Split (UnitaryLift.orb w) ∧ (chosenPlaceAbove₂ (UnitaryLift.orb w)).1 = w := by
  have hv : ¬ Split (UnitaryLift.orb w) := fun f => f (UnitaryLift.atO w) hw
  exact ⟨hv, congrArg Subtype.val (UnitaryLiftFromAscent.eq_chosenPlaceAbove_of_not_split hv (UnitaryLift.atO w)).symm⟩
theorem cmp (A : Arc (E := E) 𝔅 (2 * n + 1)) (inp : LocalGlobalInputs₂) (loc : LocalComponentProperty) (hec : HeckeSatakeConjugationOddGL) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (hS : ∀ w, w ∉ Z.SB)
    {a' : EmbeddingWeights E n} {N₁ N₂ x : Submodule ℂ M.Y} {Pi Pi₁ Pi₂ : Cusp E (Fin (2 * n + 1))} {s t : ℂ ≃+* ℂ} (hM : IsSmoothAdmissibleUnitarisable M)
    (i₁ : IsIrreducibleSubrepresentation M N₁) (i₂ : IsIrreducibleSubrepresentation M N₂) (e₁ : IsIsomorphicSubrep M N₁ x) (e₂ : IsIsomorphicSubrep M N₂ x) (R₁ : IsBaseChangeOfConstituent Z a' M N₁ Pi₁) (R₂ : IsBaseChangeOfConstituent Z a' M N₂ Pi₂)
    (sp : IsSphericalAtNonsplitPlaces Z M N₁) (c₁ : ∀ w, cP w ≠ w → IsConjugateRep s (Pi.loc w) (Pi₁.loc w)) (c₂ : ∀ w, cP w ≠ w → IsConjugateRep t (Pi.loc w) (Pi₂.loc w))
    (h₁ : ∀ v (_ : ¬ Split v) α, AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v).1) α → AutomorphicRepresentationsGL.HeckeM (Pi₁.loc (chosenPlaceAbove₂ v).1) fun i => s (α i))
    (h₂ : ∀ v (_ : ¬ Split v) α, AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v).1) α → AutomorphicRepresentationsGL.HeckeM (Pi₂.loc (chosenPlaceAbove₂ v).1) fun i => t (α i))
    (w : Pl E) (α : Fin (2 * n + 1) → ℂ) (j : ℕ) (hα : AutomorphicRepresentationsGL.HeckeM (Pi.loc w) α) : s ((AutomorphicRepresentationsGL.ms α).esymm j) = t ((AutomorphicRepresentationsGL.ms α).esymm j) := by
  have L := (loc inp.1 E n 𝔅 A Z hE hn).1 M N₁ hM i₁
  have f₁ := e₁.symm i₁.2.1
  have od : Odd (2 * n + 1) := ⟨n, rfl⟩
  by_cases hw : cP w = w
  · obtain ⟨hv, e⟩ := inert_orb hw
    have hα' : AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ (UnitaryLift.orb w)).1) α := e.symm ▸ hα
    obtain ⟨σ, li, fx⟩ := sp _ hv
    obtain ⟨z₁, q₁, y₁⟩ := R₁.unr _ hv σ li fx
    have li₂ := locI_of_isIsomorphicSubrep Z (e₂.symm i₂.2.1) (locI_of_isIsomorphicSubrep Z e₁ li)
    obtain ⟨z₂, q₂, y₂⟩ := R₂.unr _ hv σ li₂ fx
    obtain ⟨⟨σ₀, l₀, ad₀⟩, un⟩ := L.2 _ hv
    obtain ⟨-, z₀, -, -, -, u⟩ := (inp.2.2.2.2.1 E n _ hE hv hn σ li.1 li.2.1 (admis_iso (un _ _ l₀ li) ad₀)).1 fx
    have m₁ := RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (h₁ _ hv α hα') (y₁ _ rfl)
    have m₂ := RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (h₂ _ hv α hα') (y₂ _ rfl)
    rw [esymm_map, esymm_map, ← multiset_comp_eq_map, ← multiset_comp_eq_map, m₁, m₂, u _ q₁, u _ q₂]
  · have i₂₁ := locG_of_isIsomorphicSubrep f₁ (locG_of_isIsomorphicSubrep e₂ (R₂.split w (hS w) hw))
    have ι := UnitaryLiftFromAscent.pull_iso Z (hS w) ((L.1 w hw).2 _ _ (R₁.split w (hS w) hw) i₂₁)
    have S₁ : (Pi₁.loc w).Sph := DefiniteUnitaryGroup.fixes_aut (c₁ w hw) (K := SymplecticTransfer.IntegralGLSubgroup w _) hα.1
    have S₂ : (Pi₂.loc w).Sph := DefiniteUnitaryGroup.fixes_aut (c₂ w hw) (K := SymplecticTransfer.IntegralGLSubgroup w _) hα.1
    obtain ⟨β₁, b₁⟩ := RankinSelbergTheory.hecke_ex (RankinSelbergTheory.GammaVerticalStrips.good Pi₁ w) S₁
    obtain ⟨β₂, b₂⟩ := RankinSelbergTheory.hecke_ex (RankinSelbergTheory.GammaVerticalStrips.good Pi₂ w) S₂
    have sm := (RankinSelbergTheory.GammaVerticalStrips.good Pi w).1
    have sm₁ := (RankinSelbergTheory.GammaVerticalStrips.good Pi₁ w).1
    have sm₂ := (RankinSelbergTheory.GammaVerticalStrips.good Pi₂ w).1
    rw [← hec E w _ _ _ α β₁ s od (c₁ w hw) hα b₁ sm sm₁ j, ← hec E w _ _ _ α β₂ t od (c₂ w hw) hα b₂ sm sm₂ j]
    exact (hec E w _ _ _ β₁ β₂ (RingEquiv.refl ℂ) od (DefiniteUnitaryGroup.isConjugateRep_refl_of_iso ι) b₁ b₂ sm₁ sm₂ j).symm
end rel
end UnitaryBaseChange.ClozelConjugateForm
