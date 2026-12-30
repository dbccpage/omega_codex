import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.LocalGlobalisation
open ArtinGalois.Aut ArtinGalois.LocalGlobalCompatibilityInputs
open LocalCorrespondence (lf WD)
def KrasnerGlobalisation : Prop := ∀ (F : DworkFamily.St.Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (H : Subgroup (lf v).W), IsOpen (H : Set (lf v).W) →
  0 < H.index → ∃ (K : DworkFamily.St.Fld) (_ : NumberField K) (h : F ≤ K) (u : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf v) (lf u)),
    (letI := ArtinGalois.Top.alg h; u.under (𝓞 F) = v ∧ e.Over ∧ ∀ u' : RamanujanSelberg.Pl K, u'.under (𝓞 F) = v → u' = u) ∧
    (∀ w, w ∈ H ↔ ∃ w', e.Im w' w) ∧ ∀ S : Set (lf v).W, IsOpen S → IsOpen {w' | ∃ w ∈ S, e.Im w' w}
def HkExt : Prop := ∀ (K : DworkFamily.St.Fld) [NumberField K] (u : RamanujanSelberg.Pl K) (μ : (lf u).W →* ℂˣ), IsOpen {w | μ w = 1} →
  (∃ m : ℕ, 0 < m ∧ ∀ w, μ w ^ m = 1) → ∃ χ : RamanujanSelberg.Form K, χ.n = 1 ∧ Sph χ.φ ∧ (∃ M : ℕ, 0 < M ∧ ∀ g, χ.φ g ^ M = χ.φ 1 ^ M) ∧
    χ.φ 1 ≠ 0 ∧ ∀ a : LocalCorrespondence.ArtinMapFamily, LocalCorrespondence.IsArt a → ∀ w, χ.φ (RamanujanSelberg.finitePlaceEmbedding u (RamanujanSelberg.blockScalarDiagonal χ.n (a (lf u) w))) = (μ w : ℂ) * χ.φ 1
def LocalBrauerInduction : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : WD x n), (Set.range V.ρ).Finite →
  ∃ (k : ℕ) (c : Fin k → ℤ) (H : Fin k → Subgroup x.W) (μ : ∀ i, H i →* ℂˣ),
    (∀ i, IsOpen (H i : Set x.W) ∧ 0 < (H i).index ∧ IsOpen {w : x.W | ∃ h : w ∈ H i, μ i ⟨w, h⟩ = 1} ∧
      ∃ m : ℕ, 0 < m ∧ ∀ h, μ i h ^ m = 1) ∧
    ∀ (y : Fin k → LocalCorrespondence.LF) (e : ∀ i, LocalCorrespondence.Ext x (y i)) (m d : Fin k → ℕ) (U : ∀ i, WD (y i) (m i)) (T : ∀ i, WD x (d i)),
      (∀ i w, w ∈ H i ↔ ∃ w', (e i).Im w' w) → (∀ i, m i = 1) →
      (∀ i w' w (h : w ∈ H i), (e i).Im w' w → (U i).tr w' = μ i ⟨w, h⟩) →
      (∀ i, WD.IsInd (fun _ : Unit => e i) (fun _ => U i) (T i)) → ∀ w, V.tr w = ∑ i, (c i : ℂ) * (T i).tr w
def KrasnerOfLocalLanglands : Prop := LocalCorrespondence.LLC → LocalGlobalInputs.Lent2 → WeilRepBoundedConductorFiniteness.FinSub → KrasnerGlobalisation
def HeckeExtensionOfLocalLanglands : Prop := LocalCorrespondence.LLC → LocalGlobalInputs.Lent2 → HkExt
def LocalBrauerOfLocalLanglands : Prop := LocalCorrespondence.LLC → LocalBrauerInduction
end ArtinGalois.LocalGlobalisation
