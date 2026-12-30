import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs04
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

def BCPick : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K' : Type) [Field K'] (K2 : IntermediateField K' (Cl K')) (X : Src K2),
    FiniteDimensional K' K2 → SrcAx p X → Free X →
    ∃ (K3 : IntermediateField K' (Cl K')) (hle : K2 ≤ K3), FiniteDimensional K' K3 ∧
      ∃ T : Set (ValuationSubring K3), T.Finite ∧ (∀ v ∈ T, v ≠ ⊤) ∧
      ∀ (X3 : Src K3) (f : ℕ), 1 ≤ f → qq X3 = qq X ^ f → SrcAx p X3 →
        X3.S = {v | v ≠ ⊤ ∧ v.comap (IntermediateField.inclusion hle).toRingHom ∈ X.S} ∪ T →
        ∀ (hJ : X3.J = X.J) (ht : X3.t = X.t),
        (∀ (jj : Fin X3.J) (w : Fin 3), ((X3.h (Sum.inl (jj, w)) : K3) : Cl K') =
          ((X.h (Sum.inl (Fin.cast hJ jj, w)) : K2) : Cl K') ^ (qq X ^ (X.la (Fin.cast hJ jj) f).val)) →
        (∀ i : Fin X3.t, ((X3.h (Sum.inr i) : K3) : Cl K') = ((X.h (Sum.inr (Fin.cast ht i)) : K2) : Cl K')) →
        Rat X3

theorem zsSrcAx0_of {K : Type} [Field K] {p : ℕ} {X : Src K} (h : SrcAx p X) : SrcAx0 p X :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

theorem baseChange_of_extension_of_choice (hE : KummerSourceExtension) (hP : BCPick) : GaloisSideBaseChange := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI K2 X hX hF hN hFr hk
  obtain ⟨K3, hle, hfd, T, hT, hT', hR⟩ := hP p hp K' K2 X hk.1 hX hFr
  obtain ⟨X3, f, hf, hq, hX3, hF3, hN3, hk3, hJ, ht, hS3, hh1, hh2⟩ :=
    hE p hp F c hc ka K' hK th j hI K2 X (zsSrcAx0_of hX) hF hN hk K3 hle hfd T hT hT'
  exact ⟨K3, X3, hX3, hF3, hN3, hk3, hR X3 f hf hq hX3 hS3 hJ ht hh1 hh2⟩

end KummerReductionSourceData
end G
end PadicSections
