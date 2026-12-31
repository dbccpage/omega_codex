import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.TermBoundEstimate
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma length_laS {r : ℕ} (lg : Fin r → B.P → ℂ) (s : Finset (Fin r)) : (laS lg s).length = s.card := by
  simp [laS]

lemma length_loS (med : List (B.P → ℂ)) {r : ℕ} (lg : Fin r → B.P → ℂ) (s : Finset (Fin r)) :
    (loS med lg s).length = med.length + sᶜ.card := by
  simp [loS]

lemma exists_eq_of_mem_laS {r : ℕ} {lg : Fin r → B.P → ℂ} {s : Finset (Fin r)} {l : B.P → ℂ} (h : l ∈ laS lg s) :
    ∃ k, l = lg k := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; exact ⟨k, rfl⟩

lemma mem_or_exists_eq_of_mem_loS {med : List (B.P → ℂ)} {r : ℕ} {lg : Fin r → B.P → ℂ} {s : Finset (Fin r)} {l : B.P → ℂ}
    (h : l ∈ loS med lg s) : l ∈ med ∨ ∃ k, l = lg k := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 h; exact Or.inr ⟨k, rfl⟩

lemma In_inl {x : ℝ} {ξ : Ptc B} (hp : W.Pool c i ξ.1) (hx : |ξ.2.re| ≤ x) :
    ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (Sum.inl ξ.1, ξ.2) := by
  intro a ha
  simp only [kindPointMembers, List.mem_singleton] at ha
  subst ha; exact ⟨hp, hx⟩

lemma pairFactor_eq_groupPairFactor_inl (γ : ℂ) (ξ ξ₁ : Ptc B) : W.pf γ ξ ξ₁ = pfG W γ (Sum.inl ξ.1, ξ.2) (Sum.inl ξ₁.1, ξ₁.2) := by
  simp [pfG, kindPointMembers]

end ArtinGaloisProofs.A6High
