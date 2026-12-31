import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspWeights.Continuity

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]

def UnramifiedWeightForField : Prop := ∀ (X : Cv K) (F : HE.GK K) (n m : ℕ) (e : HE.GK K → ℤ_[l]), FiniteDimensional K X.F → F ∈ X.G → HasFrobeniusDegree₃ p F n →
  1 ≤ n → 1 ≤ m → ContinuousOn e (GeometricGaloisSubgroup₃ p X) → (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i ∈ X.G, HE.InertAt i w → e i = 0) →
  (∀ g ∈ GeometricGaloisSubgroup₃ p X, (∀ h ∈ GeometricGaloisSubgroup₃ p X, e (g * h) = e g + e h) ∧ e (F * g * F⁻¹) = ((p : ℤ_[l]) ^ n) ^ m * e g) → ∀ g ∈ GeometricGaloisSubgroup₃ p X, e g = 0

theorem weight_eq_of_mem_graph {C : Subgroup (HE.GK K × HE.GK K)} {D0 D1 : Subgroup (HE.GK K)} {N : ℕ} {E : HE.GK K → Fin N → ℤ_[l]}
    (h10 : D1 ≤ D0) (hN1 : ∀ g', ((1 : HE.GK K), g') ∈ C → g' ∈ D1)
    (hE : ∀ g ∈ D0, (∀ h ∈ D0, E (g * h) = E g + E h) ∧ (E g = 0 ↔ g ∈ D1))
    (x g₁ g₂ : HE.GK K) (h1 : (x, g₁) ∈ C) (h2 : (x, g₂) ∈ C) (hg1 : g₁ ∈ D0) : E g₂ = E g₁ := by
  have hq : ((1 : HE.GK K), g₁⁻¹ * g₂) ∈ C := by
    have := C.mul_mem (C.inv_mem h1) h2
    simpa using this
  have hN : g₁⁻¹ * g₂ ∈ D1 := hN1 _ hq
  have hz : E (g₁⁻¹ * g₂) = 0 := ((hE _ (h10 hN)).2).2 hN
  have := (hE g₁ hg1).1 _ (h10 hN)
  rw [mul_inv_cancel_left, hz, add_zero] at this
  exact this

theorem cusp_weight_of_unramifiedWeightForField (hW : UnramifiedWeightForField (K := K) p l)
    (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) (hX : FiniteDimensional K X.F) (hC : IsGraphOfMapOverConstants p l X Y C)
    (hin : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i ∈ X.G, HE.InertAt i w → (i, (1 : HE.GK K)) ∈ C)
    (F : HE.GK K) (n : ℕ) (hF : F ∈ X.G) (hFn : HasFrobeniusDegree₃ p F n) (hn : 1 ≤ n) (m : ℕ)
    (D0 D1 : Subgroup (HE.GK K)) (h10 : D1 ≤ D0) (hNn : GeometricProLKernelSet p l Y ⊆ D1) (hcl : IsClosed (D0 : Set (HE.GK K)))
    (hnorm : ∀ σ ∈ Y.G, ∀ g ∈ D0, σ * g * σ⁻¹ ∈ D0)
    (N : ℕ) (E : HE.GK K → Fin N → ℤ_[l]) (hEc : ContinuousOn E D0)
    (hE : ∀ g ∈ D0, (∀ h ∈ D0, E (g * h) = E g + E h) ∧ (E g = 0 ↔ g ∈ D1) ∧
      ∀ σ ∈ Y.G, ∀ n, HasFrobeniusDegree₃ p σ n → E (σ * g * σ⁻¹) = ((p : ℤ_[l]) ^ n) ^ (m + 1) • E g)
    (hIH : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ g', (g, g') ∈ C → g' ∈ D0) :
    ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ g', (g, g') ∈ C → g' ∈ D1 := by
  classical
  obtain ⟨hCc, hCx, hCq, hC1⟩ := hC
  have hN1 : ∀ g', ((1 : HE.GK K), g') ∈ C → g' ∈ D1 := fun g' h => hNn ((hC1 g').1 h)
  have hE2 : ∀ g ∈ D0, (∀ h ∈ D0, E (g * h) = E g + E h) ∧ (E g = 0 ↔ g ∈ D1) := fun g hg => ⟨(hE g hg).1, (hE g hg).2.1⟩
  have wd := weight_eq_of_mem_graph l h10 hN1 hE2
  let sel : HE.GK K → HE.GK K := fun x => if h : ∃ g', (x, g') ∈ C then h.choose else 1
  have hsel : ∀ x ∈ X.G, (x, sel x) ∈ C := by
    intro x hx
    have h : ∃ g', (x, g') ∈ C := (hCx x).1 hx
    simp only [sel, dif_pos h]
    exact h.choose_spec
  have hGbX : ∀ g ∈ GeometricGaloisSubgroup₃ p X, g ∈ X.G := fun g hg => (Subgroup.mem_inf.1 hg).1
  have hselD : ∀ g ∈ GeometricGaloisSubgroup₃ p X, sel g ∈ D0 := fun g hg => hIH g hg _ (hsel g (hGbX g hg))
  have hzero : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ j : Fin N, E (sel g) j = 0 := by
    intro g0 hg0 j
    refine hW X F n (m + 1) (fun x => E (sel x) j) hX hF hFn hn (by omega) ?_ ?_ ?_ g0 hg0
    · refine continuousOn_of_closed_graph l hcl ((continuous_apply j).comp_continuousOn hEc) hCc _ ?_ ?_
      · intro g hg g' hgg'
        refine ⟨hIH g hg g' hgg', ?_⟩
        show E (sel g) j = E g' j
        rw [wd g g' (sel g) hgg' (hsel g (hGbX g hg)) (hIH g hg g' hgg')]
      · intro g hg
        exact ⟨sel g, hsel g (hGbX g hg)⟩
    · intro w hw i hi hiw
      show E (sel i) j = 0
      rw [wd i 1 (sel i) (hin w hw i hi hiw) (hsel i hi) D0.one_mem]
      have : E 1 = 0 := ((hE 1 D0.one_mem).2.1).2 D1.one_mem
      rw [this]; rfl
    · intro g hg
      refine ⟨fun h hh => ?_, ?_⟩
      · show E (sel (g * h)) j = E (sel g) j + E (sel h) j
        have hm : (g * h, sel g * sel h) ∈ C := by
          have := C.mul_mem (hsel g (hGbX g hg)) (hsel h (hGbX h hh))
          simpa using this
        rw [wd (g * h) (sel g * sel h) (sel (g * h)) hm (hsel _ (X.G.mul_mem (hGbX g hg) (hGbX h hh)))
          (D0.mul_mem (hselD g hg) (hselD h hh)), (hE _ (hselD g hg)).1 _ (hselD h hh)]
        rfl
      · show E (sel (F * g * F⁻¹)) j = ((p : ℤ_[l]) ^ n) ^ (m + 1) * E (sel g) j
        have hF' : (F, sel F) ∈ C := hsel F hF
        have hF'Y : sel F ∈ Y.G := (hCq _ hF').1
        have hF'n : HasFrobeniusDegree₃ p (sel F) n := by
          intro c hc
          rw [← (hCq _ hF').2 c hc]
          exact hFn c hc
        have hm : (F * g * F⁻¹, sel F * sel g * (sel F)⁻¹) ∈ C := by
          have := C.mul_mem (C.mul_mem hF' (hsel g (hGbX g hg))) (C.inv_mem hF')
          simpa using this
        have hmem : F * g * F⁻¹ ∈ X.G := X.G.mul_mem (X.G.mul_mem hF (hGbX g hg)) (X.G.inv_mem hF)
        rw [wd _ _ (sel (F * g * F⁻¹)) hm (hsel _ hmem) (hnorm _ hF'Y _ (hselD g hg)),
          (hE _ (hselD g hg)).2.2 _ hF'Y n hF'n]
        rfl
  intro g hg g' hgg'
  have hg'0 := hIH g hg g' hgg'
  refine ((hE g' hg'0).2.1).1 ?_
  rw [← wd g g' (sel g) hgg' (hsel g (hGbX g hg)) hg'0]
  funext j
  exact hzero g hg j

end
end AffineCurveCorrespondences
end G
end PadicSections
