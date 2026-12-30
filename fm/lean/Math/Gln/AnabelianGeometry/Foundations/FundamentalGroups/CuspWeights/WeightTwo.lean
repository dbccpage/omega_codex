import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspWeights.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspWeights.UnramifiedWeights
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Correspondences.CentralSeriesStep

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]

def WeightAtLeastTwoForField : Prop := ∀ (X : Cv K) (F : HE.GK K) (n m : ℕ) (e : HE.GK K → ℤ_[l]), FiniteDimensional K X.F → F ∈ X.G → HasFrobeniusDegree₃ p F n →
  1 ≤ n → 2 ≤ m → ContinuousOn e (GeometricGaloisSubgroup₃ p X) →
  (∀ g ∈ GeometricGaloisSubgroup₃ p X, (∀ h ∈ GeometricGaloisSubgroup₃ p X, e (g * h) = e g + e h) ∧ e (F * g * F⁻¹) = ((p : ℤ_[l]) ^ n) ^ m * e g) → ∀ g ∈ GeometricGaloisSubgroup₃ p X, e g = 0

theorem cusp_weight_of_weightAtLeastTwoForField (hW : WeightAtLeastTwoForField (K := K) p l) (X Y : Cv K) (hX : FiniteDimensional K X.F)
    (D : ℕ → Subgroup (HE.GK K)) (hD0 : D 0 = GeometricGaloisSubgroup₃ p Y) (hA : Antitone D)
    (hcj : ∀ m, ∀ σ ∈ Y.G, ∀ g ∈ D m, σ * g * σ⁻¹ ∈ D m) (hNn : ∀ g, (∀ m, g ∈ D m) ↔ g ∈ GeometricProLKernelSet p l Y)
    (hcm : ∀ m, ⁅D 0, D m⁆ ≤ D (m + 1))
    (hlev : ∀ m, IsClosed (D m : Set (HE.GK K)) ∧ ∃ (N : ℕ) (e : HE.GK K → Fin N → ℤ_[l]), ContinuousOn e (D m) ∧
      ∀ g ∈ D m, (∀ h ∈ D m, e (g * h) = e g + e h) ∧ (e g = 0 ↔ g ∈ D (m + 1)) ∧
        ∀ σ ∈ Y.G, ∀ n, HasFrobeniusDegree₃ p σ n → e (σ * g * σ⁻¹) = ((p : ℤ_[l]) ^ n) ^ (m + 1) • e g)
    (F F' : HE.GK K) (n : ℕ) (hF : F ∈ X.G) (hFn : HasFrobeniusDegree₃ p F n) (hn : 1 ≤ n) (hF'Y : F' ∈ Y.G) (hF'n : HasFrobeniusDegree₃ p F' n)
    (R : Set (HE.GK K × HE.GK K)) (hR : IsClosed R)
    (hR1 : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∃ z, (g, z) ∈ R)
    (hR2 : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ z z', (g, z) ∈ R → (g, z') ∈ R → z⁻¹ * z' ∈ GeometricProLKernelSet p l Y)
    (hR3 : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ h ∈ GeometricGaloisSubgroup₃ p X, ∀ z z', (g, z) ∈ R → (h, z') ∈ R → ∃ c ∈ D 0, (g * h, c * z' * c⁻¹ * z) ∈ R)
    (hR4 : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ z, (g, z) ∈ R → (F * g * F⁻¹, F' * z * F'⁻¹) ∈ R)
    (hR5 : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ z, (g, z) ∈ R → z ∈ D 1) :
    ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ z, (g, z) ∈ R → z ∈ GeometricProLKernelSet p l Y := by
  classical
  have hNnD : ∀ k, ∀ g ∈ GeometricProLKernelSet p l Y, g ∈ D k := fun k g hg => (hNn g).2 hg k
  have hconjX : ∀ g ∈ GeometricGaloisSubgroup₃ p X, F * g * F⁻¹ ∈ GeometricGaloisSubgroup₃ p X := fun g hg => CentralSeriesStep.conj_mem_geometricGroup₄ hF hg
  have hQ : ∀ m, ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ z, (g, z) ∈ R → z ∈ D (m + 1) := by
    intro m
    induction m with
    | zero => exact hR5
    | succ m ih =>
      obtain ⟨hcl, N, e, hec, he⟩ := hlev (m + 1)
      have hwd : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ z z', (g, z) ∈ R → (g, z') ∈ R → e z' = e z := by
        intro g hg z z' hz hz'
        have hN := hR2 g hg z z' hz hz'
        have h2 : z⁻¹ * z' ∈ D (m + 1 + 1) := hNnD _ _ hN
        have h1 : z⁻¹ * z' ∈ D (m + 1) := hA (Nat.le_succ _) h2
        have := (he z (ih g hg z hz)).1 _ h1
        rw [mul_inv_cancel_left, ((he _ h1).2.1).2 h2, add_zero] at this
        exact this
      let sel : HE.GK K → HE.GK K := fun x => if h : ∃ z, (x, z) ∈ R then h.choose else 1
      have hsel : ∀ x ∈ GeometricGaloisSubgroup₃ p X, (x, sel x) ∈ R := by
        intro x hx
        have h : ∃ z, (x, z) ∈ R := hR1 x hx
        simp only [sel, dif_pos h]
        exact h.choose_spec
      have hselD : ∀ x ∈ GeometricGaloisSubgroup₃ p X, sel x ∈ D (m + 1) := fun x hx => ih x hx _ (hsel x hx)
      have hconj : ∀ c ∈ D 0, ∀ z ∈ D (m + 1), e (c * z * c⁻¹) = e z := by
        intro c hc z hz
        have hcY : c ∈ Y.G := by rw [hD0] at hc; exact (Subgroup.mem_inf.1 hc).1
        have hk : c * z * c⁻¹ * z⁻¹ ∈ D (m + 1 + 1) := hcm (m + 1) (Subgroup.commutator_mem_commutator hc hz)
        have hk' : c * z * c⁻¹ * z⁻¹ ∈ D (m + 1) := hA (Nat.le_succ _) hk
        have eq : c * z * c⁻¹ = (c * z * c⁻¹ * z⁻¹) * z := by group
        rw [eq, (he _ hk').1 _ hz, ((he _ hk').2.1).2 hk, zero_add]
      have hzero : ∀ g ∈ GeometricGaloisSubgroup₃ p X, ∀ j : Fin N, e (sel g) j = 0 := by
        intro g0 hg0 j
        refine hW X F n (m + 1 + 1) (fun x => e (sel x) j) hX hF hFn hn (by omega) ?_ ?_ g0 hg0
        · refine continuousOn_of_closed_relation l hcl ((continuous_apply j).comp_continuousOn hec) hR _ ?_ ?_
          · intro g hg z hz
            refine ⟨ih g hg z hz, ?_⟩
            show e (sel g) j = e z j
            rw [hwd g hg (sel g) z (hsel g hg) hz]
          · exact hR1
        · intro g hg
          refine ⟨fun h hh => ?_, ?_⟩
          · show e (sel (g * h)) j = e (sel g) j + e (sel h) j
            obtain ⟨c, hc, hgh⟩ := hR3 g hg h hh _ _ (hsel g hg) (hsel h hh)
            have hmem : g * h ∈ GeometricGaloisSubgroup₃ p X := (GeometricGaloisSubgroup₃ p X).mul_mem hg hh
            have hcz : c * sel h * c⁻¹ ∈ D (m + 1) := by
              have hcY : c ∈ Y.G := by rw [hD0] at hc; exact (Subgroup.mem_inf.1 hc).1
              exact hcj (m + 1) c hcY _ (hselD h hh)
            rw [hwd _ hmem _ _ hgh (hsel _ hmem), (he _ hcz).1 _ (hselD g hg), hconj c hc _ (hselD h hh)]
            show e (sel h) j + e (sel g) j = e (sel g) j + e (sel h) j
            ring
          · show e (sel (F * g * F⁻¹)) j = ((p : ℤ_[l]) ^ n) ^ (m + 1 + 1) * e (sel g) j
            have hmem := hconjX g hg
            rw [hwd _ hmem _ _ (hR4 g hg _ (hsel g hg)) (hsel _ hmem), (he _ (hselD g hg)).2.2 F' hF'Y n hF'n]
            rfl
      intro g hg z hz
      refine ((he z (ih g hg z hz)).2.1).1 ?_
      rw [hwd g hg (sel g) z (hsel g hg) hz]
      funext j
      exact hzero g hg j
  intro g hg z hz
  refine (hNn z).1 fun k => ?_
  cases k with
  | zero => exact hA (Nat.zero_le 1) (hQ 0 g hg z hz)
  | succ k => exact hQ k g hg z hz

end
end AffineCurveCorrespondences
end G
end PadicSections
