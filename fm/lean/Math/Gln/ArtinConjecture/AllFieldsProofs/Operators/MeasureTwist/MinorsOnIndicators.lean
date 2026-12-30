import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.CentreAction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.ProportionalityLemma
import Gln.ArtinConjecture.AllFieldsProofs.Operators.IndicatorDecomposition.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)

variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

variable (N) in
theorem red_ind (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ)
    (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker)
    (h : ∀ V W : Set (GL (Fin N) K), IsTest .univ V → IsTest .univ W → (∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V) →
      (∀ z ∈ Z', ∀ x, cen N F z * x ∈ W ↔ x ∈ W) → ∀ i j, letI := act F N;
        twSum₂ Z' χ (mE F s N S Λ η hη) (fun x => if x ∈ V then (1 : E.𝔸 Λ) else 0) i * twSum₂ Z' χ (mT F s N S Λ η hη) (fun x => if x ∈ W then (1 : E.𝔸 Λ) else 0) j = twSum₂ Z' χ (mT F s N S Λ η hη) (fun x => if x ∈ V then (1 : E.𝔸 Λ) else 0) i * twSum₂ Z' χ (mE F s N S Λ η hη) (fun x => if x ∈ W then (1 : E.𝔸 Λ) else 0) j)
    (f g : GL (Fin N) K → E.𝔸 Λ) (hf : IsCc f) (hg : IsCc g)
    (hf' : ∀ z ∈ Z', ∀ x, f (cen N F z * x) = f x) (hg' : ∀ z ∈ Z', ∀ x, g (cen N F z * x) = g x) (i j : Pole p (F.Idx N)) :
    letI := act F N; twSum₂ Z' χ (mE F s N S Λ η hη) f i * twSum₂ Z' χ (mT F s N S Λ η hη) g j = twSum₂ Z' χ (mT F s N S Λ η hη) f i * twSum₂ Z' χ (mE F s N S Λ η hη) g j := by
  letI := act F N
  obtain ⟨Tf, hTf, ef⟩ := ArtinAllFieldsProofs.IndicatorSumDecomposition.decomp hf
  obtain ⟨Tg, hTg, eg⟩ := ArtinAllFieldsProofs.IndicatorSumDecomposition.decomp hg
  have : Fintype ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Fintype.ofFinite _
  have htr : ∀ (c : (Z2 p)ˣ) (V : Set (GL (Fin N) K)), IsTest .univ V → IsTest .univ ((fun y => c • y) ⁻¹' V) := by
    intro c V hV
    refine ⟨?_, ?_, Set.subset_univ _⟩
    · exact (Homeomorph.mulLeft (cen N F c)).isCompact_preimage.2 hV.compact
    · exact hV.isOpen.preimage (Homeomorph.mulLeft (cen N F c)).continuous
  have key : ∀ (m : (GL (Fin N) K → E.𝔸 Λ) → Pole p (F.Idx N) → E.𝔸 Λ),
      (∀ (T : Finset (E.𝔸 Λ)) (U : E.𝔸 Λ → Set (GL (Fin N) K)), (∀ b ∈ T, IsTest .univ (U b)) → ∀ α,
        m (fun x => ∑ b ∈ T, if x ∈ U b then b else 0) α =
          ∑ b ∈ T, E.twist η hη b * m (fun x => if x ∈ U b then (1 : E.𝔸 Λ) else 0) α) →
      ∀ (φ : GL (Fin N) K → E.𝔸 Λ) (T : Finset (E.𝔸 Λ)), (∀ b ∈ T, IsTest .univ (φ ⁻¹' {b})) →
        (∀ x, φ x = ∑ b ∈ T, if x ∈ φ ⁻¹' {b} then b else 0) → ∀ α,
        twSum₂ Z' χ m φ α = ∑ b ∈ T, (E.twist η hη b ⊗ₜ[Z2 p] (1 : ℂ_[p])) *
          twSum₂ Z' χ m (fun x => if x ∈ φ ⁻¹' {b} then (1 : E.𝔸 Λ) else 0) α := by
    intro m hm φ T hT eφ α
    unfold twSum₂
    simp_rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : (fun x => φ (Quotient.out c • x)) =
        fun x => ∑ b ∈ T, if x ∈ (fun y => Quotient.out c • y) ⁻¹' (φ ⁻¹' {b}) then b else 0 := by
      funext x
      exact eφ _
    rw [hc, hm T _ (fun b hb => htr _ _ (hT b hb)), TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  have hT : ∀ (T : Finset (E.𝔸 Λ)) (U : E.𝔸 Λ → Set (GL (Fin N) K)), (∀ b ∈ T, IsTest .univ (U b)) → ∀ α,
      mT F s N S Λ η hη (fun x => ∑ b ∈ T, if x ∈ U b then b else 0) α =
        ∑ b ∈ T, E.twist η hη b * mT F s N S Λ η hη (fun x => if x ∈ U b then (1 : E.𝔸 Λ) else 0) α := by
    intro T U hU α
    simp only [mT]
    exact ArtinAllFieldsProofs.IndicatorSumDecomposition.twist_mu_sum F s S Λ η hη T U hU id α
  have hE : ∀ (T : Finset (E.𝔸 Λ)) (U : E.𝔸 Λ → Set (GL (Fin N) K)), (∀ b ∈ T, IsTest .univ (U b)) → ∀ α,
      mE F s N S Λ η hη (fun x => ∑ b ∈ T, if x ∈ U b then b else 0) α =
        ∑ b ∈ T, E.twist η hη b * mE F s N S Λ η hη (fun x => if x ∈ U b then (1 : E.𝔸 Λ) else 0) α := by
    intro T U hU α
    simp only [mE]
    exact ArtinAllFieldsProofs.IndicatorSumDecomposition.mu_eta_sum F s S Λ η hη T U hU id α
  have stab : ∀ (φ : GL (Fin N) K → E.𝔸 Λ), (∀ z ∈ Z', ∀ x, φ (cen N F z * x) = φ x) → ∀ b : E.𝔸 Λ,
      ∀ z ∈ Z', ∀ x, cen N F z * x ∈ φ ⁻¹' {b} ↔ x ∈ φ ⁻¹' {b} := by
    intro φ hφ b z hz x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hφ z hz x]
  rw [key _ hE f Tf hTf ef i, key _ hT g Tg hTg eg j, key _ hT f Tf hTf ef i, key _ hE g Tg hTg eg j,
    Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun d hd => ?_
  have hbd := h _ _ (hTf b hb) (hTg d hd) (stab f hf' b) (stab g hg' d) i j
  linear_combination (E.twist η hη b ⊗ₜ[Z2 p] (1 : ℂ_[p]) * E.twist η hη d ⊗ₜ[Z2 p] (1 : ℂ_[p])) * hbd

end ArtinAllFieldsProofs.CentralActionTwist
