import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocityDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FineRelationKey
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (δ : Fin n → (Af K)ˣ →* Rˣ)

theorem set_mul {a b : GroupTimesTorus n M K} (ha : a ∈ 𝔫.set S) (hb : b ∈ 𝔫.set S) : a * b ∈ 𝔫.set S := by
  obtain ⟨h1, t, ht⟩ := ha
  obtain ⟨k1, s, hs⟩ := hb
  refine ⟨?_, t * s, ?_⟩
  · rw [cut_mul₂]; exact 𝔫.𝕂.mul_mem h1 k1
  · rw [cut_mul₂, Prod.snd_mul, ht, hs, mul_pow]

theorem parabolic_weight_eq_of_isTri {x : GA K n} {g : GA K M} {t : Fin n → (Af K)ˣ} (h : B.IsTri X (part S x) g t) (m : (g, t) ∈ 𝔫.set S) :
    blockDiagonalScalar X 𝔫 S δ x = (X.wt S δ t)⁻¹ * Par.nu R X B g :=
  weight_scalar_eq_wt_inv_mul_nu X 𝔫 δ (fin_V 𝔫) h m

theorem parabolic_weight_mul : ∀ x ∈ 𝔫.fine X S, ∀ y ∈ 𝔫.fine X S, blockDiagonalScalar X 𝔫 S δ (x * y) = blockDiagonalScalar X 𝔫 S δ x * blockDiagonalScalar X 𝔫 S δ y := by
  rintro x ⟨a, ma, ha⟩ y ⟨b, mb, hb⟩
  have hab : B.IsTri X (part S (x * y)) (a.1 * b.1) (a.2 * b.2) := by rw [map_mul]; exact Par.tri_mul ha hb
  have mab : (a.1 * b.1, a.2 * b.2) ∈ 𝔫.set S := set_mul 𝔫 ma mb
  rw [parabolic_weight_eq_of_isTri X 𝔫 δ hab mab, parabolic_weight_eq_of_isTri X 𝔫 δ ha ma, parabolic_weight_eq_of_isTri X 𝔫 δ hb mb, map_mul, map_mul, mul_inv, mul_mul_mul_comm]

theorem parabolic_weight_eq_one_nhds (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) :
    ∃ U ∈ nhds (1 : GA K n), ∀ a ∈ 𝔫.fine X S, part S a ∈ U → blockDiagonalScalar X 𝔫 S δ a = 1 := by
  obtain ⟨π, τ, cπ, cτ, k⟩ := Par.exists_proj X (fin_V 𝔫)
  let χ : Par.blockParabolicSubgroup₃ B → Rˣ := fun b => (X.wt S δ (τ b))⁻¹ * Par.nu R X B (π b)
  have lc : IsLocallyConstant χ :=
    ((Par.wt_smooth X nil sm).comp_continuous cτ).inv.mul ((Par.nu_smooth X (fin_V 𝔫) nil).comp_continuous cπ)
  have o : IsOpen (χ ⁻¹' {χ 1}) := lc.isOpen_fiber _
  obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 o
  have h1 : χ 1 = 1 := by
    have hk := Par.tri_unique (k 1) (Par.tri_one (X := X) (B := B))
    show (X.wt S δ (τ 1))⁻¹ * Par.nu R X B (π 1) = 1
    rw [hk.1, hk.2, map_one, map_one, inv_one, mul_one]
  refine ⟨U, hU.mem_nhds ?_, fun a ⟨c, mc, hc⟩ ha => ?_⟩
  · have : (1 : Par.blockParabolicSubgroup₃ B) ∈ χ ⁻¹' {χ 1} := rfl
    rw [← e] at this
    exact this
  · have m : part S a ∈ Par.blockParabolicSubgroup₃ B := Par.tri_mem hc
    have hk := Par.tri_unique (k ⟨_, m⟩) hc
    rw [parabolic_weight_eq_of_isTri X 𝔫 δ hc mc]
    have : (⟨part S a, m⟩ : Par.blockParabolicSubgroup₃ B) ∈ χ ⁻¹' {χ 1} := by rw [← e]; exact ha
    rw [Set.mem_preimage, Set.mem_singleton_iff, h1] at this
    rw [← hk.1, ← hk.2]
    exact this

end ArtinAllFieldsProofs.StepFrameModP
