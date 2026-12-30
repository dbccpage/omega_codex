import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FrobeniusReciprocity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageFrame.FineRelationKey
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.BasicModuleFree
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.StepFrameModP
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (δ : Fin n → (Af K)ˣ →* Rˣ)

theorem weight_eq_of_isTri {x : GA K n} {g : GA K M} {t : Fin n → (Af K)ˣ} (h : B.IsTri X (part S x) g t) (m : (g, t) ∈ 𝔫.set S) :
    blockDiagonalScalar X 𝔫 S δ x = (X.wt S δ t)⁻¹ * Par.nu R X B g :=
  weight_scalar_eq_wt_inv_mul_nu X 𝔫 δ (fin_V 𝔫) h m

theorem weight_mul_of_mem_fine {x y : GA K n} (hx : x ∈ 𝔫.fine X S) (hy : y ∈ 𝔫.fine X S) :
    blockDiagonalScalar X 𝔫 S δ (x * y) = blockDiagonalScalar X 𝔫 S δ x * blockDiagonalScalar X 𝔫 S δ y := by
  obtain ⟨a, ma, ha⟩ := hx
  obtain ⟨b, mb, hb⟩ := hy
  have hab : B.IsTri X (part S (x * y)) (a.1 * b.1) (a.2 * b.2) := by rw [map_mul]; exact Par.tri_mul ha hb
  have mab : (a.1 * b.1, a.2 * b.2) ∈ 𝔫.set S := (setSub S 𝔫).mul_mem ma mb
  rw [weight_eq_of_isTri X 𝔫 δ hab mab, weight_eq_of_isTri X 𝔫 δ ha ma, weight_eq_of_isTri X 𝔫 δ hb mb, map_mul, map_mul, mul_inv, mul_mul_mul_comm]

theorem weight_eq_one_of_part_eq_one {x : GA K n} (h : part S x = 1) : blockDiagonalScalar X 𝔫 S δ x = 1 := by
  have ht : B.IsTri X (part S x) 1 1 := by rw [h]; exact Par.tri_one
  rw [weight_eq_of_isTri X 𝔫 δ ht ((setSub S 𝔫).one_mem)]
  simp

theorem weight_part_compl (a : GA K n) : blockDiagonalScalar X 𝔫 S δ (part Sᶜ a) = 1 :=
  weight_eq_one_of_part_eq_one X 𝔫 δ (by rw [part_part, Set.inter_compl_self]; exact ArtinAllFields.Cx.Lc.part_empty _)

variable (S) in
def wB (𝔟 : Ideal R) (x : GA K n) : (R ⧸ 𝔟)ˣ := Units.map (Ideal.Quotient.mk 𝔟).toMonoidHom (blockDiagonalScalar X 𝔫 S δ x)

theorem wB_mul_of_mem_fine (𝔟 : Ideal R) : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, wB X 𝔫 S δ 𝔟 (a * b) = wB X 𝔫 S δ 𝔟 a * wB X 𝔫 S δ 𝔟 b :=
  fun _ ha _ hb => by rw [wB, wB, wB, weight_mul_of_mem_fine X 𝔫 δ ha hb, map_mul]

theorem wB_part_compl (𝔟 : Ideal R) (a : GA K n) : wB X 𝔫 S δ 𝔟 (part Sᶜ a) = 1 := by
  rw [wB, weight_part_compl X 𝔫 δ a, map_one]


theorem exists_nhds_weight_eq_one (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) :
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
    rw [weight_eq_of_isTri X 𝔫 δ hc mc]
    have : (⟨part S a, m⟩ : Par.blockParabolicSubgroup₃ B) ∈ χ ⁻¹' {χ 1} := by rw [← e]; exact ha
    rw [Set.mem_preimage, Set.mem_singleton_iff, h1] at this
    rw [← hk.1, ← hk.2]
    exact this

theorem exists_nhds_wB_eq_one (𝔟 : Ideal R) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) :
    ∃ U ∈ nhds (1 : GA K n), ∀ a ∈ 𝔫.fine X S, part S a ∈ U → wB X 𝔫 S δ 𝔟 a = 1 := by
  obtain ⟨U, hU, h⟩ := exists_nhds_weight_eq_one X 𝔫 δ nil sm
  exact ⟨U, hU, fun a ha hp => by rw [wB, h a ha hp, map_one]⟩

end ArtinAllFieldsProofs.StageKoszulMapReduction
