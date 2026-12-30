import Mathlib
set_option autoImplicit false
open scoped Classical

namespace ArtinGaloisProofs.ResCorCochainOperators

variable {G : Type} [Group G]

def IsLeftCosetRepresentatives (K H : Subgroup G) (Rs : Finset G) : Prop :=
  (∀ x ∈ Rs, x ∈ K) ∧ ∀ y ∈ K, ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ H

lemma sum_reps {M : Type} [AddCommMonoid M] {K H : Subgroup G} (hHK : H ≤ K) {R1 R2 : Finset G}
    (h1 : IsLeftCosetRepresentatives K H R1) (h2 : IsLeftCosetRepresentatives K H R2) (F : G → M) (hF : ∀ x ∈ K, ∀ h ∈ H, F (x * h) = F x) :
    ∑ x ∈ R1, F x = ∑ x ∈ R2, F x := by
  let σ : G → G := fun x => if hx : x ∈ K then (h2.2 x hx).exists.choose else x
  let τ : G → G := fun x => if hx : x ∈ K then (h1.2 x hx).exists.choose else x
  have hσ : ∀ x ∈ R1, σ x ∈ R2 ∧ (σ x)⁻¹ * x ∈ H := fun x hx => by
    simp only [σ, dif_pos (h1.1 x hx)]; exact (h2.2 x (h1.1 x hx)).exists.choose_spec
  have hτ : ∀ x ∈ R2, τ x ∈ R1 ∧ (τ x)⁻¹ * x ∈ H := fun x hx => by
    simp only [τ, dif_pos (h2.1 x hx)]; exact (h1.2 x (h2.1 x hx)).exists.choose_spec
  refine Finset.sum_nbij' σ τ (fun x hx => (hσ x hx).1) (fun x hx => (hτ x hx).1) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  ·
    have a := hσ x hx
    have b := hτ (σ x) a.1
    refine (h1.2 x (h1.1 x hx)).unique ⟨b.1, ?_⟩ ⟨hx, by simp [H.one_mem]⟩
    have : (τ (σ x))⁻¹ * x = ((τ (σ x))⁻¹ * σ x) * ((σ x)⁻¹ * x) := by group
    rw [this]; exact H.mul_mem b.2 a.2
  · have a := hτ x hx
    have b := hσ (τ x) a.1
    refine (h2.2 x (h2.1 x hx)).unique ⟨b.1, ?_⟩ ⟨hx, by simp [H.one_mem]⟩
    have : (σ (τ x))⁻¹ * x = ((σ (τ x))⁻¹ * τ x) * ((τ x)⁻¹ * x) := by group
    rw [this]; exact H.mul_mem b.2 a.2
  · have a := hσ x hx
    have e : x = σ x * ((σ x)⁻¹ * x) := by group
    conv_lhs => rw [e]
    exact hF _ (h2.1 _ a.1) _ a.2

lemma isRp_image_mul_left {K H : Subgroup G} {R : Finset G} (hR : IsLeftCosetRepresentatives K H R) {u : G} (hu : u ∈ K) :
    IsLeftCosetRepresentatives K H (R.image (u * ·)) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact K.mul_mem hu (hR.1 z hz)
  · obtain ⟨x, ⟨hx, hxy⟩, hu'⟩ := hR.2 (u⁻¹ * y) (K.mul_mem (K.inv_mem hu) hy)
    refine ⟨u * x, ⟨Finset.mem_image_of_mem _ hx, by simpa [mul_assoc] using hxy⟩, fun z ⟨hz, hzy⟩ => ?_⟩
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
    have := hu' z' ⟨hz', by simpa [mul_assoc] using hzy⟩
    rw [this]

lemma sum_mul_reps {M : Type} [AddCommMonoid M] {K H : Subgroup G} (hHK : H ≤ K) {R : Finset G}
    (hR : IsLeftCosetRepresentatives K H R) (F : G → M) (hF : ∀ x ∈ K, ∀ h ∈ H, F (x * h) = F x) {u : G} (hu : u ∈ K) :
    ∑ x ∈ R, F (u * x) = ∑ x ∈ R, F x := by
  rw [← sum_reps hHK (isRp_image_mul_left hR hu) hR F hF, Finset.sum_image fun a _ b _ h => mul_left_cancel h]

lemma exists_finset_isLeftCosetRepresentatives [TopologicalSpace G] [ContinuousMul G] {K H : Subgroup G} (hHK : H ≤ K)
    (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G)) : ∃ R : Finset G, IsLeftCosetRepresentatives K H R := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  haveI : ContinuousMul K := K.toSubmonoid.continuousMul
  haveI : SeparatelyContinuousMul K := inferInstance
  let H' : Subgroup K := H.subgroupOf K
  have hH' : IsOpen (H' : Set K) := hH.preimage continuous_subtype_val
  haveI : Finite (K ⧸ H') := Subgroup.quotient_finite_of_isOpen H' hH'
  haveI : Fintype (K ⧸ H') := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset (K ⧸ H')).image (fun q => ((Quotient.out q : K) : G)), fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact (Quotient.out q).2
  · let q : K ⧸ H' := QuotientGroup.mk ⟨y, hy⟩
    have hq : ((Quotient.out q : K) : G)⁻¹ * y ∈ H := by
      have : (QuotientGroup.mk (Quotient.out q) : K ⧸ H') = QuotientGroup.mk ⟨y, hy⟩ := by
        rw [QuotientGroup.out_eq']
      rw [QuotientGroup.eq] at this
      simpa [H', Subgroup.mem_subgroupOf] using this
    refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), hq⟩, fun z ⟨hz, hzy⟩ => ?_⟩
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hz
    have : q' = q := by
      rw [← QuotientGroup.out_eq' q']
      apply QuotientGroup.eq.2
      simpa [H', Subgroup.mem_subgroupOf] using hzy
    rw [this]

end ArtinGaloisProofs.ResCorCochainOperators
