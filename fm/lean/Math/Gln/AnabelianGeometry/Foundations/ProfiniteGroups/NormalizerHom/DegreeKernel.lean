import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.FiniteOpenNormalOvergroups
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.ExponentBound
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Descent

namespace PadicSections
namespace G
namespace NormalizerHomDegreeKernel

open OpenNormalTorsionDegree

theorem key {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (D : ProfiniteCorrespondenceDatum G' G) (h01 : IsGoodCorrespondenceDatum D)
    (d₀ : ℕ) (hd₀ : 0 < d₀) (g₀ : G') (hg₀ : D.deg' g₀ = ProfiniteInteger.ofNat d₀)
    (N N₂ : Subgroup G) [N₂.Normal] (hN₂o : IsOpen (N₂ : Set G))
    (htors : ∀ x : G, x ^ d₀ ∈ N₂ → x ∈ N)
    (W : Subgroup G') (hcls : ∀ g g' x x', g⁻¹ * g' ∈ W → (g, x) ∈ D.CC → (g', x') ∈ D.CC →
      SameCyclicClassMod N₂ x x')
    (d₁ : ℕ) (hd₁ : 0 < d₁) (b₀ : G') (hb₀ : b₀ ∈ W) (hb₀d : D.deg' b₀ = ProfiniteInteger.ofNat d₁)
    (M : ℕ+) (hM : (M : ℕ) = ∏ r ∈ (Nat.card (G ⧸ N₂)).primeFactors,
      r ^ (d₀ + Nat.card (G ⧸ N₂) * d₁))
    (N₃ : Subgroup G) [N₃.Normal] (h32 : N₃ ≤ N₂) (h3k : N₃ ≤ (hom D.deg h01.deg_deg M).ker)
    (V : Subgroup G') [V.Normal] (hVW : V ≤ W) (hVk : V ≤ (hom D.deg' h01.deg'_deg M).ker)
    (Nm : Subgroup G') (om : Nm →* G ⧸ N₃) (hs : Nm ⊔ V = ⊤)
    (hd : ∀ t : Nm, ∃ x : G, ((t : G'), x) ∈ D.CC ∧
      (QuotientGroup.mk x : G ⧸ N₃) ∈ Subgroup.zpowers (om t)) :
    ∀ t : Nm, (t : G') ∈ W → ∃ y ∈ N, om t = (QuotientGroup.mk y : G ⧸ N₃) := by
  have := Subgroup.quotient_finite_of_isOpen N₂ hN₂o
  let q : G ⧸ N₃ →* G ⧸ N₂ := QuotientGroup.map N₃ N₂ (MonoidHom.id G) (fun x hx => h32 hx)
  let dQ : G ⧸ N₃ →* Multiplicative (ZMod M) := QuotientGroup.lift N₃ (hom D.deg h01.deg_deg M) h3k
  let degN : Nm →* Multiplicative (ZMod M) := (hom D.deg' h01.deg'_deg M).comp Nm.subtype
  let be : Nm →* Multiplicative (ZMod M) := dQ.comp om
  let omΓ : Nm →* G ⧸ N₂ := q.comp om
  let B : Subgroup Nm := W.comap Nm.subtype
  obtain ⟨t₀, ht₀⟩ := FiniteLevelDescentProof.exN hs g₀
  obtain ⟨b, hb⟩ := FiniteLevelDescentProof.exN hs b₀
  have hdeg : ∀ (t : Nm) (g : G'), (t : G')⁻¹ * g ∈ V →
      Multiplicative.toAdd (degN t) = (D.deg' g).1 M := by
    intro t g h
    have h1 := hVk h
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
    show Multiplicative.toAdd (hom D.deg' h01.deg'_deg M (t : G')) = _
    rw [h1]
    rfl
  have hbB : b ∈ B := by
    show (b : G') ∈ W
    have e : (b : G') = b₀ * ((b : G')⁻¹ * b₀)⁻¹ := by group
    rw [e]
    exact W.mul_mem hb₀ (W.inv_mem (hVW hb))
  have hfin := NormalizerHomExponentBound.free' (Nm := Nm) (Γ := G ⧸ N₂) d₀ d₁ (Nat.card (G ⧸ N₂)) _ (M : ℕ)
    hd₀ hd₁ rfl rfl hM degN be omΓ B t₀ b
    (by rw [hdeg t₀ g₀ ht₀, hg₀]; rfl) hbB (by rw [hdeg b b₀ hb, hb₀d]; rfl) (by
      intro t
      obtain ⟨x, hx, hxz⟩ := hd t
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hxz
      refine ⟨k, ?_, ?_⟩
      · have e : be t ^ k = hom D.deg h01.deg_deg M x := by
          show dQ (om t) ^ k = _
          rw [← map_zpow, hk, QuotientGroup.lift_mk]
        rw [← zsmul_eq_mul, ← toAdd_zpow, e, hom_apply, h01.deg_eq _ _ hx]
        rfl
      · intro htB
        obtain ⟨x1, hx1⟩ := h01.onto 1
        have h1 := h01.one _ hx1
        subst h1
        obtain ⟨c, hc⟩ := hcls 1 (t : G') 1 x (by rw [inv_one, one_mul]; exact htB) hx1 hx
        rw [QuotientGroup.mk_one, Subgroup.zpowers_one_eq_bot, Subgroup.map_bot,
          Subgroup.zpowers_eq_bot] at hc
        show q (om t) ^ k = 1
        rw [← map_zpow, hk]
        exact (QuotientGroup.map_mk _ _ _ _ x).trans hc)
  intro t ht
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (om t)
  refine ⟨y, htors y ?_, hy.symm⟩
  have h2 := hfin t ht
  have e2 : omΓ t = (QuotientGroup.mk y : G ⧸ N₂) := by
    show q (om t) = _
    rw [← hy]
    exact QuotientGroup.map_mk _ _ _ _ y
  rw [e2, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h2
  exact h2

end NormalizerHomDegreeKernel
end G
end PadicSections
