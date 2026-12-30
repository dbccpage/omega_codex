import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.CyclicCharacter

namespace PadicSections
namespace G

theorem cgA2Off_holds (l : ℕ) : NotMemFrattiniOfNotMem l := by
  intro G _ _ _ _ _ hl hP N hN hNo g hg
  set H : Subgroup G := N ⊔ Subgroup.zpowers g with hHdef
  let K : Subgroup H := N.subgroupOf H
  have hKn : K.Normal := inferInstance
  let g' : H := ⟨g, Subgroup.mem_sup_right (Subgroup.mem_zpowers g)⟩
  let q : H ⧸ K := (g' : H ⧸ K)
  have hq : ∀ x : H ⧸ K, x ∈ Subgroup.zpowers q := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H h =>
      have h2 : (h : G) ∈ ((N ⊔ Subgroup.zpowers g : Subgroup G) : Set G) := h.2
      rw [Subgroup.normal_mul] at h2
      obtain ⟨n, hn, z, hz, hnz⟩ := h2
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
      have hsplit : h = ⟨n, Subgroup.mem_sup_left hn⟩ * g' ^ m := by
        apply Subtype.ext
        simp [g', hnz]
      have hnK : (⟨n, Subgroup.mem_sup_left hn⟩ : H) ∈ K := by
        simpa [K, Subgroup.mem_subgroupOf] using hn
      rw [hsplit, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hnK, one_mul,
        QuotientGroup.mk_zpow]
  obtain ⟨k, hk⟩ := hP N hN hNo
  have hmul := Subgroup.relIndex_mul_index (le_sup_left : N ≤ H)
  have hdvd : N.relIndex H ∣ l ^ k := ⟨H.index, by rw [hmul, hk]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hl).mp hdvd
  have hcard : Nat.card (H ⧸ K) = N.relIndex H := (Subgroup.index_eq_card K).symm
  have hj0 : j ≠ 0 := by
    rintro rfl
    have hHN : H ≤ N := by simpa using hj
    exact hg (hHN g'.2)
  have hld : l ∣ Nat.card (H ⧸ K) := by
    rw [hcard, hj]; exact dvd_pow_self l hj0
  obtain ⟨ψ, hψ⟩ := cgA2OffCyc_char l hl q hq hld
  let χ : H →* Multiplicative (ZMod l) := ψ.comp (QuotientGroup.mk' K)
  have hKo : IsOpen ((K : Subgroup H) : Set H) := by
    rw [Subgroup.coe_subgroupOf]
    exact hNo.preimage continuous_subtype_val
  have hKle : K ≤ χ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    simp [χ, (QuotientGroup.eq_one_iff x).mpr hx]
  exact ⟨⟨χ, Subgroup.isOpen_mono hKle hKo⟩, hψ⟩

end G
end PadicSections
