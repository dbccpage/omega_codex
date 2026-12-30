import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.FrattiniArgument
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.StabilizerPigeonhole
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.Conjugation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.TrivialOnSubgroup

namespace PadicSections
namespace G

theorem normalizerHomOfSylowHom_holds : NormalizerHomOfSylowHom := by
  intro G' G _ _ _ _ D h01 hK N₃ _ hN₃ V hV
  obtain ⟨r, hr, P, W, A, iA, iM, iF, ρ, q, ka, hcard, hPV, hW, hWP, ⟨k, hk⟩, hidx, hcls, hq,
    hkaW, hkaCC, y₀, hind⟩ := hK N₃ hN₃ V hV
  have : Fact r.Prime := ⟨hr⟩
  have : W.Normal := hW.2
  have : V.Normal := hV.2
  have hWi : W.relIndex P ≠ 0 := by rw [hk]; exact pow_ne_zero _ hr.ne_zero
  have hfin : Finite (G ⧸ N₃) := Finite.of_injective _ hind.injective
  have hmulρ : ∀ (a b : G ⧸ N₃) (v : A), ρ a (ρ b v) = ρ (a * b) v := fun a b v => by
    rw [map_mul]; rfl
  have horb : ∀ (s : Subgroup.normalizer (P : Set G')) (y : P), ∃ γ : G ⧸ N₃,
      Multiplicative.toAdd (ka (normalizerConj P s y)) = ρ γ (Multiplicative.toAdd (ka y)) := by
    intro s y
    obtain ⟨x, hx⟩ := h01.onto (y : G')
    obtain ⟨hxN, ga, hga⟩ := hkaCC y x hx
    have hx' : (((normalizerConj P s y : P) : G'), x) ∈ D.CC := by
      rw [normalizerConj_apply]; exact h01.conj' _ _ _ hx
    obtain ⟨hxN', ga', hga'⟩ := hkaCC _ x hx'
    refine ⟨ga' * ga⁻¹, ?_⟩
    rw [hga', hga, hmulρ, inv_mul_cancel_right]
  obtain ⟨om, hom⟩ := exists_hom_normalizerConj_equivariant hr P W hWi ρ ka hkaW hcard ⟨y₀, hind⟩ horb
  refine ⟨Subgroup.normalizer (P : Set G'), om, frattini_normalizer_sup_eq_top r hr P W V hWP hPV ⟨k, hk⟩ hidx, ?_⟩
  intro t
  have hPN : P ≤ Subgroup.normalizer (P : Set G') := Subgroup.le_normalizer
  have : (P.subgroupOf (Subgroup.normalizer (P : Set G'))).Normal := Subgroup.normal_in_normalizer
  set m := (P.subgroupOf (Subgroup.normalizer (P : Set G'))).index with hm
  have htm : (t : G') ^ m ∈ P := by
    have h := Subgroup.pow_index_mem (P.subgroupOf (Subgroup.normalizer (P : Set G'))) t
    rw [Subgroup.mem_subgroupOf] at h
    simpa using h
  have hmr : ¬ r ∣ m := fun h => hidx (h.trans (Subgroup.relIndex_dvd_index_of_le hPN))
  have hωm : om t ^ m = 1 := by
    rw [← map_pow]
    exact normalizer_hom_eq_one_of_mem P ρ ka om hom y₀ hind _ (by simpa using htm)
  set e := Multiplicative.toAdd (ka y₀) with he
  set w := ∑ i ∈ Finset.Ioc 0 m, ρ (om t ^ i) e with hw
  set b := Multiplicative.toAdd (ka ⟨_, htm⟩) with hb
  obtain ⟨j, hj⟩ := exists_smul_add_stabilizer_le_pigeonhole ρ (Subgroup.zpowers (om t)) hcard w b
    (fun h hh => map_sum_pow_ne_of_notMem_zpowers ρ e hind (om t) m hωm hmr h hh)
  set y : P := y₀ ^ j.val with hyd
  have hy : Multiplicative.toAdd (ka y) = j • e := by
    rw [hyd, map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val]
  obtain ⟨z, hz1, hz2⟩ := exists_mul_pow_mul_inv_pow_toAdd_eq_sum P ρ ka om hom t y m
  set g : G' := (t : G') * y with hg
  have hgm : ((z * ⟨_, htm⟩ : P) : G') = g ^ m := by
    rw [Subgroup.coe_mul, hz1]
    show g ^ m * (↑t)⁻¹ ^ m * (↑t) ^ m = g ^ m
    rw [mul_assoc, inv_pow, inv_mul_cancel, mul_one]
  have hgmv : Multiplicative.toAdd (ka (z * ⟨_, htm⟩)) = j • w + b := by
    rw [map_mul ka, toAdd_mul, hz2, hy, ← hb, hw, Finset.smul_sum]
    simp only [map_smul]
  obtain ⟨x, hx⟩ := h01.onto g
  have hxm : (((z * ⟨_, htm⟩ : P) : G'), x ^ m) ∈ D.CC := by
    rw [hgm]
    exact h01.pow g x (g ^ m) (x ^ m) (ProfiniteInteger.ofNat m) hx (profinitePow_ofNat g m) (profinitePow_ofNat x m)
  obtain ⟨hxN, ga, hga⟩ := hkaCC _ (x ^ m) hxm
  have hxx : x * x ^ m * x⁻¹ = x ^ m := by
    rw [(Commute.self_pow x m).eq, mul_inv_cancel_right]
  have hcomm : x * x ^ m * x⁻¹ ∈ N₃ := by rw [hxx]; exact hxN
  have hfix := hq x ⟨x ^ m, hxN⟩ hcomm
  have hsub : (⟨x * x ^ m * x⁻¹, hcomm⟩ : N₃) = ⟨x ^ m, hxN⟩ := Subtype.ext hxx
  rw [hsub] at hfix
  have hx₂ : (g, ga.out * x * ga.out⁻¹) ∈ D.CC := h01.conj _ _ _ hx
  have hmk : (QuotientGroup.mk (ga.out * x * ga.out⁻¹) : G ⧸ N₃) =
      ga * QuotientGroup.mk x * ga⁻¹ := by simp
  have hst : (QuotientGroup.mk (ga.out * x * ga.out⁻¹) : G ⧸ N₃) ∈ Subgroup.zpowers (om t) := by
    apply hj
    rw [← hgmv, hga, hmk, hmulρ, inv_mul_cancel_right, ← hmulρ, ← hfix]
  obtain ⟨xt, hxt⟩ := h01.onto (t : G')
  have hyP : (t : G')⁻¹ * g ∈ P := by rw [hg, inv_mul_cancel_left]; exact y.2
  obtain ⟨c, hc⟩ := hcls _ _ xt _ hyP hxt hx₂
  refine ⟨c.out * xt * c.out⁻¹, h01.conj _ _ _ hxt, ?_⟩
  have h1 : (QuotientGroup.mk (c.out * xt * c.out⁻¹) : G ⧸ N₃) ∈
      Subgroup.zpowers (QuotientGroup.mk (ga.out * x * ga.out⁻¹) : G ⧸ N₃) := by
    rw [hc]
    exact ⟨QuotientGroup.mk xt, Subgroup.mem_zpowers _, by simp⟩
  exact (Subgroup.zpowers_le.2 hst) h1

end G
end PadicSections
