import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.ProfiniteExponents
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.DecompositionReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.EllAdicPower
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ResidueConstant
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaResidueField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FrobeniusDegree
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteInteger
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Uniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.ProfinitePowers
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.ProfiniteIdempotent

noncomputable section

namespace PadicSections
namespace G

theorem valuation_pow_lt_one_of_lt_one {L : Type} [Field L] (W : ValuationSubring L) {u : L} (hu : u ∈ W)
    (hv : W.valuation u < 1) (m : ℕ) (hm : m ≠ 0) : W.valuation (u ^ m) < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [pow_succ, map_mul]
  have h1 : W.valuation (u ^ k) ≤ 1 := (W.valuation_le_one_iff _).2 (W.pow_mem hu k)
  calc W.valuation (u ^ k) * W.valuation u ≤ 1 * W.valuation u := mul_le_mul_left h1 _
    _ = W.valuation u := one_mul _
    _ < 1 := hv

theorem valuation_map_lt_one_of_mem_iff {L K : Type} [Field L] [Field K] [Algebra K L] (W : ValuationSubring L)
    (y : L ≃ₐ[K] L) (hk : ∀ t, y t ∈ W ↔ t ∈ W) {u : L} (_hu : u ∈ W) (hv : W.valuation u < 1) :
    W.valuation (y u) < 1 := by
  by_cases hu0 : u = 0
  · rw [hu0, map_zero, map_zero]; exact zero_lt_one
  have hyu0 : y u ≠ 0 := fun h => hu0 (y.injective (by rw [h, map_zero]))
  rw [valuation_lt_one_iff_inv_notMem₆ W u hu0] at hv
  rw [valuation_lt_one_iff_inv_notMem₆ W _ hyu0]
  intro hinv
  apply hv
  rw [← map_inv₀] at hinv
  exact (hk _).1 hinv

theorem valuation_sub_pow_lt_one_of_actsOnConstantsWithDegree (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hW : W ≠ ⊤) (y : HE.GK (RatFunc (ZMod p))) (hk : ∀ t, y t ∈ W ↔ t ∈ W) (n : ℕ)
    (hd : ActsOnConstantsWithDegree p y (ProfiniteInteger.ofNat n)) :
    ∀ t ∈ W, W.valuation (y t - t ^ (p ^ n)) < 1 := by
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  intro t ht
  by_cases hv : W.valuation t < 1
  · exact Valuation.map_sub_lt _ (valuation_map_lt_one_of_mem_iff W y hk ht hv) (valuation_pow_lt_one_of_lt_one W ht hv _ hpn)
  have hv1 : W.valuation t = 1 :=
    le_antisymm ((W.valuation_le_one_iff t).2 ht) (not_lt.1 hv)
  obtain ⟨c, hc, hvc⟩ := unit_residue_eq_constant_holds p W hW t hv1
  have htc : t - c ∈ W := (W.valuation_le_one_iff _).1 hvc.le
  have hyc : y c = c ^ (p ^ n) := by
    obtain ⟨k, hk1, hck⟩ := hc
    have h := hd ⟨k, hk1⟩ c ⟨k, hk1, hck⟩ hck
    rw [h]
    show c ^ (p ^ ((n : ZMod k).val)) = c ^ (p ^ n)
    rw [ZMod.val_natCast, ← pow_pow_eq_pow_pow_mod₆ p k n c hck]
  have e : y t - t ^ (p ^ n) = y (t - c) + (c - t) ^ (p ^ n) := by
    rw [map_sub, hyc, sub_pow_char_pow]; ring
  rw [e]
  refine Valuation.map_add_lt _ (valuation_map_lt_one_of_mem_iff W y hk htc hvc) ?_
  have hct : c - t ∈ W := by rw [← neg_sub]; exact W.neg_mem _ htc
  have hvct : W.valuation (c - t) < 1 := by rw [← neg_sub, Valuation.map_neg]; exact hvc
  exact valuation_pow_lt_one_of_lt_one W hct hvct _ hpn

theorem exists_open_normal_le_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    ∃ N : Subgroup G, IsOpenNormalSubgroup N ∧ 0 < N.index ∧ N ≤ U := by
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNc : IsClosed (U.normalCore : Set G) := U.normalCore_isClosed (Subgroup.isClosed_of_isOpen U hU)
  have hNo : IsOpen (U.normalCore : Set G) := U.normalCore.isOpen_of_isClosed_of_finiteIndex hNc
  exact ⟨U.normalCore, ⟨hNo, inferInstance⟩,
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, U.normalCore_le⟩

theorem castHom_ordProj_profiniteOneAtPrime (l : ℕ) (hl : l.Prime) (a : ProfiniteInteger) (m : ℕ+) :
    ZMod.castHom (Nat.ordProj_dvd (m : ℕ) l) (ZMod (ordProj[l] (m : ℕ)))
      ((profiniteOneAtPrime l hl a).1 m) = 1 := by
  show ZMod.castHom _ _ (a.1 m * (1 - (ProfiniteLAdicProjector.proj l hl).1 m) + (ProfiniteLAdicProjector.proj l hl).1 m) = 1
  have h2 : ZMod.castHom (Nat.ordProj_dvd (m : ℕ) l) (ZMod (ordProj[l] (m : ℕ)))
      ((ProfiniteLAdicProjector.proj l hl).1 m) = 1 := by
    rw [ProfiniteLAdicProjector.proj_val, map_natCast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact ProfiniteLAdicProjector.pN_modEq_one_ordProj l hl m m.ne_zero
  rw [map_add, map_mul, map_sub, map_one, h2, sub_self, mul_zero, zero_add]

theorem exists_coprime_inv_mul_pow_mem {G : Type} [Group G] [TopologicalSpace G] (l : ℕ) (hl : l.Prime)
    (a : ProfiniteInteger) (x y : G) (h : IsProfinitePow x (profiniteOneAtPrime l hl a) y) (N : Subgroup G) (hN : IsOpenNormalSubgroup N)
    (hpos : 0 < N.index) : ∃ k : ℕ, Nat.Coprime k l ∧ (x⁻¹ * y) ^ k ∈ N := by
  have := hN.2
  obtain ⟨k0, hk0, hy0⟩ := h N hN hpos
  have hIne : N.index ≠ 0 := hpos.ne'
  refine ⟨ordCompl[l] N.index, (Nat.coprime_ordCompl hl hIne).symm, ?_⟩
  have hop : ordProj[l] N.index ∣ N.index := Nat.ordProj_dvd N.index l
  have hc1 : ((k0 : ℕ) : ZMod (ordProj[l] N.index)) = 1 := by
    have h3 := castHom_ordProj_profiniteOneAtPrime l hl a ⟨N.index, hpos⟩
    have h1 := congrArg (ZMod.castHom (Nat.ordProj_dvd ((⟨N.index, hpos⟩ : ℕ+) : ℕ) l)
      (ZMod (ordProj[l] ((⟨N.index, hpos⟩ : ℕ+) : ℕ)))) hk0
    rw [map_natCast] at h1
    exact h1.trans h3
  have hd1 : ((ordProj[l] N.index : ℕ) : ℤ) ∣ (k0 : ℤ) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [hc1, sub_self]
  have hd2 : (N.index : ℤ) ∣ ((k0 : ℤ) - 1) * (ordCompl[l] N.index : ℕ) := by
    have : (N.index : ℤ) = ((ordProj[l] N.index : ℕ) : ℤ) * ((ordCompl[l] N.index : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
    rw [this]; exact mul_dvd_mul hd1 dvd_rfl
  obtain ⟨t, ht⟩ := hd2
  have e1 : (QuotientGroup.mk y : G ⧸ N) = QuotientGroup.mk x ^ k0 := by
    rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.mpr hy0
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul, QuotientGroup.mk_inv, e1]
  set g : G ⧸ N := QuotientGroup.mk x
  have e2 : (g⁻¹ * g ^ k0) ^ (ordCompl[l] N.index) = g ^ (((k0 : ℤ) - 1) * (ordCompl[l] N.index : ℕ)) := by
    rw [← zpow_natCast (g⁻¹ * g ^ k0), ← zpow_neg_one, ← zpow_natCast g k0, ← zpow_add, ← zpow_mul]
    congr 1
  rw [e2, ht, zpow_mul, zpow_natCast, ← QuotientGroup.mk_pow,
    (QuotientGroup.eq_one_iff _).mpr (N.pow_index_mem x)]
  exact one_zpow t

end G
end PadicSections
