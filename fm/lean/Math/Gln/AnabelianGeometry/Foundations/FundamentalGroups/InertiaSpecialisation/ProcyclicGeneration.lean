import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.Equality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G
namespace ProcyclicKummerGeneration

open B

theorem gen_of {Q : Type} [Group Q] (l a : ℕ) (hl : l.Prime) (g : Q) (j : ℤ) (hg : g ^ (l ^ a) = 1)
    (hj : ¬ (l : ℤ) ∣ j) : ∃ u : ℤ, g = (g ^ j) ^ u := by
  have hord : orderOf g ∣ l ^ a := orderOf_dvd_of_pow_eq_one hg
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hl).1 hord
  have hcop : Nat.Coprime j.natAbs (l ^ e) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hl.coprime_iff_not_dvd]
    intro h
    exact hj (Int.natCast_dvd.2 h)
  have hgcd : Int.gcd j ((l ^ e : ℕ) : ℤ) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]; exact hcop
  refine ⟨Int.gcdA j ((l ^ e : ℕ) : ℤ), ?_⟩
  have hb := Int.gcd_eq_gcd_ab j ((l ^ e : ℕ) : ℤ)
  rw [hgcd] at hb
  have hge : g ^ ((l ^ e : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← he, pow_orderOf_eq_one]
  calc g = g ^ ((1 : ℕ) : ℤ) := by simp
    _ = g ^ (j * Int.gcdA j ((l ^ e : ℕ) : ℤ) + ((l ^ e : ℕ) : ℤ) * Int.gcdB j ((l ^ e : ℕ) : ℤ)) := by
        rw [hb]
    _ = (g ^ j) ^ Int.gcdA j ((l ^ e : ℕ) : ℤ) := by
        rw [zpow_add, zpow_mul, zpow_mul, hge, one_zpow, mul_one]

end ProcyclicKummerGeneration

namespace ProcyclicKummerGeneration

theorem zpow_act {L T : Type} [Field L] [Field T] [Algebra L T] (g : T ≃ₐ[L] T) (y : T) (c : L)
    (hg : g y = algebraMap L T c * y) (j : ℤ) (hc : c ≠ 0) :
    (g ^ j) y = algebraMap L T c ^ j * y := by
  have hn : ∀ m : ℕ, (g ^ m) y = algebraMap L T c ^ m * y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, AlgEquiv.commutes, hg, pow_succ]
      ring
  have hinv : g⁻¹ y = (algebraMap L T c)⁻¹ * y := by
    have h1 : g (g⁻¹ y) = y := AlgEquiv.apply_symm_apply g y
    have hc' : algebraMap L T c ≠ 0 := (map_ne_zero _).2 hc
    apply g.injective
    rw [h1, map_mul, ← map_inv₀, AlgEquiv.commutes, hg, map_inv₀]
    field_simp
  rcases j with m | m
  · simpa using hn m
  · rw [zpow_negSucc, ← inv_pow]
    have hn' : ∀ m : ℕ, (g⁻¹ ^ m) y = (algebraMap L T c)⁻¹ ^ m * y := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_inv₀, AlgEquiv.commutes, hinv,
          pow_succ]
        ring
    rw [hn' (m + 1), zpow_negSucc, inv_pow]

end ProcyclicKummerGeneration

open ProcyclicKummerGeneration in
theorem procyclicGenerationByKummerRoot_holds : ProcyclicGenerationByKummerRoot := by
  intro k _ _ l S hl g h y z1 z2 hy hz1 hz2 hgy hhy hmem
  have := (compact_totallyDisconnected_towerGroup k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S).1
  have := (compact_totallyDisconnected_towerGroup k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S).2
  have hz10 : z1 ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hz1
    exact zero_ne_one hz1
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff]
  intro o ho hgo
  let E : IntermediateField (RatFunc k) (twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) :=
    IntermediateField.adjoin (RatFunc k) {y}
  have hyint : IsIntegral (RatFunc k) y :=
    IntermediateField.isIntegral_iff.2 (Algebra.IsIntegral.isIntegral (y : AlgebraicClosure (RatFunc k)))
  have : FiniteDimensional (RatFunc k) E := IntermediateField.adjoin.finiteDimensional hyint
  let U := ((fun x => g * x) ⁻¹' o) ∩ (E.fixingSubgroup : Set _)
  have hUo : IsOpen U := (ho.preimage (continuous_const_mul g)).inter
    (IntermediateField.fixingSubgroup_isOpen E)
  have h1U : (1 : towerGaloisGroup₂ k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) ∈ U :=
    ⟨by simpa using hgo, one_mem _⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
  have hNy : ∀ n ∈ (N : Set (towerGaloisGroup₂ k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S)), n y = y := by
    intro n hn
    have := (hN hn).2
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 this y
      (IntermediateField.mem_adjoin_simple_self _ _)
  have hNo : IsOpen ((fun x => h⁻¹ * x) ⁻¹' (N : Set (towerGaloisGroup₂ k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S))) :=
    N.isOpen.preimage (continuous_const_mul h⁻¹)
  have hmem' := hmem
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff] at hmem'
  obtain ⟨x, hx1, hx2⟩ := hmem' _ hNo (by simpa using N.one_mem)
  obtain ⟨j, rfl⟩ := (Subgroup.mem_zpowers_iff).1 hx2
  have hx1' : h⁻¹ * g ^ j ∈ (N : Set (towerGaloisGroup₂ k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S)) := hx1
  have hact : h y = (g ^ j) y := by
    have := hNy _ hx1'
    rw [AlgEquiv.mul_apply] at this
    have h2 := congrArg h this
    change h (h.symm ((g ^ j) y)) = h y at h2
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hgj := zpow_act g y (algebraMap k (RatFunc k) z1) hgy j ((map_ne_zero _).2 hz10)
  have hz : z2 = z1 ^ j := by
    have e : algebraMap (RatFunc k) (twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S)
        (algebraMap k (RatFunc k) z2) * y =
        algebraMap (RatFunc k) (twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S)
          (algebraMap k (RatFunc k) z1) ^ j * y := by rw [← hhy, hact, hgj]
    have e2 := mul_right_cancel₀ hy e
    rw [← map_zpow₀, ← map_zpow₀] at e2
    exact (algebraMap k (RatFunc k)).injective ((algebraMap (RatFunc k) _).injective e2)
  have hj : ¬ (l : ℤ) ∣ j := by
    rintro ⟨t, rfl⟩
    apply hz2
    rw [hz, zpow_mul, zpow_natCast, hz1, one_zpow]
  obtain ⟨a, ha⟩ := towerGroup_open_normal_index_eq_pow k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S hl N.toSubgroup
    inferInstance N.isOpen
  have hpow : g ^ (l ^ a) ∈ N.toSubgroup := by
    rw [← ha]; exact Subgroup.pow_index_mem _ g
  have hga : (QuotientGroup.mk g : _ ⧸ N.toSubgroup) ^ (l ^ a) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hpow
  obtain ⟨u, hu⟩ := gen_of l a hl (QuotientGroup.mk g : _ ⧸ N.toSubgroup) j hga hj
  have hhj : (QuotientGroup.mk h : _ ⧸ N.toSubgroup) = QuotientGroup.mk g ^ j := by
    rw [← QuotientGroup.mk_zpow]
    exact QuotientGroup.eq.2 hx1'
  rw [← hhj, ← QuotientGroup.mk_zpow] at hu
  have hin : g⁻¹ * h ^ u ∈ N.toSubgroup := QuotientGroup.eq.1 hu
  refine ⟨h ^ u, ?_, Subgroup.zpow_mem_zpowers h u⟩
  have := (hN (show g⁻¹ * h ^ u ∈ (N : Set _) from hin)).1
  simpa using this

end G
end PadicSections
