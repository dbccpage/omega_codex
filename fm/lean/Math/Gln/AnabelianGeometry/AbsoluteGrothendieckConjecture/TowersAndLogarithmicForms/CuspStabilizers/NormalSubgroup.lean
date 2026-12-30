import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.BranchPointSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.SmallOpenSubgroup

namespace AbsoluteGrothendieck.CrossedProductTowers.CuspStabilizers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.LA AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem e1_three (X : Ctx p) : ∃ N0 : Subgroup X.F, IsOpen (N0 : Set X.F) ∧ ∀ V ≤ N0, ∀ (N : ℕ) (c : Fin N → Fin X.n)
    (t : Fin N → X.F), (∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s) →
    3 ≤ N := by
  obtain ⟨τ, c1, a, hτ, hτx, hτa⟩ := AbsoluteGrothendieck.CrossedProductTowers.GM.exists_hom_zmod_sq_trivial_at_cusp X.α X.β X.x X.hyp.2.1
  have hk : IsOpen (τ.ker : Set X.F) := hτ {1}
  refine ⟨τ.ker, hk, fun V hV N c t h => ?_⟩
  choose f hf _ using fun j : Fin 3 => h c1 (a ^ (j : ℕ))
  have h1 : ∀ j, τ (t (f j)) = Multiplicative.ofAdd ((j : ℕ) : ZMod (p ^ 2)) := fun j => by
    obtain ⟨-, v, hv, s, hs, e⟩ := hf j
    have h2 := congrArg τ e
    have hs' : τ s = 1 := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hτx)
      (τ.ker.isClosed_of_isOpen hk) hs
    rw [map_mul, map_mul, hs', show τ v = 1 from hV hv, map_pow, hτa, one_mul, mul_one, ← ofAdd_nsmul,
      nsmul_one] at h2
    exact h2.symm
  have h4 : 4 ≤ p ^ 2 := by
    have := (Fact.out : p.Prime).two_le
    nlinarith
  simpa using Fintype.card_le_of_injective f fun j k e => by
    have h3 := Multiplicative.ofAdd.injective ((h1 j).symm.trans (e ▸ h1 k))
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact Fin.ext h3

theorem e1_third {N : ℕ} (h : 3 ≤ N) (i i' : Fin N) : ∃ j, j ≠ i ∧ j ≠ i' := by
  by_contra hn
  push Not at hn
  have h1 : (Finset.univ : Finset (Fin N)) ⊆ {i, i'} := fun d _ => by
    by_cases hd : d = i
    · simp [hd]
    · simp [hn d hd]
  have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
  simp at h2
  omega

theorem e1_conj {V : Subgroup X.F} {R : Type} [AddCommGroup R] {w : X.F → R}
    (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') : w 1 = 0 ∧ ∀ v ∈ V, ∀ y ∈ V, w (v * y * v⁻¹) = w y := by
  refine ⟨by simpa using hw 1 V.one_mem 1 V.one_mem, fun v hv y hy => ?_⟩
  have h1 := hw _ (mul_mem (mul_mem hv hy) (inv_mem hv)) v hv
  rw [inv_mul_cancel_right, hw v hv y hy, add_comm] at h1
  exact (add_right_cancel h1).symm

theorem e1_van {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) {y z : X.F}
    (hy : y ∈ V) (h0 : w y = 0) (hz : z ∈ Cyc y) : w z = 0 := by
  let S : Subgroup X.F :=
    { carrier := V ∩ w ⁻¹' {0}
      one_mem' := ⟨V.one_mem, (e1_conj hw.2.1).1⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        show w _ = 0
        rw [hw.2.1 a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := hw.2.1 a ha.1 _ (inv_mem ha.1)
        rw [mul_inv_cancel, (e1_conj hw.2.1).1, ha.2, zero_add] at this
        exact this.symm⟩ }
  exact (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show y ∈ S from ⟨hy, h0⟩))
    (hw.1.preimage_isClosed_of_isClosed (V.isClosed_of_isOpen hV) isClosed_singleton) hz).2

theorem e1_grp (hC : Cus_Cut p) (A : Arith X) {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) [W.Normal]
    (h3 : ∀ (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F),
      (∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ W, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s) → 3 ≤ N) :
    ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ V.Normal ∧ V ≤ W ∧
      ∀ g, (∀ c t, ∃ v ∈ V, ∃ s ∈ Cyc (X.x c), g * t = v * t * s) → g ∈ V := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨N, c, t, h1, h2⟩ := (hC X A W hW).2
  have hN := h3 N c t h1
  obtain ⟨-, -, h4⟩ := h2 _ fun _ => rfl
  let i1 : Fin N := ⟨0, by omega⟩
  let i2 : Fin N := ⟨1, by omega⟩
  let i3 : Fin N := ⟨2, by omega⟩
  obtain ⟨⟨l, hl, hl2⟩, -⟩ := h4 (Pi.single i1 1 - Pi.single i3 1) (by simp [Finset.sum_sub_distrib])
  choose k hk1 hk2 using fun i => exists_relIndex_cusp_eq_pow (A := A) hW (c i) (t i)
  have hlin : ∀ i b, l (ConjugateCuspPowerHom₂ A (c i) (t i) (Multiplicative.ofAdd ((p : ℤ_[p]) ^ k i * b))) =
      b * (Pi.single i1 1 - Pi.single i3 1 : Fin N → ℤ_[p]) i := fun i b => by
    have := isHom_apply_padicHom (continuous_scaledPadicHom (continuous_conjCuspParam (A := A) (c i) (t i)) ((p : ℤ_[p]) ^ k i))
      (fun a => (hk2 _ _).2 (Dvd.intro _ rfl)) hl b
    rwa [scaledPadicHom_apply, scaledPadicHom_apply, mul_one, ← Nat.cast_pow, padicHom_natCast, conjCuspParam_one, ← hk1, hl2, hk1, Nat.cast_pow] at this
  have l1 := (e1_conj hl.2).1
  have lpow : ∀ y ∈ W, ∀ n : ℕ, l (y ^ n) = n * l y := fun y hy n => by
    induction n with
    | zero => simpa using l1
    | succ n ih => rw [pow_succ, hl.2 _ (pow_mem hy n) _ hy, ih, Nat.cast_succ, add_mul, one_mul]
  let K : Subgroup X.F :=
    { carrier := W ∩ l ⁻¹' {a | (p : ℤ_[p]) ∣ a}
      one_mem' := ⟨W.one_mem, by simp [l1]⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        show _ ∣ l _
        rw [hl.2 a ha.1 b hb.1]; exact dvd_add ha.2 hb.2⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have := hl.2 a ha.1 _ (inv_mem ha.1)
        rw [mul_inv_cancel, l1] at this
        show _ ∣ l _
        rw [eq_neg_of_add_eq_zero_right this.symm]; exact (dvd_neg).2 ha.2⟩ }
  have hK : IsOpen (K : Set X.F) := hl.1.isOpen_inter_preimage hW (by
    have : {a : ℤ_[p] | (p : ℤ_[p]) ∣ a} = Metric.ball 0 1 := by
      ext a; simp [PadicInt.norm_lt_one_iff_dvd]
    rw [this]; exact Metric.isOpen_ball)
  haveI : Finite (X.F ⧸ K) := K.quotient_finite_of_isOpen hK
  haveI : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hKW : K.normalCore ≤ W := fun a ha => (K.normalCore_le ha).1
  refine ⟨K.normalCore, K.normalCore.isOpen_of_isClosed_of_finiteIndex
    (K.normalCore_isClosed (K.isClosed_of_isOpen hK)), inferInstance, hKW, fun g hg => ?_⟩
  have hq : ∀ i, ∃ a : ℤ_[p], ∀ n : ℕ, (ConjugateCuspPowerHom₂ A (c i) (t i) (Multiplicative.ofAdd (n * a)))⁻¹ * g ^ n ∈ K.normalCore := by
    intro i
    obtain ⟨v, hv, s, hs, e⟩ := hg (c i) (t i)
    obtain ⟨a, ha⟩ : t i * s * (t i)⁻¹ ∈ (ConjugateCuspPowerHom₂ A (c i) (t i)).range := by
      rw [range_conjCuspParam, mem_cyc_conj_iff_conj_mem]; simpa [mul_assoc] using hs
    refine ⟨a.toAdd, fun n => QuotientGroup.eq.1 ?_⟩
    rw [← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd, map_pow, ha, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
      show g = v * (t i * s * (t i)⁻¹) by rw [← mul_assoc, ← mul_assoc, ← e, mul_inv_cancel_right],
      QuotientGroup.mk_mul _ v, (QuotientGroup.eq_one_iff v).2 hv, one_mul]
  obtain ⟨a, ha⟩ := hq i1
  obtain ⟨a', ha'⟩ := hq i2
  by_cases hd : (p : ℤ_[p]) ^ (k i1 + 1) ∣ a
  · obtain ⟨b, rfl⟩ := hd
    have h5 := ha 1
    rw [pow_one, Nat.cast_one, one_mul] at h5
    refine (K.normalCore.mul_mem_cancel_left (inv_mem fun h => ?_)).1 h5
    have h6 : h * ConjugateCuspPowerHom₂ A (c i1) (t i1) (Multiplicative.ofAdd ((p : ℤ_[p]) ^ k i1 * b)) * h⁻¹ ∈ W :=
      Subgroup.Normal.conj_mem inferInstance _ ((hk2 _ _).2 (Dvd.intro _ rfl)) h
    rw [pow_succ', mul_assoc (p : ℤ_[p]), ← nsmul_eq_mul, ofAdd_nsmul, map_pow, ← conj_pow]
    exact ⟨pow_mem h6 _, by show _ ∣ l _; rw [lpow _ h6]; exact Dvd.intro _ rfl⟩
  exfalso
  have ha0 : a ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  have hv : a.valuation ≤ k i1 := by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation a ha0] at hd
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hv
  have h5 := ha (p ^ m)
  have h6 := ha' (p ^ m)
  have e1 : ((p ^ m : ℕ) : ℤ_[p]) * a = (p : ℤ_[p]) ^ k i1 * PadicInt.unitCoeff ha0 := by
    conv_lhs => rw [PadicInt.unitCoeff_spec ha0]
    rw [hm, Nat.cast_pow]; ring
  have w1 : ConjugateCuspPowerHom₂ A (c i1) (t i1) (Multiplicative.ofAdd (((p ^ m : ℕ) : ℤ_[p]) * a)) ∈ W :=
    (hk2 _ _).2 (e1 ▸ Dvd.intro _ rfl)
  have w0 : g ^ p ^ m ∈ W := (W.mul_mem_cancel_left (inv_mem w1)).1 (hKW h5)
  have w2 := (inv_mem_iff.1 ((W.mul_mem_cancel_right w0).1 (hKW h6)))
  obtain ⟨b, hb⟩ := (hk2 _ _).1 w2
  have h7 := K.normalCore_le (mul_mem h5 (inv_mem h6))
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h7
  have h8 := hl.2 _ w1 _ h7.1
  rw [mul_inv_cancel_left, hb, e1, hlin, hlin] at h8
  have h9 : (p : ℤ_[p]) ∣ (PadicInt.unitCoeff ha0 : ℤ_[p]) := by
    have h10 : (p : ℤ_[p]) ∣ _ := h7.2
    rw [hb, e1] at h10
    simp only [i1, i2, i3, Pi.sub_apply, Pi.single_apply, Fin.ext_iff] at h8
    norm_num at h8
    rw [eq_neg_of_add_eq_zero_left h8.symm]
    exact dvd_neg.2 h10
  exact PadicInt.prime_p.not_unit (isUnit_of_dvd_unit h9 (Units.isUnit _))

end
end AbsoluteGrothendieck.CrossedProductTowers.CuspStabilizers
