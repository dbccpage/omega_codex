import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

private theorem profiniteInt_induction {p : ProfiniteInt₃ → Prop} (hp : IsClosed {m | p m}) (h : ∀ n, p (zi n)) (m : ProfiniteInt₃) :
    p m :=
  Hat.dense.induction_on m hp (fun a => h (Multiplicative.toAdd a))

private def profiniteIntReductionHom (k : ℕ+) : ProfiniteInt₃ →ₜ* Multiplicative (ZMod k) :=
  Hat.lift (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod k)))

private def profiniteIntReduction (k : ℕ+) (m : ProfiniteInt₃) : ZMod k := Multiplicative.toAdd (profiniteIntReductionHom k m)

private theorem continuous_profiniteIntReduction (k : ℕ+) : Continuous (profiniteIntReduction k) :=
  continuous_toAdd.comp (profiniteIntReductionHom k).continuous

private theorem profiniteIntReduction_zi (k : ℕ+) (n : ℤ) : profiniteIntReduction k (zi n) = n := by
  unfold profiniteIntReduction profiniteIntReductionHom zi
  rw [Hat.lift_of]; rfl

private theorem profiniteIntReduction_mul (k : ℕ+) (m n : ProfiniteInt₃) : profiniteIntReduction k (m * n) = profiniteIntReduction k m + profiniteIntReduction k n := by
  simp [profiniteIntReduction]

private theorem profiniteIntReduction_inv (k : ℕ+) (m : ProfiniteInt₃) : profiniteIntReduction k m⁻¹ = - profiniteIntReduction k m := by
  simp [profiniteIntReduction]

private theorem zhatResidue_one (k : ℕ+) : profiniteIntReduction k 1 = 0 := by
  simp [profiniteIntReduction]

private theorem profiniteIntReduction_zpow (k : ℕ+) (m : ProfiniteInt₃) (n : ℤ) : profiniteIntReduction k (m ^ n) = n * profiniteIntReduction k m := by
  simp [profiniteIntReduction]

private theorem profiniteIntReduction_pow (k : ℕ+) (m : ProfiniteInt₃) (n : ℕ) : profiniteIntReduction k (m ^ n) = n * profiniteIntReduction k m := by
  simp [profiniteIntReduction]

private theorem profiniteIntReduction_zp (k : ℕ+) (m n : ProfiniteInt₃) : profiniteIntReduction k (zp m n) = profiniteIntReduction k m * profiniteIntReduction k n := by
  refine profiniteInt_induction (p := fun n => profiniteIntReduction k (zp m n) = profiniteIntReduction k m * profiniteIntReduction k n) ?_ ?_ n
  · exact isClosed_eq ((continuous_profiniteIntReduction k).comp (Hat.lift (zpowersHom ProfiniteInt₃ m)).continuous)
      (continuous_const.mul (continuous_profiniteIntReduction k))
  · intro a
    have : zp m (zi a) = m ^ a := by
      unfold zp zi
      rw [Hat.lift_of]; rfl
    rw [this, profiniteIntReduction_zpow, profiniteIntReduction_zi, mul_comm]

private theorem profiniteIntReduction_eq_zero_iff (k : ℕ+) (m : ProfiniteInt₃) : profiniteIntReduction k m = 0 ↔ ∃ n, m = n ^ (k : ℕ) := by
  constructor
  · have : profiniteIntReduction k m ≠ 0 ∨ m ∈ Set.range (fun n : ProfiniteInt₃ => n ^ (k : ℕ)) := by
      refine profiniteInt_induction (p := fun m => profiniteIntReduction k m ≠ 0 ∨ m ∈ Set.range (fun n : ProfiniteInt₃ => n ^ (k : ℕ))) ?_ ?_ m
      · exact IsClosed.union ((isClosed_discrete {x | x ≠ 0}).preimage (continuous_profiniteIntReduction k))
          (isCompact_range (continuous_pow _)).isClosed
      · intro a
        by_cases h : profiniteIntReduction k (zi a) = 0
        · right
          rw [profiniteIntReduction_zi, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
          obtain ⟨c, rfl⟩ := h
          refine ⟨zi c, ?_⟩
          simp only [zi]
          rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
        · exact Or.inl h
    intro h
    obtain ⟨n, hn⟩ := this.resolve_left (not_not.2 h)
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    rw [profiniteIntReduction_pow, ZMod.natCast_self, zero_mul]

private theorem eq_one_of_profiniteIntReduction_eq_zero (m : ProfiniteInt₃) (h : ∀ k, profiniteIntReduction k m = 0) : m = 1 := by
  by_contra hm
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := ProfiniteInt₃) (U := {m}ᶜ) isOpen_compl_singleton (Ne.symm hm)
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ := (profiniteIntReduction_eq_zero_iff ⟨N.toSubgroup.index, Nat.pos_of_ne_zero this.index_ne_zero⟩ m).1 (h _)
  have hmem : m ∈ N.toSubgroup := hn ▸ Subgroup.pow_index_mem N.toSubgroup n
  exact hN hmem rfl

private theorem eq_of_profiniteIntReduction_eq (m n : ProfiniteInt₃) (h : ∀ k, profiniteIntReduction k m = profiniteIntReduction k n) : m = n := by
  rw [← mul_inv_eq_one]
  exact eq_one_of_profiniteIntReduction_eq_zero _ fun k => by rw [profiniteIntReduction_mul, profiniteIntReduction_inv, h, add_neg_cancel]

private theorem castHom_profiniteIntReduction (k l : ℕ+) (h : (k : ℕ) ∣ l) (m : ProfiniteInt₃) :
    ZMod.castHom h (ZMod k) (profiniteIntReduction l m) = profiniteIntReduction k m := by
  refine profiniteInt_induction (p := fun m => ZMod.castHom h (ZMod k) (profiniteIntReduction l m) = profiniteIntReduction k m) ?_ ?_ m
  · exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_profiniteIntReduction l)) (continuous_profiniteIntReduction k)
  · intro a
    rw [profiniteIntReduction_zi, profiniteIntReduction_zi, map_intCast]

private theorem exists_profiniteIntReduction_eq_of_compatible (c : ∀ k : ℕ+, ZMod k)
    (hc : ∀ (k l : ℕ+) (h : (k : ℕ) ∣ l), ZMod.castHom h _ (c l) = c k) :
    ∃ m, ∀ k, profiniteIntReduction k m = c k := by
  have hcl : ∀ k, IsClosed {m | profiniteIntReduction k m = c k} := fun k =>
    isClosed_eq (continuous_profiniteIntReduction k) continuous_const
  have hle : ∀ (k l : ℕ+), (k : ℕ) ∣ l → {m | profiniteIntReduction l m = c l} ⊆ {m | profiniteIntReduction k m = c k} := by
    intro k l h m hm
    have hm' : profiniteIntReduction l m = c l := hm
    show profiniteIntReduction k m = c k
    rw [← castHom_profiniteIntReduction k l h, hm', hc]
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun k : ℕ+ => {m | profiniteIntReduction k m = c k})
    (fun k l => ⟨k * l, hle _ _ (by simp), hle _ _ (by simp)⟩)
    (fun k => by
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (c k)
      exact ⟨zi a, (profiniteIntReduction_zi k a).trans ha⟩)
    (fun k => (hcl k).isCompact) hcl
  exact ⟨m, fun k => Set.mem_iInter.1 hm k⟩

private theorem profiniteIntReduction_lp (k : ℕ+) (g m : ProfiniteInt₃) : profiniteIntReduction k (lp g m) = (2 * profiniteIntReduction k m + 1) * profiniteIntReduction k g := by
  unfold lp
  rw [profiniteIntReduction_mul, profiniteIntReduction_mul, profiniteIntReduction_zp]; ring

private theorem Un_iff_isUnit_two_mul_reduction_add_one (m : ProfiniteInt₃) : IsTwoMulAddOneUnit m ↔ ∀ k, IsUnit (2 * profiniteIntReduction k m + 1) := by
  constructor
  · rintro ⟨g, hg⟩ k
    refine isUnit_iff_exists_inv.2 ⟨profiniteIntReduction k g, ?_⟩
    rw [← profiniteIntReduction_lp, hg, profiniteIntReduction_zi, Int.cast_one]
  · intro h
    choose c hc using fun k => isUnit_iff_exists_inv.1 (h k)
    obtain ⟨g, hg⟩ := exists_profiniteIntReduction_eq_of_compatible c (by
      intro k l hkl
      have h1 := congrArg (ZMod.castHom hkl (ZMod k)) (hc l)
      rw [map_mul, map_add, map_mul, map_one, castHom_profiniteIntReduction, map_ofNat] at h1
      exact (h k).mul_left_cancel (h1.trans (hc k).symm))
    exact ⟨g, eq_of_profiniteIntReduction_eq _ _ fun k => by rw [profiniteIntReduction_lp, hg, hc, profiniteIntReduction_zi, Int.cast_one]⟩

theorem profiniteIntegerProduct_holds : ProfiniteIntegerProduct := by
  refine ⟨fun m n => eq_of_profiniteIntReduction_eq _ _ fun k => by rw [profiniteIntReduction_mul, profiniteIntReduction_mul, add_comm],
    fun m n => eq_of_profiniteIntReduction_eq _ _ fun k => by rw [profiniteIntReduction_zp, profiniteIntReduction_zp, mul_comm],
    fun m => eq_of_profiniteIntReduction_eq _ _ fun k => by rw [profiniteIntReduction_zp, profiniteIntReduction_zi, Int.cast_one, one_mul], ?_, ?_, ?_,
    profiniteIntReduction, fun k => (IsLocallyConstant.iff_continuous _).2 (continuous_profiniteIntReduction k), profiniteIntReduction_zi,
    fun k m n => ⟨profiniteIntReduction_mul k m n, profiniteIntReduction_zp k m n⟩, eq_of_profiniteIntReduction_eq, profiniteIntReduction_eq_zero_iff, Un_iff_isUnit_two_mul_reduction_add_one, exists_profiniteIntReduction_eq_of_compatible⟩
  · intro a b hab
    have h := congrArg (profiniteIntReduction (b - a).natAbs.succPNat) hab
    rw [profiniteIntReduction_zi, profiniteIntReduction_zi, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have h2 : (b - a).natAbs + 1 ∣ (b - a).natAbs := Int.natCast_dvd.1 h
    have := Nat.eq_zero_of_dvd_of_lt h2 (Nat.lt_succ_self _)
    omega
  · intro m k hk hm
    refine eq_one_of_profiniteIntReduction_eq_zero m fun l => ?_
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (profiniteIntReduction (⟨k, hk⟩ * l) m)
    have h := profiniteIntReduction_pow (⟨k, hk⟩ * l) m k
    rw [hm, zhatResidue_one, ← ha, ← Int.cast_natCast, ← Int.cast_mul, eq_comm,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h' : (k : ℤ) * ((l : ℕ) : ℤ) ∣ k * a := by
      rw [← Nat.cast_mul]; exact h
    have h3 := (mul_dvd_mul_iff_left (by exact_mod_cast hk.ne')).1 h'
    rw [← castHom_profiniteIntReduction l (⟨k, hk⟩ * l) (Dvd.intro_left k rfl), ← ha, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h3
  · intro m k n hk hm
    have h := (profiniteIntReduction_eq_zero_iff ⟨k, hk⟩ (zi n)).2 ⟨m, hm.symm⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n k).1 ((profiniteIntReduction_zi ⟨k, hk⟩ n).symm.trans h)

end P1
end PadicSections.GrothendieckTeichmullerTheory
