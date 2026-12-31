import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement

open Filter Topology MonoidAlgebra

namespace AbsoluteGrothendieck

instance fact_five_prime : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev algClosureZModFive : Type := AlgebraicClosure (ZMod 5)

lemma algClosureZModFive_five_eq_zero : (5 : algClosureZModFive) = 0 := by exact_mod_cast CharP.cast_eq_zero algClosureZModFive 5
lemma algClosureZModFive_two_ne_zero : (2 : algClosureZModFive) ≠ 0 := by
  intro h
  exact absurd ((CharP.cast_eq_zero_iff algClosureZModFive 5 2).1 (by exact_mod_cast h)) (by norm_num)
lemma algClosureZModFive_neg_one_ne_one : (-1 : algClosureZModFive) ≠ 1 := by
  intro h
  apply algClosureZModFive_two_ne_zero
  linear_combination -h

def twoPowerTorsionUnits : Subgroup algClosureZModFiveˣ where
  carrier := {g | ∃ n : ℕ, g ^ (2 ^ n) = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨l, hl⟩
    exact ⟨n + l, by rw [mul_pow, pow_add, pow_mul, hn, one_pow, one_mul,
      mul_comm (2 ^ n) (2 ^ l), pow_mul, hl, one_pow]⟩
  inv_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

noncomputable def twoPowerTorsionVal : twoPowerTorsionUnits →* algClosureZModFive := (Units.coeHom algClosureZModFive).comp twoPowerTorsionUnits.subtype
lemma twoPowerTorsionVal_inj : Function.Injective twoPowerTorsionVal := fun _ _ h => Subtype.ext (Units.ext h)
lemma twoPowerTorsionVal_ne (g : twoPowerTorsionUnits) : twoPowerTorsionVal g ≠ 0 := Units.ne_zero _

noncomputable def compatibleSqrtTwo : ℕ → algClosureZModFive
  | 0 => 2
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (compatibleSqrtTwo n) (by norm_num : 0 < 2))
lemma compatibleSqrtTwo_sq (n : ℕ) : compatibleSqrtTwo (n + 1) ^ 2 = compatibleSqrtTwo n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (compatibleSqrtTwo n) (by norm_num : 0 < 2))

noncomputable def compatibleTwoPowerRoot : ℕ → algClosureZModFive
  | 0 => 1
  | 1 => -1
  | n + 2 => compatibleSqrtTwo n
lemma compatibleTwoPowerRoot_sq : ∀ n, compatibleTwoPowerRoot (n + 1) ^ 2 = compatibleTwoPowerRoot n
  | 0 => by simp [compatibleTwoPowerRoot]
  | 1 => by
      show (2 : algClosureZModFive) ^ 2 = -1
      linear_combination algClosureZModFive_five_eq_zero
  | n + 2 => compatibleSqrtTwo_sq n
lemma compatibleTwoPowerRoot_pow : ∀ n, compatibleTwoPowerRoot n ^ (2 ^ n) = 1
  | 0 => by simp [compatibleTwoPowerRoot]
  | n + 1 => by rw [pow_succ', pow_mul, compatibleTwoPowerRoot_sq, compatibleTwoPowerRoot_pow n]
lemma compatibleTwoPowerRoot_pow_two_pow (b : ℕ) : ∀ a, compatibleTwoPowerRoot (b + a) ^ (2 ^ a) = compatibleTwoPowerRoot b
  | 0 => by simp
  | a + 1 => by
      rw [pow_succ', pow_mul, ← add_assoc, compatibleTwoPowerRoot_sq, compatibleTwoPowerRoot_pow_two_pow b a]
lemma compatibleTwoPowerRoot_ne (n : ℕ) : compatibleTwoPowerRoot n ≠ 0 := fun h => by
  simpa [h] using compatibleTwoPowerRoot_pow n
lemma isPrimitiveRoot_compatibleTwoPowerRoot : ∀ n, IsPrimitiveRoot (compatibleTwoPowerRoot n) (2 ^ n)
  | 0 => by simp [compatibleTwoPowerRoot]
  | n + 1 => by
      have hnot : ¬ compatibleTwoPowerRoot (n + 1) ^ 2 ^ n = 1 := by
        rw [add_comm, compatibleTwoPowerRoot_pow_two_pow]
        exact algClosureZModFive_neg_one_ne_one
      have h := orderOf_eq_prime_pow hnot (compatibleTwoPowerRoot_pow (n + 1))
      rw [← h]
      exact IsPrimitiveRoot.orderOf _

noncomputable def compatibleTwoPowerRootUnit (n : ℕ) : twoPowerTorsionUnits :=
  ⟨Units.mk0 (compatibleTwoPowerRoot n) (compatibleTwoPowerRoot_ne n), n,
    Units.ext (by simp [compatibleTwoPowerRoot_pow])⟩
@[simp] lemma twoPowerTorsionVal_lamG (n : ℕ) : twoPowerTorsionVal (compatibleTwoPowerRootUnit n) = compatibleTwoPowerRoot n := rfl
lemma compatibleTwoPowerRootUnit_sq (n : ℕ) : compatibleTwoPowerRootUnit (n + 1) ^ 2 = compatibleTwoPowerRootUnit n :=
  twoPowerTorsionVal_inj (by simp [compatibleTwoPowerRoot_sq])
lemma compatibleTwoPowerRootUnit_pow (n : ℕ) : compatibleTwoPowerRootUnit n ^ (2 ^ n) = 1 :=
  twoPowerTorsionVal_inj (by simp [compatibleTwoPowerRoot_pow])
lemma compatibleTwoPowerRootUnit_four (j : ℕ) : compatibleTwoPowerRootUnit (2 + j) ^ 4 = compatibleTwoPowerRootUnit j :=
  twoPowerTorsionVal_inj (by
    have := compatibleTwoPowerRoot_pow_two_pow j 2
    rw [add_comm] at this
    simpa using this)

noncomputable def twoPowerTorsionOfIndex (t : tateIndex 2) : twoPowerTorsionUnits := compatibleTwoPowerRootUnit t.1 ^ (t.2.1 : ℕ)
lemma prim_idx (t : tateIndex 2) :
    IsPrimitiveRoot (compatibleTwoPowerRoot t.1 ^ (t.2.1 : ℕ)) (2 ^ t.1) := by
  obtain ⟨j, k, hk, hd⟩ := t
  cases j with
  | zero =>
    obtain rfl : k = 0 := by simpa using hk
    simp [compatibleTwoPowerRoot]
  | succ j =>
    have h2 : ¬ 2 ∣ k := hd (Nat.succ_pos j)
    have hc : Nat.Coprime k 2 :=
      Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
    exact (isPrimitiveRoot_compatibleTwoPowerRoot (j + 1)).pow_of_coprime k (Nat.Coprime.pow_right _ hc)
lemma twoPowerTorsionOfIndex_inj : Function.Injective twoPowerTorsionOfIndex := by
  intro t t' h
  have hv : compatibleTwoPowerRoot t.1 ^ (t.2.1 : ℕ) = compatibleTwoPowerRoot t'.1 ^ (t'.2.1 : ℕ) := by
    have := congrArg twoPowerTorsionVal h
    simpa [twoPowerTorsionOfIndex] using this
  have hj : t.1 = t'.1 := by
    have h1 : IsPrimitiveRoot (compatibleTwoPowerRoot t.1 ^ (t.2.1 : ℕ)) (2 ^ t'.1) := by
      rw [hv]; exact prim_idx t'
    exact Nat.pow_right_injective le_rfl ((prim_idx t).unique h1)
  obtain ⟨j, k, hk, hd⟩ := t
  obtain ⟨j', k', hk', hd'⟩ := t'
  simp only at hj
  subst hj
  have : k = k' := (isPrimitiveRoot_compatibleTwoPowerRoot j).pow_inj hk hk' hv
  subst this
  rfl
lemma twoPowerTorsionOfIndex_surj : Function.Surjective twoPowerTorsionOfIndex := by
  intro g
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (g : algClosureZModFiveˣ) ^ (2 ^ n) = 1 := g.2
  have hK : twoPowerTorsionVal g ^ (2 ^ n) = 1 := by
    show ((g : algClosureZModFiveˣ) : algClosureZModFive) ^ (2 ^ n) = 1
    rw [← Units.val_pow_eq_pow_val, hn, Units.val_one]
  obtain ⟨i, hi, hgi⟩ := (isPrimitiveRoot_compatibleTwoPowerRoot n).eq_pow_of_pow_eq_one hK
  suffices h : ∃ t : tateIndex 2, compatibleTwoPowerRoot t.1 ^ (t.2.1 : ℕ) = twoPowerTorsionVal g by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, twoPowerTorsionVal_inj (by simpa [twoPowerTorsionOfIndex] using ht)⟩
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    exact ⟨tateIndexZero 2, by simpa [tateIndexZero] using hgi⟩
  · obtain ⟨a, k, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
    have hk0 : 0 < k := hodd.pos
    have ha : a < n := by
      by_contra hc
      push Not at hc
      have h1 : 2 ^ n ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hc
      have h2 : 2 ^ a ≤ 2 ^ a * k := Nat.le_mul_of_pos_right _ hk0
      omega
    have hkl : k < 2 ^ (n - a) := by
      have h1 : 2 ^ n = 2 ^ a * 2 ^ (n - a) := by
        rw [← pow_add]; congr 1; omega
      rw [h1] at hi
      exact Nat.lt_of_mul_lt_mul_left hi
    refine ⟨⟨n - a, k, hkl, fun _ => ?_⟩, ?_⟩
    · rw [Nat.two_dvd_ne_zero]; exact Nat.odd_iff.1 hodd
    · show compatibleTwoPowerRoot (n - a) ^ k = twoPowerTorsionVal g
      rw [← hgi, pow_mul, ← compatibleTwoPowerRoot_pow_two_pow (n - a) a, Nat.sub_add_cancel ha.le]

noncomputable def indexEquivTwoPowerTorsion : tateIndex 2 ≃ twoPowerTorsionUnits :=
  Equiv.ofBijective twoPowerTorsionOfIndex ⟨twoPowerTorsionOfIndex_inj, twoPowerTorsionOfIndex_surj⟩

abbrev twoPowerTorsionAlgebra : Type := MonoidAlgebra algClosureZModFive twoPowerTorsionUnits
lemma algebraMap_twoPowerTorsionAlgebra_eq_single (c : algClosureZModFive) : algebraMap algClosureZModFive twoPowerTorsionAlgebra c = single 1 c := rfl

noncomputable def torsionAlgebraZeta (n : ℕ) : twoPowerTorsionAlgebraˣ where
  val := single (compatibleTwoPowerRootUnit n ^ 4) (compatibleTwoPowerRoot n)
  inv := single (compatibleTwoPowerRootUnit n ^ 4)⁻¹ (compatibleTwoPowerRoot n)⁻¹
  val_inv := by
    rw [single_mul_single, mul_inv_cancel, mul_inv_cancel₀ (compatibleTwoPowerRoot_ne n), one_def]
  inv_val := by
    rw [single_mul_single, inv_mul_cancel, inv_mul_cancel₀ (compatibleTwoPowerRoot_ne n), one_def]
lemma torsionAlgebraZeta_val (n : ℕ) :
    ((torsionAlgebraZeta n : twoPowerTorsionAlgebraˣ) : twoPowerTorsionAlgebra) = single (compatibleTwoPowerRootUnit n ^ 4) (compatibleTwoPowerRoot n) := rfl
lemma tate_index_unit_eq_single (t : tateIndex 2) :
    tateIndexUnit 2 2 torsionAlgebraZeta t = single (twoPowerTorsionOfIndex t) (compatibleTwoPowerRoot (2 + t.1) ^ (t.2.1 : ℕ)) := by
  unfold tateIndexUnit twoPowerTorsionOfIndex
  rw [torsionAlgebraZeta_val, single_pow, compatibleTwoPowerRootUnit_four]
lemma tateIndexUnit_mul_algebraMap_eq_single (t : tateIndex 2) (c : algClosureZModFive) :
    tateIndexUnit 2 2 torsionAlgebraZeta t * algebraMap algClosureZModFive twoPowerTorsionAlgebra c =
      single (twoPowerTorsionOfIndex t) (compatibleTwoPowerRoot (2 + t.1) ^ (t.2.1 : ℕ) * c) := by
  rw [tate_index_unit_eq_single, algebraMap_twoPowerTorsionAlgebra_eq_single, single_mul_single, mul_one]

noncomputable def twistedFifthPowerHom : twoPowerTorsionUnits →* twoPowerTorsionAlgebra where
  toFun g := single (g ^ 5) (twoPowerTorsionVal g)
  map_one' := by rw [one_pow, map_one, one_def]
  map_mul' g h := by rw [single_mul_single, mul_pow, map_mul]

noncomputable def frobeniusInvCharFive : algClosureZModFive ≃+* algClosureZModFive := (frobeniusEquiv algClosureZModFive 5).symm

noncomputable def twoPowerTorsionFifthRoot : twoPowerTorsionUnits →* twoPowerTorsionUnits :=
  ((Units.map (frobeniusInvCharFive : algClosureZModFive →* algClosureZModFive)).comp twoPowerTorsionUnits.subtype).codRestrict twoPowerTorsionUnits
    (fun g => by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (g : algClosureZModFiveˣ) ^ (2 ^ n) = 1 := g.2
      refine ⟨n, ?_⟩
      show (Units.map (frobeniusInvCharFive : algClosureZModFive →* algClosureZModFive) (g : algClosureZModFiveˣ)) ^ (2 ^ n) = 1
      rw [← map_pow, hn, map_one])
lemma twoPowerTorsionVal_psi (g : twoPowerTorsionUnits) : twoPowerTorsionVal (twoPowerTorsionFifthRoot g) = frobeniusInvCharFive (twoPowerTorsionVal g) := rfl
lemma twoPowerTorsionFifthRoot_pow (g : twoPowerTorsionUnits) : twoPowerTorsionFifthRoot g ^ 5 = g :=
  twoPowerTorsionVal_inj (by rw [map_pow, twoPowerTorsionVal_psi]; exact frobeniusEquiv_symm_pow_p algClosureZModFive 5 _)
lemma twoPowerTorsionFifthRoot_of_pow (g : twoPowerTorsionUnits) : twoPowerTorsionFifthRoot (g ^ 5) = g :=
  twoPowerTorsionVal_inj (by rw [twoPowerTorsionVal_psi, map_pow]; exact frobeniusEquiv_symm_pow algClosureZModFive 5 _)

noncomputable def twistedFifthRootHom : twoPowerTorsionUnits →* twoPowerTorsionAlgebra where
  toFun g := single (twoPowerTorsionFifthRoot g) (twoPowerTorsionVal (twoPowerTorsionFifthRoot g))⁻¹
  map_one' := by rw [map_one, map_one, inv_one, one_def]
  map_mul' g h := by rw [single_mul_single, map_mul, map_mul, mul_inv]

noncomputable def twistedFifthPowerAlgHom : twoPowerTorsionAlgebra →ₐ[algClosureZModFive] twoPowerTorsionAlgebra :=
  MonoidAlgebra.lift algClosureZModFive twoPowerTorsionAlgebra twoPowerTorsionUnits twistedFifthPowerHom

noncomputable def twistedFifthRootAlgHom : twoPowerTorsionAlgebra →ₐ[algClosureZModFive] twoPowerTorsionAlgebra :=
  MonoidAlgebra.lift algClosureZModFive twoPowerTorsionAlgebra twoPowerTorsionUnits twistedFifthRootHom
lemma twistedFifthPowerAlgHom_single (g : twoPowerTorsionUnits) (c : algClosureZModFive) :
    twistedFifthPowerAlgHom (single g c) = single (g ^ 5) (c * twoPowerTorsionVal g) := by
  rw [twistedFifthPowerAlgHom, lift_single]
  show c • single (g ^ 5) (twoPowerTorsionVal g) = _
  rw [smul_single']
lemma twistedFifthRootAlgHom_single (g : twoPowerTorsionUnits) (c : algClosureZModFive) :
    twistedFifthRootAlgHom (single g c) = single (twoPowerTorsionFifthRoot g) (c * (twoPowerTorsionVal (twoPowerTorsionFifthRoot g))⁻¹) := by
  rw [twistedFifthRootAlgHom, lift_single]
  show c • single (twoPowerTorsionFifthRoot g) (twoPowerTorsionVal (twoPowerTorsionFifthRoot g))⁻¹ = _
  rw [smul_single']
lemma twistedFifthPower_comp_twistedFifthRoot : twistedFifthPowerAlgHom.comp twistedFifthRootAlgHom = AlgHom.id algClosureZModFive twoPowerTorsionAlgebra := by
  apply algHom_ext
  · intro g
    rw [AlgHom.comp_apply, twistedFifthRootAlgHom_single, twistedFifthPowerAlgHom_single, twoPowerTorsionFifthRoot_pow, AlgHom.id_apply,
      one_mul, inv_mul_cancel₀ (twoPowerTorsionVal_ne _)]
  · exact Subsingleton.elim _ _
lemma twistedFifthRoot_comp_twistedFifthPower : twistedFifthRootAlgHom.comp twistedFifthPowerAlgHom = AlgHom.id algClosureZModFive twoPowerTorsionAlgebra := by
  apply algHom_ext
  · intro g
    rw [AlgHom.comp_apply, twistedFifthPowerAlgHom_single, twistedFifthRootAlgHom_single, twoPowerTorsionFifthRoot_of_pow, AlgHom.id_apply,
      one_mul, mul_inv_cancel₀ (twoPowerTorsionVal_ne _)]
  · exact Subsingleton.elim _ _

noncomputable def twistedFifthPowerRingEquiv : twoPowerTorsionAlgebra ≃+* twoPowerTorsionAlgebra :=
  (AlgEquiv.ofAlgHom twistedFifthPowerAlgHom twistedFifthRootAlgHom twistedFifthPower_comp_twistedFifthRoot twistedFifthRoot_comp_twistedFifthPower).toRingEquiv
lemma twistedFifthPowerRingEquiv_apply (x : twoPowerTorsionAlgebra) : twistedFifthPowerRingEquiv x = twistedFifthPowerAlgHom x := rfl
lemma twistedFifthPowerRingEquiv_am (c : algClosureZModFive) :
    twistedFifthPowerRingEquiv (algebraMap algClosureZModFive twoPowerTorsionAlgebra c) = algebraMap algClosureZModFive twoPowerTorsionAlgebra c :=
  twistedFifthPowerAlgHom.commutes c

noncomputable def torsionAlgebraScalars : Subring twoPowerTorsionAlgebra := (algebraMap algClosureZModFive twoPowerTorsionAlgebra).range

open Classical in
noncomputable abbrev torsionAlgebraTrivialNorm : NormedCommRing twoPowerTorsionAlgebra :=
  { RingNorm.toNormedRing (1 : RingNorm twoPowerTorsionAlgebra) with mul_comm := mul_comm }

attribute [local instance] torsionAlgebraTrivialNorm

open Classical in
lemma twoPowerTorsionAlgebra_norm_def (x : twoPowerTorsionAlgebra) : ‖x‖ = (1 : RingNorm twoPowerTorsionAlgebra) x := rfl
lemma twoPowerTorsionAlgebra_norm_eq_one_of_ne_zero {x : twoPowerTorsionAlgebra} (h : x ≠ 0) : ‖x‖ = 1 := by
  classical
  rw [twoPowerTorsionAlgebra_norm_def, RingNorm.apply_one, if_neg h]
lemma twoPowerTorsionAlgebra_norm_le_one (x : twoPowerTorsionAlgebra) : ‖x‖ ≤ 1 := by
  by_cases h : x = 0
  · rw [h, norm_zero]; exact zero_le_one
  · rw [twoPowerTorsionAlgebra_norm_eq_one_of_ne_zero h]

instance discreteUniformityTwoPowerTorsionAlgebra : DiscreteUniformity twoPowerTorsionAlgebra :=
  ⟨Metric.uniformSpace_eq_bot.2 ⟨1, one_pos, fun x y h => by
    show 1 ≤ dist x y
    rw [dist_eq_norm, twoPowerTorsionAlgebra_norm_eq_one_of_ne_zero (sub_ne_zero.2 h)]⟩⟩

instance isUltrametricDist_twoPowerTorsionAlgebra : IsUltrametricDist twoPowerTorsionAlgebra :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    by_cases hx : x = 0
    · rw [hx, zero_add]; exact le_max_right _ _
    · rw [twoPowerTorsionAlgebra_norm_eq_one_of_ne_zero hx]; exact le_max_of_le_left (twoPowerTorsionAlgebra_norm_le_one _)
lemma twoPowerTorsionAlgebra_exists_sum_eq_of_hasSum {ι : Type} {f : ι → twoPowerTorsionAlgebra} {x : twoPowerTorsionAlgebra} (h : HasSum f x) :
    ∃ s : Finset ι, (∀ i ∉ s, f i = 0) ∧ ∑ i ∈ s, f i = x := by
  have h0 := h.summable.tendsto_cofinite_zero
  rw [nhds_discrete, tendsto_pure] at h0
  have hfin : {i | ¬ f i = 0}.Finite := Filter.eventually_cofinite.1 h0
  have hout : ∀ i ∉ hfin.toFinset, f i = 0 := fun i hi =>
    by_contra fun hne => hi (hfin.mem_toFinset.2 hne)
  exact ⟨hfin.toFinset, hout, (hasSum_sum_of_ne_finset_zero hout).unique h⟩
lemma compatibleTwoPowerRootUnit_one_four : compatibleTwoPowerRootUnit 1 ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 ^ 1 * 2 from rfl, pow_mul, compatibleTwoPowerRootUnit_pow, one_pow]
lemma compatibleTwoPowerRootUnit_two_four : compatibleTwoPowerRootUnit 2 ^ 4 = 1 := compatibleTwoPowerRootUnit_pow 2
lemma torsionAlgebraZeta_one : torsionAlgebraZeta 1 = -1 := by
  apply Units.ext
  rw [torsionAlgebraZeta_val, Units.val_neg, Units.val_one, one_def, ← single_neg, compatibleTwoPowerRootUnit_one_four]
  rfl
lemma five_S : (5 : twoPowerTorsionAlgebra) = 0 := by
  rw [← map_ofNat (algebraMap algClosureZModFive twoPowerTorsionAlgebra) 5, algClosureZModFive_five_eq_zero, map_zero]

theorem tateDecompositionSatisfiable_holds : tateDecompositionSatisfiable := by
  refine ⟨2, ⟨Nat.prime_two⟩, 2, 1, twoPowerTorsionAlgebra, torsionAlgebraTrivialNorm, isUltrametricDist_twoPowerTorsionAlgebra, inferInstance, torsionAlgebraScalars,
    torsionAlgebraZeta, twistedFifthPowerRingEquiv, 1, 0, 1, ?_, ?_⟩
  · refine ⟨le_rfl, by norm_num, ?_, fun n => ⟨twoPowerTorsionAlgebra_norm_le_one _, twoPowerTorsionAlgebra_norm_le_one _⟩, ?_, ?_,
      isClosed_discrete _, ?_, ?_, ?_, ?_, ?_, one_pos, le_rfl, one_pos, ?_, ?_⟩
    · intro n
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, torsionAlgebraZeta_val, torsionAlgebraZeta_val, single_pow, ← pow_mul,
        mul_comm 4 2, pow_mul, compatibleTwoPowerRootUnit_sq, compatibleTwoPowerRoot_sq]
    · refine RingHom.mem_range.2 ⟨2, ?_⟩
      rw [algebraMap_twoPowerTorsionAlgebra_eq_single, torsionAlgebraZeta_val, compatibleTwoPowerRootUnit_two_four]
      rfl
    · refine RingHom.mem_range.2 ⟨2⁻¹, ?_⟩
      rw [algebraMap_twoPowerTorsionAlgebra_eq_single]
      show single 1 _ = single (compatibleTwoPowerRootUnit 2 ^ 4)⁻¹ (compatibleTwoPowerRoot 2)⁻¹
      rw [compatibleTwoPowerRootUnit_two_four, inv_one]
      rfl
    · intro x
      refine ⟨fun t => algebraMap algClosureZModFive twoPowerTorsionAlgebra
          (x.coeff (twoPowerTorsionOfIndex t) * (compatibleTwoPowerRoot (2 + t.1) ^ (t.2.1 : ℕ))⁻¹),
        fun t => RingHom.mem_range.2 ⟨_, rfl⟩, ?_, ?_⟩
      · have h : HasSum (fun g => (single g (x.coeff g) : twoPowerTorsionAlgebra))
            (∑ g ∈ x.coeff.support, (single g (x.coeff g) : twoPowerTorsionAlgebra)) :=
          hasSum_sum_of_ne_finset_zero (fun g hg => by
            show single g (x.coeff g) = 0
            rw [Finsupp.notMem_support_iff.1 hg, single_zero])
        have hx : ∑ g ∈ x.coeff.support, (single g (x.coeff g) : twoPowerTorsionAlgebra) = x :=
          sum_coeff_single x
        rw [hx] at h
        refine (indexEquivTwoPowerTorsion.hasSum_iff.2 h).congr_fun (fun t => ?_)
        dsimp only
        rw [tateIndexUnit_mul_algebraMap_eq_single, mul_comm (x.coeff _),
          mul_inv_cancel_left₀ (pow_ne_zero _ (compatibleTwoPowerRoot_ne _))]
        rfl
      · intro t
        by_cases hx : x = 0
        · subst hx; simp
        · rw [twoPowerTorsionAlgebra_norm_eq_one_of_ne_zero hx, mul_one]; exact twoPowerTorsionAlgebra_norm_le_one _
    · intro a ha hs t0
      have ha' : ∀ t, ∃ c, algebraMap algClosureZModFive twoPowerTorsionAlgebra c = a t := fun t =>
        RingHom.mem_range.1 (ha t)
      choose c hc using ha'
      have hterm : ∀ t, tateIndexUnit 2 2 torsionAlgebraZeta t * a t =
          single (twoPowerTorsionOfIndex t) (compatibleTwoPowerRoot (2 + t.1) ^ (t.2.1 : ℕ) * c t) := fun t => by
        rw [← hc t, tateIndexUnit_mul_algebraMap_eq_single]
      obtain ⟨s, hs0, hsum⟩ := twoPowerTorsionAlgebra_exists_sum_eq_of_hasSum hs
      have hw : c t0 = 0 := by
        by_cases ht0 : t0 ∈ s
        · have h1 := congrArg (fun z : twoPowerTorsionAlgebra => z.coeff (twoPowerTorsionOfIndex t0)) hsum
          classical
          simp only [hterm, coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
            twoPowerTorsionOfIndex_inj.eq_iff, Finset.sum_ite_eq', ht0, if_true, coeff_zero,
            Finsupp.coe_zero, Pi.zero_apply] at h1
          exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (compatibleTwoPowerRoot_ne _))
        · have h1 := hs0 t0 ht0
          rw [hterm, single_eq_zero] at h1
          exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (compatibleTwoPowerRoot_ne _))
      rw [← hc t0, hw, map_zero]
    · intro x
      by_cases hx : x = 0
      · rw [hx, map_zero]
      · rw [twoPowerTorsionAlgebra_norm_eq_one_of_ne_zero hx,
          twoPowerTorsionAlgebra_norm_eq_one_of_ne_zero ((map_ne_zero_iff _ twistedFifthPowerRingEquiv.injective).2 hx)]
    · rintro a ⟨c, rfl⟩
      exact RingHom.mem_range.2 ⟨c, (twistedFifthPowerRingEquiv_am c).symm⟩
    · intro n
      have h5 : (1 + ((2 : ℕ) : ℤ) ^ 2 * 1) = ((5 : ℕ) : ℤ) := by norm_num
      rw [h5, zpow_natCast, Units.val_pow_eq_pow_val, torsionAlgebraZeta_val, single_pow,
        twistedFifthPowerRingEquiv_apply, twistedFifthPowerAlgHom_single, map_pow, twoPowerTorsionVal_lamG]
      congr 1
      ring
    · intro v hv
      have hodd : Odd v := Int.not_even_iff_odd.1 (by rw [even_iff_two_dvd]; exact_mod_cast hv)
      refine ⟨2, RingHom.mem_range.2 ⟨2, map_ofNat _ 2⟩, ?_, ?_⟩
      · rw [torsionAlgebraZeta_one, hodd.neg_one_zpow, Units.val_neg, Units.val_one]
        linear_combination (-1 : twoPowerTorsionAlgebra) * five_S
      · rw [inv_one]; exact twoPowerTorsionAlgebra_norm_le_one _
    · rintro j a ⟨c, rfl⟩
      rw [Function.iterate_fixed (twistedFifthPowerRingEquiv_am c), sub_self, norm_zero, zero_mul]
  · classical
    let t1 : tateIndex 2 := ⟨1, 1, by norm_num, fun _ => by norm_num⟩
    refine ⟨tateIndexUnit 2 2 torsionAlgebraZeta t1,
      ⟨fun t => if t = t1 then 1 else 0, fun t => ?_, ?_, ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      exacts [torsionAlgebraScalars.one_mem, torsionAlgebraScalars.zero_mem]
    · refine (hasSum_ite_eq t1 (tateIndexUnit 2 2 torsionAlgebraZeta t1)).congr_fun (fun t => ?_)
      dsimp only
      by_cases h : t = t1
      · rw [if_pos h, if_pos h, h, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    · dsimp only
      rw [if_neg]
      intro h
      exact absurd (congrArg Sigma.fst h) zero_ne_one
    · rw [tate_index_unit_eq_single]
      exact mt single_eq_zero.1 (pow_ne_zero _ (compatibleTwoPowerRoot_ne _))

end AbsoluteGrothendieck
