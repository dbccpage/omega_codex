import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.NormCharacterOnUnits
open LocalCorrespondence

variable {y : LocalCorrespondence.LF}

theorem q1 (y : LocalCorrespondence.LF) : (1:ℝ) < (y.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ y.v

theorem lt_one_le {a : y.K} (h : ‖a‖ < 1) : ‖a‖ ≤ (y.q : ℝ)⁻¹ := (SymplecticTransfer.norm_lt_one_iff a).1 h

theorem unif_norm {ϖ : y.Kˣ} (h : RamanujanSelberg.Unif y.v ϖ) : ‖(ϖ : y.K)‖ = (y.q : ℝ)⁻¹ := by
  have := SymplecticTransfer.norm_of_val y.v h
  rw [zpow_neg_one] at this
  exact this

def res (a : y.K) : IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F) :=
  if h : ‖a‖ ≤ 1 then IsLocalRing.residue _ ⟨a, (SymplecticTransfer.mem_int_iff a).2 h⟩ else 0

theorem res_eq_zero {a : y.K} (h : ‖a‖ ≤ 1) : res a = 0 ↔ ‖a‖ < 1 := by
  rw [res, dif_pos h, AutomorphyLiftingStatement.nonunit_iff]
  exact Valued.toNormedField.norm_lt_one_iff.symm

theorem res_coe (r : y.v.adicCompletionIntegers y.F) :
    res (r : y.K) = IsLocalRing.residue _ r := by
  rw [res, dif_pos ((SymplecticTransfer.mem_int_iff _).1 r.2)]

theorem res_add {a b : y.K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : res (a + b) = res a + res b := by
  rw [res, res, res, dif_pos ha, dif_pos hb, dif_pos (SymplecticTransfer.norm_add_le_of_le_local ha hb), ← map_add]
  rfl

theorem res_mul {a b : y.K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : res (a * b) = res a * res b := by
  have h : ‖a * b‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  rw [res, res, res, dif_pos ha, dif_pos hb, dif_pos h, ← map_mul]
  rfl

theorem res_one : res (1 : y.K) = 1 := by
  rw [res, dif_pos (le_of_eq norm_one)]
  exact map_one _

theorem res_sum {ι : Type*} (s : Finset ι) (g : ι → y.K) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    res (∑ i ∈ s, g i) = ∑ i ∈ s, res (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (res_eq_zero (y := y) (a := 0) (by simp)).2 (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, res_add (hg i (by simp))
      (SymplecticTransfer.norm_sum_le_of_le_local s g zero_le_one fun j hj => hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

theorem res_eq_iff {a b : y.K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : res a = res b ↔ ‖a - b‖ < 1 := by
  have hs := SymplecticTransfer.norm_sub_le_of_le_local ha hb
  rw [← res_eq_zero hs]
  have h := res_add hs hb
  rw [sub_add_cancel] at h
  rw [h]
  constructor
  · intro h'; simpa using h'
  · intro h'; simp [h']

theorem res_surj (r : IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F)) :
    ∃ a : y.K, ‖a‖ ≤ 1 ∧ res a = r := by
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨c, (SymplecticTransfer.mem_int_iff _).1 c.2, res_coe c⟩

theorem res_finite (y : LocalCorrespondence.LF) : Finite (IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F)) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res]; exact fun h => y.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

theorem res_pow {a : y.K} (ha : ‖a‖ ≤ 1) (k : ℕ) : res (a ^ k) = res a ^ k := by
  induction k with
  | zero => simpa using res_one
  | succ k ih =>
    rw [pow_succ, pow_succ, res_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha) ha, ih]

theorem res_pow_q {a : y.K} (ha : ‖a‖ ≤ 1) : ‖a ^ y.q - a‖ < 1 := by
  haveI := res_finite y
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F))
  have hq : ‖a ^ y.q‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
  rw [← res_eq_iff hq ha, res_pow ha]
  have := FiniteField.pow_card (res a)
  rwa [← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res] at this

theorem contr {u v : y.K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : ‖u - v‖ < 1) :
    ‖u ^ y.q - v ^ y.q‖ ≤ (y.q : ℝ)⁻¹ * ‖u - v‖ := by
  haveI := res_finite y
  letI := Fintype.ofFinite (IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F))
  rw [← geom_sum₂_mul, norm_mul]
  have hu' : ∀ k, ‖u ^ k‖ ≤ 1 := fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have hv' : ∀ k, ‖v ^ k‖ ≤ 1 := fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv
  have hi : ∀ i ∈ Finset.range y.q, ‖u ^ i * v ^ (y.q - 1 - i)‖ ≤ 1 := fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (hu' _) (norm_nonneg _) (hv' _)
  refine mul_le_mul_of_nonneg_right (lt_one_le ?_) (norm_nonneg _)
  rw [← res_eq_zero (SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one hi), res_sum _ _ hi]
  simp only [res_mul (hu' _) (hv' _), res_pow hu, res_pow hv, (res_eq_iff hu hv).2 h]
  rw [geom_sum₂_self]
  have hc : (y.q : IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F)) = 0 := by
    have := Nat.cast_card_eq_zero (IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F))
    rwa [← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res] at this
  rw [hc, zero_mul]

theorem fix_le {z : y.K} (hz : z ^ y.q = z) : ‖z‖ ≤ 1 := by
  by_contra hlt
  have h1 : ‖z‖ < ‖z‖ ^ y.q := by
    conv_lhs => rw [← pow_one ‖z‖]
    exact pow_lt_pow_right₀ (not_le.1 hlt) (by exact_mod_cast q1 y)
  rw [← norm_pow, hz] at h1
  exact lt_irrefl _ h1

theorem fix_uniq {z z' : y.K} (hz : z ^ y.q = z) (hz' : z' ^ y.q = z') (h : ‖z - z'‖ < 1) : z = z' := by
  have := contr (fix_le hz) (fix_le hz') h
  rw [hz, hz'] at this
  have hlt : (y.q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (q1 y)
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _)))
  nlinarith [norm_nonneg (z - z')]

theorem tch {a : y.K} (ha : ‖a‖ ≤ 1) : ∃ z : y.K, z ^ y.q = z ∧ ‖a - z‖ < 1 := by
  let u : ℕ → y.K := fun k => (fun c : y.K => c ^ y.q)^[k] a
  have us : ∀ k, u (k + 1) = u k ^ y.q := fun k => Function.iterate_succ_apply' _ _ _
  have hle : ∀ k, ‖u k‖ ≤ 1 := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih => rw [us, norm_pow]; exact pow_le_one₀ (norm_nonneg _) ih
  have hlt : (y.q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (q1 y)
  have h0 : 0 ≤ (y.q : ℝ)⁻¹ := by positivity
  have hd : ∀ k, ‖u (k + 1) - u k‖ ≤ (y.q : ℝ)⁻¹ * ((y.q : ℝ)⁻¹) ^ k := by
    intro k
    induction k with
    | zero =>
      have h1 : ‖u 1 - u 0‖ < 1 := by rw [us]; exact res_pow_q ha
      simpa using lt_one_le h1
    | succ k ih =>
      have h1 : ‖u (k + 1) - u k‖ < 1 := ih.trans_lt (by
        rw [← pow_succ']
        exact pow_lt_one₀ h0 hlt (by omega))
      have := contr (hle (k+1)) (hle k) h1
      rw [← us, ← us] at this
      refine this.trans ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih h0
  have hc : CauchySeq u := cauchySeq_of_le_geometric (y.q : ℝ)⁻¹ (y.q : ℝ)⁻¹ hlt fun k => by
    rw [dist_comm, dist_eq_norm]; exact hd k
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, ?_, ?_⟩
  · have t1 : Tendsto (fun k => u (k + 1)) atTop (𝓝 (z ^ y.q)) := by
      simp only [us]
      exact hz.pow _
    exact tendsto_nhds_unique t1 (hz.comp (tendsto_add_atTop_nat 1))
  · refine lt_of_le_of_lt (le_of_tendsto ((tendsto_const_nhds.sub hz).norm)
      (Eventually.of_forall fun k => (?_ : ‖a - u k‖ ≤ (y.q : ℝ)⁻¹))) hlt
    induction k with
    | zero => simp [u]
    | succ k ih =>
      rw [show a - u (k+1) = (a - u k) - (u (k+1) - u k) by ring]
      exact SymplecticTransfer.norm_sub_le_of_le_local ih ((hd k).trans (mul_le_of_le_one_right h0 (pow_le_one₀ h0 hlt.le)))

end ArtinGaloisProofs.NormCharacterOnUnits
