import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Multiplier
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open MvPowerSeries
open scoped Classical

variable {τ R : Type} [CommRing R] (T : Set τ)

def IsFreeOfVariables (f : MvPowerSeries τ R) : Prop := ∀ d : τ →₀ ℕ, (∃ j ∈ T, d j ≠ 0) → coeff d f = 0

def AvoidsVariables (d : τ →₀ ℕ) : Prop := ∀ j ∈ T, d j = 0

def slice (β : τ →₀ ℕ) (f : MvPowerSeries τ R) : MvPowerSeries τ R := fun d => if AvoidsVariables T d then coeff (d + β) f else 0

theorem coeff_slice (β d : τ →₀ ℕ) (f : MvPowerSeries τ R) : coeff d (slice T β f) = if AvoidsVariables T d then coeff (d + β) f else 0 := rfl

theorem isFreeOfVariables_iff (f : MvPowerSeries τ R) : IsFreeOfVariables T f ↔ ∀ d, coeff d f ≠ 0 → AvoidsVariables T d := by
  constructor
  · intro h d hd j hj
    by_contra hne
    exact hd (h d ⟨j, hj, hne⟩)
  · intro h d ⟨j, hj, hne⟩
    by_contra hd
    exact hne (h d hd j hj)

theorem avoidsVariables_add {d e : τ →₀ ℕ} : AvoidsVariables T (d + e) ↔ AvoidsVariables T d ∧ AvoidsVariables T e := by
  simp only [AvoidsVariables, Finsupp.add_apply, Nat.add_eq_zero_iff]
  exact ⟨fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩, fun h j hj => ⟨h.1 j hj, h.2 j hj⟩⟩

theorem IsFreeOfVariables.mul {f g : MvPowerSeries τ R} (hf : IsFreeOfVariables T f) (hg : IsFreeOfVariables T g) : IsFreeOfVariables T (f * g) := by
  rw [isFreeOfVariables_iff] at *
  intro d hd
  rw [coeff_mul] at hd
  obtain ⟨⟨u, w⟩, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hm
  rw [← hm, avoidsVariables_add]
  exact ⟨hf u (left_ne_zero_of_mul hne), hg w (right_ne_zero_of_mul hne)⟩

theorem IsFreeOfVariables.one : IsFreeOfVariables T (1 : MvPowerSeries τ R) := by
  intro d ⟨j, hj, hne⟩
  rw [coeff_one, if_neg]
  rintro rfl
  exact hne rfl

theorem IsFreeOfVariables.sub {f g : MvPowerSeries τ R} (hf : IsFreeOfVariables T f) (hg : IsFreeOfVariables T g) : IsFreeOfVariables T (f - g) := by
  intro d hd
  rw [map_sub, hf d hd, hg d hd, sub_zero]

theorem IsFreeOfVariables.X {j : τ} (hj : j ∉ T) : IsFreeOfVariables T (X j : MvPowerSeries τ R) := by
  intro d ⟨i, hi, hne⟩
  rw [coeff_X, if_neg]
  rintro rfl
  have : i = j := by
    by_contra h
    exact hne (Finsupp.single_eq_of_ne h)
  exact hj (this ▸ hi)

theorem IsFreeOfVariables.pow {f : MvPowerSeries τ R} (hf : IsFreeOfVariables T f) (m : ℕ) : IsFreeOfVariables T (f ^ m) := by
  induction m with
  | zero => simpa using IsFreeOfVariables.one T
  | succ m ih => rw [pow_succ]; exact ih.mul T hf

theorem IsFreeOfVariables.prod {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries τ R) (hf : ∀ i ∈ s, IsFreeOfVariables T (f i)) :
    IsFreeOfVariables T (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsFreeOfVariables.one T
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul T (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exists_slice_ne {f : MvPowerSeries τ R} (hf : f ≠ 0) : ∃ β, (∀ j ∉ T, β j = 0) ∧ slice T β f ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, coeff d f ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (MvPowerSeries.ext fun d => by simpa using h d)
  refine ⟨d.filter (· ∈ T), fun j hj => by simp [hj], fun h0 => hd ?_⟩
  have := congrArg (coeff (d.filter (· ∉ T))) h0
  rw [coeff_slice, if_pos, map_zero] at this
  · rwa [add_comm, Finsupp.filter_add_filter_not] at this
  · intro j hj
    simp [hj]

theorem slice_mul_of_isFreeOfVariables {A : MvPowerSeries τ R} (hA : IsFreeOfVariables T A) (β : τ →₀ ℕ) (hβ : ∀ j ∉ T, β j = 0) (f : MvPowerSeries τ R) :
    slice T β (A * f) = A * slice T β f := by
  rw [isFreeOfVariables_iff] at hA
  refine MvPowerSeries.ext fun d => ?_
  rw [coeff_slice, coeff_mul, coeff_mul]
  by_cases hd : AvoidsVariables T d
  · rw [if_pos hd]
    symm
    refine Finset.sum_bij_ne_zero (fun uw _ _ => (uw.1, uw.2 + β)) ?_ ?_ ?_ ?_
    · intro uw huw _
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huw ⊢
      rw [← huw, add_assoc]
    · intro uw huw _ uw' huw' _ h
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
    · intro uw' huw' hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huw'
      have hu : AvoidsVariables T uw'.1 := hA _ (left_ne_zero_of_mul hne)
      have hle : β ≤ uw'.2 := by
        intro j
        by_cases hj : j ∈ T
        · have h1 := congrArg (· j) huw'
          simp only [Finsupp.add_apply] at h1
          rw [hu j hj, hd j hj] at h1
          omega
        · rw [hβ j hj]; exact Nat.zero_le _
      refine ⟨(uw'.1, uw'.2 - β), ?_, ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext j
        have h1 := congrArg (· j) huw'
        have h2 := hle j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h1 h2 ⊢
        omega
      · have hw : AvoidsVariables T (uw'.2 - β) := by
          intro j hj
          have h1 := congrArg (· j) huw'
          simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h1 ⊢
          rw [hu j hj, hd j hj] at h1
          omega
        simp only [coeff_slice, hw, if_true, tsub_add_cancel_of_le hle]
        exact hne
      · simp [tsub_add_cancel_of_le hle]
    · intro uw huw _
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huw
      have hw : AvoidsVariables T uw.2 := ((avoidsVariables_add T).mp (huw ▸ hd)).2
      simp [coeff_slice, hw]
  · rw [if_neg hd]
    refine (Finset.sum_eq_zero fun uw huw => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huw
    by_cases hu : coeff uw.1 A = 0
    · rw [hu, zero_mul]
    · have hu' := hA _ hu
      by_cases hw : AvoidsVariables T uw.2
      · exact absurd (huw ▸ (avoidsVariables_add T).mpr ⟨hu', hw⟩) hd
      · rw [coeff_slice, if_neg hw, mul_zero]

def scaledVariable (P : MvPowerSeries τ R) (j : τ) : MvPowerSeries τ R := if j ∈ T then X j * P else X j

theorem hasSubst_scaledVariable [Finite τ] (P : MvPowerSeries τ R) : HasSubst (scaledVariable T P) :=
  hasSubst_of_constantCoeff_zero fun j => by unfold scaledVariable; split_ifs <;> simp

def degreeInVariables (d : τ →₀ ℕ) : ℕ := d.sum fun s n => if s ∈ T then n else 0

theorem degreeInVariables_add (d e : τ →₀ ℕ) : degreeInVariables T (d + e) = degreeInVariables T d + degreeInVariables T e := by
  unfold degreeInVariables
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun s a b => by split_ifs <;> simp)

theorem tdeg_eq_zero_of_tOff {d : τ →₀ ℕ} (hd : AvoidsVariables T d) : degreeInVariables T d = 0 := by
  unfold degreeInVariables Finsupp.sum
  refine Finset.sum_eq_zero fun s _ => ?_
  try dsimp only
  split_ifs with hs
  · exact hd s hs
  · rfl

theorem prod_scaledVariable_pow (P : MvPowerSeries τ R) (d : τ →₀ ℕ) :
    (d.prod fun s n => scaledVariable T P s ^ n) = monomial d 1 * P ^ degreeInVariables T d := by
  have h1 : (d.prod fun s n => scaledVariable T P s ^ n) =
      (d.prod fun s n => (X s : MvPowerSeries τ R) ^ n) * d.prod (fun s n => P ^ (if s ∈ T then n else 0)) := by
    rw [← Finsupp.prod_mul]
    refine Finsupp.prod_congr fun s _ => ?_
    unfold scaledVariable
    split_ifs <;> simp [mul_pow]
  have h2 : (d.prod fun s n => (X s : MvPowerSeries τ R) ^ n) = monomial d 1 := by
    have := monomial_eq (R := R) d (fun _ => 1)
    simpa using this.symm
  have h3 : d.prod (fun s n => P ^ (if s ∈ T then n else 0)) = P ^ degreeInVariables T d := by
    unfold degreeInVariables Finsupp.prod Finsupp.sum
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [h1, h2, h3]

theorem slice_subst_scaledVariable [Finite τ] {P : MvPowerSeries τ R} (hP : IsFreeOfVariables T P) (β : τ →₀ ℕ) (hβ : ∀ j ∉ T, β j = 0)
    (f : MvPowerSeries τ R) : slice T β (subst (scaledVariable T P) f) = P ^ degreeInVariables T β * slice T β f := by
  have hPm : ∀ m, ∀ d, coeff d (P ^ m) ≠ 0 → AvoidsVariables T d := fun m => (isFreeOfVariables_iff T _).mp (hP.pow T m)
  refine MvPowerSeries.ext fun δ => ?_
  rw [coeff_slice, coeff_mul]
  by_cases hδ : AvoidsVariables T δ
  · rw [if_pos hδ, coeff_subst (hasSubst_scaledVariable T P)]
    simp only [prod_scaledVariable_pow, coeff_monomial_mul, one_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.Iic (δ + β))]
    · symm
      refine Finset.sum_bij_ne_zero (fun uw _ _ => uw.2 + β) ?_ ?_ ?_ ?_
      · intro uw huw _
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huw
        rw [Finset.mem_Iic, ← huw]
        intro j
        simp only [Finsupp.add_apply]
        omega
      · intro uw huw _ uw' huw' _ h
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huw huw'
        have hw : uw.2 = uw'.2 := add_right_cancel h
        refine Prod.ext ?_ hw
        rw [hw] at huw
        exact add_right_cancel (huw.trans huw'.symm)
      · intro d hd hne
        rw [Finset.mem_Iic] at hd
        rw [if_pos hd, smul_eq_mul] at hne
        have hu : AvoidsVariables T (δ + β - d) := hPm _ _ (right_ne_zero_of_mul hne)
        have hle : β ≤ d := by
          intro j
          by_cases hj : j ∈ T
          · have h1 := hu j hj
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, hδ j hj] at h1
            omega
          · rw [hβ j hj]; exact Nat.zero_le _
        have hwle : d - β ≤ δ := by
          intro j
          have := hd j
          simp only [Finsupp.tsub_apply, Finsupp.add_apply] at this ⊢
          omega
        have hw : AvoidsVariables T (d - β) := by
          intro j hj
          have h1 := hu j hj
          have h3 := hd j
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, hδ j hj] at h1 h3 ⊢
          omega
        have htd : degreeInVariables T d = degreeInVariables T β := by
          rw [← tsub_add_cancel_of_le hle, degreeInVariables_add, tdeg_eq_zero_of_tOff T hw, zero_add]
        have hu' : δ - (d - β) = δ + β - d := by
          ext j
          have h1 := hd j
          have h2 := hle j
          simp only [Finsupp.tsub_apply, Finsupp.add_apply] at h1 h2 ⊢
          omega
        refine ⟨(δ - (d - β), d - β), ?_, ?_, ?_⟩
        · rw [Finset.HasAntidiagonal.mem_antidiagonal]
          exact tsub_add_cancel_of_le hwle
        · rw [coeff_slice, if_pos hw, tsub_add_cancel_of_le hle, hu', ← htd, mul_comm]
          exact hne
        · exact tsub_add_cancel_of_le hle
      · intro uw huw _
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huw
        have hw : AvoidsVariables T uw.2 := ((avoidsVariables_add T).mp (huw ▸ hδ)).2
        have hle : uw.2 + β ≤ δ + β := by
          rw [← huw]
          intro j
          simp only [Finsupp.add_apply]
          omega
        have hsub : δ + β - (uw.2 + β) = uw.1 := by
          rw [← huw]
          ext j
          simp only [Finsupp.tsub_apply, Finsupp.add_apply]
          omega
        rw [coeff_slice, if_pos hw, if_pos hle, hsub, degreeInVariables_add, tdeg_eq_zero_of_tOff T hw, zero_add, smul_eq_mul, mul_comm]
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.coe_Iic, Set.mem_Iic]
      by_contra h
      rw [if_neg h, smul_zero] at hd
      exact hd rfl
  · rw [if_neg hδ]
    refine (Finset.sum_eq_zero fun uw huw => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huw
    by_cases hu : coeff uw.1 (P ^ degreeInVariables T β) = 0
    · rw [hu, zero_mul]
    · have hu' := hPm _ _ hu
      by_cases hw : AvoidsVariables T uw.2
      · exact absurd (huw ▸ (avoidsVariables_add T).mpr ⟨hu', hw⟩) hδ
      · rw [coeff_slice, if_neg hw, mul_zero]

theorem subst_scaledVariable_injective [Finite τ] [IsDomain R] {P : MvPowerSeries τ R} (hP : IsFreeOfVariables T P) (hP0 : P ≠ 0) :
    Function.Injective (subst (scaledVariable T P) : MvPowerSeries τ R → MvPowerSeries τ R) := by
  have hd := hasSubst_scaledVariable T P
  have key : ∀ f : MvPowerSeries τ R, subst (scaledVariable T P) f = 0 → f = 0 := by
    intro f hf
    by_contra hne
    obtain ⟨β, hβT, hβ⟩ := exists_slice_ne T hne
    have h := slice_subst_scaledVariable T hP β hβT f
    have h0 : slice T β (0 : MvPowerSeries τ R) = 0 := by
      refine MvPowerSeries.ext fun d => ?_
      rw [coeff_slice]
      split_ifs <;> simp
    rw [hf, h0] at h
    exact hβ ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hP0))
  intro f g hfg
  have : subst (scaledVariable T P) (f - g) = 0 := by
    rw [← substAlgHom_apply hd, map_sub, substAlgHom_apply, substAlgHom_apply, hfg, sub_self]
  exact sub_eq_zero.mp (key _ this)

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem X_sub_X_ne {n : ℕ} {y y' : Fin (n + 1)} (h : y ≠ y') : (MvPowerSeries.X y - MvPowerSeries.X y' : R0 O n) ≠ 0 := by
  intro h0
  have := congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) h0
  rw [map_sub, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_pos rfl, if_neg, map_zero] at this
  · exact one_ne_zero (sub_zero (1 : ResidueField O) ▸ this)
  · intro he
    exact h (Finsupp.single_left_injective one_ne_zero he)

theorem X_ne {n : ℕ} (y : Fin (n + 1)) : (MvPowerSeries.X y : R0 O n) ≠ 0 := by
  intro h0
  have := congrArg (MvPowerSeries.coeff (Finsupp.single y 1)) h0
  rw [MvPowerSeries.coeff_X, if_pos rfl, map_zero] at this
  exact one_ne_zero this

theorem mix_ne (a n : ℕ) : mix (O := O) D a n ≠ 0 := by
  unfold mix
  refine Finset.prod_ne_zero_iff.mpr fun y _ => ?_
  split_ifs
  · refine mul_ne_zero (X_ne y) (Finset.prod_ne_zero_iff.mpr fun y' _ => ?_)
    split_ifs with h
    · exact X_sub_X_ne (ne_of_lt h.2)
    · exact one_ne_zero
  · exact one_ne_zero

theorem sig_injective {a n c k M M' : ℕ} (hck : c + k ≤ n) (Q : R0 O n)
    (hQ1 : 3 * D.N ≤ a + c + k → mix (O := O) D a n ^ M = shiftedMultiplier O D a c k n ^ M' * Q)
    (hQ2 : ¬ 3 * D.N ≤ a + c + k → Q = mix (O := O) D a n ^ M) :
    Function.Injective (MvPowerSeries.subst (sig O D a n c k Q) : R0 O k → R0 O n) := by
  let T : Set (Fin (n + 1)) := {j | ∃ x : Fin (k + 1), j = sh c x ∧ 3 * D.N ≤ a + n ∧ a + c + x.1 < 3 * D.N}
  have hinj := sh_injective (n := n) (k := k) hck
  have t1 : ∀ x : Fin (k + 1), sh c x ∈ T ↔ (3 * D.N ≤ a + n ∧ a + c + x.1 < 3 * D.N) := by
    intro x
    constructor
    · rintro ⟨x', hx', h⟩
      rw [hinj hx']
      exact h
    · intro h
      exact ⟨x, rfl, h⟩
  have t2 : ∀ j ∈ T, a + j.1 < 3 * D.N := by
    rintro j ⟨x, rfl, -, h⟩
    rw [sh_val hck]
    omega
  have notT : ∀ j : Fin (n + 1), 3 * D.N ≤ a + j.1 → j ∉ T := fun j hj hT => by have := t2 j hT; omega
  have t3 : IsFreeOfVariables T (mix (O := O) D a n) := by
    unfold mix
    refine IsFreeOfVariables.prod T _ _ fun y _ => ?_
    split_ifs with hy
    · refine (IsFreeOfVariables.X T (notT y hy)).mul T (IsFreeOfVariables.prod T _ _ fun y' _ => ?_)
      split_ifs with hy'
      · exact (IsFreeOfVariables.X T (notT y hy)).sub T (IsFreeOfVariables.X T (notT y' hy'.1))
      · exact IsFreeOfVariables.one T
    · exact IsFreeOfVariables.one T
  have notT' : ∀ y : Fin (k + 1), 3 * D.N ≤ a + c + y.1 → sh c y ∉ T := fun y hy => notT _ (by rw [sh_val hck]; omega)
  have t4 : IsFreeOfVariables T (shiftedMultiplier O D a c k n) := by
    unfold shiftedMultiplier
    refine IsFreeOfVariables.prod T _ _ fun y _ => ?_
    split_ifs with hy
    · refine (IsFreeOfVariables.X T (notT' y hy)).mul T (IsFreeOfVariables.prod T _ _ fun y' _ => ?_)
      split_ifs with hy'
      · exact (IsFreeOfVariables.X T (notT' y hy)).sub T (IsFreeOfVariables.X T (notT' y' hy'.1))
      · exact IsFreeOfVariables.one T
    · exact IsFreeOfVariables.one T
  have hmix0 := mix_ne (O := O) (D := D) a n
  have hQ : IsFreeOfVariables T Q ∧ Q ≠ 0 := by
    by_cases hm : 3 * D.N ≤ a + c + k
    · have h1 := hQ1 hm
      have hS0 : shiftedMultiplier O D a c k n ^ M' ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact pow_ne_zero _ hmix0 h1
      refine ⟨?_, fun h0 => by rw [h0, mul_zero] at h1; exact pow_ne_zero _ hmix0 h1⟩
      intro d ⟨j, hj, hne⟩
      let β := d.filter (· ∈ T)
      have hβT : ∀ i ∉ T, β i = 0 := fun i hi => by simp [β, hi]
      have hsl : slice T β Q = 0 := by
        have e1 := slice_mul_of_isFreeOfVariables T (t4.pow T M') β hβT Q
        rw [← h1] at e1
        have e2 : slice T β (mix (O := O) D a n ^ M) = 0 := by
          refine MvPowerSeries.ext fun δ => ?_
          rw [coeff_slice]
          split_ifs with hδ
          · refine (t3.pow T M) _ ⟨j, hj, ?_⟩
            simp [β, hj, hδ j hj, hne]
          · simp
        rw [e2] at e1
        exact (mul_eq_zero.mp e1.symm).resolve_left hS0
      have := congrArg (MvPowerSeries.coeff (d.filter (· ∉ T))) hsl
      have hdd : d.filter (· ∉ T) + β = d := by
        ext i
        by_cases hi : i ∈ T <;> simp [β, hi]
      rw [coeff_slice, if_pos (show AvoidsVariables T (d.filter (· ∉ T)) from fun i hi => by simp [hi]), map_zero, hdd] at this
      exact this
    · rw [hQ2 hm]
      exact ⟨t3.pow T M, pow_ne_zero _ hmix0⟩
  let e : Fin (k + 1) ↪ Fin (n + 1) := ⟨sh c, hinj⟩
  have hfac : ∀ f : R0 O k, MvPowerSeries.subst (sig O D a n c k Q) f =
      MvPowerSeries.subst (scaledVariable T Q) (MvPowerSeries.rename (R := ResidueField O) e f) := by
    intro f
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) (hasSubst_scaledVariable T Q)]
    congr 1
    funext x
    simp only [Function.comp_apply, MvPowerSeries.subst_X (hasSubst_scaledVariable T Q)]
    unfold scaledVariable sig
    simp only [e, Function.Embedding.coeFn_mk]
    by_cases hx : 3 * D.N ≤ a + n ∧ a + c + x.1 < 3 * D.N
    · rw [if_pos ((t1 x).mpr hx), if_pos hx]
    · rw [if_neg (fun h => hx ((t1 x).mp h)), if_neg hx]
  intro f g hfg
  rw [hfac, hfac] at hfg
  exact MvPowerSeries.rename_injective e (subst_scaledVariable_injective T hQ.1 hQ.2 hfg)

end ArtinAllFieldsProofs.GrowthAtP
end
end
