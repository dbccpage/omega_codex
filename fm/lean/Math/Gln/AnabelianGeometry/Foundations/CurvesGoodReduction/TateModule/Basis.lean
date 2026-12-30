import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.CompatibleBases

namespace PadicSections
namespace V

open B

section F

variable {K F : Type} [Field K] [Field F] [Algebra K F] (p : ℕ) [hp : Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem natCast_val_toZModPow_succ (x : ℤ_[p]) (n : ℕ) :
    (((PadicInt.toZModPow (n + 1) x).val : ℕ) : ZMod (p ^ n)) = PadicInt.toZModPow n x := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [← ZMod.cast_eq_val, PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]

variable (L : ℕ → ι → PicardZero K F)

noncomputable def TateSeqOfCoords (v : ι → ℤ_[p]) (n : ℕ) : PicardZero K F :=
  ∑ i, ((PadicInt.toZModPow n (v i)).val) • L n i

variable {L}

theorem tateSeqOfCoords_mem_tateMod (ha : ∀ n i, (p ^ n) • L n i = 0) (hb : ∀ n i, p • L (n + 1) i = L n i)
    (v : ι → ℤ_[p]) : TateSeqOfCoords p L v ∈ TateMod K F p := by
  show ∀ n, TateSeqOfCoords p L v n ∈ Pic0Tors K F (p ^ n) ∧
    p • TateSeqOfCoords p L v (n + 1) = TateSeqOfCoords p L v n
  intro n
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine ⟨?_, ?_⟩
  · show (p ^ n) • TateSeqOfCoords p L v n = 0
    simp only [TateSeqOfCoords, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ha, smul_zero]
  · simp only [TateSeqOfCoords, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, hb]
    exact nsmul_eq_nsmul_of_zmod_eq (ha n i) ((natCast_val_toZModPow_succ p (v i) n).trans (ZMod.natCast_zmod_val _).symm)

noncomputable def TateModOfCoords (ha : ∀ n i, (p ^ n) • L n i = 0)
    (hb : ∀ n i, p • L (n + 1) i = L n i) : (ι → ℤ_[p]) →+ TateMod K F p :=
  AddMonoidHom.mk' (fun v => ⟨TateSeqOfCoords p L v, tateSeqOfCoords_mem_tateMod p ha hb v⟩) (fun v w => by
    apply Subtype.ext
    funext n
    show TateSeqOfCoords p L (v + w) n = TateSeqOfCoords p L v n + TateSeqOfCoords p L w n
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    simp only [TateSeqOfCoords, ← Finset.sum_add_distrib, ← add_nsmul]
    refine Finset.sum_congr rfl fun i _ => nsmul_eq_nsmul_of_zmod_eq (ha n i) ?_
    simp [map_add])

theorem exists_isTateBasis_and_torsion_lift (ha : ∀ n i, (p ^ n) • L n i = 0) (hb : ∀ n i, p • L (n + 1) i = L n i)
    (hc : ∀ k, IsPrimePowTorsionBasis p (k + 1) (L (k + 1))) :
    ∃ φ : TateMod K F p ≃+ (ι → ℤ_[p]), IsTateBasis p φ ∧
      ∀ (n : ℕ) (a : PicardZero K F), (p ^ n) • a = 0 → ∃ x : TateMod K F p, x.1 n = a := by
  have tors0 : ∀ x : TateMod K F p, x.1 0 = 0 := fun x => by
    have h : (p ^ 0) • x.1 0 = 0 := (x.2 0).1
    simpa using h
  have zero_tz : ∀ z : ℤ_[p], PadicInt.toZModPow 0 z = 0 := fun z =>
    (exists_eq_pow_mul_iff_toZModPow_eq_zero z 0).1 ⟨z, by simp⟩
  have inj : Function.Injective (TateModOfCoords p ha hb) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext i
    apply padicInt_eq_of_forall_toZModPow_eq
    intro n
    rw [Pi.zero_apply, map_zero]
    cases n with
    | zero => exact zero_tz _
    | succ k =>
      have h : (TateModOfCoords p ha hb v).1 (k + 1) = 0 := by rw [hv]; rfl
      have h2 := (hc k).2.1 (fun i => PadicInt.toZModPow (k + 1) (v i)) h
      exact congrFun h2 i
  have surj : Function.Surjective (TateModOfCoords p ha hb) := by
    intro x
    have ex : ∀ k, ∃ a : ι → ZMod (p ^ (k + 1)),
        TorsionCombination p (k + 1) (L (k + 1)) a = x.1 (k + 1) := fun k => (hc k).2.2 _ (x.2 (k + 1)).1
    choose a ha' using ex
    have compat : ∀ k i, (((a (k + 1) i).val : ℕ) : ZMod (p ^ (k + 1))) = a k i := by
      intro k
      have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      have e : TorsionCombination p (k + 1) (L (k + 1))
          (fun i => (((a (k + 1) i).val : ℕ) : ZMod (p ^ (k + 1)))) =
            TorsionCombination p (k + 1) (L (k + 1)) (a k) := by
        rw [ha' k, ← (x.2 (k + 1)).2, ← ha' (k + 1)]
        simp only [TorsionCombination, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_comm, hb]
        exact nsmul_eq_nsmul_of_zmod_eq (ha (k + 1) i) (ZMod.natCast_zmod_val _)
      exact congrFun (torsionCombination_inj p (k + 1) _ (hc k) e)
    let f : ι → ℕ → ℤ := fun i n => match n with
      | 0 => 0
      | k + 1 => ((a k i).val : ℤ)
    have hf : ∀ i n, (p : ℤ) ^ n ∣ f i (n + 1) - f i n := by
      intro i n
      cases n with
      | zero => rw [pow_zero]; exact one_dvd _
      | succ k =>
        have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
        have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ((a k i).val : ℤ) ((a (k + 1) i).val : ℤ)
          (p ^ (k + 1))).1 (by rw [Int.cast_natCast, Int.cast_natCast, compat k i,
            ZMod.natCast_zmod_val])
        show (p : ℤ) ^ (k + 1) ∣ ((a (k + 1) i).val : ℤ) - ((a k i).val : ℤ)
        simpa using h
    choose v hv using fun i => exists_padicInt_toZModPow_eq_of_dvd_sub (f i) (hf i)
    refine ⟨v, ?_⟩
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact (tors0 _).trans (tors0 x).symm
    | succ k =>
      have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      show TorsionCombination p (k + 1) (L (k + 1)) (fun i => PadicInt.toZModPow (k + 1) (v i)) =
        x.1 (k + 1)
      rw [← ha' k]
      congr 1
      funext i
      rw [hv i (k + 1)]
      show ((((a k i).val : ℤ)) : ZMod (p ^ (k + 1))) = a k i
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let φ := (AddEquiv.ofBijective (TateModOfCoords p ha hb) ⟨inj, surj⟩).symm
  refine ⟨φ, ?_, ?_⟩
  · intro x n
    obtain ⟨v, rfl⟩ := surj x
    have hφ : φ (TateModOfCoords p ha hb v) = v := by
      show (AddEquiv.ofBijective (TateModOfCoords p ha hb) ⟨inj, surj⟩).symm
        ((AddEquiv.ofBijective (TateModOfCoords p ha hb) ⟨inj, surj⟩) v) = v
      rw [AddEquiv.symm_apply_apply]
    rw [hφ]
    simp only [exists_eq_pow_mul_iff_toZModPow_eq_zero]
    cases n with
    | zero => exact ⟨fun _ i => zero_tz _, fun _ => tors0 _⟩
    | succ k =>
      constructor
      · intro h
        have h2 := (hc k).2.1 _ h
        exact fun i => congrFun h2 i
      · intro h
        show TorsionCombination p (k + 1) (L (k + 1)) (fun i => PadicInt.toZModPow (k + 1) (v i)) = 0
        have e : (fun i => PadicInt.toZModPow (k + 1) (v i)) = 0 := funext h
        rw [e, torsionCombination_zero]
  · intro n a hna
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      have e : a = 0 := by simpa using hna
      rw [e]
      rfl
    | succ k =>
      have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      obtain ⟨c, hc'⟩ := (hc k).2.2 a hna
      refine ⟨TateModOfCoords p ha hb (fun i => ((c i).val : ℤ_[p])), ?_⟩
      show TorsionCombination p (k + 1) (L (k + 1))
        (fun i => PadicInt.toZModPow (k + 1) ((c i).val : ℤ_[p])) = a
      rw [← hc']
      congr 1
      funext i
      rw [map_natCast, ZMod.natCast_zmod_val]

end F

end V
end PadicSections
