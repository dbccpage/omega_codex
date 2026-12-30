import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.PicardTorsionExact
import Gln.AnabelianGeometry.Foundations.Curves.KummerTrace.PermutationTrace

noncomputable section

namespace PadicSections
namespace G
namespace SUnitsModPowers

open B PermutationTraceSumZero

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_eq (hdeg1 : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) :
    HDiv.deg D = D.sum fun _ m => m := by
  unfold HDiv.deg
  congr 1
  funext V m
  rw [hdeg1]; simp

theorem sum_S_dvd (hdeg1 : ∀ V : HPlace k F, V.deg = 1) (Sf : Finset (HPlace k F)) (n : ℕ)
    (D : HDiv k F) (h0 : HDiv.deg D = 0) (hD : ∀ V, V ∉ (Sf : Set (HPlace k F)) → (n : ℤ) ∣ D V) :
    (n : ℤ) ∣ ∑ V ∈ Sf, D V := by
  classical
  rw [deg_eq hdeg1, Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := Sf))
    (fun _ m => m) (fun _ _ => rfl)] at h0
  rw [← Finset.sum_sdiff (Finset.subset_union_right (s₁ := D.support))] at h0
  have h1 : (n : ℤ) ∣ ∑ x ∈ (D.support ∪ Sf) \ Sf, D x :=
    Finset.dvd_sum fun V hV => hD V (by simpa using (Finset.mem_sdiff.1 hV).2)
  have h2 : ∑ V ∈ Sf, D V = -∑ x ∈ (D.support ∪ Sf) \ Sf, D x := by linarith
  rw [h2]
  exact h1.neg_right

variable [IsAlgClosed k]

theorem rQ_mem_sumZ (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (hdeg : ∀ D ∈ Prin k F, HDiv.deg D = 0)
    (Sf : Finset (HPlace k F)) (n : ℕ) (y : Xq Sf n) : ordersOnPowerQuotient hB hF Sf n y ∈ sumZ Sf (ZMod n) := by
  induction y using QuotientGroup.induction_on with
  | H f =>
    rw [mem_sumZero_iff_sum_eq_zero]
    change ∑ V : Sf, ((dv Sf n f V : ℤ) : ZMod n) = 0
    have h0 : HDiv.deg (dv Sf n f) = 0 :=
      hdeg _ ⟨_, (f : Fˣ).ne_zero, (isDivOf_unitDivisor_and_dvd Sf n f).1⟩
    have := sum_S_dvd (hB k F hF).2.2.2.2.2.1 Sf n (dv Sf n f) h0 (isDivOf_unitDivisor_and_dvd Sf n f).2
    rw [← (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)] at this
    push_cast at this
    rw [← this]
    exact (Finset.sum_coe_sort Sf (fun V => ((dv Sf n f V : ℤ) : ZMod n)))

theorem exists_rQ_eq_of_mem_sumZ (hB : PadicSections.V.CurveBasicProperties.{0}) (hF : IsFunField k F) (n : ℕ)
    (hdiv : ∀ x : PicardZero k F, ∃ y : PicardZero k F, n • y = x)
    [NeZero n] (Sf : Finset (HPlace k F)) (V0 : HPlace k F) (hV0 : V0 ∈ Sf) (v : Sf → ZMod n)
    (hv : v ∈ sumZ Sf (ZMod n)) : ∃ y : Xq Sf n, ordersOnPowerQuotient hB hF Sf n y = v := by
  classical
  have hex := (hB k F hF).2.1
  have hdeg1 := (hB k F hF).2.2.2.2.2.1
  rw [mem_sumZero_iff_sum_eq_zero] at hv
  let w : Sf → ℤ := fun V => ((v V).val : ℤ)
  let E : HDiv k F := ∑ V : Sf, w V • Finsupp.single (V : HPlace k F) 1 -
    (∑ V : Sf, w V) • Finsupp.single V0 1
  have hEapp : ∀ V : HPlace k F, E V =
      (if h : V ∈ Sf then w ⟨V, h⟩ else 0) - (if V = V0 then ∑ V : Sf, w V else 0) := by
    intro V
    simp only [E, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    congr 1
    · split_ifs with h
      · rw [Finset.sum_eq_single ⟨V, h⟩]
        · simp
        · intro b _ hb
          rw [if_neg]
          intro e; exact hb (Subtype.ext e)
        · simp
      · apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        intro e; exact h (e ▸ b.2)
    · by_cases h : V0 = V
      · subst h; simp
      · simp [h, Ne.symm h]
  have hdegE : HDiv.deg E = 0 := by
    have hs : ∀ V : HPlace k F, HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := fun V => by
      unfold HDiv.deg; rw [Finsupp.sum_single_index (by simp), hdeg1]; simp
    have hd : ∀ (a : ℤ) (V : HPlace k F), HDiv.deg (a • Finsupp.single V (1 : ℤ)) = a := fun a V => by
      change degHom k F _ = _
      rw [map_zsmul]; change a • HDiv.deg _ = a; rw [hs]; simp
    change degHom k F E = 0
    simp only [E, map_sub, map_sum]
    change ∑ V : Sf, HDiv.deg (w V • Finsupp.single (V : HPlace k F) 1) -
      HDiv.deg ((∑ V : Sf, w V) • Finsupp.single V0 1) = 0
    simp only [hd]; ring
  have hE0 : E ∈ DegreeZeroDivisors k F := hdegE
  obtain ⟨y, hy⟩ := hdiv (QuotientAddGroup.mk ⟨E, hE0⟩)
  obtain ⟨E', rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨f, hf0, hfD⟩ := hy
  have hfD' : IsDivOf k F f (E - n • (E' : HDiv k F)) := by
    have : (((-(n • E') + ⟨E, hE0⟩ : DegreeZeroDivisors k F)) : HDiv k F) = E - n • (E' : HDiv k F) := by
      simp [sub_eq_neg_add]
    rw [← this]; exact hfD
  have hfU : Units.mk0 f hf0 ∈ UnitsDivisorDivisibleOff Sf n := by
    refine ⟨_, hfD', fun V hV => ?_⟩
    have hVS : V ∉ Sf := by simpa using hV
    have hVne : V ≠ V0 := fun e => hVS (e ▸ hV0)
    rw [Finsupp.sub_apply, hEapp V, dif_neg hVS, if_neg hVne, Finsupp.smul_apply, nsmul_eq_mul]
    simp
  refine ⟨Additive.ofMul ((⟨Units.mk0 f hf0, hfU⟩ : UnitsDivisorDivisibleOff Sf n) : UnitsDivisorDivisibleOff Sf n ⧸ PowersInDivisibleUnits Sf n), ?_⟩
  funext V
  show ((dv Sf n ⟨Units.mk0 f hf0, hfU⟩ V : ℤ) : ZMod n) = v V
  rw [unitDivisor_eq_of_isDivOf hex _ hfD', Finsupp.sub_apply, hEapp V, dif_pos V.2, Finsupp.smul_apply, nsmul_eq_mul]
  have hw : ∑ x : Sf, ((w x : ℤ) : ZMod n) = 0 := by
    simp only [w, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hv
  push_cast
  split_ifs with h
  · rw [hw]; simp [w, ZMod.natCast_zmod_val]
  · simp [w, ZMod.natCast_zmod_val]

end SUnitsModPowers
end G
end PadicSections
