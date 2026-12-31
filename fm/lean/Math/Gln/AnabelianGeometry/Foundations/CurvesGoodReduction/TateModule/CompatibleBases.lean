import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.EndomorphismMatrices

namespace PadicSections
namespace V

open B

section A

variable {K F : Type} [Field K] [Field F] [Algebra K F] (p : ℕ) [hp : Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

omit [Fact p.Prime] in
theorem nsmul_eq_nsmul_of_zmod_eq {A : Type} [AddCommGroup A] {N : ℕ} {x : A} (hx : N • x = 0) {c d : ℕ}
    (h : (c : ZMod N) = d) : c • x = d • x := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have e : ∀ m : ℕ, m • x = (m % N) • x := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m N]
    rw [add_nsmul, mul_nsmul, hx, nsmul_zero, zero_add]
  rw [e c, e d, h]

noncomputable def TorsionCombination (n : ℕ) (u : ι → PicardZero K F) (a : ι → ZMod (p ^ n)) : PicardZero K F :=
  ∑ i, (a i).val • u i

def IsPrimePowTorsionBasis (n : ℕ) (u : ι → PicardZero K F) : Prop :=
  (∀ i, (p ^ n) • u i = 0) ∧ (∀ a : ι → ZMod (p ^ n), TorsionCombination p n u a = 0 → a = 0) ∧
    ∀ x : PicardZero K F, (p ^ n) • x = 0 → ∃ a, TorsionCombination p n u a = x

theorem torsionCombination_add (n : ℕ) (u : ι → PicardZero K F) (hu : ∀ i, (p ^ n) • u i = 0)
    (a b : ι → ZMod (p ^ n)) :
    TorsionCombination p n u (a + b) = TorsionCombination p n u a + TorsionCombination p n u b := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  simp only [TorsionCombination, ← Finset.sum_add_distrib, ← add_nsmul]
  refine Finset.sum_congr rfl fun i _ => nsmul_eq_nsmul_of_zmod_eq (hu i) ?_
  simp

theorem torsionCombination_inj (n : ℕ) (u : ι → PicardZero K F) (hu : IsPrimePowTorsionBasis p n u)
    {a b : ι → ZMod (p ^ n)} (h : TorsionCombination p n u a = TorsionCombination p n u b) : a = b := by
  have e := torsionCombination_add p n u hu.1 (a - b) b
  rw [sub_add_cancel, h] at e
  have e2 : TorsionCombination p n u (a - b) = 0 := by
    have := congrArg (· - TorsionCombination p n u b) e
    simpa using this.symm
  exact sub_eq_zero.1 (hu.2.1 _ e2)

theorem torsionCombination_zero (n : ℕ) (u : ι → PicardZero K F) : TorsionCombination p n u 0 = 0 := by
  simp [TorsionCombination]

theorem isPrimePowTorsionBasis_one (E : Pic0Tors K F (p ^ 1) ≃+ (ι → ZMod (p ^ 1))) :
    IsPrimePowTorsionBasis p 1 (fun i => ((E.symm (Pi.single i 1) : Pic0Tors K F (p ^ 1)) : PicardZero K F)) := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have key : ∀ a : ι → ZMod (p ^ 1), TorsionCombination p 1
      (fun i => ((E.symm (Pi.single i 1) : Pic0Tors K F (p ^ 1)) : PicardZero K F)) a =
        ((E.symm a : Pic0Tors K F (p ^ 1)) : PicardZero K F) := by
    intro a
    have ha : a = ∑ i, (a i).val • (Pi.single i 1 : ι → ZMod (p ^ 1)) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_rhs => rw [ha]
    rw [map_sum, AddSubgroup.val_finsetSum]
    simp only [TorsionCombination, map_nsmul, AddSubgroup.coe_nsmul]
  refine ⟨fun i => (E.symm (Pi.single i 1)).2, fun a ha => ?_, fun x hx => ⟨E ⟨x, hx⟩, ?_⟩⟩
  · rw [key] at ha
    have e : E.symm a = 0 := Subtype.ext ha
    simpa using congrArg E e
  · rw [key, AddEquiv.symm_apply_apply]

theorem exists_torsion_basis_succ_level (u1 : ι → PicardZero K F) (h1 : IsPrimePowTorsionBasis p 1 u1)
    (hdiv : ∀ x : PicardZero K F, ∃ y, p • y = x) (k : ℕ) (u : ι → PicardZero K F)
    (hu : IsPrimePowTorsionBasis p (k + 1) u ∧ ∀ i, (p ^ k) • u i = u1 i) :
    ∃ u' : ι → PicardZero K F, (IsPrimePowTorsionBasis p (k + 1 + 1) u' ∧ ∀ i, (p ^ (k + 1)) • u' i = u1 i) ∧
      ∀ i, p • u' i = u i := by
  choose u' hu' using fun i => hdiv (u i)
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero (p ^ (k + 1 + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hp1 : ∀ i, p • u1 i = 0 := fun i => by simpa using h1.1 i
  have top : ∀ i, (p ^ (k + 1)) • u' i = u1 i := by
    intro i
    rw [pow_succ, mul_nsmul', hu' i, hu.2 i]
  have tors : ∀ i, (p ^ (k + 1 + 1)) • u' i = 0 := by
    intro i
    rw [pow_succ, mul_nsmul, top i, hp1 i]
  have push : ∀ a : ι → ZMod (p ^ (k + 1 + 1)), p • TorsionCombination p (k + 1 + 1) u' a =
      TorsionCombination p (k + 1) u (fun i => ((a i).val : ZMod (p ^ (k + 1)))) := by
    intro a
    simp only [TorsionCombination, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, hu' i]
    exact nsmul_eq_nsmul_of_zmod_eq (hu.1.1 i) (ZMod.natCast_zmod_val _).symm
  refine ⟨u', ⟨⟨tors, fun a ha => ?_, fun x hx => ?_⟩, top⟩, hu'⟩
  · have h2 := push a
    rw [ha, smul_zero] at h2
    have h3 := hu.1.2.1 _ h2.symm
    have hdv : ∀ i, p ^ (k + 1) ∣ (a i).val := fun i =>
      (ZMod.natCast_eq_zero_iff _ _).1 (congrFun h3 i)
    choose b hb using hdv
    have h4 : TorsionCombination p 1 u1 (fun i => (b i : ZMod (p ^ 1))) = 0 := by
      rw [← ha]
      simp only [TorsionCombination]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb i, mul_nsmul, top i]
      exact nsmul_eq_nsmul_of_zmod_eq (h1.1 i) (ZMod.natCast_zmod_val _)
    have h5 := h1.2.1 _ h4
    funext i
    have h6 : p ^ 1 ∣ b i := (ZMod.natCast_eq_zero_iff _ _).1 (congrFun h5 i)
    obtain ⟨c, hc⟩ := h6
    rw [Pi.zero_apply, ← ZMod.natCast_zmod_val (a i), hb i, hc, ZMod.natCast_eq_zero_iff]
    exact ⟨c, by ring⟩
  · have hpx : (p ^ (k + 1)) • (p • x) = 0 := by
      rw [← mul_nsmul', ← pow_succ]
      exact hx
    obtain ⟨a, ha⟩ := hu.1.2.2 _ hpx
    have hsum : ∑ i, p • ((a i).val • u' i) = TorsionCombination p (k + 1) u a :=
      Finset.sum_congr rfl fun i _ => by rw [smul_comm, hu' i]
    have hy : (p ^ 1) • (x - ∑ i, (a i).val • u' i) = 0 := by
      rw [pow_one, smul_sub, Finset.smul_sum, hsum, ha, sub_self]
    obtain ⟨b, hb⟩ := h1.2.2 _ hy
    refine ⟨fun i => (((a i).val + p ^ (k + 1) * (b i).val : ℕ) : ZMod (p ^ (k + 1 + 1))), ?_⟩
    have hxy : x = ∑ i, (a i).val • u' i + (x - ∑ i, (a i).val • u' i) :=
      (add_sub_cancel _ _).symm
    rw [hxy, ← hb]
    simp only [TorsionCombination]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_nsmul_of_zmod_eq (tors i) (ZMod.natCast_zmod_val _), add_nsmul, mul_nsmul, top i]

theorem exists_compatible_primePowTorsionBasis (E : Pic0Tors K F (p ^ 1) ≃+ (ι → ZMod (p ^ 1)))
    (hdiv : ∀ x : PicardZero K F, ∃ y, p • y = x) :
    ∃ L : ℕ → ι → PicardZero K F, (∀ n i, (p ^ n) • L n i = 0) ∧ (∀ n i, p • L (n + 1) i = L n i) ∧
      ∀ k, IsPrimePowTorsionBasis p (k + 1) (L (k + 1)) := by
  set u1 : ι → PicardZero K F := fun i => ((E.symm (Pi.single i 1) : Pic0Tors K F (p ^ 1)) : PicardZero K F)
    with hu1
  have h1 : IsPrimePowTorsionBasis p 1 u1 := isPrimePowTorsionBasis_one p E
  let S : ∀ k : ℕ, {u : ι → PicardZero K F // IsPrimePowTorsionBasis p (k + 1) u ∧ ∀ i, (p ^ k) • u i = u1 i} :=
    fun k => Nat.rec
      (motive := fun k => {u : ι → PicardZero K F // IsPrimePowTorsionBasis p (k + 1) u ∧ ∀ i, (p ^ k) • u i = u1 i})
      ⟨u1, h1, fun i => by rw [pow_zero, one_nsmul]⟩
      (fun k u => ⟨Classical.choose (exists_torsion_basis_succ_level p u1 h1 hdiv k u.1 u.2),
        (Classical.choose_spec (exists_torsion_basis_succ_level p u1 h1 hdiv k u.1 u.2)).1⟩) k
  let L : ℕ → ι → PicardZero K F := fun n => match n with
    | 0 => 0
    | k + 1 => (S k).1
  refine ⟨L, ?_, ?_, fun k => (S k).2.1⟩
  · intro n i
    cases n with
    | zero => show (p ^ 0) • (0 : PicardZero K F) = 0; rw [smul_zero]
    | succ k => exact (S k).2.1.1 i
  · intro n i
    cases n with
    | zero => show p • u1 i = 0; simpa using h1.1 i
    | succ k => exact (Classical.choose_spec (exists_torsion_basis_succ_level p u1 h1 hdiv k (S k).1 (S k).2)).2 i

end A

end V
end PadicSections
