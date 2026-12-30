import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.PoleOrderBasis

noncomputable section

namespace PadicSections
namespace G
namespace ValuationDominantTerm

open PadicSections.B PadicSections.G.UniformizerSeriesValues

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem push_fix_inv (u : ConstantPreservingAut₃ k F) {P : HPlace k F} (hP : HPlace.push u P = P) :
    HPlace.push u.inv P = P := by
  conv_lhs => rw [← hP]
  exact HPlace.inv_push u P

theorem map_in_riemannRochSpace_single_of_push_eq (u : ConstantPreservingAut₃ k F) {P : HPlace k F} (hP : HPlace.push u P = P) (j : ℤ) {f : F}
    (hf : InL (Finsupp.single P j) f) : InL (Finsupp.single P j) (u.σ f) := by
  classical
  intro V t ht
  obtain ⟨W, rfl⟩ : ∃ W, HPlace.push u W = V := ⟨_, HPlace.push_inv u V⟩
  have hsame : (Finsupp.single P j : HDiv k F) (HPlace.push u W) = (Finsupp.single P j) W := by
    have : (P = HPlace.push u W) ↔ (P = W) := by
      constructor
      · intro h; rw [← hP] at h; exact HPlace.push_injective u h
      · intro h; rw [h] at hP ⊢; exact hP.symm
    by_cases h : P = W
    · rw [Finsupp.single_apply, Finsupp.single_apply, if_pos h, if_pos (this.2 h)]
    · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg h, if_neg (fun h' => h (this.1 h'))]
  rw [hsame, ← map_zpow₀, HPlace.push_le_iff, map_zpow₀, RingEquiv.symm_apply_apply, map_zpow₀]
  exact hf W _ (IsUnif.of_push u W ht)

theorem push_mem (u : ConstantPreservingAut₃ k F) {P : HPlace k F} (hP : HPlace.push u P = P) (j : ℤ) {f : F}
    (hf : f ∈ LSp (Finsupp.single P j)) : u.σ f ∈ LSp (Finsupp.single P j) :=
  RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.2 (map_in_riemannRochSpace_single_of_push_eq u hP j (RiemannRochSpaceDimensionCount.mem_riemannRochSpace_iff_inL₉.1 hf))

theorem val_push (u : ConstantPreservingAut₃ k F) {x : HPlace k F} (hx : HPlace.push u x = x) {Q : ℕ}
    (hc : ∀ c : k, u.σ (algebraMap k F c) = algebraMap k F (c ^ Q)) {f : F} {c : k}
    (h : HValAt x f c) : HValAt x (u.σ f) (c ^ Q) := by
  unfold HValAt at *
  rw [← hc, ← map_sub]
  have := (HPlace.push_lt_iff u x (u.σ (f - algebraMap k F c)) 1).2 (by simpa using h)
  rw [hx] at this
  simpa using this

theorem val_sum {x : HPlace k F} {ι : Type} (S : Finset ι) (f : ι → F) (c : ι → k)
    (h : ∀ i ∈ S, HValAt x (f i) (c i)) : HValAt x (∑ i ∈ S, f i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using val_const x 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact val_add (h a (Finset.mem_insert_self a S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem val_pow {x : HPlace k F} {f : F} {c : k} (h : HValAt x f c) (n : ℕ) :
    HValAt x (f ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using val_const x 1
  | succ n ih => rw [pow_succ, pow_succ]; exact val_mul ih h

theorem kernel [IsAlgClosed k] {p e : ℕ} [Fact p.Prime] [CharP F p]
    (R T : Submodule k F) [FiniteDimensional k R] [FiniteDimensional k T] {M : ℕ} (s : Fin M → F)
    (hs : ∀ i, ∀ h ∈ R, h ^ (p ^ e) * s i ∈ T)
    (hdim : Module.finrank k T < M * Module.finrank k R) :
    ∃ h : Fin M → F, (∀ i, h i ∈ R) ∧ (∃ i, h i ≠ 0) ∧ ∑ i, h i ^ (p ^ e) * s i = 0 := by
  classical
  have hr : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let b := Module.finBasis k R
  let v : Fin M × Fin (Module.finrank k R) → F := fun il => (b il.2 : F) ^ (p ^ e) * s il.1
  have hv : ∀ il, v il ∈ T := fun il => hs il.1 _ (b il.2).2
  let Ψ : (Fin M × Fin (Module.finrank k R) → k) →ₗ[k] T :=
    LinearMap.codRestrict T (Fintype.linearCombination k v) (fun c => by
      rw [Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun il _ => Submodule.smul_mem _ _ (hv il))
  have hker : LinearMap.ker Ψ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hdim
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hΨ : ∑ il, c il • v il = 0 := by
    have := congrArg Subtype.val (LinearMap.mem_ker.1 hc)
    simpa [Ψ, Fintype.linearCombination_apply] using this
  choose d hd using fun il => IsAlgClosed.exists_pow_nat_eq (c il) hr
  refine ⟨fun i => ∑ l, d (i, l) • (b l : F), fun i => ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (b l).2
  · by_contra hall
    push_neg at hall
    apply hc0
    funext il
    have hi := hall il.1
    have h1 : ∑ l, d (il.1, l) • b l = 0 := by
      apply Subtype.ext; simpa using hi
    have h2 := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ h1 il.2
    rw [← hd il, h2, zero_pow hr.ne']; rfl
  · have hpow : ∀ i, (∑ l, d (i, l) • (b l : F)) ^ (p ^ e) = ∑ l, c (i, l) • (b l : F) ^ (p ^ e) := by
      intro i
      rw [sum_pow_char_pow]
      congr 1; funext l
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, hd]
    simp_rw [hpow, Finset.sum_mul]
    rw [← hΨ, Fintype.sum_prod_type]
    congr 1; funext i; congr 1; funext l
    simp [v, smul_mul_assoc]

theorem zpow_neg_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Γ} (hw0 : w ≠ 0)
    (hw1 : w < 1) {a b : ℕ} (hab : a < b) : w ^ (-(a : ℤ)) < w ^ (-(b : ℤ)) := by
  have e : w ^ (-(a : ℤ)) = w ^ (-(b : ℤ)) * w ^ (b - a) := by
    rw [← zpow_natCast, ← zpow_add₀ hw0]; congr 1; omega
  rw [e]
  have h1 : w ^ (b - a) < 1 := pow_lt_one₀ zero_le hw1 (by omega)
  have h2 : w ^ (-(b : ℤ)) ≠ 0 := zpow_ne_zero _ hw0
  calc w ^ (-(b : ℤ)) * w ^ (b - a) < w ^ (-(b : ℤ)) * 1 := mul_lt_mul_of_pos_left h1 (zero_lt_iff.2 h2)
    _ = _ := mul_one _

theorem zpow_comb {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Γ} (hw0 : w ≠ 0)
    (a b r : ℕ) : w ^ (-(a : ℤ)) * (w ^ (-(b : ℤ))) ^ r = w ^ (-((a + r * b : ℕ) : ℤ)) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hw0]; congr 1; push_cast; ring

theorem sum_ne_zero {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {ι : Type}
    [DecidableEq ι] (S : Finset ι) (x : ι → F) {i0 : ι} (hi0 : i0 ∈ S) (hx0 : x i0 ≠ 0)
    (hlt : ∀ i ∈ S, i ≠ i0 → v (x i) < v (x i0)) : ∑ i ∈ S, x i ≠ 0 := by
  rw [← Finset.add_sum_erase S x hi0]
  have hv0 : v (x i0) ≠ 0 := (Valuation.ne_zero_iff v).2 hx0
  have h1 : v (∑ i ∈ S.erase i0, x i) < v (x i0) :=
    Valuation.map_sum_lt v hv0 (fun i hi => hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
  have h2 := Valuation.map_add_eq_of_lt_left v h1
  intro h
  rw [h, map_zero] at h2
  exact hv0 h2.symm

end ValuationDominantTerm
end G
end PadicSections
