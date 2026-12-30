import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.PointInjectivity

noncomputable section

universe u

namespace PadicSections
namespace O

open PadicSections.B PadicSections.V

section Lem
variable {K FK : Type u} [Field K] [Field FK] [Algebra K FK]

theorem hDiv_deg_add₃ (A B : HDiv K FK) : (A + B).deg = A.deg + B.deg :=
  map_add (degHom K FK) A B

theorem hDiv_deg_sub₃ (A B : HDiv K FK) : (A - B).deg = A.deg - B.deg :=
  map_sub (degHom K FK) A B

theorem hDiv_deg_neg (A : HDiv K FK) : (-A).deg = -A.deg :=
  map_neg (degHom K FK) A

theorem hDiv_deg_single₂ (P : HPlace K FK) (n : ℤ) :
    HDiv.deg (Finsupp.single P n : HDiv K FK) = n * (P.deg : ℤ) := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem hDiv_deg_nonneg_of_nonneg {E : HDiv K FK} (hE : 0 ≤ E) : 0 ≤ E.deg := by
  unfold HDiv.deg
  exact Finset.sum_nonneg fun V _ => mul_nonneg (hE V) (Nat.cast_nonneg _)

theorem inL_mono_of_le₂ {A B : HDiv K FK} (hAB : A ≤ B) {f : FK} (hf : InL A f) : InL B f :=
  fun V t ht => (hf V t ht).trans ((valuation_uniformizer_zpow_le_iff₃ V ht _ _).2 (by have := hAB V; omega))

theorem lSp_mono_of_le₂ {A B : HDiv K FK} (hAB : A ≤ B) : LSp A ≤ LSp B :=
  Submodule.span_mono fun _ hf => inL_mono_of_le₂ hAB hf

theorem finrank_lSp_mono {g : ℤ} (hg : IsGenus K FK g) {A B : HDiv K FK} (hAB : A ≤ B) :
    Module.finrank K (LSp A) ≤ Module.finrank K (LSp B) := by
  haveI := (hg.1 B).1
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion (lSp_mono_of_le₂ hAB))
    (Submodule.inclusion_injective _)

theorem inL_sub_mul_of_isDivOf₃ {f x : FK} {D D' : HDiv K FK} (hf : IsDivOf K FK f D') (hx : InL D x) :
    InL (D - D') (f * x) := by
  intro V t ht
  rw [map_mul, hf V t ht]
  calc V.1.valuation t ^ D' V * V.1.valuation x
      ≤ V.1.valuation t ^ D' V * V.1.valuation t ^ (-(D V)) := by gcongr; exact hx V t ht
    _ = V.1.valuation t ^ (-((D - D') V)) := by
      rw [← zpow_add₀ (Voc_unif_ne_zero V ht)]
      congr 1
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      ring

theorem isDivOf_inv_neg₁₁ {f : FK} {D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    IsDivOf K FK f⁻¹ (-D') := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

def RiemannRochMulMap {f : FK} {D D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    LSp D →ₗ[K] LSp (D - D') where
  toFun x := ⟨f * x, mem_of_InL (inL_sub_mul_of_isDivOf₃ hf (inL_of_mem_LSp₂ x.2))⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp

theorem finrank_lSp_le_sub_principal {f : FK} (hf0 : f ≠ 0) {D D' : HDiv K FK} (hf : IsDivOf K FK f D')
    (hfin : FiniteDimensional K (LSp (D - D'))) :
    Module.finrank K (LSp D) ≤ Module.finrank K (LSp (D - D')) := by
  refine LinearMap.finrank_le_finrank_of_injective (f := RiemannRochMulMap hf) ?_
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [RiemannRochMulMap, LinearMap.coe_mk, AddHom.coe_mk] at h
  exact Subtype.ext (mul_left_cancel₀ hf0 h)

theorem finrank_lSp_eq_sub_principal {g : ℤ} (hg : IsGenus K FK g) {f : FK} (hf0 : f ≠ 0) (D : HDiv K FK)
    {D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    Module.finrank K (LSp D) = Module.finrank K (LSp (D - D')) := by
  refine le_antisymm (finrank_lSp_le_sub_principal hf0 hf (hg.1 _).1) ?_
  have h := finrank_lSp_le_sub_principal (D := D - D') (inv_ne_zero hf0) (isDivOf_inv_neg₁₁ hf)
    (by rw [sub_neg_eq_add, sub_add_cancel]; exact (hg.1 _).1)
  rwa [sub_neg_eq_add, sub_add_cancel] at h

theorem deg_eq_zero_of_isDivOf₄ {g : ℤ} (hg : IsGenus K FK g) {f : FK} (hf0 : f ≠ 0) {D' : HDiv K FK}
    (hf : IsDivOf K FK f D') : D'.deg = 0 := by
  obtain ⟨D₀, hD₀⟩ := hg.2
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (finrank_lSp_eq_sub_principal hg hf0 D₀ hf)
  have h2 := congrArg (Nat.cast : ℕ → ℤ)
    (finrank_lSp_eq_sub_principal hg (inv_ne_zero hf0) D₀ (isDivOf_inv_neg₁₁ hf))
  have l1 := (hg.1 (D₀ - D')).2
  have l2 := (hg.1 (D₀ - -D')).2
  rw [hDiv_deg_sub₃] at l1
  rw [hDiv_deg_sub₃, hDiv_deg_neg] at l2
  omega

end Lem

section H
variable {K FK : Type u} [Field K] [Field FK] [Algebra K FK]

theorem pow_InL {P Q : HPlace K FK} (hPQ : P ≠ Q) {h : FK}
    (hdiv : IsDivOf K FK h (Finsupp.single P 1 - Finsupp.single Q 1)) {k n : ℕ} (hkn : k ≤ n) :
    InL (Finsupp.single Q (n : ℤ)) (h ^ k) := by
  classical
  intro V t ht
  rw [map_pow, hdiv V t ht, ← zpow_natCast, ← zpow_mul, valuation_uniformizer_zpow_le_iff₃ V ht]
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;>
    first
    | exact absurd (h2.trans h1.symm) hPQ
    | (have := (Nat.cast_le (α := ℤ)).2 hkn; have := Nat.cast_nonneg (α := ℤ) k; linarith)

theorem transcendental_of_isDivOf_single_sub_single (hFF : IsFunField K FK) {Q P : HPlace K FK} (hPQ : P ≠ Q) {t : FK}
    (ht : IsUnif Q t) {h : FK} (hh0 : h ≠ 0)
    (hdiv : IsDivOf K FK h (Finsupp.single P 1 - Finsupp.single Q 1)) : Transcendental K h := by
  intro halg
  obtain ⟨c, rfl⟩ := hFF.2.2 _ halg
  have hc : c ≠ 0 := by rintro rfl; exact hh0 (map_zero _)
  have h1 := hdiv Q t ht
  rw [place_valuation_algebraMap_eq_one₂₆ Q hc] at h1
  have e : ((Finsupp.single P (1 : ℤ) - Finsupp.single Q 1 : HDiv K FK) Q) = -1 := by
    simp [Finsupp.single_apply, hPQ]
  rw [e, zpow_neg, zpow_one] at h1
  have h2 : Q.1.valuation t = 1 := by
    have := congrArg (·⁻¹) h1
    simpa using this.symm
  exact absurd ht.1 (by rw [h2]; exact lt_irrefl _)

theorem linearIndependent_pow_of_transcendental₉ {h : FK} (htr : Transcendental K h) :
    LinearIndependent K (fun i : ℕ => h ^ i) := by
  classical
  have hinj := (transcendental_iff_injective).1 htr
  rw [linearIndependent_iff']
  intro s c hs i hi
  have hp : (∑ j ∈ s, Polynomial.monomial j (c j)) = 0 := by
    apply hinj
    rw [map_zero, map_sum, ← hs]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.aeval_monomial, Algebra.smul_def]
  have := congrArg (fun q => Polynomial.coeff q i) hp
  simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, hi] using this

theorem succ_le_finrank_lSp_single {g : ℤ} (hg : IsGenus K FK g) {P Q : HPlace K FK} (hPQ : P ≠ Q) {h : FK}
    (hdiv : IsDivOf K FK h (Finsupp.single P 1 - Finsupp.single Q 1))
    (hli : LinearIndependent K (fun i : ℕ => h ^ i)) (n : ℕ) :
    n + 1 ≤ Module.finrank K (LSp (Finsupp.single Q (n : ℤ))) := by
  haveI := (hg.1 (Finsupp.single Q (n : ℤ))).1
  let v : Fin (n + 1) → LSp (Finsupp.single Q (n : ℤ)) := fun j =>
    ⟨h ^ (j : ℕ), mem_of_InL (pow_InL hPQ hdiv (Nat.lt_succ_iff.1 j.2))⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp (LSp (Finsupp.single Q (n : ℤ))).subtype
    exact hli.comp (fun j : Fin (n + 1) => (j : ℕ)) Fin.val_injective
  simpa using hv.fintype_card_le_finrank

end H

section Main
variable {K FK : Type u} [Field K] [Field FK] [Algebra K FK]

theorem exists_ne_zero_valuation_lt_one_mem_of_mem {R : HPlace K FK} (hR : 1 ≤ R.deg) {h : FK} (hh : h ∈ R.1)
    (hli : LinearIndependent K (fun i : ℕ => h ^ i)) :
    ∃ y : FK, y ≠ 0 ∧ R.1.valuation y < 1 ∧ ∀ V : HPlace K FK, h ∈ V.1 → y ∈ V.1 := by
  classical
  let N := (R.max).comap R.ring.subtype
  have hpow : ∀ j : ℕ, h ^ j ∈ R.ring := fun j => by
    show h ^ j ∈ R.1
    exact R.1.pow_mem hh j
  let x : Fin (R.deg + 1) → R.ring := fun j => ⟨h ^ (j : ℕ), hpow j⟩
  let w : Fin (R.deg + 1) → R.ring ⧸ N := fun j => N.mkQ (x j)
  haveI : Module.Finite K (R.ring ⧸ N) := Module.finite_of_finrank_pos (by exact hR)
  have hnot : ¬ LinearIndependent K w := by
    intro hw
    have h1 : Fintype.card (Fin (R.deg + 1)) ≤ R.deg := hw.fintype_card_le_finrank
    simp at h1
  obtain ⟨c, hc, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.1 hnot
  refine ⟨∑ j, c j • h ^ (j : ℕ), ?_, ?_, ?_⟩
  · intro h0
    have hli' := hli.comp (fun j : Fin (R.deg + 1) => (j : ℕ)) Fin.val_injective
    exact hj₀ (Fintype.linearIndependent_iff.1 hli' c h0 j₀)
  · have hc' : N.mkQ (∑ j, c j • x j) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      exact hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hc'
    have e : (R.ring.subtype (∑ j, c j • x j)) = ∑ j, c j • h ^ (j : ℕ) := by
      rw [map_sum]
      simp [x]
    rw [e] at hc'
    exact hc'
  · intro V hV
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact V.1.mul_mem _ _ (V.2.1 _) (V.1.pow_mem hV _)

end Main

end O
end PadicSections
