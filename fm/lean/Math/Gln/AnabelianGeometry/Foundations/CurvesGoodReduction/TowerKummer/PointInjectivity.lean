import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.KummerStep
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace V

open B

def UniformizersAndDivisorsExist : Prop :=
  ∀ (K FK : Type) [Field K] [Field FK] [Algebra K FK], IsFunField K FK →
    (∀ V : HPlace K FK, ∃ t : FK, IsUnif V t) ∧ ∀ f : FK, f ≠ 0 → ∃ D : HDiv K FK, IsDivOf K FK f D

def RiemannRochDimAddEffectiveLe : Prop :=
  ∀ (K FK : Type) [Field K] [Field FK] [Algebra K FK], IsFunField K FK → ∀ g : ℤ,
    IsGenus K FK g → ∀ D E : HDiv K FK, 0 ≤ E →
      (Module.finrank K (LSp (D + E)) : ℤ) ≤ Module.finrank K (LSp D) + E.deg

section Lem
variable {K FK : Type} [Field K] [Field FK] [Algebra K FK]

theorem divisor_deg_add₁₉ (A B : HDiv K FK) : (A + B).deg = A.deg + B.deg :=
  map_add (degHom K FK) A B

theorem divisor_deg_sub₁₅ (A B : HDiv K FK) : (A - B).deg = A.deg - B.deg :=
  map_sub (degHom K FK) A B

theorem divisor_deg_neg₅ (A : HDiv K FK) : (-A).deg = -A.deg :=
  map_neg (degHom K FK) A

theorem divisor_deg_single₁₁ (P : HPlace K FK) (n : ℤ) :
    HDiv.deg (Finsupp.single P n : HDiv K FK) = n * (P.deg : ℤ) := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem divisor_deg_nonneg₂ {E : HDiv K FK} (hE : 0 ≤ E) : 0 ≤ E.deg := by
  unfold HDiv.deg
  exact Finset.sum_nonneg fun V _ => mul_nonneg (hE V) (Nat.cast_nonneg _)

theorem inL_mono₆ {A B : HDiv K FK} (hAB : A ≤ B) {f : FK} (hf : InL A f) : InL B f :=
  fun V t ht => (hf V t ht).trans ((valuation_uniformizer_zpow_le_iff₃ V ht _ _).2 (by have := hAB V; omega))

theorem riemannRochSpace_mono₉ {A B : HDiv K FK} (hAB : A ≤ B) : LSp A ≤ LSp B :=
  Submodule.span_mono fun _ hf => inL_mono₆ hAB hf

theorem finrank_riemannRochSpace_mono {g : ℤ} (hg : IsGenus K FK g) {A B : HDiv K FK} (hAB : A ≤ B) :
    Module.finrank K (LSp A) ≤ Module.finrank K (LSp B) := by
  haveI := (hg.1 B).1
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion (riemannRochSpace_mono₉ hAB))
    (Submodule.inclusion_injective _)

theorem inL_sub_mul_of_isDivOf₄ {f x : FK} {D D' : HDiv K FK} (hf : IsDivOf K FK f D') (hx : InL D x) :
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

theorem isDivOf_inv₁₇ {f : FK} {D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    IsDivOf K FK f⁻¹ (-D') := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

def RiemannRochSpaceMulMap {f : FK} {D D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    LSp D →ₗ[K] LSp (D - D') where
  toFun x := ⟨f * x, mem_of_InL (inL_sub_mul_of_isDivOf₄ hf (inL_of_mem_LSp₂ x.2))⟩
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp

theorem finrank_riemannRochSpace_le_sub_principal {f : FK} (hf0 : f ≠ 0) {D D' : HDiv K FK} (hf : IsDivOf K FK f D')
    (hfin : FiniteDimensional K (LSp (D - D'))) :
    Module.finrank K (LSp D) ≤ Module.finrank K (LSp (D - D')) := by
  refine LinearMap.finrank_le_finrank_of_injective (f := RiemannRochSpaceMulMap hf) ?_
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [RiemannRochSpaceMulMap, LinearMap.coe_mk, AddHom.coe_mk] at h
  exact Subtype.ext (mul_left_cancel₀ hf0 h)

theorem finrank_riemannRochSpace_eq_sub_principal {g : ℤ} (hg : IsGenus K FK g) {f : FK} (hf0 : f ≠ 0) (D : HDiv K FK)
    {D' : HDiv K FK} (hf : IsDivOf K FK f D') :
    Module.finrank K (LSp D) = Module.finrank K (LSp (D - D')) := by
  refine le_antisymm (finrank_riemannRochSpace_le_sub_principal hf0 hf (hg.1 _).1) ?_
  have h := finrank_riemannRochSpace_le_sub_principal (D := D - D') (inv_ne_zero hf0) (isDivOf_inv₁₇ hf)
    (by rw [sub_neg_eq_add, sub_add_cancel]; exact (hg.1 _).1)
  rwa [sub_neg_eq_add, sub_add_cancel] at h

theorem deg_eq_zero_of_isDivOf_of_isGenus {g : ℤ} (hg : IsGenus K FK g) {f : FK} (hf0 : f ≠ 0) {D' : HDiv K FK}
    (hf : IsDivOf K FK f D') : D'.deg = 0 := by
  obtain ⟨D₀, hD₀⟩ := hg.2
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (finrank_riemannRochSpace_eq_sub_principal hg hf0 D₀ hf)
  have h2 := congrArg (Nat.cast : ℕ → ℤ)
    (finrank_riemannRochSpace_eq_sub_principal hg (inv_ne_zero hf0) D₀ (isDivOf_inv₁₇ hf))
  have l1 := (hg.1 (D₀ - D')).2
  have l2 := (hg.1 (D₀ - -D')).2
  rw [divisor_deg_sub₁₅] at l1
  rw [divisor_deg_sub₁₅, divisor_deg_neg₅] at l2
  omega

end Lem

section H
variable {K FK : Type} [Field K] [Field FK] [Algebra K FK]

theorem pow_inL_single_of_simple_pole {P Q : HPlace K FK} (hPQ : P ≠ Q) {h : FK}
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

theorem transcendental_of_isDivOf_single_sub_single₂ (hFF : IsFunField K FK) {Q P : HPlace K FK} (hPQ : P ≠ Q) {t : FK}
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

theorem linearIndependent_pow_of_transcendental₁₀ {h : FK} (htr : Transcendental K h) :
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

theorem succ_le_finrank_riemannRochSpace_single {g : ℤ} (hg : IsGenus K FK g) {P Q : HPlace K FK} (hPQ : P ≠ Q) {h : FK}
    (hdiv : IsDivOf K FK h (Finsupp.single P 1 - Finsupp.single Q 1))
    (hli : LinearIndependent K (fun i : ℕ => h ^ i)) (n : ℕ) :
    n + 1 ≤ Module.finrank K (LSp (Finsupp.single Q (n : ℤ))) := by
  haveI := (hg.1 (Finsupp.single Q (n : ℤ))).1
  let v : Fin (n + 1) → LSp (Finsupp.single Q (n : ℤ)) := fun j =>
    ⟨h ^ (j : ℕ), mem_of_InL (pow_inL_single_of_simple_pole hPQ hdiv (Nat.lt_succ_iff.1 j.2))⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp (LSp (Finsupp.single Q (n : ℤ))).subtype
    exact hli.comp (fun j : Fin (n + 1) => (j : ℕ)) Fin.val_injective
  simpa using hv.fintype_card_le_finrank

end H

section Main
variable {K FK : Type} [Field K] [Field FK] [Algebra K FK]

theorem exists_vanishing_mem_of_powers_independent {R : HPlace K FK} (hR : 1 ≤ R.deg) {h : FK} (hh : h ∈ R.1)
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

theorem degreeOnePlacesInjectPic_of_dimAddEffectiveLe (hB : UniformizersAndDivisorsExist) (hA : RiemannRochDimAddEffectiveLe) : DegreeOnePlacesInjectPic := by
  classical
  intro K FK _ _ _ hFF g hg hg1 P Q hP hQ hPQprin
  by_contra hne
  obtain ⟨hu, hdv⟩ := hB K FK hFF
  obtain ⟨h, hh0, hdiv⟩ := hPQprin
  obtain ⟨tQ, htQ⟩ := hu Q
  have htr := transcendental_of_isDivOf_single_sub_single₂ hFF hne htQ hh0 hdiv
  have hli := linearIndependent_pow_of_transcendental₁₀ htr
  have hlQ := succ_le_finrank_riemannRochSpace_single hg hne hdiv hli
  have hint : ∀ V : HPlace K FK, V ≠ Q → h ∈ V.1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hu V
    rw [← V.1.valuation_le_one_iff, hdiv V t ht]
    have e0 : 0 ≤ ((Finsupp.single P (1 : ℤ) - Finsupp.single Q 1 : HDiv K FK) V) := by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hV)]
      split_ifs <;> omega
    have := (valuation_uniformizer_zpow_le_iff₃ V ht _ 0).2 e0
    simpa using this
  obtain ⟨D₀, hD₀⟩ := hg.2
  set m : ℤ := D₀.deg - (g : ℤ) with hm
  have hR0 := (hg.1 (D₀ - Finsupp.single Q m)).2
  rw [divisor_deg_sub₁₅, divisor_deg_single₁₁, hQ] at hR0
  obtain ⟨f, hfmem, hf0⟩ := (Submodule.ne_bot_iff (LSp (D₀ - Finsupp.single Q m))).1 (by
    intro hbot
    have h0 : Module.finrank K (LSp (D₀ - Finsupp.single Q m)) = 0 := by
      rw [hbot]; exact finrank_bot K FK
    rw [h0] at hR0
    push_cast at hR0
    omega)
  obtain ⟨Df, hDf⟩ := hdv f hf0
  have hDf0 := deg_eq_zero_of_isDivOf_of_isGenus hg hf0 hDf
  have hE : 0 ≤ Df + (D₀ - Finsupp.single Q m) := le_of_InL hu hDf (inL_of_mem_LSp₂ hfmem)
  set E := Df + (D₀ - Finsupp.single Q m) with hEdef
  have hEdeg : E.deg = g := by
    rw [hEdef, divisor_deg_add₁₉, divisor_deg_sub₁₅, divisor_deg_single₁₁, hQ, hDf0]; omega
  have hD₁ : D₀ - -Df = Finsupp.single Q m + E := by rw [hEdef]; abel
  have hl1 := finrank_riemannRochSpace_eq_sub_principal hg (inv_ne_zero hf0) D₀ (isDivOf_inv₁₇ hDf)
  rw [hD₁] at hl1
  have hup : ∀ E' : HDiv K FK, 0 ≤ E' →
      (Module.finrank K (LSp (Finsupp.single Q m + E + E')) : ℤ) ≤ D₀.deg + 1 - g + E'.deg := by
    intro E' hE'
    have := hA K FK hFF (g : ℤ) hg (Finsupp.single Q m + E) E' hE'
    rw [← hl1] at this
    omega
  obtain ⟨R, hER, hRdeg⟩ : ∃ R : HPlace K FK, 1 ≤ E R ∧ 1 ≤ R.deg := by
    by_contra hno
    push Not at hno
    have h0 : E.deg = 0 := by
      unfold HDiv.deg
      refine Finset.sum_eq_zero fun V _ => ?_
      rcases lt_or_ge (E V) 1 with h1 | h1
      · have : E V = 0 := le_antisymm (by omega) (hE V)
        simp [this]
      · have := hno V h1
        simp [Nat.lt_one_iff.1 this]
    omega
  have hk : m ≤ (m.toNat : ℤ) := Int.self_le_toNat m
  set k : ℕ := m.toNat
  have hkm : 0 ≤ Finsupp.single Q ((k : ℤ) - m) := by
    intro V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
    split_ifs <;> omega
  by_cases hRQ : R = Q
  · rw [hRQ] at hER
    have hup' := hup _ hkm
    have heq : Finsupp.single Q m + E + Finsupp.single Q ((k : ℤ) - m) = Finsupp.single Q (k : ℤ) + E := by
      rw [add_right_comm]
      congr 1
      rw [← Finsupp.single_add]
      congr 1
      ring
    rw [heq, divisor_deg_single₁₁, hQ] at hup'
    have hle : Finsupp.single Q (((k + 1 : ℕ) : ℤ)) ≤ Finsupp.single Q (k : ℤ) + E := by
      intro V
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      have : 0 ≤ E V := by simpa using hE V
      split_ifs with hV
      · subst hV; push_cast; omega
      · omega
    have h1 := finrank_riemannRochSpace_mono hg hle
    have h2 := hlQ (k + 1)
    omega
  · have hhR := hint R hRQ
    obtain ⟨y, hy0, hyR, hyV⟩ := exists_vanishing_mem_of_powers_independent hRdeg hhR hli
    obtain ⟨Dy, hDy⟩ := hdv y hy0
    have hDy0 := deg_eq_zero_of_isDivOf_of_isGenus hg hy0 hDy
    have hDyV : ∀ V : HPlace K FK, V ≠ Q → 0 ≤ Dy V := by
      intro V hV
      obtain ⟨t, ht⟩ := hu V
      have h1 : V.1.valuation y ≤ 1 := (V.1.valuation_le_one_iff _).2 (hyV V (hint V hV))
      rw [hDy V t ht] at h1
      exact (valuation_uniformizer_zpow_le_iff₃ V ht (Dy V) 0).1 (by simpa using h1)
    have hDyR : 1 ≤ Dy R := by
      obtain ⟨t, ht⟩ := hu R
      have h1 := hyR
      rw [hDy R t ht] at h1
      by_contra hlt
      have h2 := (valuation_uniformizer_zpow_le_iff₃ R ht 0 (Dy R)).2 (by omega)
      rw [zpow_zero] at h2
      exact absurd h1 (not_lt.2 h2)
    set e : ℤ := -(Dy Q) with he
    set Z := Dy + Finsupp.single Q e with hZ
    have hZR : Z R = Dy R := by simp [hZ, Finsupp.single_apply, Ne.symm hRQ]
    have hZ0 : 0 ≤ Z := by
      intro V
      simp only [hZ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finsupp.coe_zero,
        Pi.zero_apply]
      split_ifs with hQV
      · subst hQV; omega
      · have := hDyV V (Ne.symm hQV); omega
    have hZdeg : Z.deg = e := by
      rw [hZ, divisor_deg_add₁₉, divisor_deg_single₁₁, hQ, hDy0]; ring
    have he0 : 0 ≤ e := hZdeg ▸ divisor_deg_nonneg₂ hZ0
    have hE'0 : 0 ≤ Finsupp.single Q ((k : ℤ) - m) + Z - Finsupp.single R 1 := by
      intro V
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_apply,
        Finsupp.coe_zero, Pi.zero_apply]
      have hZV : 0 ≤ Z V := by simpa using hZ0 V
      split_ifs with h1 h2 h2
      · exact absurd (h2.trans h1.symm) hRQ
      · omega
      · subst h2; omega
      · omega
    have hup' := hup _ hE'0
    have heq : Finsupp.single Q m + E + (Finsupp.single Q ((k : ℤ) - m) + Z - Finsupp.single R 1) =
        Finsupp.single Q (k : ℤ) + Z + (E - Finsupp.single R 1) := by
      have : Finsupp.single Q (k : ℤ) = Finsupp.single Q m + Finsupp.single Q ((k : ℤ) - m) := by
        rw [← Finsupp.single_add]; congr 1; ring
      rw [this]; abel
    rw [heq, divisor_deg_sub₁₅, divisor_deg_add₁₉, divisor_deg_single₁₁, divisor_deg_single₁₁, hQ,
      hZdeg] at hup'
    have hER' : 0 ≤ E - Finsupp.single R 1 := by
      intro V
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      have : 0 ≤ E V := by simpa using hE V
      split_ifs with hV
      · subst hV; omega
      · omega
    have hle : Finsupp.single Q (k : ℤ) + Z ≤ Finsupp.single Q (k : ℤ) + Z + (E - Finsupp.single R 1) :=
      le_add_of_nonneg_right hER'
    have hmono := finrank_riemannRochSpace_mono hg hle
    have hce : ((k + e.toNat : ℕ) : ℤ) = k + e := by push_cast; rw [Int.toNat_of_nonneg he0]
    have hiso := finrank_riemannRochSpace_eq_sub_principal hg (inv_ne_zero hy0)
      (Finsupp.single Q (((k + e.toNat : ℕ) : ℤ))) (isDivOf_inv₁₇ hDy)
    have heq2 : Finsupp.single Q (((k + e.toNat : ℕ) : ℤ)) - -Dy = Finsupp.single Q (k : ℤ) + Z := by
      rw [hZ, sub_neg_eq_add, hce, Finsupp.single_add]; abel
    rw [heq2] at hiso
    have hl := hlQ (k + e.toNat)
    omega

end V
end PadicSections
