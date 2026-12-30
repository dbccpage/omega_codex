import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.DimensionGrowth
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.ClosedConstants

noncomputable section

universe u

namespace PadicSections
namespace O

open PadicSections.B PadicSections.V

section At
variable {K FK : Type u} [Field K] [Field FK] [Algebra K FK]

theorem finrank_lSp_add_le_add_deg {g : ℤ} (hg : IsGenus K FK g) (hu : ∀ V : HPlace K FK, ∃ t : FK, IsUnif V t)
    (hfin : ∀ V : HPlace K FK, FiniteDimensional K (V.ring ⧸ (V.max).comap V.ring.subtype))
    (D E : HDiv K FK) (hE : 0 ≤ E) :
    (Module.finrank K (LSp (D + E)) : ℤ) ≤ Module.finrank K (LSp D) + E.deg := by
  classical
  induction E using Finsupp.induction generalizing D with
  | zero =>
    rw [add_zero, show HDiv.deg (0 : HDiv K FK) = 0 from map_zero (degHom K FK), add_zero]
  | single_add a b f haf hb ih =>
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 haf
    have hEa := hE a
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hfa, add_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hEa
    have hf0 : 0 ≤ f := by
      intro V
      have := hE V
      by_cases hV : V = a
      · subst hV; simp [hfa]
      · simpa [Finsupp.single_apply, Ne.symm hV] using this
    obtain ⟨t, ht⟩ := hu a
    have h1 := finrank_lSp_add_single_le hg ht (hfin a) (D + f) b.toNat
    rw [Int.toNat_of_nonneg hEa] at h1
    have h2 := ih D hf0
    have e : D + (Finsupp.single a b + f) = (D + f) + Finsupp.single a b := by abel
    rw [e, hDiv_deg_add₃, hDiv_deg_single₂]
    push_cast at h1 ⊢
    linarith


theorem eq_of_single_sub_single_mem_prin (hFF : IsFunField K FK) {g : ℕ} (hg : IsGenus K FK (g : ℤ)) (hg1 : 1 ≤ g)
    (hu : ∀ V : HPlace K FK, ∃ t : FK, IsUnif V t)
    (hdv : ∀ f : FK, f ≠ 0 → ∃ D : HDiv K FK, IsDivOf K FK f D)
    (hA : ∀ D E : HDiv K FK, 0 ≤ E →
      (Module.finrank K (LSp (D + E)) : ℤ) ≤ Module.finrank K (LSp D) + E.deg)
    (P Q : HPlace K FK) (hP : P.deg = 1) (hQ : Q.deg = 1)
    (hPQprin : Finsupp.single P (1 : ℤ) - Finsupp.single Q 1 ∈ Prin K FK) : P = Q := by
  classical
  by_contra hne
  obtain ⟨h, hh0, hdiv⟩ := hPQprin
  obtain ⟨tQ, htQ⟩ := hu Q
  have htr := transcendental_of_isDivOf_single_sub_single hFF hne htQ hh0 hdiv
  have hli := linearIndependent_pow_of_transcendental₉ htr
  have hlQ := succ_le_finrank_lSp_single hg hne hdiv hli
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
  rw [hDiv_deg_sub₃, hDiv_deg_single₂, hQ] at hR0
  obtain ⟨f, hfmem, hf0⟩ := (Submodule.ne_bot_iff (LSp (D₀ - Finsupp.single Q m))).1 (by
    intro hbot
    have h0 : Module.finrank K (LSp (D₀ - Finsupp.single Q m)) = 0 := by
      rw [hbot]; exact finrank_bot K FK
    rw [h0] at hR0
    push_cast at hR0
    omega)
  obtain ⟨Df, hDf⟩ := hdv f hf0
  have hDf0 := deg_eq_zero_of_isDivOf₄ hg hf0 hDf
  have hE : 0 ≤ Df + (D₀ - Finsupp.single Q m) := le_of_InL hu hDf (inL_of_mem_LSp₂ hfmem)
  set E := Df + (D₀ - Finsupp.single Q m) with hEdef
  have hEdeg : E.deg = g := by
    rw [hEdef, hDiv_deg_add₃, hDiv_deg_sub₃, hDiv_deg_single₂, hQ, hDf0]; omega
  have hD₁ : D₀ - -Df = Finsupp.single Q m + E := by rw [hEdef]; abel
  have hl1 := finrank_lSp_eq_sub_principal hg (inv_ne_zero hf0) D₀ (isDivOf_inv_neg₁₁ hDf)
  rw [hD₁] at hl1
  have hup : ∀ E' : HDiv K FK, 0 ≤ E' →
      (Module.finrank K (LSp (Finsupp.single Q m + E + E')) : ℤ) ≤ D₀.deg + 1 - g + E'.deg := by
    intro E' hE'
    have := hA (Finsupp.single Q m + E) E' hE'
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
    rw [heq, hDiv_deg_single₂, hQ] at hup'
    have hle : Finsupp.single Q (((k + 1 : ℕ) : ℤ)) ≤ Finsupp.single Q (k : ℤ) + E := by
      intro V
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      have : 0 ≤ E V := by simpa using hE V
      split_ifs with hV
      · subst hV; push_cast; omega
      · omega
    have h1 := finrank_lSp_mono hg hle
    have h2 := hlQ (k + 1)
    omega
  · have hhR := hint R hRQ
    obtain ⟨y, hy0, hyR, hyV⟩ := exists_ne_zero_valuation_lt_one_mem_of_mem hRdeg hhR hli
    obtain ⟨Dy, hDy⟩ := hdv y hy0
    have hDy0 := deg_eq_zero_of_isDivOf₄ hg hy0 hDy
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
      rw [hZ, hDiv_deg_add₃, hDiv_deg_single₂, hQ, hDy0]; ring
    have he0 : 0 ≤ e := hZdeg ▸ hDiv_deg_nonneg_of_nonneg hZ0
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
    rw [heq, hDiv_deg_sub₃, hDiv_deg_add₃, hDiv_deg_single₂, hDiv_deg_single₂, hQ,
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
    have hmono := finrank_lSp_mono hg hle
    have hce : ((k + e.toNat : ℕ) : ℤ) = k + e := by push_cast; rw [Int.toNat_of_nonneg he0]
    have hiso := finrank_lSp_eq_sub_principal hg (inv_ne_zero hy0)
      (Finsupp.single Q (((k + e.toNat : ℕ) : ℤ))) (isDivOf_inv_neg₁₁ hDy)
    have heq2 : Finsupp.single Q (((k + e.toNat : ℕ) : ℤ)) - -Dy = Finsupp.single Q (k : ℤ) + Z := by
      rw [hZ, sub_neg_eq_add, hce, Finsupp.single_add]; abel
    rw [heq2] at hiso
    have hl := hlQ (k + e.toNat)
    omega


end At

end O
end PadicSections
