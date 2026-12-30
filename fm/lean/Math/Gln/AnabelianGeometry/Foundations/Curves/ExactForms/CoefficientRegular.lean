import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.SpanningFamily
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_parameter_at_genericPoint (hJ6 : J6) (hJR : CurveWithFormFifthStatement) (hCr : PlaceDivisorNinthStatement) (hGv : GenericValuesStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Q : Fin C.g → C.CurvePlace₂)
    (τ : Fin C.g → C.F) (hτ : IsLocalParameterFamily C (k0 K k Ω) Q τ) (P : Fin C.g → C.CurvePlace₂)
    (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (i : Fin C.g) :
    (∃ (c : Ω) (σ : C.F), c ≠ 0 ∧ B.IsUnif (P i) σ ∧ τ i = algebraMap Ω C.F c + σ) ∧
      ∀ l, Q l ≠ P i := by
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hreg : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ (P i).1 := by
    intro f hf
    have h1 := (((hGv p K k Ω hp hU C hC _).2 (P i)).1).mp (hP i)
    exact h1 f (functionsOver_le_of_le C le_sup_left hf)
  have hGp : C.IsGenericPointOver (k0 K k Ω) (P i) := (((hGv p K k Ω hp hU C hC _).2 (P i)).1).mpr hreg
  have hne0 : ∀ l, τ l ≠ 0 := fun l h0 =>
    B.Voc_unif_ne_zero (Q l) (hτ l).2 (by rw [h0, map_zero])
  have hQW : ∀ l, Q l ≠ P i := by
    intro l hl
    refine hGp (τ l) (hτ l).1 (not_mem_image_algebraMap_of_valuation_lt_one (Q l) (τ l) (hτ l).2.1 (hne0 l) _) ⟨hreg _ (hτ l).1, 0,
      (k0 K k Ω).zero_mem, ?_⟩
    rw [map_zero, sub_zero, ← hl]; exact (hτ l).2.1
  refine ⟨?_, hQW⟩
  obtain ⟨s, hs, hsp⟩ := ((hJ6 p K k Ω hp hU C hC _ hCl).2.2 P hP).1 Q
  obtain ⟨u, rd, rp, hRj⟩ := hJR p K k Ω hp hU C hC s hs
  have hrp : rp (P i) = Q i := hsp u rd rp hRj i
  have hvlQ : C.vl (Q i) (τ i) = 0 := value_eq_zero_of_valuation_lt_one₂ (Q i) (τ i) (hτ i).2.1
  have hmemQ : τ i ∈ (Q i).1 := ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le
  have hcr := hCr p K k Ω hp hU C hC s u rd rp hs hRj (P i) (τ i) (hτ i).1 (by rw [hrp]; exact hmemQ)
    (by rw [hrp, hvlQ, map_zero, sub_zero]; exact (hτ i).2)
  refine ⟨C.vl (P i) (τ i), τ i - algebraMap Ω C.F (C.vl (P i) (τ i)), ?_, hcr.1.1, by ring⟩
  intro hc0
  have hσ := hcr.1.1
  rw [hc0, map_zero, sub_zero] at hσ
  refine hGp (τ i) (hτ i).1 (not_mem_image_algebraMap_of_valuation_lt_one (Q i) (τ i) (hτ i).2.1 (hne0 i) _) ⟨hreg _ (hτ i).1, 0,
    (k0 K k Ω).zero_mem, ?_⟩
  rw [map_zero, sub_zero]; exact hσ.1

theorem frobeniusCoeff_regular_of_regular {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (V : C.CurvePlace₂) (σ : C.F) (hσ : B.IsUnif V σ) (c : Ω) (hc : c ≠ 0) (f : C.F)
    (G : Fin p → C.F)
    (hG : (algebraMap Ω C.F c + σ) ^ p * f = ∑ j : Fin p, G j ^ p * (algebraMap Ω C.F c + σ) ^ (j : ℕ))
    (hf : V.1.valuation f ≤ 1) : ∀ j : Fin p, V.1.valuation (G j) ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hσ0 : V.1.valuation σ ≠ 0 := B.Voc_unif_ne_zero V hσ
  have hc1 : V.1.valuation (algebraMap Ω C.F c) = 1 := valuation_const_eq_one₄ V c hc
  have hvt : V.1.valuation (algebraMap Ω C.F c + σ) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hc1]; exact hσ.1), hc1]
  choose r hr using fun (j l : Fin p) =>
    IsAlgClosed.exists_pow_nat_eq (((j : ℕ).choose (l : ℕ) : Ω) * c ^ ((j : ℕ) - (l : ℕ))) hp.pos
  set H : Fin p → C.F := fun l => ∑ j : Fin p, algebraMap Ω C.F (r j l) * G j with hH
  have hsum : ∑ l : Fin p, H l ^ p * σ ^ (l : ℕ) = (algebraMap Ω C.F c + σ) ^ p * f := by
    rw [hG]; exact frobeniusCoeff_reexpand_shift c σ G r hr
  set b : Fin p → C.F := fun l => H l ^ p * σ ^ (l : ℕ) with hb
  have hbord2 : ∀ l, b l ≠ 0 → ∃ n : ℤ, V.1.valuation (H l) = V.1.valuation σ ^ n ∧
      V.1.valuation (b l) = V.1.valuation σ ^ ((p : ℤ) * n + (l : ℕ) + 0) := by
    intro l hl
    have hHl : H l ≠ 0 := fun h0 => hl (by simp [b, h0, zero_pow hp.ne_zero])
    obtain ⟨D, hD⟩ := CapCntZ.div_exists hC.1 hHl
    refine ⟨D V, hD V σ hσ, ?_⟩
    simp only [b, map_mul, map_pow, hD V σ hσ]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hσ0]
    congr 1
    ring
  have hkey := key_valuation_term_le_valuation_sum hσ b 0 (fun l hl => let ⟨n, _, h2⟩ := hbord2 l hl; ⟨n, h2⟩)
  have hvsum : V.1.valuation (∑ l, b l) ≤ 1 := by
    rw [hsum, map_mul, map_pow, hvt, one_pow, one_mul]; exact hf
  have hHj : ∀ l : Fin p, V.1.valuation (H l) ≤ 1 := by
    intro l
    by_cases hH0 : H l = 0
    · rw [hH0, map_zero]; exact zero_le
    have hbl : b l ≠ 0 := mul_ne_zero (pow_ne_zero _ hH0) (pow_ne_zero _ (fun h0 => hσ0 (by rw [h0, map_zero])))
    obtain ⟨n, hn1, hn2⟩ := hbord2 l hbl
    have hle := (hkey l).trans hvsum
    rw [hn2, ← zpow_zero (V.1.valuation σ), valuation_unif_zpow_le_iff₄ hσ] at hle
    have hl1 := l.2
    have hn : 0 ≤ n := by
      by_contra hcon
      push Not at hcon
      have : (p : ℤ) * n ≤ -(p : ℤ) := by nlinarith
      omega
    rw [hn1, ← zpow_zero (V.1.valuation σ)]
    exact (valuation_unif_zpow_le_iff₄ hσ _ _).2 hn
  have hr0 : ∀ j l : Fin p, (j : ℕ) < l → r j l = 0 := by
    intro j l hjl
    have := hr j l
    rw [Nat.choose_eq_zero_of_lt hjl, Nat.cast_zero, zero_mul] at this
    exact pow_eq_zero_iff hp.ne_zero |>.mp this
  have hr1 : ∀ j : Fin p, r j j = 1 := by
    intro j
    have h1 := hr j j
    rw [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul] at h1
    have h2 : (r j j - 1) ^ p = 0 := by rw [sub_pow_char, h1, one_pow, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff hp.ne_zero |>.mp h2)
  have hvr : ∀ j l : Fin p, V.1.valuation (algebraMap Ω C.F (r j l)) ≤ 1 :=
    fun j l => (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have main : ∀ d : ℕ, ∀ j : Fin p, p - 1 - (j : ℕ) = d → V.1.valuation (G j) ≤ 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hd
      have hsplit := Finset.add_sum_erase Finset.univ (fun j' => algebraMap Ω C.F (r j' j) * G j')
        (Finset.mem_univ j)
      rw [hr1, map_one, one_mul] at hsplit
      have hGj : G j = H j - ∑ j' ∈ Finset.univ.erase j, algebraMap Ω C.F (r j' j) * G j' := by
        rw [hH]; simp only; rw [← hsplit]; ring
      have hS : V.1.valuation (∑ j' ∈ Finset.univ.erase j, algebraMap Ω C.F (r j' j) * G j') ≤ 1 := by
        refine Valuation.map_sum_le _ fun j' hj' => ?_
        have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · rw [hr0 j' j hlt, map_zero, zero_mul, map_zero]; exact zero_le
        · rw [map_mul]
          have hlt' : p - 1 - (j' : ℕ) < d := by have := j'.2; omega
          exact (mul_le_of_le_one_left' (hvr j' j)).trans (ih _ hlt' j' rfl)
      rw [hGj]
      exact (Valuation.map_sub _ _ _).trans (max_le (hHj j) hS)
  exact fun j => main _ j rfl

theorem frobeniusCoeffRegularGeneric_holds (hJ6 : J6) (hJR : CurveWithFormFifthStatement) (hCr : PlaceDivisorNinthStatement) (hGv : GenericValuesStatement) : FrobeniusCoeffRegularGeneric := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ τ hτ P hP f hf i j
  obtain ⟨⟨c, σ, hc, hσ, hτeq⟩, hQW⟩ := exists_parameter_at_genericPoint hJ6 hJR hCr hGv hp hU hC Q τ hτ P hP i
  obtain ⟨Δ⟩ := PadicSections.G.Mv.derivationStatement_holds p K k Ω hp hU C hC
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hdτ : Δ.dr (τ i) ≠ 0 := by
    intro h0
    have := Δ.hK (Q i) (τ i) (hτ i).2
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero (Q i) (hτ i).2) this.symm
  have hex : ∃ a : Fin p → C.F, τ i ^ p * f = ∑ l, a l ^ p * τ i ^ (l : ℕ) :=
    (hDe2.2.1 (τ i) hdτ (τ i ^ p * f)).exists
  have hGdef : τ i ^ p * f = ∑ l, FrobeniusBasisCoeff p (τ i) f l ^ p * τ i ^ (l : ℕ) := by
    unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hG' : (algebraMap Ω C.F c + σ) ^ p * f =
      ∑ l : Fin p, FrobeniusBasisCoeff p (τ i) f l ^ p * (algebraMap Ω C.F c + σ) ^ (l : ℕ) := by
    rw [← hτeq]; exact hGdef
  have hEQ : C.PlaceSumDivisor₂ Q (P i) = 0 := by
    unfold Cv.PlaceSumDivisor₂
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [Finsupp.single_apply, if_neg (hQW l)]
  have hfv : (P i).1.valuation f ≤ 1 := by
    rw [mem_riemannRochSpace_iff₂] at hf
    have := hf (P i) σ hσ
    rwa [Finsupp.smul_apply, hEQ, smul_zero, neg_zero, zpow_zero] at this
  exact ((P i).1.valuation_le_one_iff _).1 (frobeniusCoeff_regular_of_regular hp hU hC (P i) σ hσ c hc f _ hG' hfv j)

end PadicSections.G
