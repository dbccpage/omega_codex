import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.SpanningFamily
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.DistinctOrdersModP
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem frobeniusBasisCoeff_pow_const_add_sum {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) {ι : Type} [Fintype ι] (τ : C.F) (hτ : Δ.dr τ ≠ 0) (l : ι → C.F) (c₀ : Ω) (c : ι → Ω)
    (j : Fin p) (hj : (j : ℕ) ≠ 0) :
    FrobeniusBasisCoeff p τ (algebraMap Ω C.F c₀ + ∑ m, c m • l m) j ^ p =
      ∑ m, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p τ (l m) j ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hDe2 := PadicSections.G.Mv.derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hspec : ∀ f : C.F, τ ^ p * f = ∑ i, FrobeniusBasisCoeff p τ f i ^ p * τ ^ (i : ℕ) := by
    intro f
    have hex : ∃ a : Fin p → C.F, τ ^ p * f = ∑ i, a i ^ p * τ ^ (i : ℕ) :=
      (hDe2.2.1 τ hτ (τ ^ p * f)).exists
    unfold FrobeniusBasisCoeff; rw [dif_pos hex]; exact Classical.choose_spec hex
  choose d hd using fun m => IsAlgClosed.exists_pow_nat_eq (c m) hp.pos
  obtain ⟨d₀, hd₀⟩ := IsAlgClosed.exists_pow_nat_eq c₀ hp.pos
  set h := algebraMap Ω C.F c₀ + ∑ m, c m • l m
  set a : Fin p → C.F := fun i => (if (i : ℕ) = 0 then algebraMap Ω C.F d₀ * τ else 0) +
    ∑ m, algebraMap Ω C.F (d m) * FrobeniusBasisCoeff p τ (l m) i with ha
  have hap : ∀ i : Fin p, a i ^ p = (if (i : ℕ) = 0 then algebraMap Ω C.F c₀ * τ ^ p else 0) +
      ∑ m, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p τ (l m) i ^ p := by
    intro i
    simp only [a]
    rw [add_pow_char, sum_pow_char]
    congr 1
    · split_ifs
      · rw [mul_pow, ← map_pow, hd₀]
      · exact zero_pow hp.ne_zero
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← map_pow, hd m]
  have hdec : τ ^ p * h = ∑ i, a i ^ p * τ ^ (i : ℕ) := by
    simp_rw [hap, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have h0 : ∑ i : Fin p, (if (i : ℕ) = 0 then algebraMap Ω C.F c₀ * τ ^ p else 0) * τ ^ (i : ℕ) =
        algebraMap Ω C.F c₀ * τ ^ p := by
      rw [Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)]
      · simp
      · intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h)), zero_mul]
      · simp
    rw [h0, Finset.sum_comm]
    have h1 : ∀ m, ∑ i : Fin p, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p τ (l m) i ^ p * τ ^ (i : ℕ) =
        algebraMap Ω C.F (c m) * (τ ^ p * l m) := by
      intro m
      rw [hspec (l m), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    simp only [h, mul_add, Finset.mul_sum, Algebra.smul_def]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ => by ring
  have huniq := (hDe2.2.1 τ hτ (τ ^ p * h)).unique (hspec h) hdec
  rw [huniq, hap, if_neg hj, zero_add]

theorem frobeniusCoeffFullRank_of_matrixInvertible (hBs : ExistsRiemannRochSpanningFamily) (hReg : FrobeniusCoeffRegularGeneric) (hPhi : FrobeniusCoeffMatrixInvertible) :
    FrobeniusCoeffFullRank := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ Q hQ τ hτ P hP h hh hcond
  obtain ⟨l, hl⟩ := hBs p K k Ω hp hU C hC Q hQ
  obtain ⟨c₀, c, hhc⟩ := hl.2 h hh
  have hdτ : ∀ i, Δ.dr (τ i) ≠ 0 := by
    intro i h0
    have := Δ.hK (Q i) (τ i) (hτ i).2
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero (Q i) (hτ i).2) this.symm
  have hF := hC.1
  have : IsAlgClosed Ω := hU.2.2.1
  have hmv : (FrobeniusCoeffMatrix p τ P l).mulVec c = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, FrobeniusCoeffMatrix, Matrix.of_apply, Pi.zero_apply]
    set j : Fin p := ⟨(r.2 : ℕ) + 1, by have := r.2.2; omega⟩ with hjdef
    have hj : (j : ℕ) ≠ 0 := by simp [hjdef]
    have hlin := frobeniusBasisCoeff_pow_const_add_sum hp hU hC Δ (τ r.1) (hdτ r.1) l c₀ c j hj
    rw [← hhc] at hlin
    obtain ⟨hmem, hvl⟩ := hcond r.1 j hj
    have hsp := PlaceValueLinearity.valuation_sub_value_lt_one₄ C hF (P r.1) _ hmem
    rw [hvl, map_zero, sub_zero] at hsp
    have hv0 : C.vl (P r.1) (FrobeniusBasisCoeff p (τ r.1) h j ^ p) = 0 := by
      apply PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃
      rw [map_zero, sub_zero, map_pow]
      exact pow_lt_one₀ zero_le hsp hp.ne_zero
    rw [hlin] at hv0
    have hmem' : ∀ m ∈ Finset.univ, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p (τ r.1) (l m) j ^ p ∈ (P r.1).1 :=
      fun m _ => mul_mem ((P r.1).2.1 _)
        (pow_mem (hReg p K k Ω hp hU C hC Q hQ τ hτ P hP (l m) (hl.1 m).2 r.1 j) _)
    rw [PlaceValueLinearity.value_sum₂ C hF (P r.1) _ _ hmem'] at hv0
    rw [← hv0]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PlaceValueLinearity.value_mul₃ C hF (P r.1) _ _ ((P r.1).2.1 _)
      (pow_mem (hReg p K k Ω hp hU C hC Q hQ τ hτ P hP (l m) (hl.1 m).2 r.1 j) _),
      PlaceValueLinearity.value_algebraMap₃, mul_comm]
  have hc0 : c = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (hPhi p K k Ω hp hU C hC Q hQ τ hτ P hP l hl) hmv
  rw [hhc, hc0]
  simp

end PadicSections.G
