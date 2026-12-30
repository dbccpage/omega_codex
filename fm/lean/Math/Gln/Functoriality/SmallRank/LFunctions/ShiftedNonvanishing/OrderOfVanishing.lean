import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.LaurentPolynomialOrder
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.Statements
import Gln.Functoriality.SmallRank.LFunctions.ShiftedNonvanishing.IrreducibleOnLine
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ShiftedLocalZetaOrder
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals SymplecticTransfer.SphericalLaurentFactors LocalFactorsTheory UnitaryLift UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
variable (ψ 𝔉) in
def OrderBoundHypotheses (y : ZZ 𝔉) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ℓ : LTv n v) : Prop :=
  G0 ψ 𝔉 𝒲 ℓ ∧ (Split v → IsUnramifiedFamily 𝔉 → IsEntireDualZetaQuotient ψ 𝔉 𝒲 ℓ y)
section
variable {b0 : ℝ} {y : ZZ 𝔉} {KN KD : ZZ 𝔉 → ℂ} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ℓ : LTv n v} {c : ℂ}
theorem div_rightS (s0 : ℝ) (hs0 : 0 ≤ s0) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0)
    (hF : G0 ψ 𝔉 𝒲 ℓ) {W} (hW : W ∈ 𝒲) {κ : Type} [Fintype κ] [DecidableEq κ]
    {cj : κ → ℂ → ℂ} (hc : ∀ j, Differentiable ℂ (cj j)) {h : κ → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hh : ∀ j, FlatSec 𝔉 Λ false (h j)) {e P : ℂ → ℂ} (he : Differentiable ℂ e) (e0 : e s0 ≠ 0)
    (hP : Differentiable ℂ P) {fA fB : ℂ → LocalEvenUnitary n v → FnL n v}
    (hrel : ∀ s x, e s * fA s x 1 = P s * ∑ j, cj j s * h j (fun i => y i + s) x 1)
    {c' : ℂ} {R : ℂ → ℂ} (hR : Differentiable ℂ R) (hZ : ZId 𝔉 ℓ y b0 c' 1 1 fA fB W R) :
    analyticOrderAt P s0 ≤ analyticOrderAt R s0 := by
  have q := q1 v
  obtain ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, -⟩ := hF
  have hWs : FSmooth W := hWM.1.2.2.1 W hW
  have H := fun j => h22 θ hθ0 hWM hE Λ hJ hA false W hW (h j) (hh j)
  choose hn hcc Pj Qj lP lQ eq using H
  obtain ⟨A, dA, hAe⟩ := denom_sum (c := cj) (P := fun j s => Pj j fun i => y i + s)
    (Q := fun j s => Qj j fun i => y i + s) hc (fun j => (LF.line_ent q (lP j) y).1) fun j => (LF.line_ent q (lQ j) y).1
  have dL : Differentiable ℂ fun s : ℂ => iL 𝔉 ℓ fun j => (y j + s) + 1 / 2 := (LF.line_ent q (liL 𝔉 ℓ) y).1
  have dQ : Differentiable ℂ fun s => ∏ j, Qj j fun i => y i + s := fun s =>
    DifferentiableAt.fun_finsetProd fun j _ => (LF.line_ent q (lQ j) y).1 s
  refine analyticOrderAt_le_of_mul_eq_on_halfPlane (B := fun s => e s * ∏ j, Qj j fun i => y i + s) (A := fun s => A s * iL 𝔉 ℓ fun j => (y j + s) + 1 / 2)
    hP hR (dA.mul dL) (he.mul dQ) (mul_ne_zero e0 (Finset.prod_ne_zero_iff.2 fun j _ => (eq j _ fun i => ?_).1))
    1 (b0 + 1) one_ne_zero fun s hs => ?_
  · simp only [Complex.add_re, hy0, Complex.ofReal_re, zero_add]; linarith
  · rw [one_mul] at hs
    have hn' : ∀ j, zetaIntegrandNorm W (h j fun i => y i + s) < ⊤ := fun j => hn j _ fun i => (tube_of_pos hθ hy hs i).2
    have z1 : EvenUnitaryZetaIntegral W (e s • fA s) = ∑ j, (P s * cj j s) * EvenUnitaryZetaIntegral W (h j fun i => y i + s) :=
      ZH_eq_sum_mul_ZH hWs _ _ _ (fun j => ((hh j).1 _).2.2) hn' fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, hrel, Finset.mul_sum, mul_assoc]
    rw [evenUnitaryZetaIntegral_smul] at z1
    have z2 := hAe s (fun j => EvenUnitaryZetaIntegral W (h j fun i => y i + s)) fun j =>
      (eq j _ fun i => (tube_of_pos hθ hy hs i).2).2
    have z3 := hZ.1 s hs
    simp only [Pi.one_apply, one_mul] at z3
    have ee : (fun j => s + 1 / 2 + y j) = fun j => (y j + s) + 1 / 2 := by funext j; ring
    rw [ee] at z3
    rw [← z3, ← z2]
    simp only [mul_assoc, ← Finset.mul_sum] at z1
    linear_combination (iL 𝔉 ℓ (fun j => (y j + s) + 1 / 2) * ∏ j, Qj j fun i => y i + s) * z1
theorem analyticOrderAt_le_of_left_side (s0 : ℝ) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hy : ∀ j, |(y j).re| ≤ b0)
    (hF : G0 ψ 𝔉 𝒲 ℓ) (hE : IsEntireDualZetaQuotient ψ 𝔉 𝒲 ℓ y) {W} (hW : W ∈ 𝒲) {f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hf' : FlatSec 𝔉 Λ true f') {u D N K : ZZ 𝔉 → ℂ} (lu : Laurent (residueCardAbove v) u) (lD : Laurent (residueCardAbove v) D)
    (lN : Laurent (residueCardAbove v) N) (lK : Laurent (residueCardAbove v) K) (hK : K (fun j => y j + (s0 : ℂ)) ≠ 0)
    {fA : ℂ → LocalEvenUnitary n v → FnL n v} {c' : ℂ} (hc' : c' ≠ 0) {R : ℂ → ℂ} (hR : Differentiable ℂ R)
    (hZ : ZId 𝔉 ℓ y b0 c' 1 1 fA (holomorphicSectionCombination 𝔉 true y (fun _ : Fin 1 => fun z => u z * D z * N z) fun _ => f') W R) :
    analyticOrderAt (fun s => u (fun j => y j + s) * K (fun j => y j + s) * D fun j => y j + s) s0 ≤
      analyticOrderAt R s0 := by
  have q := q1 v
  obtain ⟨hWM, ⟨θ, hθ0, hθ, hE'⟩, h22, heps⟩ := hF
  have hWs : FSmooth W := hWM.1.2.2.1 W hW
  obtain ⟨hn, -, -⟩ := h22 θ hθ0 hWM hE' Λ hJ hA true W hW f' hf'
  obtain ⟨G, X, dG, hG⟩ := hE Λ hJ W hW f' hf'
  have dl : ∀ {G : ZZ 𝔉 → ℂ}, Laurent (residueCardAbove v) G → Differentiable ℂ fun s : ℂ => G fun j => y j + s := fun {G} h =>
    (LF.line_ent q h y).1
  refine analyticOrderAt_le_of_mul_eq_on_halfPlane (p := fun s => u (fun j => y j + s) * K (fun j => y j + s) * D fun j => y j + s)
    (B := fun s => c' * (eps 𝔉 ℓ fun j => (y j + s) + 1 / 2) * K fun j => y j + s)
    (A := fun s => N (fun j => y j + s) * G s)
    (((dl lu).mul (dl lK)).mul (dl lD)) hR ((dl lN).mul dG)
    (((dl (laurent_epsilon_shift 𝔉 ℓ)).const_mul c').mul (dl lK))
    (mul_ne_zero (mul_ne_zero hc' (heps _)) hK)
    (-1) (max (b0 + 1) X) (by norm_num) fun s hs => ?_
  rw [neg_one_mul] at hs
  have hs' : b0 + 1 < -s.re := (le_max_left _ _).trans_lt hs
  have hsX : s.re < -X := by have := (le_max_right (b0 + 1) X).trans_lt hs; linarith
  have hn' : ∀ _ : Fin 1, zetaIntegrandNorm W (f' fun j => y j + s) < ⊤ := fun _ => by
    refine hn (fun j => y j + s) fun j => ?_
    have := (tube_of_neg hθ hy hs' j).2; simpa [UnitaryLift.sgn] using this
  have z1 := hZ.2 s hs'
  rw [ZH_cmb_eq_sum hI (hA true).2 hWs (fun _ => hf') s hn', Pi.one_apply, one_mul, Fin.sum_univ_one] at z1
  have e1 : (fun j => 1 / 2 - s - y j) = fun j => 1 / 2 - (y j + s) := by funext j; ring
  have e2 : (fun j => s + 1 / 2 + y j) = fun j => (y j + s) + 1 / 2 := by funext j; ring
  rw [e1, e2] at z1
  rw [hG s hsX]
  linear_combination -(K fun j => y j + s) * z1
end
theorem trans5S (s0 : ℝ) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0)
    {ιA ιB : Type} [Fintype ιA] [Fintype ιB] {rA : ιA → ZZ 𝔉 → ℂ} {fl : ιA → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    {rB : ιB → ZZ 𝔉 → ℂ} {fr : ιB → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hA' : ∀ l, Laurent (residueCardAbove v) (rA l) ∧ FlatSec 𝔉 Λ false (fl l))
    (hB' : ∀ l, Laurent (residueCardAbove v) (rB l) ∧ FlatSec 𝔉 Λ true (fr l)) {KN KD : ZZ 𝔉 → ℂ} {ℓA ℓB : ℂ → ℂ}
    (hFE : ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧
      ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W R)
    {p : ℂ → ℂ} (hDiv : ∀ 𝒲 ℓ, OrderBoundHypotheses ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R →
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W R →
      analyticOrderAt p s0 ≤ analyticOrderAt R s0)
    {P : ℂ → ℂ} {ξ : FnL n v} (hv : ∀ s : ℂ, b0 + 1 < s.re → holomorphicSectionCombination 𝔉 false y rA fl s 1 = P s • ξ) (a : LocalSiegelLevi n v) :
    ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧ HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (P s * (abA a : ℂ) ^ s) • rt a ξ) ∧
      (∀ s x, fB s x ≠ 0 → holomorphicSectionCombination 𝔉 true y rB fr s (x * mH a) ≠ 0) ∧
      (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB fA fB W R) ∧
      ∀ 𝒲 ℓ, OrderBoundHypotheses ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c ℓA ℓB fA fB W R →
        analyticOrderAt p s0 ≤ analyticOrderAt R s0 := by
  set κ : ℂ := (abA a : ℂ) ^ (-((n : ℂ) / 2))
  have hκ : κ ≠ 0 := by
    simp [κ, Complex.cpow_eq_zero_iff, (UnitaryLift.absDet_pos₃ a).ne']
  set x := mH a
  obtain ⟨mA, rA', fA', hA'', eA⟩ := exists_rt_cmb_eq_cmb hI (hA false).2 (fun l => (hA' l).1) (fun l => (hA' l).2) x
  obtain ⟨mB, rB', fB', hB'', eB⟩ := exists_rt_cmb_eq_cmb hI (hA true).2 (fun l => (hB' l).1) (fun l => (hB' l).2) x
  have hlA := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rA' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy
    (fun l => (Laurent.const κ).mul (hA'' l).1) fun l => (hA'' l).2
  have hlB := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rB' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA true).1 (hA true).2 hy
    (fun l => (Laurent.const κ).mul (hB'' l).1) fun l => (hB'' l).2
  have fA_eq : ∀ s, holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA' s = κ • rt x (holomorphicSectionCombination 𝔉 false y rA fl s) := fun s => by
    rw [eA, smul_cmb]
  have fB_eq : ∀ s, holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB' s = κ • rt x (holomorphicSectionCombination 𝔉 true y rB fr s) := fun s => by
    rw [eB, smul_cmb]
  have key : ∀ 𝒲 ℓ, G0 ψ 𝔉 𝒲 ℓ → ∀ W ∈ 𝒲, ∃ W' ∈ 𝒲, ∀ (c : ℂ) (R : ℂ → ℂ),
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W' R ↔
      ZId 𝔉 ℓ y b0 c ℓA ℓB (holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA') (holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB')
        W fun s => κ * R s := by
    rintro 𝒲 ℓ ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, -⟩ W hW
    set W' := rt (emb x)⁻¹ W
    have hW' : W' ∈ 𝒲 := hWM.1.1 _ W hW
    have e' : rt (emb x) W' = W := by simp [W']
    have sm := hWM.1.2.2.1 W' hW'
    have wh := hWM.2.1 W' hW'
    have zA : ∀ s : ℂ, b0 + 1 < s.re → EvenUnitaryZetaIntegral W (holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA' s) =
        κ * EvenUnitaryZetaIntegral W' (holomorphicSectionCombination 𝔉 false y rA fl s) := fun s hs => by
      have hn : ∀ l, zetaIntegrandNorm W' (fl l fun j => y j + s) < ⊤ := fun l =>
        (h22 θ hθ0 hWM hE Λ hJ hA false W' hW' (fl l) (hA' l).2).1 _ fun j => (tube_of_pos hθ hy hs j).2
      rw [fA_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA false).1 (hA false).2 sm wh (fun l => (hA' l).2) s hn]
    have zB : ∀ s : ℂ, b0 + 1 < -s.re → EvenUnitaryZetaIntegral W (holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB' s) =
        κ * EvenUnitaryZetaIntegral W' (holomorphicSectionCombination 𝔉 true y rB fr s) := fun s hs => by
      have hn : ∀ l, zetaIntegrandNorm W' (fr l fun j => y j + s) < ⊤ := fun l => by
        refine (h22 θ hθ0 hWM hE Λ hJ hA true W' hW' (fr l) (hB' l).2).1 (fun j => y j + s) fun j => ?_
        have := (tube_of_neg hθ hy hs j).2; simpa [UnitaryLift.sgn] using this
      rw [fB_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA true).1 (hA true).2 sm wh (fun l => (hB' l).2) s hn]
    refine ⟨W', hW', fun c R => ⟨fun ⟨h1, h2⟩ => ⟨fun s hs => ?_, fun s hs => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩⟩
    · rw [zA s hs]; have := h1 s hs; linear_combination κ * this
    · rw [zB s hs]; have := h2 s hs; linear_combination κ * this
    · have := h1 s hs; rw [zA s hs] at this; beta_reduce at this
      refine mul_left_cancel₀ hκ ?_
      linear_combination this
    · have := h2 s hs; rw [zB s hs] at this; beta_reduce at this
      refine mul_left_cancel₀ hκ ?_
      linear_combination this
  refine ⟨_, _, hlA, hlB, fun s hs => ?_, fun s x' hx => ?_, fun 𝒲 ℓ c hF W hW => ?_, fun 𝒲 ℓ hF W hW c hc R hR hZ => ?_⟩
  · have hsec := (holomorphicSectionCombination_isHolomorphic (r := rA) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy (fun l => (hA' l).1)
      fun l => (hA' l).2).1 s (by simpa [boolSignInt] using hs)
    have := hsec.2.1 a 0 1
    rw [UnitaryLift.siegelUnipotent_zero₄, mul_one, mul_one, hv s hs] at this
    rw [fA_eq, Pi.smul_apply, rightTranslate_apply₂, one_mul, this, smul_smul, rightTranslate_smul, smul_smul, intCast_boolSignInt]
    congr 1
    simp only [boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    rw [show κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2) * P s = P s * (κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2)) by ring, ht_half]
  · rw [fB_eq] at hx
    intro h; apply hx; simp [rightTranslate_apply₂, h]
  · obtain ⟨W', hW', h⟩ := key 𝒲 ℓ hF.g0 W hW
    obtain ⟨R, lR, h0⟩ := hFE 𝒲 ℓ c hF W' hW'
    exact ⟨_, laurent1_const_mul κ lR, (h _ _).1 h0⟩
  · obtain ⟨W', hW', h⟩ := key 𝒲 ℓ hF.1 W hW
    have e1 : R = fun s => κ * (κ⁻¹ * R s) := funext fun s => by field_simp
    rw [e1] at hZ
    have d0 : Differentiable ℂ fun s => κ⁻¹ * R s := hR.const_mul _
    have e2 := hDiv 𝒲 ℓ hF W' hW' c hc _ d0 ((h _ _).2 hZ)
    refine e2.trans (analyticOrderAt_le_of_mul_eq_on_halfPlane (p := fun s => κ⁻¹ * R s) (R := fun s => κ * (κ⁻¹ * R s)) (A := fun _ => κ) (B := fun _ => 1)
      d0 (d0.const_mul _) (differentiable_const _) (differentiable_const _) one_ne_zero 1 0 one_ne_zero
      fun s _ => by ring) |>.trans_eq ?_
    rw [← e1]
end UnitaryWhittaker.ShiftedLocalZetaOrder
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.ShiftedLocalZetaOrder
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory UnitaryLift UnitaryLift.Pk
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem exists_local_sections_shifted (t0 : ℝ) (hspl : Split v) (hu : IsUnramifiedFamily 𝔉) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) (hK : KD (fun j => y j + (t0 : ℂ)) ≠ 0) :
    ∃ p : ℂ → ℂ, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ ∃ G : Finset (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ),
      (∀ g ∈ G, ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) ∧
      WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ {W | ∃ g ∈ G, ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} ∧
      ∀ g ∈ G, ∀ a : LocalSiegelLevi n v, ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
        HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
        (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (p s * (abA a : ℂ) ^ s) • tensorOverPlaces fun w => rt (gw w a) (g w)) ∧
        (∃ R : ℝ, ∀ s x, fB s x ≠ 0 → ∃ a b β, (∀ i j, ‖(β : Skew n (SemilocalCompletion v)).1 i j‖ ≤ R) ∧
          x = UnitaryLift.mH a * UnitaryLift.nH b * wH n _ * nH β) ∧
        (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R) ∧
        ∀ 𝒲 ℓ, OrderBoundHypotheses ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
          analyticOrderAt p t0 ≤ analyticOrderAt R t0 := by
  classical
  have q := q1 v
  obtain ⟨G, hG, hsp⟩ := pure_gens hA y
  have hb := fun g : G => exists_laurent_zetaIdentity_sectionCombination (b0 := b0) hI hJ hA hRat hy (ξ := tensorOverPlaces g.1)
    (Submodule.subset_span ⟨g.1, hG _ g.2, rfl⟩)
  choose D lD nD m ρ f f' hf hf' hsupp hcore using hb
  have lP : Laurent (residueCardAbove v) fun z => KD z * ∏ g : G, D g z := lK.mul (LC.laurent_finset_prod₂ _ fun g _ => lD g)
  obtain ⟨s0, hs0⟩ := nonzeroOnDiagonalLines_mul q lK (LC.laurent_finset_prod₂ _ fun g _ => lD g) nK
    (nonzeroOnDiagonalLines_prod q Finset.univ (fun g => lD g) fun g _ => nD g) y
  refine ⟨fun s => KD (fun j => y j + s) * ∏ g : G, D g (fun j => y j + s), LF.line q lP y,
    fun h => hs0 (congrFun h s0), G, hG, hsp, fun g hg a => ?_⟩
  set g' : G := ⟨g, hg⟩
  set u : ZZ 𝔉 → ℂ := fun z => ∏ h ∈ Finset.univ.erase g', D h z
  have lu : Laurent (residueCardAbove v) u := LC.laurent_finset_prod₂ _ fun h _ => lD h
  have eu : ∀ z, u z * KD z * D g' z = KD z * ∏ g : G, D g z := fun z => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ g')]; ring
  obtain ⟨hval, hFE⟩ := hcore g' u KN KD lu lN lK
  obtain ⟨fA, fB, h1, h2, h3, h4, h5, h6⟩ := trans5S t0 hI hJ hA hy
    (rA := fun l z => u z * KD z * ρ g' l z) (fl := f g') (rB := fun _ : Fin 1 => fun z => u z * D g' z * KN z)
    (fr := fun _ => f' g') (fun l => ⟨(lu.mul lK).mul (hf g' l).1, (hf g' l).2⟩)
    (fun _ => ⟨(lu.mul (lD g')).mul lN, hf' g'⟩) hFE
    (p := fun s => KD (fun j => y j + s) * ∏ g : G, D g (fun j => y j + s))
    (fun 𝒲 ℓ hF W hW c hc R hR hZ => by
      have := analyticOrderAt_le_of_left_side t0 hI hJ hA hy hF.1 (hF.2 hspl hu) hW (hf' g') lu (lD g') lN lK hK hc hR hZ
      simpa only [eu] using this)
    (P := fun s => KD (fun j => y j + s) * ∏ g : G, D g (fun j => y j + s)) (ξ := tensorOverPlaces g)
    (fun s _ => by rw [hval s]; congr 1; exact eu _) a
  obtain ⟨R, hR⟩ := exists_bigCell_bounded_of_mul_siegelLevi a
  refine ⟨fA, fB, h1, h2, fun s hs => by rw [h3 s hs, rt_tensorOverPlaces₂], ⟨R, fun s x hx => hR x ?_⟩, h5, h6⟩
  have := h4 s x hx
  exact hsupp g' y (x * mH a) fun h => this (by simp [holomorphicSectionCombination, h])
theorem one58S (t0 : ℝ) (ht0 : 0 ≤ t0) (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) {F : ZZ 𝔉 → FnL n v} (hF : F ∈ flatWhittakerFamilies 𝔉 Λ false) {D : ZZ 𝔉 → ℂ} {K : ℕ} {m : Fin K → ℕ}
    {f' : Fin K → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {ρ : ∀ k, Fin (m k) → ZZ 𝔉 → ℂ}
    {f : ∀ k, Fin (m k) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {r : Fin K → ℂ → ℂ} {p e : ℂ → ℂ} {J : ℕ} {c : Fin J → ℂ → ℂ}
    {h : Fin J → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hk : ∀ k, FlatSec 𝔉 Λ true (f' k) ∧ IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D (ρ k) (f k) ∧ IsLaurentPolynomialInPower (residueCardAbove v) (r k))
    (le : IsLaurentPolynomialInPower (residueCardAbove v) e) (e0 : e t0 ≠ 0) (hch : ∀ j, IsLaurentPolynomialInPower (residueCardAbove v) (c j) ∧ FlatSec 𝔉 Λ false (h j))
    (H : ∀ s, (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) 1 = p s • F (fun j => y j + s) ∧
      e s • (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) • f k l (fun j => y j + s)) =
        p s • ∑ j, c j s • h j (fun j' => y j' + s))
    {uR Pt : ℂ → ℂ} (lu' : IsLaurentPolynomialInPower (residueCardAbove v) uR) (lP : IsLaurentPolynomialInPower (residueCardAbove v) Pt)
    (ePt : ∀ s, Pt s = KD (fun j => y j + s) * (uR s * p s)) (a : LocalSiegelLevi n v) :
    ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
      HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (Pt s * (abA a : ℂ) ^ s) • rt a (F y)) ∧
      (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R) ∧
      ∀ 𝒲 ℓ, OrderBoundHypotheses ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
        analyticOrderAt Pt t0 ≤ analyticOrderAt R t0 := by
  classical
  have q := q1 v
  obtain ⟨u, lu, hu⟩ := l1lift (𝔉 := 𝔉) n1 y lu'
  choose t lt ht using fun k => l1lift (𝔉 := 𝔉) n1 y (hk k).2.2
  obtain ⟨D', lD, hM⟩ : ∃ D' : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) D' ∧ ∀ k, IsIntertwiningExpansion₂ 𝔉 Λ true (f' k) D' (ρ k) (f k) := by
    rcases isEmpty_or_nonempty (Fin K) with h0 | ⟨⟨k⟩⟩
    · exact ⟨1, Laurent.const 1, fun k => h0.elim k⟩
    · exact ⟨D, (hk k).2.1.1, fun k => (hk k).2.1⟩
  have hfl : ∀ i : (Σ k, Fin (m k)), Laurent (residueCardAbove v) (ρ i.1 i.2) ∧ FlatSec 𝔉 Λ false (f i.1 i.2) :=
    fun i => (hM i.1).2.2.1 i.2
  have key : ∀ (s : ℂ) x b, ∑ i : (Σ k, Fin (m k)), (fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun j => y j + s) * f i.1 i.2 (fun j => y j + s) x b =
      uR s * KD (fun j => y j + s) * (∑ k, r k s • ∑ l, ρ k l (fun j => y j + s) •
        f k l (fun j => y j + s)) x b := fun s x b => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma, Finset.mul_sum, ht, hu]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hv : ∀ s : ℂ, holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun i => f i.1 i.2) s 1 = Pt s • F y := fun s => by
    funext b
    rw [cmb_apply_eq_cpow_mul_sum hI (hA false).2 (fun i => (hfl i).2), key]
    have v1 := congrFun (H s).1 b
    have v2 := (hA false).1.line F hF y s b
    simp only [Pi.smul_apply, smul_eq_mul] at v1 ⊢
    rw [v1, v2, ePt]
    simp only [boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    have := cpow_cancel (UnitaryLift.absDet_pos₃ b) s
    linear_combination (uR s * KD (fun j => y j + s) * p s * F y b) * this
  have hrel : ∀ s x, e s * holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z))
      (fun i => f i.1 i.2) s x 1 = Pt s * ∑ j, c j s * h j (fun i => y i + s) x 1 := fun s x => by
    have w1 := congrFun (congrFun (H s).2 x) 1
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at w1
    rw [cmb_apply_eq_cpow_mul_sum hI (hA false).2 (fun i => (hfl i).2), key, ePt]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    simp only [UnitaryLift.absDet_one₃, Complex.ofReal_one, Complex.one_cpow, one_mul]
    linear_combination (uR s * KD (fun j => y j + s)) * w1
  have hFE : ∀ 𝒲 ℓ c', FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c' → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c'⁻¹ 1 1
      (holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) fun i => f i.1 i.2)
      (holomorphicSectionCombination 𝔉 true y (fun k z => u z * D' z * KN z * t k z) f') W R :=
    fun 𝒲 ℓ c' hF W hW => functionalEquation_intertwining_combination hI hJ hA hy (fun k => (hk k).1) hM lD lt lu lN lK hF hW
  have hDv : ∀ 𝒲 ℓ, OrderBoundHypotheses ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c', c' ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c' 1 1
      (holomorphicSectionCombination 𝔉 false y (fun i : (Σ k, Fin (m k)) => fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) fun i => f i.1 i.2)
      (holomorphicSectionCombination 𝔉 true y (fun k z => u z * D' z * KN z * t k z) f') W R → analyticOrderAt Pt t0 ≤ analyticOrderAt R t0 :=
    fun 𝒲 ℓ hF W hW c' _ R hR hZ => div_rightS t0 ht0 hJ hA hy hy0 hF.1 hW (cj := c)
      (fun j => (LF.l1_ent q (hch j).1).1) (h := h) (fun j => (hch j).2) (LF.l1_ent q le).1 e0
      (LF.l1_ent q lP).1 hrel hR hZ
  have hA1 : ∀ i : (Σ k, Fin (m k)), Laurent (residueCardAbove v) (fun z => u z * KD z * (t i.1 z * ρ i.1 i.2 z)) ∧
      FlatSec 𝔉 Λ false (f i.1 i.2) := fun i => ⟨(lu.mul lK).mul ((lt i.1).mul (hfl i).1), (hfl i).2⟩
  have hB1 : ∀ k, Laurent (residueCardAbove v) (fun z => u z * D' z * KN z * t k z) ∧ FlatSec 𝔉 Λ true (f' k) :=
    fun k => ⟨((lu.mul lD).mul lN).mul (lt k), (hk k).1⟩
  obtain ⟨fA, fB, h1, h2, h3, -, h5, h6⟩ := trans5S t0 hI hJ hA hy hA1 hB1 hFE hDv (fun s _ => hv s) a
  exact ⟨fA, fB, h1, h2, h3, h5, h6⟩
theorem loc58S (t0 : ℝ) (ht0 : 0 ≤ t0) (n1 : 1 ≤ n) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) (hy0 : ∀ j, (y j).re = 0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN)
    (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) :
    ∃ p : ℂ → ℂ, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ ∃ G : Finset (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ),
      (∀ g ∈ G, ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) ∧
      WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ {W | ∃ g ∈ G, ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} ∧
      ∀ g ∈ G, ∀ a : LocalSiegelLevi n v, ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
        HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
        (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (p s * (abA a : ℂ) ^ s) • tensorOverPlaces fun w => rt (gw w a) (g w)) ∧
        (∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R) ∧
        ∀ 𝒲 ℓ, OrderBoundHypotheses ψ 𝔉 y 𝒲 ℓ → ∀ W ∈ 𝒲, ∀ c, c ≠ 0 → ∀ R, Differentiable ℂ R → ZId 𝔉 ℓ y b0 c 1 1 fA fB W R →
          analyticOrderAt p t0 ≤ analyticOrderAt R t0 := by
  classical
  have q := q1 v
  have : Fact (1 < residueCardAbove v) := ⟨q⟩
  obtain ⟨G, hG, hsp⟩ := pure_gens hA y
  have hξ : ∀ g : G, ∃ F ∈ flatWhittakerFamilies 𝔉 Λ false, F y = tensorOverPlaces g.1 := fun g =>
    (hA false).1.surj y _ (Submodule.subset_span ⟨g.1, hG _ g.2, rfl⟩)
  choose F hF hFy using hξ
  have hb := fun g : G => eq_smul_sum_on_shifted_line hI hJ hA hRat hy0 (hF g) t0
  choose D K m f' ρ f r pp e J c h hb using hb
  let pR : G → HermitianLaurentSections.RR v := fun g => ⟨pp g, (hb g).2.1⟩
  let Pt : HermitianLaurentSections.RR v := HermitianLaurentSections.laurentRestrictToLine y lK * ∏ g, pR g
  have Pt0 : Pt ≠ 0 := mul_ne_zero (HermitianLaurentSections.laurentRestrictToLine_ne_zero y lK nK) (Finset.prod_ne_zero_iff.2 fun g _ e =>
    (hb g).2.2.1 (congrArg Subtype.val e))
  refine ⟨Pt.1, Pt.2, fun e => Pt0 (Subtype.ext e), G, hG, hsp, fun g hg a => ?_⟩
  obtain ⟨hk, lp, p0, le, e0, hch, H⟩ := hb ⟨g, hg⟩
  let uR : HermitianLaurentSections.RR v := ∏ h ∈ Finset.univ.erase (⟨g, hg⟩ : G), pR h
  have ePt : ∀ s, Pt.1 s = KD (fun j => y j + s) * (uR.1 s * pp ⟨g, hg⟩ s) := fun s => by
    have : (∏ g, pR g) = uR * pR ⟨g, hg⟩ := (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
    show KD _ * (∏ g, pR g).1 s = _
    rw [this]; rfl
  obtain ⟨fA, fB, h1, h2, h3, h5, h6⟩ := one58S t0 ht0 n1 hI hJ hA hy hy0 lN lK (hF ⟨g, hg⟩) hk le e0 hch H uR.2 Pt.2 ePt a
  refine ⟨fA, fB, h1, h2, fun s hs => ?_, h5, h6⟩
  rw [h3 s hs, hFy, rt_tensorOverPlaces₂]
end UnitaryWhittaker.ShiftedLocalZetaOrder
end
end
