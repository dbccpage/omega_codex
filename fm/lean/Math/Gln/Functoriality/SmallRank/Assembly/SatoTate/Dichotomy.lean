import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.BranchingRule
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace SatoTateDichotomy

theorem cof {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) : ∀ᶠ v in cofinite, v ∉ S := by
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  simpa using hv

theorem st1 {F : Type} [Field F] [NumberField F] (hFI : AnalyticInputsForForms F) (hPNT : TraceMeanPrimeNumberTheorem) (hPlN : PlN) (hDT : PlaceCountRealVersusNatural)
    (hU : UltralimitsAreSheets) (h9 : N9) (hGT : GelfandTsetlinWeylFormula) (hGT2 : GT2) (hSW : WeylOrthonormality) (hWD : WeylCharacterDensity) (hWE : WeylCriterion) {n : ℕ} (h2 : 2 ≤ n)
    (S : Finset (Pl F)) (t : Pl F → Fin n → ℂ) (hun : ∀ v ∉ S, ∀ i, ‖t v i‖ = 1) {R B : Type} [CommRing R]
    (D : Dat R B) (L : Loc D n (Out F S)) (k : R →+* IntLaurentPolynomialRing n) (lam) (hS : IsSch D k (fun _ => 0) lam)
    (hH : L.Hom k) (hα : ∀ v i, (L.α v i : ℂ) = t v.1 i)
    (hform : ∀ ρ, ∃ g : Form F, g.n = L.rk ρ ∧ Fam S g (L.ψ · ρ) ∧ IsUnitModulusFamily (L.ψ · ρ)) : ST S t := by
  obtain ⟨-, -, hC, hE⟩ := hGT2 hGT
  obtain ⟨e, he, hLR⟩ := hE n R B D k lam hS
  choose z hz1 hz2 hz3 hz4 using loc9 L k h9 hU h2 lam hS hH
  choose g hgn hgF hgU using hform
  obtain ⟨zc, hzc⟩ := glue S (fun v i => (z v i : ℂ)) hz1
  obtain ⟨tc, htc⟩ := glue S (fun v => t v.1) (fun v => hun v.1 v.2)
  have hzc' : ∀ v (hv : v ∉ S) i, (zc v i : ℂ) = z ⟨v, hv⟩ i := fun v hv i => hzc ⟨v, hv⟩ i
  have htc' : ∀ v (hv : v ∉ S) i, (tc v i : ℂ) = t v i := fun v hv i => htc ⟨v, hv⟩ i
  have hα' : ∀ v (hv : v ∉ S) i, (L.α ⟨v, hv⟩ i : ℂ) = t v i := fun v hv i => hα ⟨v, hv⟩ i
  have hT := (hPNT F).2.1
  have hW := fun x => hWE hGT hSW hWD n (Pl F) (PlacesOfNormLe F) x hT
  have hm : ∀ l : Dominant n, ((gelfandTsetlinWeights n l.1).card : ℤ) = L.rk (e l) := by
    intro l
    have hNn : HasNonnegCoeffs (ch l.1) := he l ▸ (hS.2.1.1 (e l)).1
    rw [← (hC n l).1, card_weights_eq_mass hNn, ← he l, (hH _).1]
  have hev : ∀ (v : Out F S) (l : Dominant n), (L.ψ v (e l)).sum = (eig l fun i => (zc v.1 i : ℂ)).sum := by
    intro v l
    rw [hz2, he, ((hC n l).2.2.2.2.2 (z v)).1]
    congr 2; funext i; exact (hzc v i).symm
  have hEz : IsWeylEquidistributed (PlacesOfNormLe F) zc := by
    refine (hW zc).1 fun l hl0 hl => ?_
    let c : Pl F → Multiset ℂ := fun v =>
      if h : v ∉ S then L.ψ ⟨v, h⟩ (e l) else {(eig l fun i => (zc v i : ℂ)).sum}
    have hc : ∀ v, (c v).sum = (eig l fun i => (zc v i : ℂ)).sum := by
      intro v; by_cases h : v ∉ S
      · simp only [c, h, not_false_eq_true, dite_true]; exact hev ⟨v, h⟩ l
      · simp only [c, h, dite_false, Multiset.sum_singleton]
    have h2l : 2 ≤ (g (e l)).n := by
      rw [hgn]
      have h1 := hm l
      have := (hC n l).2.2.2.1 hl0 hl
      omega
    have hN : Nice (PlaceNorm₃ F) c 0 := (hFI.2.2.2 S).2.2.2.2 (g (e l)) _ (hgF (e l)) (hgU (e l)) h2l c
      (fun v => by simp only [c, v.2, not_false_eq_true, dite_true])
    have hB : BdC c := ⟨L.rk (e l), by
      filter_upwards [cof S] with v hv
      simp only [c, hv, not_false_eq_true, dite_true]
      exact ⟨(L.card _ _).le, fun a ha => (hgU (e l) ⟨v, hv⟩ a ha).le⟩⟩
    have := (hPNT F).2.2 c 0 hB hN
    simp only [hc, Nat.cast_zero] at this
    exact this
  have hEq : ∀ y : Pl F → Fin n → Circle, (∀ (v : Out F S) i, (y v.1 i : ℂ) = t v.1 i) → IsWeylEquidistributed (PlacesOfNormLe F) y := by
    intro y hy
    refine (hW zc).2.2 hEz y _ ((hW zc).2.1 hEz (M0 n) (by unfold M0; exact Nat.mul_pos two_pos (primorial_pos _))) ?_
    filter_upwards [cof S] with v hv
    rcases hz3 ⟨v, hv⟩ with ⟨s, hs⟩ | ⟨i, j, hij, h⟩
    · right; refine ⟨s.symm, funext fun i => Circle.ext ?_⟩
      show (y v i : ℂ) = (zc v (s.symm i) : ℂ)
      rw [hzc' v hv, hs, Function.comp_apply, Equiv.apply_symm_apply, hα' v hv, hy ⟨v, hv⟩ i]
    · left; refine ⟨i, j, hij, Circle.ext ?_⟩
      have := congrArg Units.val h
      simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_one] at this
      simp only [Circle.coe_pow, Circle.coe_div, Circle.coe_one, hzc' v hv]
      exact this
  have hnull : NatNull (ExceptionalPlaces S t) := by
    have h1 := (hW tc).2.1 (hEq tc htc) (expo n) (by unfold expo; exact Nat.mul_pos (Nat.mul_pos two_pos (primorial_pos _)) (Nat.factorial_pos _))
    have h2 : DensityZeroAlong (PlacesOfNormLe F) (· ∈ ExceptionalPlaces S t) := by
      refine squeeze_zero (fun X => by positivity) (fun X => ?_) h1
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
      simp only [Finset.mem_filter] at hv ⊢
      obtain ⟨hvT, hvS, i, j, hij, hp⟩ := hv
      refine ⟨hvT, i, j, hij, Circle.ext ?_⟩
      simp only [Circle.coe_pow, Circle.coe_div, Circle.coe_one, htc' v hvS]
      exact hp
    have h3 := (hDT hPlN F).1 _ 0 h2
    have e' : ∀ X : ℝ, {v ∈ ExceptionalPlaces S t | q v ≤ X} = {v | q v ≤ X ∧ v ∈ ExceptionalPlaces S t} := fun X => by
      ext; simp [and_comm]
    simp only [NatNull, e']
    exact h3
  have hequid : HaarEquidistributed S t := by
    intro x hx Φ hΦ
    exact (hDT hPlN F).2.1 (fun v => Φ (x v)) (weylIntegral Φ) (hEq x (fun v i => (hx v.1 v.2 i).symm) Φ hΦ)
  have hD : ∀ v (hv : v ∉ S), (∀ ρ, L.ψ ⟨v, hv⟩ ρ = (weightMultiset₂ (k (D.b ρ))).map fun w => evC (L.α ⟨v, hv⟩) (laurentMonomial₃ w)) →
      ∀ l, L.ψ ⟨v, hv⟩ (e l) = eig l (t v) := by
    intro v hv h l
    rw [h, he l, (hC n l).1]
    unfold eig
    refine Multiset.map_congr rfl fun w _ => ?_
    rw [((hC n l).2.2.2.2.2 _).2 w]
    congr 1; funext i; exact hα' v hv i
  refine ⟨hun, fun l => g (e l), fun l v => if h : v ∉ S then L.ψ ⟨v, h⟩ (e l) else 0,
    fun l => ⟨?_, fun v hv => ?_⟩, fun l hl v hv => ?_, fun l m => ⟨_, hLR l m, fun v hv => ?_⟩,
    fun v hv hfo l => ?_, fun v hv hE l => ?_, hnull, hequid⟩
  · rw [hgn]; exact_mod_cast (hm l).symm
  · simp only [hv, not_false_eq_true, dite_true]; exact hgF (e l) ⟨v, hv⟩
  · simp only [hv, not_false_eq_true, dite_true]
    have hn : 0 < n := by omega
    rw [std L k (fun x y h => hS.1 h) hS.2.1.2.1 e l (by rw [he l]; exact (hC n l).2.2.2.2.1 hl hn), L.ψπ]
    congr 1; funext i; exact hα' v hv i
  · simp only [hv, not_false_eq_true, dite_true]
    exact (L.mul ⟨v, hv⟩ (e l) (e m)).trans (bind_fs e _ (L.ψ ⟨v, hv⟩)).symm
  · simp only [hv, not_false_eq_true, dite_true]
    rcases hz4 ⟨v, hv⟩ with h | ⟨-, i, j, hij, hfin⟩
    · exact hD v hv h l
    · exfalso; apply hij
      have h1 := hfo i j (by rw [← hα' v hv, ← hα' v hv]; exact fin_ord hfin)
      have hj : t v j ≠ 0 := by intro h0; have := hun v hv j; rw [h0, norm_zero] at this; exact zero_ne_one this
      rw [div_eq_one_iff_eq hj] at h1
      exact Units.ext (by rw [hα' v hv, hα' v hv, h1])
  · simp only [hv, not_false_eq_true, dite_true]
    rcases hz4 ⟨v, hv⟩ with h | ⟨⟨i, j, hij, hp⟩, -⟩
    · exact hD v hv h l
    · exfalso; apply hE
      refine ⟨hv, i, j, hij, ?_⟩
      have := congrArg Units.val hp
      simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_one, hα' v hv] at this
      exact this

theorem end3 : WeylCharacterImplication := by
  intro hFI hPNT hPlN hDT hU h9 hGT hGT2 hSW hWD hWE h1a h1b
  have hT : TemperedSatoTateOfGeneric := by
    intro F _ _ _ f S t h2 hsat hgen
    obtain ⟨htemp, hun⟩ := h1a F f S t h2 hsat hgen
    obtain ⟨R, B, _, D, L, k, lam, hS, hH, hα, hform⟩ := h1b F f S t h2 hsat hgen hun
    exact ⟨htemp, st1 (hFI F) hPNT hPlN hDT hU h9 hGT hGT2 hSW hWD hWE h2 S t hun D L k lam hS hH hα hform⟩
  refine ⟨hT, ?_⟩
  intro F _ _ _ f S t h2 hsat
  by_cases hg : SatakeRelationsDensityZero S t
  · exact Or.inr (hT F f S t h2 hsat hg)
  · left
    unfold SatakeRelationsDensityZero at hg
    push Not at hg
    obtain ⟨β, h0, hs, hd⟩ := hg
    exact ⟨β, h0, hs, pos_iff_ne_zero.mpr hd⟩

end SatoTateDichotomy

theorem end3 : WeylCharacterImplication := SatoTateDichotomy.end3

end SchurFunctorLifts
