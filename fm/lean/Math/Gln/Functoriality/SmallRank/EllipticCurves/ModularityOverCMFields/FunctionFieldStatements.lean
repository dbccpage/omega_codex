import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ParallelogramLaw
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas

def nX {e : Fin 3 → Qb} (C : Finset (Pt (lg e))) (i : Fin 3) (P : Pt (lg e)) : Qb :=
  (∏ T ∈ C, (xc (P + T) - e i)) / cc C (e i)
def nY {e : Fin 3 → Qb} (C : Finset (Pt (lg e))) (P : Pt (lg e)) : Qb :=
  (∏ T ∈ C, TotallyRealModularity.X.ps (P + T)) / ∏ T ∈ C.erase 0, TotallyRealModularity.X.ps T
def ep {e : Fin 3 → Qb} (C : Finset (Pt (lg e))) : Fin 3 → Qb :=
  ![0, (e 1 - e 0) ^ C.card * cc C (e 2) / (cc C (e 0) * cc C (e 1)),
    (e 2 - e 0) ^ C.card * cc C (e 1) / (cc C (e 0) * cc C (e 2))]

def QuotientXDifferenceConstant : Prop := ∀ (e : Fin 3 → Qb) (C : Finset (Pt (lg e))), DistinctRoots e → Sub C → ∀ i j, ∃ κ : Qb,
  ∀ P ∉ C, nX C i P - nX C j P = κ

def QuotientValueAtTwoTorsion : Prop := ∀ (e : Fin 3 → Qb) (C : Finset (Pt (lg e))), DistinctRoots e → Sub C → ∀ i j k : Fin 3, i ≠ j → i ≠ k →
  j ≠ k → ∀ Q : Pt (lg e), Q ≠ 0 → xc Q = e j →
    nX C i Q = (e j - e i) ^ C.card * cc C (e k) / (cc C (e i) * cc C (e j))

def QuotientLegendreEquation : Prop := ∀ (e : Fin 3 → Qb) (C : Finset (Pt (lg e))), DistinctRoots e → Sub C → ∀ P ∉ C,
  nY C P ^ 2 = 4 * ∏ i, nX C i P

def IsQuotientIsogenyMap {e : Fin 3 → Qb} (C : Finset (Pt (lg e))) (φ : Pt (lg e) → Pt (lg (ep C))) : Prop :=
  (∀ P ∈ C, φ P = 0) ∧ ∀ P ∉ C, φ P ≠ 0 ∧ xc (φ P) = nX C 0 P ∧ TotallyRealModularity.X.ps (φ P) = nY C P

def QuotientGenericAdditive : Prop := ∀ (e : Fin 3 → Qb) (C : Finset (Pt (lg e))) (φ : Pt (lg e) → Pt (lg (ep C))), DistinctRoots e → Sub C →
  QuotientXDifferenceConstant → QuotientValueAtTwoTorsion → QuotientLegendreEquation → IsQuotientIsogenyMap C φ → ∀ P, ∃ B : Finset (Pt (lg e)), ∀ Q ∉ B, φ (P + Q) = φ P + φ Q

def AdditiveOfGenericAdditive : Prop := ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] [Infinite A] (φ : A → B),
  (∀ P, ∃ S : Finset A, ∀ Q ∉ S, φ (P + Q) = φ P + φ Q) → ∀ P Q, φ (P + Q) = φ P + φ Q

def QuotientMapSurjective : Prop := ∀ (e : Fin 3 → Qb) (C : Finset (Pt (lg e))) (φ : Pt (lg e) →+ Pt (lg (ep C))), DistinctRoots e → Sub C →
  QuotientXDifferenceConstant → QuotientValueAtTwoTorsion → QuotientLegendreEquation → IsQuotientIsogenyMap C φ → Function.Surjective φ

def QuotientMapRational : Prop := ∀ (e : Fin 3 → Qb) (C : Finset (Pt (lg e))) (φ : Pt (lg e) →+ Pt (lg (ep C))), DistinctRoots e → Sub C →
  IsQuotientIsogenyMap C φ → ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) Qb, {P : Pt (lg e) | ¬ ∃ x y h, P = .some x y h ∧
    q₁.eval ![x, y] ≠ 0 ∧ q₂.eval ![x, y] ≠ 0 ∧ ∃ h', φ P = .some (p₁.eval ![x, y] / q₁.eval ![x, y])
      (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}.Finite

def QuotLOf : Prop := QuotientXDifferenceConstant → QuotientValueAtTwoTorsion → QuotientLegendreEquation → QuotientGenericAdditive → AdditiveOfGenericAdditive → QuotientMapSurjective → QuotientMapRational → OddOrderSubgroupQuotient

def rv (l : ℕ) (μ : Qb) : Qb[X] := reflect ((l ^ 2 - 1) / 2) ((TotallyRealModularity.P.cv (-(μ + 1)) μ).preΨ' l)
def wh {e : Fin 3 → Qb} (T : Pt (lg e)) : Qb := (e 2 - e 0) / (xc T - e 0)
def gv (m : ℕ) (g : Qb[X]) (a : Qb) : Qb := (reflect m g).eval a

def CanPoly : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (e : Fin 3 → Qb) (D : Finset (Pt (lg e))), GoodOrdinaryReductionAt l O e →
  ↑D = can l O e → ∃ g u : Qb[X], g.Monic ∧ g.natDegree = (l - 1) / 2 ∧
    (∏ T ∈ D.erase 0, (X - Polynomial.C (wh T))) = g ^ 2 ∧ g * u = rv l (lam e) ∧
    (∀ i, O.valuation (g.coeff i) ≤ 1) ∧ (∀ i, O.valuation (u.coeff i) ≤ 1) ∧ O.valuation (u.coeff 0) = 1

def LowCoeff : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (μ : Qb) (g u : Qb[X]), l.Prime → 5 ≤ l →
  O.valuation (l : Qb) < 1 → O.valuation μ ≤ 1 → g.Monic → g.natDegree = (l - 1) / 2 →
  (∀ i, O.valuation (g.coeff i) ≤ 1) → (∀ i, O.valuation (u.coeff i) ≤ 1) → O.valuation (u.coeff 0) = 1 →
  g * u = rv l μ → ∀ i < (l - 1) / 2, O.valuation (g.coeff i) ≤ O.valuation (l : Qb)

def Hensel : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (μ μ' : Qb) (g u g' u' : Qb[X]), l.Prime → 5 ≤ l →
  O.valuation (l : Qb) < 1 → O.valuation μ ≤ 1 → O.valuation μ' ≤ 1 → O.valuation (μ - μ') ≤ O.valuation (l : Qb) →
  g.Monic → g'.Monic → g.natDegree = (l - 1) / 2 → g'.natDegree = (l - 1) / 2 →
  (∀ i, O.valuation (g.coeff i) ≤ 1) → (∀ i, O.valuation (u.coeff i) ≤ 1) → O.valuation (u.coeff 0) = 1 →
  (∀ i, O.valuation (g'.coeff i) ≤ 1) → (∀ i, O.valuation (u'.coeff i) ≤ 1) → O.valuation (u'.coeff 0) = 1 →
  (∀ i < (l - 1) / 2, O.valuation (g.coeff i) ≤ O.valuation (l : Qb)) →
  (∀ i < (l - 1) / 2, O.valuation (g'.coeff i) ≤ O.valuation (l : Qb)) →
  g * u = rv l μ → g' * u' = rv l μ' →
  ∀ i, O.valuation (g.coeff i - g'.coeff i) ≤ O.valuation (l : Qb) * O.valuation (μ - μ')

def PowerValuationEstimate : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (μ μ' f f' : Qb) (g g' : Qb[X]), l.Prime → 5 ≤ l →
  O.valuation (l : Qb) < 1 → O.valuation μ ≤ 1 → O.valuation μ' ≤ 1 → O.valuation (μ - μ') ≤ O.valuation (l : Qb) →
  g.Monic → g'.Monic → g.natDegree = (l - 1) / 2 → g'.natDegree = (l - 1) / 2 →
  (∀ i, O.valuation (g.coeff i) ≤ 1) → (∀ i, O.valuation (g'.coeff i) ≤ 1) →
  (∀ i < (l - 1) / 2, O.valuation (g.coeff i) ≤ O.valuation (l : Qb)) →
  (∀ i < (l - 1) / 2, O.valuation (g'.coeff i) ≤ O.valuation (l : Qb)) →
  (∀ i, O.valuation (g.coeff i - g'.coeff i) ≤ O.valuation (l : Qb) * O.valuation (μ - μ')) →
  f = μ ^ l * (gv ((l - 1) / 2) g 1 / gv ((l - 1) / 2) g μ) ^ 4 →
  f' = μ' ^ l * (gv ((l - 1) / 2) g' 1 / gv ((l - 1) / 2) g' μ') ^ 4 →
  O.valuation (f - f') ≤ O.valuation (l : Qb) * O.valuation (μ - μ')

def ContrOf : Prop := CanPoly → LowCoeff → Hensel → PowerValuationEstimate → Comp → Contr

def GalLeg : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  ∃ (σ : K →+* Qb) (e : Fin 3 → Qb) (V : VariableChange Qb), DistinctRoots e ∧ V • W.map σ = lg e ∧
    ((∃ f : Pt (lg e) →+ Pt (lg e), RatEnd (lg e) f ∧ ∀ n : ℤ, ∃ T, f T ≠ n • T) → EllipticTateModule.HasComplexMultiplication₂ W)

def GalLine : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic]
  (σ : K →+* Qb) (e : Fin 3 → Qb) (V : VariableChange Qb), TwoChars W → DistinctRoots e → V • W.map σ = lg e →
  ∃ (k : Fld) (l : ℕ) (O : ValuationSubring Qb) (P : Ideal Zb) (L : ℕ → Finset (Pt (lg e))),
    FiniteDimensional ℚ k ∧ (∀ i, e i ∈ k) ∧ GoodOrdinaryReductionAt l O e ∧ P.IsMaximal ∧ (l : Zb) ∈ P ∧ IsValuationRingOf O P ∧ Dec P ≤ Gal k ∧
    normOfPlaceUnder k P = l ∧ ∀ n, (L n).card = l ^ n ∧ Sub (L n) ∧ (∀ T ∈ L n, l ^ n • T = 0) ∧
      (∀ T, T ∈ L n ↔ ∃ S ∈ L (n + 1), T = l • S) ∧ (∀ g ∈ Gal k, ∀ T ∈ L n, act (lg e) g T ∈ L n) ∧
      ∀ g ∈ Ine P, ∀ T ∈ L n, act (lg e) g T = T

def GalEt : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (P : Ideal Zb) (k : Fld) (e : Fin 3 → Qb)
  (L : Finset (Pt (lg e))) (n : ℕ), GoodOrdinaryReductionAt l O e → P.IsMaximal → (l : Zb) ∈ P → IsValuationRingOf O P → Dec P ≤ Gal k → normOfPlaceUnder k P = l →
  (∀ i, e i ∈ k) → Sub L → (∀ T ∈ L, l ^ n • T = 0) → (∀ g ∈ Ine P, ∀ T ∈ L, act (lg e) g T = T) →
  CanPoly → LowCoeff → ∀ T ∈ L, E1 O.valuation T → T = 0

def GalCOf : Prop := GalLeg → GalLine → GalEt → GaloisEtaleCyclicSubgroupSystem

end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreTwoTorsion
open ModularityOverCMFields.CurveReductionLemmas

variable {e : Fin 3 → Qb}

theorem curveEqn {x y : Qb} (h : (lg e).toAffine.Nonsingular x y) :
    y ^ 2 = (x - e 0) * (x - e 1) * (x - e 2) := by
  have h1 := (WeierstrassCurve.Affine.equation_iff _ _).1 h.1
  simp only [lg] at h1
  linear_combination h1

theorem prod_sum_fin_three_perm (f : Fin 3 → Qb) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    f 0 * f 1 * f 2 = f i * f j * f k ∧ f 0 + f 1 + f 2 = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | (refine ⟨?_, ?_⟩ <;> (try simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]) <;> ring)

theorem ps_sq {R : Pt (lg e)} (hR : R ≠ 0) : TotallyRealModularity.X.ps R ^ 2 = 4 * ∏ i, (xc R - e i) := by
  cases R with
  | zero => exact absurd rfl hR
  | some x y h =>
    have h1 := curveEqn h
    show (2 * y + 0 * x + 0) ^ 2 = 4 * ∏ i, (x - e i)
    rw [Fin.prod_univ_three]
    linear_combination 4 * h1

theorem neg_mem {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {T : Pt (lg e)} (hT : T ∈ C) : -T ∈ C := by
  have h1 : C.image (fun S => T + S) = C :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun S hS => hC.2.1 T hT S hS)
      (Finset.card_image_of_injective _ (add_right_injective T)).ge
  have h2 : (0 : Pt (lg e)) ∈ C.image (fun S => T + S) := h1.symm ▸ hC.1
  obtain ⟨S, hS, hS'⟩ := Finset.mem_image.1 h2
  rwa [neg_eq_of_add_eq_zero_right hS']

def finsetAddSubgroup {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) : AddSubgroup (Pt (lg e)) where
  carrier := ↑C
  add_mem' := fun {a b} ha hb => hC.2.1 a ha b hb
  zero_mem' := hC.1
  neg_mem' := fun ha => neg_mem hC ha

theorem noOrdTwo {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {T : Pt (lg e)} (hT : T ∈ C) (h2 : T + T = 0) :
    T = 0 := by
  by_contra h0
  let t : finsetAddSubgroup hC := ⟨T, hT⟩
  have ht : addOrderOf t = 2 := by
    apply addOrderOf_eq_prime
    · apply Subtype.ext
      show 2 • T = 0
      rw [two_nsmul, h2]
    · intro h
      exact h0 (congrArg Subtype.val h)
  have hd := addOrderOf_dvd_natCard t
  have hc : Nat.card (finsetAddSubgroup hC) = C.card := by
    show Nat.card (↑(↑C : Set (Pt (lg e)))) = C.card
    simp
  rw [ht, hc] at hd
  exact (Nat.not_even_iff_odd.2 hC.2.2) (even_iff_two_dvd.2 hd)

theorem ordTwo {T : Pt (lg e)} {j : Fin 3} (hT : T ≠ 0) (hx : xc T = e j) : T + T = 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x = e j := hx
    have h1 := curveEqn h
    have hy : y = 0 := by
      have : y ^ 2 = 0 := by
        rw [h1]
        fin_cases j <;> simp [hx']
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    apply Affine.Point.add_self_of_Y_eq
    simp [Affine.negY, lg, hy]

theorem step {Q T : Pt (lg e)} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hQ : Q ≠ 0)
    (hQx : xc Q = e j) (hT : T ≠ 0) (hx : xc T ≠ e j) :
    xc (Q + T) - e i = (e j - e i) * (xc T - e k) / (xc T - e j) := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some a b hab =>
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have ha : a = e j := hQx
    have hx' : x ≠ e j := hx
    subst ha
    have hne : e j - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx')
    have hne' : x - e j ≠ 0 := sub_ne_zero.2 hx'
    have hb : b = 0 := by
      have h1 := curveEqn hab
      have : b ^ 2 = 0 := by
        rw [h1]
        fin_cases j <;> simp
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    subst hb
    have h1 := curveEqn h
    have hp : (x - e 0) * (x - e 1) * (x - e 2) = (x - e i) * (x - e j) * (x - e k) :=
      (prod_sum_fin_three_perm (fun t => x - e t) i j k hij hik hjk).1
    have hs := (prod_sum_fin_three_perm e i j k hij hik hjk).2
    rw [hp] at h1
    rw [Affine.Point.add_of_X_ne (Ne.symm hx')]
    show (lg e).toAffine.addX _ _ _ - e i = (e j - e i) * (x - e k) / (x - e j)
    rw [Affine.slope_of_X_ne (Ne.symm hx'), eq_div_iff hne']
    have hL : ((0 - y) / (e j - x)) ^ 2 * (x - e j) = (x - e i) * (x - e k) := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hne)]
      linear_combination (x - e j) * h1
    simp only [Affine.addX, lg]
    linear_combination hL + (x - e j) * hs

end ModularityOverCMFields.LegendreTwoTorsion

namespace ModularityOverCMFields.CurveReductionLemmas
open ModularityOverCMFields.LegendreTwoTorsion

theorem qExt : AdditiveOfGenericAdditive := by
  intro A B _ _ _ φ h P Q
  obtain ⟨S₁, h₁⟩ := h (P + Q)
  obtain ⟨S₂, h₂⟩ := h P
  obtain ⟨S₃, h₃⟩ := h Q
  obtain ⟨R, hR⟩ := Infinite.exists_notMem_finset (S₁ ∪ S₂.image (fun a => a - Q) ∪ S₃)
  simp only [Finset.mem_union, not_or, Finset.mem_image, not_exists, not_and] at hR
  obtain ⟨⟨hR₁, hR₂⟩, hR₃⟩ := hR
  have hQR : Q + R ∉ S₂ := fun hm => hR₂ _ hm (by abel)
  have a₁ := h₁ R hR₁
  have a₂ := h₂ _ hQR
  have a₃ := h₃ R hR₃
  rw [← add_assoc, a₃] at a₂
  rw [a₁] at a₂
  rw [← add_assoc] at a₂
  exact add_right_cancel a₂

theorem qVal : QuotientValueAtTwoTorsion := by
  intro e C _ hC i j k hij hik hjk Q hQ hQx
  have hx : ∀ T ∈ C.erase 0, xc T ≠ e j := fun T hT hxT =>
    (Finset.mem_erase.1 hT).1 (noOrdTwo hC (Finset.mem_erase.1 hT).2 (ordTwo (Finset.mem_erase.1 hT).1 hxT))
  have h1 : ∏ T ∈ C.erase 0, (xc (Q + T) - e i) =
      (e j - e i) ^ (C.card - 1) * cc C (e k) / cc C (e j) := by
    rw [Finset.prod_congr rfl fun T hT =>
      step hij hik hjk hQ hQx (Finset.mem_erase.1 hT).1 (hx T hT)]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem hC.1]
    rfl
  have hp : (e j - e i) * (e j - e i) ^ (C.card - 1) = (e j - e i) ^ C.card := by
    rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.2 ⟨0, hC.1⟩)]
  have h2 := Finset.mul_prod_erase C (fun T => xc (Q + T) - e i) hC.1
  simp only [add_zero] at h2
  rw [nX, ← h2, h1, hQx, ← hp]
  ring

theorem qY : QuotientLegendreEquation := by
  intro e C _ hC P hP
  have hne : ∀ T ∈ C, P + T ≠ 0 := fun T hT h0 =>
    hP (by rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem hC hT)
  have h1 : (∏ T ∈ C, TotallyRealModularity.X.ps (P + T)) ^ 2 =
      4 ^ C.card * ∏ i, ∏ T ∈ C, (xc (P + T) - e i) := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun T hT => ps_sq (hne T hT),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_comm]
  have h2 : (∏ T ∈ C.erase 0, TotallyRealModularity.X.ps T) ^ 2 = 4 ^ (C.card - 1) * ∏ i, cc C (e i) := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun T hT => ps_sq (Finset.mem_erase.1 hT).1,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hC.1, Finset.prod_comm]
    rfl
  have h4 : (4 : Qb) ^ C.card = 4 * 4 ^ (C.card - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.2 ⟨0, hC.1⟩)]
  have hc : (4 : Qb) ^ (C.card - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [nY, nX, div_pow, h1, h2, Finset.prod_div_distrib]
  rw [h4, mul_comm 4, mul_assoc, mul_div_mul_left _ _ hc, mul_div_assoc]

end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas

variable {e : Fin 3 → Qb}

theorem prodShift {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {T : Pt (lg e)} (hT : T ∈ C)
    (f : Pt (lg e) → Qb) : ∏ S ∈ C, f (T + S) = ∏ S ∈ C, f S := by
  have h1 : C.image (fun S => T + S) = C :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun S hS => hC.2.1 T hT S hS)
      (Finset.card_image_of_injective _ (add_right_injective T)).ge
  conv_rhs => rw [← h1]
  rw [Finset.prod_image fun a _ b _ h => add_left_cancel h]

theorem prodNeg {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (f : Pt (lg e) → Qb) :
    ∏ S ∈ C, f (-S) = ∏ S ∈ C, f S := by
  have h1 : C.image (fun S => -S) = C :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun S hS => LegendreTwoTorsion.neg_mem hC hS)
      (Finset.card_image_of_injective _ neg_injective).ge
  conv_rhs => rw [← h1]
  rw [Finset.prod_image fun a _ b _ h => neg_injective h]

theorem nX_add_of_mem {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {T : Pt (lg e)} (hT : T ∈ C) (i : Fin 3)
    (P : Pt (lg e)) : nX C i (P + T) = nX C i P := by
  unfold nX
  congr 1
  rw [← prodShift hC hT (fun S => xc (P + S) - e i)]
  simp only [add_assoc]

theorem nY_add_of_mem {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {T : Pt (lg e)} (hT : T ∈ C)
    (P : Pt (lg e)) : nY C (P + T) = nY C P := by
  unfold nY
  congr 1
  rw [← prodShift hC hT (fun S => TotallyRealModularity.X.ps (P + S))]
  simp only [add_assoc]

theorem xCoord_neg₃ (R : Pt (lg e)) : xc (-R) = xc R := by
  cases R with
  | zero => rfl
  | some x y h => rfl

theorem ps_neg (R : Pt (lg e)) : TotallyRealModularity.X.ps (-R) = -TotallyRealModularity.X.ps R := by
  cases R with
  | zero => show TotallyRealModularity.X.ps (-(0 : Pt (lg e))) = -TotallyRealModularity.X.ps 0; rw [neg_zero]; show (0 : Qb) = -0; exact neg_zero.symm
  | some x y h =>
    show 2 * (lg e).toAffine.negY x y + 0 * x + 0 = -(2 * y + 0 * x + 0)
    simp only [WeierstrassCurve.Affine.negY, lg]
    ring

theorem nX_neg_eq_self {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (i : Fin 3) (P : Pt (lg e)) :
    nX C i (-P) = nX C i P := by
  unfold nX
  congr 1
  rw [← prodNeg hC (fun S => xc (P + S) - e i)]
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [← xCoord_neg₃ (P + -S), neg_add, neg_neg]

theorem nY_neg_eq_neg {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (P : Pt (lg e)) :
    nY C (-P) = -nY C P := by
  unfold nY
  rw [← prodNeg hC (fun S => TotallyRealModularity.X.ps (P + S))]
  have h : ∀ S ∈ C, TotallyRealModularity.X.ps (-P + S) = -TotallyRealModularity.X.ps (P + -S) := fun S _ => by
    rw [← ps_neg, neg_add, neg_neg]
  rw [Finset.prod_congr rfl h, Finset.prod_neg, hC.2.2.neg_one_pow, neg_one_mul, neg_div]

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas

variable {e : Fin 3 → Qb}

theorem ne_of_distinct_legendre_roots (hd : DistinctRoots e) {i j : Fin 3} (h : i ≠ j) : e i ≠ e j := by
  obtain ⟨h01, h02, h12⟩ := hd
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl h | exact h01 | exact Ne.symm h01 | exact h02 | exact Ne.symm h02 | exact h12 | exact Ne.symm h12

theorem twoTorsion_nonsingular (hd : DistinctRoots e) (j : Fin 3) : (lg e).toAffine.Nonsingular (e j) 0 := by
  obtain ⟨h01, h02, h12⟩ := hd
  have a := sub_ne_zero.2 h01
  have b := sub_ne_zero.2 h02
  have c := sub_ne_zero.2 h12
  rw [Affine.nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [Affine.equation_iff]
    simp only [lg]
    fin_cases j <;> simp <;> ring
  · simp only [lg]
    intro h
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h
    · exact mul_ne_zero a b (by first | linear_combination h | linear_combination -h)
    · exact mul_ne_zero a (sub_ne_zero.2 (Ne.symm h12)) (by first | linear_combination h | linear_combination -h)
    · exact mul_ne_zero b c (by first | linear_combination h | linear_combination -h)

def tp (hd : DistinctRoots e) (j : Fin 3) : Pt (lg e) := .some (e j) 0 (twoTorsion_nonsingular hd j)

theorem twoTorsionPoint_ne_zero (hd : DistinctRoots e) (j : Fin 3) : tp hd j ≠ 0 := by
  intro h; cases h

theorem twoTorsionPoint_add_self (hd : DistinctRoots e) (j : Fin 3) : tp hd j + tp hd j = 0 :=
  LegendreTwoTorsion.ordTwo (twoTorsionPoint_ne_zero hd j) rfl

theorem tp_not_mem_subgroup (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (j : Fin 3) : tp hd j ∉ C :=
  fun h => twoTorsionPoint_ne_zero hd j (LegendreTwoTorsion.noOrdTwo hC h (twoTorsionPoint_add_self hd j))

theorem cc_ne {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (i : Fin 3) : cc C (e i) ≠ 0 := by
  unfold cc
  rw [Finset.prod_ne_zero_iff]
  intro T hT h
  have hT0 := Finset.ne_of_mem_erase hT
  exact hT0 (LegendreTwoTorsion.noOrdTwo hC (Finset.mem_of_mem_erase hT) (LegendreTwoTorsion.ordTwo hT0 (sub_eq_zero.1 h)))

theorem nX_tp_self_eq_zero (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (i : Fin 3) :
    nX C i (tp hd i) = 0 := by
  unfold nX
  rw [Finset.prod_eq_zero hC.1 (by rw [add_zero]; exact sub_self _), zero_div]

theorem nX_tp_ne_zero_of_ne (hd : DistinctRoots e) {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) {i j : Fin 3} (hij : i ≠ j) :
    nX C i (tp hd j) ≠ 0 := by
  unfold nX
  refine div_ne_zero ?_ (cc_ne hC i)
  rw [Finset.prod_ne_zero_iff]
  intro T hT h
  have h1 : tp hd j + T ≠ 0 := by
    intro h0
    have : T = tp hd j := by
      rw [eq_neg_of_add_eq_zero_right h0]; exact neg_eq_of_add_eq_zero_right (twoTorsionPoint_add_self hd j)
    exact tp_not_mem_subgroup hd hC j (this ▸ hT)
  have h2 := LegendreTwoTorsion.ordTwo h1 (sub_eq_zero.1 h)
  have h3 : T + T = 0 := by
    have : tp hd j + T + (tp hd j + T) = (tp hd j + tp hd j) + (T + T) := by abel
    rwa [this, twoTorsionPoint_add_self, zero_add] at h2
  have h4 := LegendreTwoTorsion.noOrdTwo hC hT h3
  subst h4
  rw [add_zero] at h
  exact ne_of_distinct_legendre_roots hd (Ne.symm hij) (sub_eq_zero.1 h)

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreQuotientExistence
open ModularityOverCMFields.CurveReductionLemmas

variable {l : ℕ} {O : ValuationSubring Qb} {e : Fin 3 → Qb}

theorem reversed_eval_eq_pow_mul_eval_inv (m : ℕ) (g : Qb[X]) (hg : g.natDegree ≤ m) {a : Qb} (ha : a ≠ 0) :
    gv m g a = a ^ m * g.eval a⁻¹ := by
  let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha)
  have h := eval₂_reflect_mul_pow (RingHom.id Qb) a⁻¹ m g hg
  rw [invOf_eq_inv, inv_inv] at h
  have h' : (reflect m g).eval a * a⁻¹ ^ m = g.eval a⁻¹ := h
  rw [gv, ← h', mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, mul_one]

theorem prod_one_sub_mul_eq_sq {ι : Type} (S : Finset ι) (w : ι → Qb) (m : ℕ) (g : Qb[X]) (hg : g.natDegree ≤ m)
    (hS : S.card = 2 * m) (hp : ∏ T ∈ S, (X - Polynomial.C (w T)) = g ^ 2) {a : Qb} (ha : a ≠ 0) :
    ∏ T ∈ S, (1 - a * w T) = gv m g a ^ 2 := by
  have h1 : ∏ T ∈ S, (a⁻¹ - w T) = (g.eval a⁻¹) ^ 2 := by
    have := congrArg (eval a⁻¹) hp
    simpa [eval_prod] using this
  have h2 : ∏ T ∈ S, (1 - a * w T) = a ^ (2 * m) * ∏ T ∈ S, (a⁻¹ - w T) := by
    rw [← hS, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun T _ => by field_simp
  rw [h2, h1, reversed_eval_eq_pow_mul_eval_inv m g hg ha]
  ring

theorem roots_distinct_of_good (h : GoodOrdinaryReductionAt l O e) : DistinctRoots e := by
  have key : ∀ i j : Fin 3, i ≠ j → e i ≠ e j := fun i j hij he => by
    have := h.unit i j hij
    rw [he, sub_self, map_zero] at this
    exact zero_ne_one this
  exact ⟨key 0 1 (by decide), key 0 2 (by decide), key 1 2 (by decide)⟩

theorem lamInt (h : GoodOrdinaryReductionAt l O e) : O.valuation (lam e) ≤ 1 := by
  rw [lam, map_div₀, h.unit 1 0 (by decide), h.unit 2 0 (by decide)]
  simp

theorem lamNe (h : GoodOrdinaryReductionAt l O e) : lam e ≠ 0 := by
  have hd := roots_distinct_of_good h
  exact div_ne_zero (sub_ne_zero.2 hd.1.symm) (sub_ne_zero.2 hd.2.1.symm)

theorem card_canonical_subgroup (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) : D.card = l := by
  have h1 : Nat.card (↑(↑D : Set (Pt (lg e)))) = D.card := by simp
  rw [hD] at h1
  exact h1.symm.trans h.ord

theorem xNe (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) {T : Pt (lg e)}
    (hT : T ∈ D.erase 0) (i : Fin 3) : xc T - e i ≠ 0 := by
  obtain ⟨h0, hm⟩ := Finset.mem_erase.1 hT
  have hm' : T ∈ can l O e := by rw [← hD]; exact hm
  have hE : 1 < O.valuation (xc T) := hm'.2.resolve_left h0
  intro hx
  rw [sub_eq_zero.1 hx] at hE
  exact absurd (h.int i) (not_le.2 hE)

theorem ratio (h : GoodOrdinaryReductionAt l O e) {D : Finset (Pt (lg e))} (hD : ↑D = can l O e) {T : Pt (lg e)}
    (hT : T ∈ D.erase 0) :
    (1 - 1 * wh T) / (1 - lam e * wh T) = (xc T - e 2) / (xc T - e 1) := by
  have hd := roots_distinct_of_good h
  have h0 := xNe h hD hT 0
  have h20 : e 2 - e 0 ≠ 0 := sub_ne_zero.2 hd.2.1.symm
  have a1 : 1 - 1 * wh T = (xc T - e 2) / (xc T - e 0) := by
    rw [wh]; field_simp; ring
  have a2 : 1 - lam e * wh T = (xc T - e 1) / (xc T - e 0) := by
    rw [wh, lam]; field_simp; ring
  rw [a1, a2, div_div_div_cancel_right₀ h0]

theorem lamForm (hC : Comp) (h : GoodOrdinaryReductionAt l O e) {f : Fin 3 → Qb} {D : Finset (Pt (lg e))} {φ}
    (hD : ↑D = can l O e) (hq : Quo e f D φ) {g : Qb[X]} (hg : g.natDegree = (l - 1) / 2)
    (hp : ∏ T ∈ D.erase 0, (X - Polynomial.C (wh T)) = g ^ 2) :
    lam f = lam e ^ l * (gv ((l - 1) / 2) g 1 / gv ((l - 1) / 2) g (lam e)) ^ 4 := by
  have hc := card_canonical_subgroup h hD
  have hl : Odd l := h.five.1.odd_of_ne_two (by have := h.five.2.1; omega)
  have h0 : (0 : Pt (lg e)) ∈ D := by
    have : (0 : Pt (lg e)) ∈ can l O e := ⟨smul_zero _, Or.inl rfl⟩
    rw [← hD] at this; exact this
  have hS : (D.erase 0).card = 2 * ((l - 1) / 2) := by
    rw [Finset.card_erase_of_mem h0, hc]
    obtain ⟨t, rfl⟩ := hl
    omega
  have w1 := prod_one_sub_mul_eq_sq (D.erase 0) wh _ g hg.le hS hp one_ne_zero
  have w2 := prod_one_sub_mul_eq_sq (D.erase 0) wh _ g hg.le hS hp (lamNe h)
  have hr : cc D (e 2) / cc D (e 1) =
      (gv ((l - 1) / 2) g 1) ^ 2 / (gv ((l - 1) / 2) g (lam e)) ^ 2 := by
    rw [← w1, ← w2, ← Finset.prod_div_distrib, cc, cc, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun T hT => (ratio h hD hT).symm
  rw [hC.2.2.1 e f D φ (roots_distinct_of_good h) hq, hc, hr, ← div_pow, ← pow_mul]

end ModularityOverCMFields.LegendreQuotientExistence
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule WithZero
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreQuotientReduction
section
variable {R : Type} [CommRing R]
def auxiliaryCoeffThree (a2 a4 a6 x2 e : R) : R := 2 * (-2*a2*e*x2 - a4*e - a4*x2 - 2*a6 - 3*e*x2^2 + x2^3)
def auxiliaryCoeffTwo (a2 a4 a6 x2 e : R) : R := -4*a2*a6 + 8*a2*e*x2^2 + a4^2 + 2*a4*e*x2 + 4*a4*x2^2 - 4*a6*e + 4*a6*x2 +
  14*e*x2^3 - 5*x2^4
def qc1 (a2 a4 a6 x2 e : R) : R :=
  2*x2*(4*a2*a6 - 2*a2*e*x2^2 - a4^2 + a4*e*x2 - a4*x2^2 + 4*a6*e + 2*a6*x2 - 5*e*x2^3 + 2*x2^4)
def qc0 (a2 a4 a6 x2 e : R) : R := -x2^2*(4*a2*a6 - a4^2 + 2*a4*e*x2 + 4*a6*e + 4*a6*x2 - 2*e*x2^3 + x2^4)
def pn (a2 a4 a6 x2 e x1 : R) : R :=
  auxiliaryCoeffThree a2 a4 a6 x2 e * x1 ^ 3 + auxiliaryCoeffTwo a2 a4 a6 x2 e * x1 ^ 2 + qc1 a2 a4 a6 x2 e * x1 + qc0 a2 a4 a6 x2 e
end

theorem pair {L : Type} [Field L] {W : WeierstrassCurve L} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) {x1 y1 x2 y2 : L}
    (p : W.toAffine.Nonsingular x1 y1) (q : W.toAffine.Nonsingular x2 y2) (hx : x1 ≠ x2) (e : L) :
    (xc (Point.some x1 y1 p + Point.some x2 y2 q) - e) * (xc (Point.some x1 y1 p - Point.some x2 y2 q) - e) -
      (x2 - e) ^ 2 = pn W.a₂ W.a₄ W.a₆ x2 e x1 / (x1 - x2) ^ 4 := by
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
  have e1 : y1 ^ 2 = x1 ^ 3 + W.a₂ * x1 ^ 2 + W.a₄ * x1 + W.a₆ := by
    have := (equation_iff x1 y1).1 p.1; rw [h1, h3] at this; linear_combination this
  have e2 : y2 ^ 2 = x2 ^ 3 + W.a₂ * x2 ^ 2 + W.a₄ * x2 + W.a₆ := by
    have := (equation_iff x2 y2).1 q.1; rw [h1, h3] at this; linear_combination this
  rw [show Point.some x1 y1 p - Point.some x2 y2 q = Point.some x1 y1 p + -Point.some x2 y2 q from
    sub_eq_add_neg _ _, Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
  simp only [xc, addX, negY, slope_of_X_ne hx, h1, h3]
  set u := (x1 - x2)⁻¹ with hu
  have key : ∀ a b : L, a / (x1 - x2) = a * u := fun a b => div_eq_mul_inv _ _
  rw [key _ 0, key _ 0]
  have k2 : ((y1 - y2) * u) ^ 2 + 0 * ((y1 - y2) * u) - W.a₂ - x1 - x2 - e =
      (y1 ^ 2 + y2 ^ 2) * u ^ 2 - 2 * y1 * y2 * u ^ 2 - (W.a₂ + x1 + x2 + e) := by ring
  have k3 : ((y1 - (-y2 - 0 * x2 - 0)) * u) ^ 2 + 0 * ((y1 - (-y2 - 0 * x2 - 0)) * u) - W.a₂ - x1 - x2 - e =
      (y1 ^ 2 + y2 ^ 2) * u ^ 2 + 2 * y1 * y2 * u ^ 2 - (W.a₂ + x1 + x2 + e) := by ring
  rw [k2, k3]
  have k4 : ∀ s t w : L, (s - t - w) * (s + t - w) = s ^ 2 - t ^ 2 - 2 * s * w + w ^ 2 := fun s t w => by ring
  rw [k4, show (2 * y1 * y2 * u ^ 2) ^ 2 = 4 * y1 ^ 2 * y2 ^ 2 * u ^ 4 by ring, e1, e2, hu]
  field_simp
  simp only [pn, auxiliaryCoeffThree, auxiliaryCoeffTwo, qc1, qc0]
  ring

theorem valuation_le_exp_neg_two_of_double_pole {L : Type} [Field L] {K : Type} [Field K] (j : K →+* L) (v : Valuation L (WithZero (Multiplicative ℤ)))
    (hj : ∀ c, v (j c) ≤ 1) (a2 a4 a6 x2 e : K) (x1 : L) (hx : v x1 = exp 2) :
    v (pn (j a2) (j a4) (j a6) (j x2) (j e) x1 / (x1 - j x2) ^ 4) ≤ exp (-2) := by
  have d : v (x1 - j x2) = exp 2 := by
    rw [Valuation.map_sub_eq_of_lt_left]; exact hx; rw [hx]; exact (hj _).trans_lt (by simp [← exp_zero])
  have t : ∀ (c : K) (k : ℕ), k ≤ 3 → v (j c * x1 ^ k) ≤ exp 6 := fun c k hk => by
    rw [map_mul, map_pow, hx, ← exp_nsmul]
    calc v (j c) * exp (k • (2 : ℤ)) ≤ 1 * exp (k • (2 : ℤ)) := mul_le_mul' (hj c) le_rfl
      _ ≤ exp 6 := by rw [one_mul, exp_le_exp]; simp only [nsmul_eq_mul]; omega
  have n : v (pn (j a2) (j a4) (j a6) (j x2) (j e) x1) ≤ exp 6 := by
    have m3 : auxiliaryCoeffThree (j a2) (j a4) (j a6) (j x2) (j e) = j (auxiliaryCoeffThree a2 a4 a6 x2 e) := by simp [auxiliaryCoeffThree, map_ofNat]
    have m2 : auxiliaryCoeffTwo (j a2) (j a4) (j a6) (j x2) (j e) = j (auxiliaryCoeffTwo a2 a4 a6 x2 e) := by simp [auxiliaryCoeffTwo, map_ofNat]
    have m1 : qc1 (j a2) (j a4) (j a6) (j x2) (j e) = j (qc1 a2 a4 a6 x2 e) := by simp [qc1, map_ofNat]
    have m0 : qc0 (j a2) (j a4) (j a6) (j x2) (j e) = j (qc0 a2 a4 a6 x2 e) := by simp [qc0, map_ofNat]
    have t0 := t (qc0 a2 a4 a6 x2 e) 0 (by norm_num)
    rw [pow_zero, mul_one] at t0
    simp only [pn, m3, m2, m1, m0]
    refine v.map_add_le (v.map_add_le (v.map_add_le (t _ 3 le_rfl) (t _ 2 (by norm_num))) ?_) t0
    simpa using t _ 1 (by norm_num)
  rw [map_div₀, map_pow, d, ← exp_nsmul, div_le_iff₀ (by simp), ← exp_add]
  simpa using n
end ModularityOverCMFields.LegendreQuotientReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule WithZero
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreQuotientReduction
open ModularityOverCMFields.CurveReductionLemmas

theorem negm {e : Fin 3 → Qb} {C : Finset (Pt (lg e))} (hS : CurveReductionLemmas.Sub C) {T : Pt (lg e)} (hT : T ∈ C) : -T ∈ C := by
  have im : C.image (· + T) = C := Finset.eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨S, hS', rfl⟩ := Finset.mem_image.1 hx; exact hS.2.1 S hS' T hT)
    (by rw [Finset.card_image_of_injective _ (add_left_injective T)])
  have h0 : (0 : Pt (lg e)) ∈ C.image (· + T) := by rw [im]; exact hS.1
  obtain ⟨S, hS', e0⟩ := Finset.mem_image.1 h0
  rwa [← eq_neg_of_add_eq_zero_left e0]

theorem no2 {e : Fin 3 → Qb} {C : Finset (Pt (lg e))} (hS : CurveReductionLemmas.Sub C) {T : Pt (lg e)} (hT : T ∈ C)
    (h2 : 2 • T = 0) : T = 0 := by
  let G : AddSubgroup (Pt (lg e)) := ⟨⟨⟨(C : Set (Pt (lg e))), fun {a b} ha hb => hS.2.1 a ha b hb⟩, hS.1⟩,
    fun {a} ha => negm hS ha⟩
  have ck : Nat.card G = C.card := by
    rw [← Fintype.card_coe C, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)
  have d1 := AddSubgroup.addOrderOf_dvd_natCard G (x := T) hT
  have d2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [ck] at d1
  rcases (Nat.dvd_prime Nat.prime_two).1 d2 with h | h
  · exact AddMonoid.addOrderOf_eq_one_iff.1 h
  · rw [h] at d1; exact absurd (Nat.odd_iff.1 hS.2.2) (by omega)

theorem two_smul_eq_zero_of_x_eq_root (e : Fin 3 → Qb) (i : Fin 3) (T : Pt (lg e)) (hT : T ≠ 0) (hx : xc T = e i) : 2 • T = 0 := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT
  simp only [xc] at hx
  subst hx
  have eq := (equation_iff _ y).1 h.1
  have y0 : y = 0 := by
    have : y ^ 2 = 0 := by
      fin_cases i <;> simp [lg] at eq <;> linear_combination eq
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have nn : -(Point.some (e i) y h) = Point.some (e i) y h := by
    rw [Point.neg_some]
    simp [negY, lg, y0]
  rw [two_nsmul]
  nth_rewrite 1 [← nn]
  exact neg_add_cancel _

theorem subgroup_const_root_ne_zero {e : Fin 3 → Qb} {C : Finset (Pt (lg e))} (hS : CurveReductionLemmas.Sub C) (i : Fin 3) : cc C (e i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun T hT h => (Finset.mem_erase.1 hT).1
    (no2 hS (Finset.mem_erase.1 hT).2 (two_smul_eq_zero_of_x_eq_root e i T (Finset.mem_erase.1 hT).1 (sub_eq_zero.1 h)))

theorem discriminant_ne_zero_of_distinct {e : Fin 3 → Qb} (h : DistinctRoots e) : (lg e).Δ ≠ 0 := by
  have : (lg e).Δ = 16 * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ^ 2 := by
    simp only [Δ, b₂, b₄, b₆, b₈, lg]; ring
  rw [this]
  refine mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero ?_ ?_) ?_))
  exacts [sub_ne_zero.2 h.1, sub_ne_zero.2 h.2.1, sub_ne_zero.2 h.2.2]

section
variable {L : Type} [Field L] (v : Valuation L (WithZero (Multiplicative ℤ)))
theorem pdiff {ι : Type} (s : Finset ι) (a b : ι → L) (ε : WithZero (Multiplicative ℤ))
    (ha : ∀ i ∈ s, v (a i) ≤ 1) (hb : ∀ i ∈ s, v (b i) ≤ 1) (hab : ∀ i ∈ s, v (a i - b i) ≤ ε) :
    v (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ ε ∧ v (∏ i ∈ s, b i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    obtain ⟨i1, i2⟩ := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi)) (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hx1 := ha x (Finset.mem_insert_self x s)
    have hx2 := hb x (Finset.mem_insert_self x s)
    have hx3 := hab x (Finset.mem_insert_self x s)
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    refine ⟨?_, by rw [map_mul]; exact mul_le_one' hx2 i2⟩
    have : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [this]
    refine v.map_add_le ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul' hx1 i1).trans (by rw [one_mul])
    · exact (mul_le_mul' hx3 i2).trans (by rw [mul_one])
end

theorem xCoord_add_mul_xCoord_sub {L : Type} [Field L] {W : WeierstrassCurve L} (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (R Q : Pt W)
    (hR : R ≠ 0) (hQ : Q ≠ 0) (hx : xc R ≠ xc Q) (e : L) :
    (xc (R + Q) - e) * (xc (R - Q) - e) - (xc Q - e) ^ 2 = pn W.a₂ W.a₄ W.a₆ (xc Q) e (xc R) / (xc R - xc Q) ^ 4 := by
  rcases R with _ | ⟨x1, y1, p⟩
  · exact absurd rfl hR
  rcases Q with _ | ⟨x2, y2, q⟩
  · exact absurd rfl hQ
  exact pair h1 h3 p q hx e
end ModularityOverCMFields.LegendreQuotientReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule EllipticTateModule.OrdinaryReductionKernel WithZero
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreQuotientReduction
open ModularityOverCMFields.CurveReductionLemmas

theorem valuation_prod_le_one_and_reduction_prod {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {π : K → K'} (h : IsResidueEmbedding v π) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, v (f i) ≤ 1) : v (∏ i ∈ s, f i) ≤ 1 ∧ π (∏ i ∈ s, f i) = ∏ i ∈ s, π (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert a s ha ih =>
    have ih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul _ _ ha' ih.1, ih.2, map_mul]
    exact ⟨mul_le_one' ha' ih.1, rfl⟩

section
variable {e : Fin 3 → Qb} (D : CurveFunctionField (lg e)) (hP : T.PointMapAdditive) (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm)
  (hW : (lg e).Δ ≠ 0) (C : Finset (Pt (lg e)))

def GenericQuotientX (i : Fin 3) : D.L := (∏ S ∈ C, (xc (D.g + cs D hP S) - D.j (e i))) / D.j (cc C (e i))

theorem valuation_const_eq_one₈ (k : D.ι) {c : Qb} (hc : c ≠ 0) : D.v k (D.j c) = 1 :=
  (D.cst k c).1.eq_of_not_lt fun h => hc ((D.cst k c).2.symm.trans (((D.rd k).ker _ (D.cst k c).1).2 h))

theorem residue_div_const (k : D.ι) {N : D.L} {c : Qb} (hc : c ≠ 0) (hN : D.v k N ≤ 1) :
    D.v k (N / D.j c) ≤ 1 ∧ D.π k (N / D.j c) = D.π k N / c := by
  have v1 := valuation_const_eq_one₈ D k hc
  have a : D.v k (N / D.j c) ≤ 1 := by rw [map_div₀, v1, div_one]; exact hN
  refine ⟨a, ?_⟩
  have jc : D.j c ≠ 0 := fun h => by rw [h, map_zero] at v1; exact zero_ne_one v1
  have := (D.rd k).mul _ _ a (D.cst k c).1
  rw [div_mul_cancel₀ _ jc, (D.cst k c).2] at this
  rw [this, mul_div_cancel_right₀ _ hc]

include hR hD hW in
theorem good (hS : CurveReductionLemmas.Sub C) (k : D.ι) (hk : ∀ S ∈ C, D.ev k D.g + S ≠ 0) (i : Fin 3) :
    D.v k (GenericQuotientX D hP C i) ≤ 1 ∧ D.π k (GenericQuotientX D hP C i) = nX C i (D.ev k D.g) := by
  obtain ⟨gd, ec, -⟩ := hD _ _ D hW
  have r : ∀ S ∈ C, D.v k (xc (D.g + cs D hP S) - D.j (e i)) ≤ 1 ∧
      D.π k (xc (D.g + cs D hP S) - D.j (e i)) = xc (D.ev k D.g + S) - e i := fun S hS' => by
    have ev : rho hR (gd k) (D.g + cs D hP S) = D.ev k D.g + S := by
      rw [map_add]; exact congrArg _ (ec k S)
    have a := rx hR (gd k) (P := D.g + cs D hP S) (by rw [ev]; exact hk S hS')
    rw [ev] at a
    have b := reduction_sub₃ (D.rd k) a.1 (D.cst k (e i)).1
    rw [a.2, (D.cst k _).2] at b
    exact b
  have p := valuation_prod_le_one_and_reduction_prod (D.rd k) C _ fun S hS' => (r S hS').1
  have q := residue_div_const D k (subgroup_const_root_ne_zero hS i) p.1
  refine ⟨q.1, ?_⟩
  rw [GenericQuotientX, q.2, p.2, nX]
  congr 1
  exact Finset.prod_congr rfl fun S hS' => (r S hS').2
end
end ModularityOverCMFields.LegendreQuotientReduction
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule EllipticTateModule.OrdinaryReductionKernel WithZero
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreQuotientReduction
open ModularityOverCMFields.CurveReductionLemmas
variable {e : Fin 3 → Qb} (D : CurveFunctionField (lg e)) (hP : T.PointMapAdditive) (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm)
  (hW : (lg e).Δ ≠ 0) (C : Finset (Pt (lg e)))

include hG hR hD hW in
theorem bad (hS : CurveReductionLemmas.Sub C) (k : D.ι) (T0 : Pt (lg e)) (hT0 : T0 ∈ C) (hk : D.ev k D.g + T0 = 0) (i : Fin 3) :
    D.v k (GenericQuotientX D hP C i - xc (D.g + cs D hP T0)) ≤ 1 := by
  obtain ⟨gd, ec, -⟩ := hD _ _ D hW
  have hxs : ∀ S, xc (cs D hP S) = D.j (xc S) := ((hP Qb D.L (lg e)).1 D.j _ rfl).2.2
  have vh : D.v k (xc (D.g + cs D hP T0)) = exp 2 := by
    have := hval D hP hG hR hD hW k 1 (by simp) T0
    rw [one_smul, one_smul, if_pos hk] at this
    rcases max_choice 1 (D.v k (xc (D.g + cs D hP T0))) with m | m
    · rw [LocalNaiveHeight, m] at this; exact absurd this (by rw [← exp_zero, exp_inj]; norm_num)
    · rw [LocalNaiveHeight, m] at this; exact this
  set h := D.g + cs D hP T0 with hh
  have ev : ∀ B, rho hR (gd k) (h + cs D hP B) = B := fun B => by
    rw [map_add, map_add, show rho hR (gd k) (cs D hP T0) = T0 from ec k T0,
      show rho hR (gd k) (cs D hP B) = B from ec k B, show rho hR (gd k) D.g = D.ev k D.g from rfl, hk, zero_add]
  have jle : ∀ c, D.v k (D.j c) ≤ 1 := fun c => (D.cst k c).1
  have h0 : h ≠ 0 := fun h' => by
    rw [h', show xc (0 : Pt ((lg e).map D.j)) = 0 from rfl, map_zero] at vh; exact exp_ne_zero vh.symm
  have cs0 : ∀ S, S ≠ 0 → cs D hP S ≠ 0 := fun S hS0 h' => hS0 (by
    have := ec k S
    rw [show D.c S = cs D hP S from rfl, h'] at this
    rw [← this]; exact map_zero (rho hR (gd k)))
  have xne : ∀ S, xc h ≠ xc (cs D hP S) := fun S h' => by
    have := jle (xc S)
    rw [← hxs, ← h', vh, ← exp_zero, exp_le_exp] at this; norm_num at this
  have rxS : ∀ B, B ≠ 0 → D.v k (xc (h + cs D hP B) - D.j (e i)) ≤ 1 ∧
      D.π k (xc (h + cs D hP B) - D.j (e i)) = xc B - e i := fun B hB => by
    have a := rx hR (gd k) (P := h + cs D hP B) (by rw [ev]; exact hB)
    rw [ev] at a
    have b := reduction_sub₃ (D.rd k) a.1 (jle (e i))
    rwa [a.2, (D.cst k _).2] at b
  set c := cc C (e i) with hcdef
  have hc : c ≠ 0 := subgroup_const_root_ne_zero hS i
  set N := ∏ S ∈ C.erase 0, (xc (h + cs D hP S) - D.j (e i)) with hN
  have pN := valuation_prod_le_one_and_reduction_prod (D.rd k) (C.erase 0) _ fun S hS' => (rxS S (Finset.mem_erase.1 hS').1).1
  have πN : D.π k N = c := by
    rw [pN.2]; exact Finset.prod_congr rfl fun S hS' => (rxS S (Finset.mem_erase.1 hS').1).2
  set A := N / D.j c with hA
  have q := residue_div_const D k hc pN.1
  rw [← hA, πN, div_self hc] at q
  have A1 : D.v k (A - 1) < 1 := by
    have b := reduction_sub₃ (D.rd k) q.1 (D.v k).map_one.le
    exact ((D.rd k).ker _ b.1).1 (by rw [b.2, q.2, (D.rd k).one, sub_self])
  have A2 : D.v k (A + 1) = 1 := by
    have le := (D.v k).map_add_le q.1 (D.v k).map_one.le
    refine le.eq_of_not_lt fun lt => ?_
    have := ((D.rd k).ker _ le).2 lt
    rw [(D.rd k).add _ _ q.1 (D.v k).map_one.le, q.2, (D.rd k).one] at this
    norm_num at this
  have hmem : ∀ S ∈ C.erase 0, -S ∈ C.erase 0 := fun S hS' =>
    Finset.mem_erase.2 ⟨neg_ne_zero.2 (Finset.mem_erase.1 hS').1, negm hS (Finset.mem_erase.1 hS').2⟩
  have ng : N = ∏ S ∈ C.erase 0, (xc (h - cs D hP S) - D.j (e i)) :=
    Finset.prod_nbij' (fun S => -S) (fun S => -S) hmem hmem (fun S _ => neg_neg S) (fun S _ => neg_neg S)
      (fun S _ => by simp only [map_neg, sub_neg_eq_add])
  have sq : N * N = ∏ S ∈ C.erase 0, (xc (h + cs D hP S) - D.j (e i)) * (xc (h - cs D hP S) - D.j (e i)) := by
    nth_rewrite 2 [ng]; rw [hN, ← Finset.prod_mul_distrib]
  have jc2 : D.j c * D.j c = ∏ S ∈ C.erase 0, (xc (cs D hP S) - D.j (e i)) ^ 2 := by
    have jcp : D.j c = ∏ S ∈ C.erase 0, (xc (cs D hP S) - D.j (e i)) := by
      simp only [hcdef, cc, map_prod, map_sub, hxs]
    rw [jcp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun S _ => (pow_two _).symm
  have h1 : ((lg e).map D.j).a₁ = 0 := by simp [lg]
  have h3 : ((lg e).map D.j).a₃ = 0 := by simp [lg]
  have pd := pdiff (D.v k) (C.erase 0) (fun S => (xc (h + cs D hP S) - D.j (e i)) * (xc (h - cs D hP S) - D.j (e i)))
    (fun S => (xc (cs D hP S) - D.j (e i)) ^ 2) (exp (-2))
    (fun S hS' => by
      have a := (rxS S (Finset.mem_erase.1 hS').1).1
      have b := (rxS (-S) (neg_ne_zero.2 (Finset.mem_erase.1 hS').1)).1
      rw [map_neg, ← sub_eq_add_neg] at b
      simp only [map_mul]; exact mul_le_one' a b)
    (fun S _ => by
      simp only [map_pow, hxs]; exact pow_le_one' (reduction_sub₃ (D.rd k) (jle _) (jle _)).1 2)
    (fun S hS' => by
      rw [xCoord_add_mul_xCoord_sub h1 h3 h (cs D hP S) h0 (cs0 S (Finset.mem_erase.1 hS').1) (xne S), hxs]
      exact valuation_le_exp_neg_two_of_double_pole D.j (D.v k) jle (lg e).a₂ (lg e).a₄ (lg e).a₆ (xc S) (e i) (xc h) vh)
  rw [← sq, ← jc2] at pd
  have jc0 : D.j c ≠ 0 := fun h' => hc (by simpa using h')
  have valuation_const_eq_one₈ := valuation_const_eq_one₈ D k hc
  have AA : A * A - 1 = (N * N - D.j c * D.j c) / (D.j c * D.j c) := by rw [hA]; field_simp
  have vA : D.v k (A - 1) ≤ exp (-2) := by
    have : D.v k (A - 1) * D.v k (A + 1) ≤ exp (-2) := by
      rw [← map_mul, show (A - 1) * (A + 1) = A * A - 1 by ring, AA, map_div₀, map_mul, valuation_const_eq_one₈, mul_one, div_one]
      exact pd.1
    rwa [A2, mul_one] at this
  have re : ∏ S ∈ C, (xc (D.g + cs D hP S) - D.j (e i)) = ∏ S ∈ C, (xc (h + cs D hP S) - D.j (e i)) :=
    (Finset.prod_nbij' (fun S => T0 + S) (fun S => -T0 + S) (fun S hS' => hS.2.1 _ hT0 _ hS')
      (fun S hS' => hS.2.1 _ (negm hS hT0) _ hS') (fun S _ => neg_add_cancel_left T0 S)
      (fun S _ => add_neg_cancel_left T0 S) (fun S _ => by rw [hh, add_assoc, ← map_add])).symm
  have xg : GenericQuotientX D hP C i = (xc h - D.j (e i)) * A := by
    rw [GenericQuotientX, re, ← Finset.mul_prod_erase C _ hS.1, map_zero, add_zero, ← hN, hA, mul_div_assoc]
  rw [xg, show (xc h - D.j (e i)) * A - xc h = xc h * (A - 1) - D.j (e i) * A by ring]
  refine (D.v k).map_sub_le ?_ ?_ <;> rw [map_mul]
  · rw [vh]; calc exp 2 * D.v k (A - 1) ≤ exp 2 * exp (-2) := mul_le_mul' le_rfl vA
      _ = 1 := by rw [← exp_add]; rfl
  · exact mul_le_one' (jle _) q.1
end ModularityOverCMFields.LegendreQuotientReduction
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.LegendreSubgroupProducts
open ModularityOverCMFields.CurveReductionLemmas EllipticTateModule.OrdinaryReductionKernel

variable {e : Fin 3 → Qb}

def QuotientXCoordinateAt (D : CurveFunctionField (lg e)) (C : Finset (Pt (lg e))) (i : Fin 3) (ψ : Pt ((lg e).map D.j)) : D.L :=
  (∏ T ∈ C, (xc (ψ + D.c T) - D.j (e i))) / D.j (cc C (e i))
def QuotientTwoYAtPoint (D : CurveFunctionField (lg e)) (C : Finset (Pt (lg e))) (ψ : Pt ((lg e).map D.j)) : D.L :=
  (∏ T ∈ C, TotallyRealModularity.X.ps (ψ + D.c T)) / D.j (∏ T ∈ C.erase 0, TotallyRealModularity.X.ps T)

variable {D : CurveFunctionField (lg e)} (H : ParallelogramDegreeForm.Hy D)

theorem reduction_prod (k : D.ι) {ι' : Type} (s : Finset ι') (f : ι' → D.L) (hf : ∀ i ∈ s, D.v k (f i) ≤ 1) :
    D.v k (∏ i ∈ s, f i) ≤ 1 ∧ D.π k (∏ i ∈ s, f i) = ∏ i ∈ s, D.π k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [(D.rd k).one]
  | insert a s ha ih =>
    have ih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, (D.rd k).mul _ _ ha' ih.1, ih.2, map_mul]
    exact ⟨mul_le_one' ha' ih.1, rfl⟩

theorem cdiv (k : D.ι) {x : D.L} (hx : D.v k x ≤ 1) (c : Qb) :
    D.v k (x / D.j c) ≤ 1 ∧ D.π k (x / D.j c) = D.π k x / c := by
  rw [div_eq_mul_inv, ← map_inv₀, div_eq_mul_inv]
  have hc := D.cst k c⁻¹
  exact ⟨by rw [map_mul]; exact mul_le_one' hx hc.1, by rw [(D.rd k).mul _ _ hx hc.1, hc.2]⟩

theorem vc1 (k : D.ι) {c : Qb} (hc : c ≠ 0) : D.v k (D.j c) = 1 := by
  refine le_antisymm (D.cst k c).1 ?_
  have h1 : D.v k (D.j c) * D.v k (D.j c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt (D.cst k c⁻¹).1
  rw [h1] at this
  exact lt_irrefl _ this

include H in
theorem xCoordinate_specialisation (k : D.ι) (φ : Pt ((lg e).map D.j)) (h : D.ev k φ ≠ 0) :
    D.v k (xc φ) ≤ 1 ∧ D.π k (xc φ) = xc (D.ev k φ) := by
  rcases φ with _ | ⟨x, y, hxy⟩
  · exact absurd (H.e0 k) h
  have hv := H.two _ (fun h' => h (by rw [h', H.e0])) k h
  have vx : D.v k x ≤ 1 := max_eq_left_iff.1 hv
  obtain ⟨-, h', he⟩ := H.r4 k x y hxy vx
  rw [he]
  exact ⟨vx, rfl⟩

include H in
theorem psp (k : D.ι) (φ : Pt ((lg e).map D.j)) (h : D.ev k φ ≠ 0) :
    D.v k (TotallyRealModularity.X.ps φ) ≤ 1 ∧ D.π k (TotallyRealModularity.X.ps φ) = TotallyRealModularity.X.ps (D.ev k φ) := by
  rcases φ with _ | ⟨x, y, hxy⟩
  · exact absurd (H.e0 k) h
  have hv := H.two _ (fun h' => h (by rw [h', H.e0])) k h
  have vx : D.v k x ≤ 1 := max_eq_left_iff.1 hv
  obtain ⟨vy, h', he⟩ := H.r4 k x y hxy vx
  rw [he]
  have a1 : TotallyRealModularity.X.ps (Affine.Point.some x y hxy : Pt ((lg e).map D.j)) = D.j 2 * y := by
    simp [TotallyRealModularity.X.ps, lg, map_ofNat]
  have a2 : TotallyRealModularity.X.ps (Affine.Point.some (D.π k x) (D.π k y) h' : Pt (lg e)) = 2 * D.π k y := by
    simp [TotallyRealModularity.X.ps, lg]
  rw [a1, a2]
  have c2 := D.cst k 2
  exact ⟨by rw [map_mul]; exact mul_le_one' c2.1 vy, by rw [(D.rd k).mul _ _ c2.1 vy, c2.2]⟩

include H in
theorem evT (k : D.ι) (ψ : Pt ((lg e).map D.j)) (T : Pt (lg e)) : D.ev k (ψ + D.c T) = D.ev k ψ + T := by
  rw [H.eadd, H.evalConst₂]

include H in
theorem quotient_x_specialize {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (i : Fin 3) (k : D.ι) (ψ : Pt ((lg e).map D.j))
    (h : D.ev k ψ ∉ C) : D.v k (QuotientXCoordinateAt D C i ψ) ≤ 1 ∧ D.π k (QuotientXCoordinateAt D C i ψ) = nX C i (D.ev k ψ) := by
  have hf : ∀ T ∈ C, D.v k (xc (ψ + D.c T) - D.j (e i)) ≤ 1 ∧
      D.π k (xc (ψ + D.c T) - D.j (e i)) = xc (D.ev k ψ + T) - e i := by
    intro T hT
    have h0 : D.ev k (ψ + D.c T) ≠ 0 := by
      rw [evT H]
      intro h0
      exact h (by rw [eq_neg_of_add_eq_zero_left h0]; exact LegendreTwoTorsion.neg_mem hC hT)
    have a := xCoordinate_specialisation H k _ h0
    have b := reduction_sub₃ (D.rd k) a.1 (D.cst k (e i)).1
    rw [a.2, (D.cst k (e i)).2, evT H] at b
    exact b
  have p := reduction_prod k C _ fun T hT => (hf T hT).1
  have q := cdiv k p.1 (cc C (e i))
  refine ⟨q.1, ?_⟩
  unfold QuotientXCoordinateAt
  rw [q.2, p.2, Finset.prod_congr rfl fun T hT => (hf T hT).2]
  rfl

include H in
theorem quotient_y_specialize {C : Finset (Pt (lg e))} (hC : CurveReductionLemmas.Sub C) (k : D.ι) (ψ : Pt ((lg e).map D.j))
    (h : D.ev k ψ ∉ C) : D.v k (QuotientTwoYAtPoint D C ψ) ≤ 1 ∧ D.π k (QuotientTwoYAtPoint D C ψ) = nY C (D.ev k ψ) := by
  have hf : ∀ T ∈ C, D.v k (TotallyRealModularity.X.ps (ψ + D.c T)) ≤ 1 ∧
      D.π k (TotallyRealModularity.X.ps (ψ + D.c T)) = TotallyRealModularity.X.ps (D.ev k ψ + T) := by
    intro T hT
    have h0 : D.ev k (ψ + D.c T) ≠ 0 := by
      rw [evT H]
      intro h0
      exact h (by rw [eq_neg_of_add_eq_zero_left h0]; exact LegendreTwoTorsion.neg_mem hC hT)
    have a := psp H k _ h0
    rw [evT H] at a
    exact a
  have p := reduction_prod k C _ fun T hT => (hf T hT).1
  have q := cdiv k p.1 (∏ T ∈ C.erase 0, TotallyRealModularity.X.ps T)
  refine ⟨q.1, ?_⟩
  unfold QuotientTwoYAtPoint
  rw [q.2, p.2, Finset.prod_congr rfl fun T hT => (hf T hT).2]
  rfl

end ModularityOverCMFields.LegendreSubgroupProducts
end
end
