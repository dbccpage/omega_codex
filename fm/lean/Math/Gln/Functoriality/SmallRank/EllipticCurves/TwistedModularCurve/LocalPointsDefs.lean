import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GenericCurve
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver GoodAt TorIso Cen E₁)
open MoretBaillyTheory (yc IsTorsionBasis₂ Eqv SEq gen Geo AlgClosureRatFunc)
noncomputable section
namespace TotallyRealModularity.P
def cv {R : Type} [CommRing R] (a₂ a₄ : R) : WeierstrassCurve R := ⟨0, a₂, 0, a₄, 0⟩
def hs {R : Type} [CommRing R] (l : ℕ) (W : WeierstrassCurve R) : R := (W.preΨ' l).coeff (l * ((l - 1) / 2))
def DivisionPolynomialRootTorsion : Prop := ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (n : ℕ) (x y : K) (h : W.toAffine.Nonsingular x y),
  W.Δ ≠ 0 → Odd n → (n • (.some x y h : Pt W) = 0 ↔ (W.preΨ' n).eval x = 0)
def Fac : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (a₂ a₄ : IsLocalRing.ResidueField O), l.Prime → 5 ≤ l →
  O.valuation l < 1 → (cv a₂ a₄).Δ ≠ 0 → ∃ (c : IsLocalRing.ResidueField O) (Z : Finset (IsLocalRing.ResidueField O)), c ≠ 0 ∧
    (cv a₂ a₄).preΨ' l = C c * ∏ x ∈ Z, (X - C x) ^ l ∧ (Z.card = 0 ∨ Z.card = (l - 1) / 2)
def Exp : Prop := ∀ (l : ℕ) (R : Type) [CommRing R] (a₂ a₄ : R), l.Prime → 5 ≤ l → ∃ h χ : R[X],
  (cv a₂ a₄).preΨ' l = expand R l h + C (l : R) * χ ∧ h.natDegree ≤ (l - 1) / 2
def Two : Prop := (∀ (R : Type) [CommRing R] (a₂ a₄ : R) (n : ℕ), Odd n → ∃ e : ℕ,
    ((cv a₂ a₄).preΨ' n).eval 0 = (-1) ^ e * a₄ ^ ((n ^ 2 - 1) / 4)) ∧
  ∀ (l : ℕ) (K : Type) [Field K] [CharP K l], l.Prime → l ≠ 2 → hs l (cv (1 : K) 0) ≠ 0
def fam {R : Type} [CommRing R] (l : ℕ) (a₂ a₄ x₀ : R) : R[X] := ((cv (C a₂) (C a₄ + X)).preΨ' l).eval (C x₀)
def Der : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb), l.Prime → 5 ≤ l → O.valuation l < 1 →
  ∃ a₄ x₀ : IsLocalRing.ResidueField O, (cv 1 a₄).Δ ≠ 0 ∧ hs l (cv 1 a₄) ≠ 0 ∧
    (fam l 1 a₄ x₀).coeff 0 = 0 ∧ (fam l 1 a₄ x₀).coeff 1 ≠ 0
section loc
variable (l : ℕ) (O : ValuationSubring Qb) (ζ μ x₀ y₀ : Qb)
structure OrdinaryReductionData (W : WeierstrassCurve Qb) : Prop where
  prime : l.Prime
  five : 5 ≤ l
  vl : O.valuation l < 1
  zeta : IsPrimitiveRoot ζ l
  eq : W = cv W.a₂ W.a₄
  int : IsIntegralUnitDiscriminant O.valuation W
  mu : O.valuation μ = 1 ∧ O.valuation (μ ^ (l - 1) - hs l W) < 1
  x : O.valuation x₀ ≤ 1 ∧ O.valuation ((W.preΨ' l).eval x₀) < 1
  y : O.valuation y₀ ≤ 1 ∧ O.valuation (y₀ ^ 2 - (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀)) < 1
def IsNormalizedCanonicalGenerator {W : WeierstrassCurve Qb} (T : Pt W) : Prop := l • T = 0 ∧
  O.valuation ((ζ - 1) ^ 2 * xc T - μ ^ 2) < 1 ∧ O.valuation ((ζ - 1) ^ 3 * yc T - μ ^ 3) < 1
def IsTorsionPointLifting {W : WeierstrassCurve Qb} (Q : Pt W) : Prop := l • Q = 0 ∧ O.valuation (xc Q - x₀) < 1 ∧ O.valuation (yc Q - y₀) < 1
end loc
def Nrm : Prop := ∀ l O ζ μ x₀ y₀ (W : WeierstrassCurve Qb), OrdinaryReductionData l O ζ μ x₀ y₀ W → O.valuation y₀ = 1 ∧
  O.valuation (ζ - 1) ^ (l - 1) = O.valuation l ∧ ∃ T Q : Pt W, IsNormalizedCanonicalGenerator l O ζ μ T ∧ IsTorsionPointLifting l O x₀ y₀ Q ∧ ¬ E1 O.valuation Q ∧
    (∀ T' : Pt W, l • T' = 0 → (E1 O.valuation T' ↔ ∃ a : ℕ, T' = a • T)) ∧
    (∀ a : ℕ, ¬ l ∣ a → O.valuation ((a * (ζ - 1)) ^ 2 * xc (a • T) - μ ^ 2) < 1 ∧
      O.valuation ((a * (ζ - 1)) ^ 3 * yc (a • T) - μ ^ 3) < 1) ∧
    (∀ Q' : Pt W, IsTorsionPointLifting l O x₀ y₀ Q' ↔ ∃ a : ℕ, Q' = Q + a • T) ∧
    ∀ (Q' : Pt W) (a : ℕ), l • Q' = 0 → ¬ E1 O.valuation Q' → O.valuation (yc Q') = 1 ∧ O.valuation (xc Q') ≤ 1 ∧
      O.valuation (xc (Q' + a • T) - xc Q' + 2 * a * yc Q' * (ζ - 1) / μ) < O.valuation (ζ - 1)
def Kra : Prop := ∀ l O ζ μ x₀ y₀ (W : WeierstrassCurve Qb) (D : Subgroup G) (y : Qb), OrdinaryReductionData l O ζ μ x₀ y₀ W →
  (∀ g ∈ D, (∀ z, O.valuation (g z) = O.valuation z) ∧ g W.a₂ = W.a₂ ∧ g W.a₄ = W.a₄ ∧ g μ = μ ∧ g x₀ = x₀ ∧ g y₀ = y₀ ∧
    g (y ^ l) = y ^ l) →
  (∀ z : Qb, (∀ g ∈ D, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation l) →
  O.valuation ((y ^ l - 1) / l) ≤ 1 →
  O.valuation ((W.preΨ' l).eval x₀ / l + (taylor x₀ (W.preΨ' l)).coeff l * (-2 * y₀ / μ) ^ l * ((y ^ l - 1) / l)) < 1 →
  ∃ T Q : Pt W, IsNormalizedCanonicalGenerator l O ζ μ T ∧ IsTorsionPointLifting l O x₀ y₀ Q ∧ ∀ g ∈ D, (∀ e : ℕ, g ζ = ζ ^ e → act W g T = e • T) ∧
    ∀ κ : ℕ, g y = ζ ^ κ * y → act W g Q = Q + κ • T
def PolynomialSquareValuesStatement : Prop := ∀ (g : Qb[X]) (k : Fld), FiniteDimensional ℚ k → (∀ K : Fld, k ≤ K → FiniteDimensional ℚ K →
  {s | s ∈ K ∧ ¬ ∃ z ∈ K, g.eval s = z ^ 2}.Finite) → IsSquare g
def MonodromySquareDet : Prop := ∀ (l : ℕ) (W : WeierstrassCurve Qb[X]) (α : (Fin 2 → ZMod l) →+ Pt (gen Qb W)) (h : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb)
  (M : Matrix (Fin 2) (Fin 2) (ZMod l)), l.Prime → W.Δ ≠ 0 → IsTorsionBasis₂ _ l α → Geo h → Eqv _ α 1 h M → IsSquare M.det
def Sgn : Prop := ∀ (l : ℕ) (ζ a₂ a₄ : Qb) (I : Type) [Finite I] (O : I → ValuationSubring Qb) (μ x₀ y₀ : I → Qb),
  (∀ i, OrdinaryReductionData l (O i) ζ (μ i) (x₀ i) (y₀ i) (cv a₂ a₄)) → ∃ ε : I → (ZMod l)ˣ, ∀ s : Qb, l.Prime → (∀ i, s ∈ O i) →
    (cv a₂ (a₄ + l * s)).Δ ≠ 0 → ∃ β : (Fin 2 → ZMod l) →+ Pt (cv a₂ (a₄ + l * s)), IsTorsionBasis₂ _ l β ∧
      ∀ i T Q, IsNormalizedCanonicalGenerator l (O i) ζ (μ i) T → IsTorsionPointLifting l (O i) (x₀ i) (y₀ i) Q → ∃ g : Matrix (Fin 2) (Fin 2) (ZMod l),
        β (g *ᵥ ![1, 0]) = T ∧ β (g *ᵥ ![0, 1]) = Q ∧ IsSquare (g.det * ε i)
def Unr : Prop := (∀ P : Ideal Zb, P.IsMaximal → ∃ O, IsValuationRingOf O P) ∧
  (∀ (P : Ideal Zb) O, P.IsMaximal → IsValuationRingOf O P → (∀ O', IsValuationRingOf O' P → O' = O) ∧
    (∀ g ∈ Dec P, ∀ z, O.valuation (g z) = O.valuation z) ∧
    ∀ l : ℕ, l.Prime → (l : Zb) ∈ P → ∀ z : Qb, (∀ g ∈ Ine P, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation l) ∧
  ∀ (F : Fld) (S : Finset (Ideal Zb)) (t : Ideal Zb → Qb), TR F → (∀ P ∈ S, P.IsMaximal ∧ ∀ g ∈ loc F P, g (t P) = t P) →
    (∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') → ∃ a ∈ F, ∀ P ∈ S, ∀ O, IsValuationRingOf O P → O.valuation (a - t P) < 1
def Dat : Prop := ∀ l : ℕ, l.Prime → 5 ≤ l → ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧ ∀ (P : Ideal Zb) O (ζ : Qb),
  P.IsMaximal → (l : Zb) ∈ P → IsValuationRingOf O P → IsPrimitiveRoot ζ l → ∃ a₄ ∈ N, ∃ μ ∈ N, ∃ x₀ ∈ N, ∃ y₀ ∈ N,
    OrdinaryReductionData l O ζ μ x₀ y₀ (cv 1 a₄) ∧ O.valuation ((fam l 1 a₄ x₀).coeff 1) = 1
def SameGoodReductionTorsionIso : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) O (W : WeierstrassCurve Qb) (r : Rep 2 (ZMod l)),
  l ≠ 2 → P.IsMaximal → (l : Zb) ∉ P → (2 : Zb) ∉ P → IsValuationRingOf O P → IsEllipticCurveOver F W → W = cv W.a₂ W.a₄ → O.valuation W.a₂ < 1 →
  O.valuation (W.a₄ + 1) < 1 → TorIso F (loc F P) E₁ r → Cen (loc F P) r →
  IsIntegralUnitDiscriminant O.valuation W ∧ ∀ β, IsTorsionBasis₂ W l β → SEq W β (loc F P) r
def Glob : Prop := ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ (F : Fld) (r : Rep 2 (ZMod l)) (S : Finset (Ideal Zb)), TR F → UnramIn l F →
  (∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') → (∃ P ∈ S, (l : Zb) ∈ P) →
  (∀ P ∈ S, P.IsMaximal ∧ (((l : Zb) ∈ P ∧ loc F P ≤ Gal N ∧ Peu F P r) ∨
    ((l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r))) →
  ∃ (E : WeierstrassCurve Qb) (β : (Fin 2 → ZMod l) →+ Pt E), IsEllipticCurveOver F E ∧ E.a₁ = 0 ∧ E.a₃ = 0 ∧ IsTorsionBasis₂ E l β ∧
    ∀ P ∈ S, (∃ a, GoodAt F E P a) ∧ SEq E β (loc F P) r
def GlobOf : Prop := Dat → Unr → Kra → Sgn → SameGoodReductionTorsionIso → Glob
def CurveAOf : Prop := Glob → MoretBaillyTheory.T.AuxiliaryCurveOverNumberFields → CurveA
end TotallyRealModularity.P
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions Polynomial WeierstrassCurve IsLocalRing
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant)
noncomputable section
namespace TotallyRealModularity.P.S
section val
variable {K : Type} [Field K] (O : ValuationSubring K)

lemma residue_eq_zero_iff_valuation_lt_one₆ (a : O) : residue O a = 0 ↔ O.valuation (a : K) < 1 := by
  rw [residue_eq_zero_iff, O.valuation_lt_one_iff]

lemma res_eq (a b : O) : residue O a = residue O b ↔ O.valuation ((a : K) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_valuation_lt_one₆]; rfl

lemma one_of {a b : K} (hb : O.valuation b = 1) (h : O.valuation (a - b) < 1) : O.valuation a = 1 := by
  rw [← hb] at h ⊢
  exact Valuation.map_eq_of_sub_lt _ h

lemma le_of {a b : K} (hb : O.valuation b ≤ 1) (h : O.valuation (a - b) < 1) : O.valuation a ≤ 1 := by
  have := O.valuation.map_add_le h.le hb
  rwa [sub_add_cancel] at this

lemma lt_of {a b : K} (hb : O.valuation b < 1) (h : O.valuation (a - b) < 1) : O.valuation a < 1 := by
  have := O.valuation.map_add_lt h hb
  rwa [sub_add_cancel] at this

lemma small_coeff (A : Set O) (hA : (residue O '' A).Infinite) (p : K[X])
    (h : ∀ s ∈ A, O.valuation (p.eval (s : K)) < 1) (n : ℕ) : O.valuation (p.coeff n) < 1 := by
  by_contra hn
  have hp : p.support.Nonempty := ⟨n, mem_support_iff.2 fun e => hn (by simp [e])⟩
  obtain ⟨m, -, hm⟩ := p.support.exists_max_image (fun k => O.valuation (p.coeff k)) hp
  have hm' : ∀ k, O.valuation (p.coeff k) ≤ O.valuation (p.coeff m) := fun k => by
    by_cases hk : k ∈ p.support
    · exact hm k hk
    · simp [notMem_support_iff.1 hk]
  have h1 : 1 ≤ O.valuation (p.coeff m) := (not_lt.1 hn).trans (hm' n)
  have h0 : 0 < O.valuation (p.coeff m) := zero_lt_one.trans_le h1
  have c0 : p.coeff m ≠ 0 := fun e => by simp [e] at h0
  obtain ⟨q, hq⟩ : C (p.coeff m)⁻¹ * p ∈ lifts O.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro k
    refine ⟨⟨(C (p.coeff m)⁻¹ * p).coeff k, O.mem_of_valuation_le_one _ ?_⟩, rfl⟩
    rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ h0]
    exact hm' k
  have hq : q.map O.subtype = C (p.coeff m)⁻¹ * p := hq
  have hz : q.map (residue O) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine hA.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    change (q.map (residue O)).eval (residue O s) = 0
    rw [eval_map, eval₂_hom, residue_eq_zero_iff_valuation_lt_one₆]
    have e : ((q.eval s : O) : K) = (q.map O.subtype).eval (s : K) := by
      rw [eval_map]; exact (eval₂_hom O.subtype s).symm
    rw [e, hq, eval_mul, eval_C, map_mul, map_inv₀, inv_mul_lt_one₀ h0]
    exact (h s hs).trans_le h1
  have := congrArg (coeff · m) hz
  simp only [coeff_map, coeff_zero, residue_eq_zero_iff_valuation_lt_one₆] at this
  have e := congrArg (coeff · m) hq
  simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ c0, ValuationSubring.coe_subtype] at e
  simp [e] at this

lemma small_eval (p : K[X]) (h : ∀ n, O.valuation (p.coeff n) < 1) (s : K) (hs : s ∈ O) :
    O.valuation (p.eval s) < 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (h i) (pow_le_one' ((O.valuation_le_one_iff s).2 hs) i)

lemma pigeon [IsAlgClosed K] {J : Type} [Finite J] (A : J → K → Prop) (hA : ∀ s ∈ O, ∃ j, A j s) :
    ∃ j, ∀ p : K[X], (∀ s ∈ O, A j s → O.valuation (p.eval s) < 1) → ∀ n, O.valuation (p.coeff n) < 1 := by
  have := O.isAlgClosed_residueField
  have : ∃ j, (residue O '' {s : O | A j s}).Infinite := by
    by_contra hc
    simp only [not_exists, Set.not_infinite] at hc
    refine Set.infinite_univ ((Set.finite_iUnion hc).subset fun z _ => ?_)
    obtain ⟨s, rfl⟩ := residue_surjective z
    obtain ⟨j, hj⟩ := hA s s.2
    exact Set.mem_iUnion.2 ⟨j, s, hj, rfl⟩
  obtain ⟨j, hj⟩ := this
  exact ⟨j, fun p hp => small_coeff O _ hj p fun s hs => hp s s.2 hs⟩
end val

lemma map_twoTorsionCurve {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) : (cv a b).map f = cv (f a) (f b) := by
  simp [cv, WeierstrassCurve.map]

lemma hs_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ) (a b : R) :
    f (hs l (cv a b)) = hs l (cv (f a) (f b)) := by
  rw [← map_twoTorsionCurve, hs, hs, map_preΨ', coeff_map]

lemma ev_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ) (a b x : R) :
    f (((cv a b).preΨ' l).eval x) = ((cv (f a) (f b)).preΨ' l).eval (f x) := by
  rw [← map_twoTorsionCurve, map_preΨ', eval_map, eval₂_hom]

lemma Δ_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    f (cv a b).Δ = (cv (f a) (f b)).Δ := by
  rw [← map_twoTorsionCurve, map_Δ]

theorem Od_congr_of_residues_eq {l : ℕ} {O : ValuationSubring Qb} {ζ μ x₀ y₀ a₂ a₄ μ' x₀' y₀' a₂' a₄' : Qb}
    (h : OrdinaryReductionData l O ζ μ x₀ y₀ (cv a₂ a₄)) (h2 : O.valuation (a₂' - a₂) < 1) (h4 : O.valuation (a₄' - a₄) < 1)
    (hμ : O.valuation (μ' - μ) < 1) (hx : O.valuation (x₀' - x₀) < 1) (hy : O.valuation (y₀' - y₀) < 1) :
    OrdinaryReductionData l O ζ μ' x₀' y₀' (cv a₂' a₄') := by
  have i2 : O.valuation a₂ ≤ 1 := h.int.a₂
  have i4 : O.valuation a₄ ≤ 1 := h.int.a₄
  have m := O.mem_of_valuation_le_one
  lift a₂' to O using m _ (le_of O i2 h2)
  lift a₄' to O using m _ (le_of O i4 h4)
  lift μ' to O using m _ (le_of O h.mu.1.le hμ)
  lift x₀' to O using m _ (le_of O h.x.1 hx)
  lift y₀' to O using m _ (le_of O h.y.1 hy)
  lift a₂ to O using m _ i2
  lift a₄ to O using m _ i4
  lift μ to O using m _ h.mu.1.le
  lift x₀ to O using m _ h.x.1
  lift y₀ to O using m _ h.y.1
  have hμ1 := one_of O h.mu.1 hμ
  rw [← res_eq] at h2 h4 hμ hx hy
  have eh : ∀ a b : O, hs l (cv (a : Qb) b) = (hs l (cv a b) : O) := fun a b => (hs_map O.subtype l a b).symm
  have ee : ∀ a b x : O, ((cv (a : Qb) b).preΨ' l).eval (x : Qb) = (((cv a b).preΨ' l).eval x : O) :=
    fun a b x => (ev_map O.subtype l a b x).symm
  have eD : ∀ a b : O, (cv (a : Qb) b).Δ = ((cv a b).Δ : O) := fun a b => (Δ_map O.subtype a b).symm
  have ey : ∀ a b x y : O, (y : Qb) ^ 2 - (x ^ 3 + (cv (a : Qb) b).a₂ * x ^ 2 + (cv (a : Qb) b).a₄ * x) =
      (y ^ 2 - (x ^ 3 + a * x ^ 2 + b * x) : O) := fun a b x y => by simp [cv]
  have em : ∀ a : O, (a : Qb) ^ (l - 1) = (a ^ (l - 1) : O) := fun a => by simp
  refine ⟨h.prime, h.five, h.vl, h.zeta, rfl, ⟨h.int.a₁, O.valuation_le_one _, h.int.a₃, O.valuation_le_one _,
    h.int.a₆, one_of O h.int.Δ ?_⟩, ⟨hμ1, ?_⟩, ⟨O.valuation_le_one _, ?_⟩, ⟨O.valuation_le_one _, ?_⟩⟩
  · rw [eD, eD, ← res_eq, Δ_map, Δ_map, h2, h4]
  · have := h.mu.2
    rw [eh, em, ← res_eq, hs_map, map_pow] at this ⊢
    rwa [h2, h4, hμ]
  · have := h.x.2
    rw [ee, ← residue_eq_zero_iff_valuation_lt_one₆, ev_map] at this ⊢
    rwa [h2, h4, hx]
  · have := h.y.2
    rw [ey, ← residue_eq_zero_iff_valuation_lt_one₆] at this ⊢
    simp only [map_sub, map_add, map_mul, map_pow] at this ⊢
    rwa [h2, h4, hx, hy]

theorem Od_congr_of_coeff_valuation_lt_one {l : ℕ} {O : ValuationSubring Qb} {ζ μ x₀ y₀ a₂ a₄ a₂' a₄' : Qb}
    (h : OrdinaryReductionData l O ζ μ x₀ y₀ (cv a₂ a₄)) (h2 : O.valuation (a₂' - a₂) < 1) (h4 : O.valuation (a₄' - a₄) < 1) :
    OrdinaryReductionData l O ζ μ x₀ y₀ (cv a₂' a₄') := Od_congr_of_residues_eq h h2 h4 (by simp) (by simp) (by simp)
end TotallyRealModularity.P.S
end
end
section
open Polynomial WeierstrassCurve
noncomputable section
namespace TotallyRealModularity.P.D

lemma preNormEDS_zero_neg_sq_odd {R : Type} [CommRing R] (a d : R) (k : ℕ) :
    ∃ e : ℕ, preNormEDS' 0 (-a ^ 2) d (2 * k + 1) = (-1) ^ e * a ^ (k * (k + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact ⟨0, by simp⟩
    | 1, _ => exact ⟨1, by simp⟩
    | m + 2, ih =>
      rw [preNormEDS'_odd]
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · obtain ⟨e₁, h₁⟩ := ih j (by omega)
        obtain ⟨e₂, h₂⟩ := ih (j + 1) (by omega)
        refine ⟨e₁ + 3 * e₂ + 1, ?_⟩
        have a2 : 2 * j + 3 = 2 * (j + 1) + 1 := by ring
        rw [a2, h₁, h₂]
        simp only [even_two_mul, if_true]
        ring
      · obtain ⟨e₁, h₁⟩ := ih (j + 2) (by omega)
        obtain ⟨e₂, h₂⟩ := ih (j + 1) (by omega)
        refine ⟨e₁ + 3 * e₂, ?_⟩
        have a1 : 2 * j + 1 + 4 = 2 * (j + 2) + 1 := by ring
        have a2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by ring
        have a3 : ¬ Even (2 * j + 1) := by simp
        rw [a1, a2, h₁, h₂]
        simp only [a3, if_false]
        ring

theorem eval_zero_preDivisionPolynomial_odd (R : Type) [CommRing R] (a₂ a₄ : R) (n : ℕ) (hn : Odd n) :
    ∃ e : ℕ, ((cv a₂ a₄).preΨ' n).eval 0 = (-1) ^ e * a₄ ^ ((n ^ 2 - 1) / 4) := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨e, he⟩ := preNormEDS_zero_neg_sq_odd a₄ ((cv a₂ a₄).preΨ₄.eval 0) k
  refine ⟨e, ?_⟩
  have h1 : ((2 * k + 1) ^ 2 - 1) / 4 = k * (k + 1) := by
    have : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
      have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      omega
    omega
  have h2 : (cv a₂ a₄).Ψ₂Sq.eval 0 = 0 := by
    simp [Ψ₂Sq, cv, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  have h3 : (cv a₂ a₄).Ψ₃.eval 0 = -a₄ ^ 2 := by
    simp [Ψ₃, cv, WeierstrassCurve.b₈]
  have h4 := map_preNormEDS' (evalRingHom (0 : R)) ((cv a₂ a₄).Ψ₂Sq ^ 2) (cv a₂ a₄).Ψ₃ (cv a₂ a₄).preΨ₄ (2 * k + 1)
  rw [h1, ← he]
  simp only [coe_evalRingHom, eval_pow, h2, h3] at h4
  simpa [preΨ'] using h4

def T (n : ℕ) : ℕ := n.choose 2
lemma T_succ (n : ℕ) : T (n + 1) = T n + n := by
  simp [T, Nat.choose_succ_succ', add_comm]
lemma T5 (m : ℕ) : T (2 * m + 5) = 4 * T m + 11 * m + 10 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have : 2 * (m + 1) + 5 = 2 * m + 5 + 1 + 1 := by ring
    rw [this, T_succ, T_succ, ih, T_succ]; omega
lemma T6 (m : ℕ) : T (2 * m + 6) = 4 * T m + 13 * m + 15 := by
  have : 2 * m + 6 = 2 * m + 5 + 1 := by ring
  rw [this, T_succ, T5]; omega

section seq
variable {R : Type} [CommRing R]
def U (t i : R) (n : ℕ) : R := i * ((t + 1) ^ n - (t - 1) ^ n)
def w (t i : R) (n : ℕ) : R := (t ^ 2 - 1) ^ T n * U t i n

lemma id_odd (t i a b y : R) (h8 : 8 * i ^ 3 = 1) :
    y * ((i * (a * (t + 1) ^ 4 - b * (t - 1) ^ 4)) * (i * (a * (t + 1) ^ 2 - b * (t - 1) ^ 2)) ^ 3
      - (i * (a * (t + 1) - b * (t - 1))) * (i * (a * (t + 1) ^ 3 - b * (t - 1) ^ 3)) ^ 3)
    = y * ((t ^ 2 - 1) * (a * b)) * (i * (a ^ 2 * (t + 1) ^ 5 - b ^ 2 * (t - 1) ^ 5)) := by
  linear_combination (y * (t ^ 2 - 1) * a * b * (a ^ 2 * (t + 1) ^ 5 - b ^ 2 * (t - 1) ^ 5) * i) * h8

lemma id_even (t i a b y : R) (h8 : 8 * i ^ 3 = 1) :
    y * ((i * (a * (t + 1) ^ 2 - b * (t - 1) ^ 2)) ^ 2 * (i * (a * (t + 1) ^ 3 - b * (t - 1) ^ 3))
        * (i * (a * (t + 1) ^ 5 - b * (t - 1) ^ 5))
      - (i * (a * (t + 1) - b * (t - 1))) * (i * (a * (t + 1) ^ 3 - b * (t - 1) ^ 3))
        * (i * (a * (t + 1) ^ 4 - b * (t - 1) ^ 4)) ^ 2)
    = y * (2 * t * ((t ^ 2 - 1) * (a * b))) * (i * (a ^ 2 * (t + 1) ^ 6 - b ^ 2 * (t - 1) ^ 6)) := by
  linear_combination (y * 2 * t * (t ^ 2 - 1) * a * b * (a ^ 2 * (t + 1) ^ 6 - b ^ 2 * (t - 1) ^ 6) * i) * h8

lemma T_add (m : ℕ) : T (m + 1) = T m + m ∧ T (m + 2) = T m + 2 * m + 1 ∧ T (m + 3) = T m + 3 * m + 3 ∧
    T (m + 4) = T m + 4 * m + 6 ∧ T (m + 5) = T m + 5 * m + 10 := by
  have h1 := T_succ m
  have h2 : T (m + 2) = T (m + 1) + (m + 1) := T_succ _
  have h3 : T (m + 3) = T (m + 2) + (m + 2) := T_succ _
  have h4 : T (m + 4) = T (m + 3) + (m + 3) := T_succ _
  have h5 : T (m + 5) = T (m + 4) + (m + 4) := T_succ _
  omega

lemma w_odd (t i : R) (h8 : 8 * i ^ 3 = 1) (m : ℕ) :
    w t i (m + 4) * w t i (m + 2) ^ 3 - w t i (m + 1) * w t i (m + 3) ^ 3 = w t i (2 * m + 5) := by
  have hz : (t ^ 2 - 1) ^ m = (t + 1) ^ m * (t - 1) ^ m := by rw [← mul_pow]; ring_nf
  have e := id_odd t i ((t + 1) ^ m) ((t - 1) ^ m) ((t ^ 2 - 1) ^ (4 * T m + 10 * m + 9)) h8
  rw [← hz] at e
  obtain ⟨h1, h2, h3, h4, -⟩ := T_add m
  simp only [w, U, h1, h2, h3, h4, T5]
  generalize t ^ 2 - 1 = x at e ⊢
  linear_combination e

lemma w_even (t i : R) (h8 : 8 * i ^ 3 = 1) (m : ℕ) :
    w t i (m + 2) ^ 2 * w t i (m + 3) * w t i (m + 5) - w t i (m + 1) * w t i (m + 3) * w t i (m + 4) ^ 2 =
      2 * t * (t ^ 2 - 1) * w t i (2 * m + 6) := by
  have hz : (t ^ 2 - 1) ^ m = (t + 1) ^ m * (t - 1) ^ m := by rw [← mul_pow]; ring_nf
  have e := id_even t i ((t + 1) ^ m) ((t - 1) ^ m) ((t ^ 2 - 1) ^ (4 * T m + 12 * m + 15)) h8
  rw [← hz] at e
  obtain ⟨h1, h2, h3, h4, h5⟩ := T_add m
  simp only [w, U, h1, h2, h3, h4, h5, T6]
  generalize t ^ 2 - 1 = x at e ⊢
  linear_combination e

theorem key [IsDomain R] (t i c d : R) (h2 : 2 * i = 1) (hB : 2 * t * (t ^ 2 - 1) ≠ 0) (hc : c = w t i 3)
    (hd : d * (2 * t * (t ^ 2 - 1)) = w t i 4) (n : ℕ) :
    preNormEDS' ((2 * t * (t ^ 2 - 1)) ^ 4) c d n * (if Even n then 2 * t * (t ^ 2 - 1) else 1) = w t i n := by
  have h8 : 8 * i ^ 3 = 1 := by linear_combination (4 * i ^ 2 + 2 * i + 1) * h2
  set B := 2 * t * (t ^ 2 - 1) with hBd
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [w, U]
    | 1, _ => simp [w, U, T]; linear_combination -h2
    | 2, _ => simp [w, U, T, hBd]; linear_combination (-(t ^ 2 - 1) * (2 * t)) * h2
    | 3, _ => simpa [show ¬ Even 3 by decide] using hc
    | 4, _ => simpa [show Even 4 by decide] using hd
    | n + 5, ih =>
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hn : ¬ Even (2 * m + 5) := by simp [Nat.even_add_one, parity_simps]
        rw [if_neg hn, mul_one, show 2 * m + 5 = 2 * (m + 2) + 1 by ring, preNormEDS'_odd,
          show 2 * (m + 2) + 1 = 2 * m + 5 by ring, ← w_odd t i h8, ← ih _ (by omega), ← ih _ (by omega),
          ← ih _ (by omega), ← ih _ (by omega)]
        by_cases hm : Even m
        · have e1 : ¬ Even (m + 1) := by simp [Nat.even_add_one, hm]
          have e2 : Even (m + 2) := by simp [Nat.even_add, hm]
          have e3 : ¬ Even (m + 3) := by simp [Nat.even_add, hm, show ¬ Even 3 by decide]
          have e4 : Even (m + 4) := by simp [Nat.even_add, hm, show Even 4 by decide]
          simp only [hm, e1, e2, e3, e4, if_true, if_false]
          ring
        · have e1 : Even (m + 1) := by simp [Nat.even_add_one, hm]
          have e2 : ¬ Even (m + 2) := by simp [Nat.even_add, hm]
          have e3 : Even (m + 3) := by simp [Nat.even_add, hm, show ¬ Even 3 by decide]
          have e4 : ¬ Even (m + 4) := by simp [Nat.even_add, hm, show Even 4 by decide]
          simp only [hm, e1, e2, e3, e4, if_true, if_false]
          ring
      · have hn : Even (2 * m + 1 + 5) := by simp [Nat.even_add_one, parity_simps]
        rw [if_pos hn, show 2 * m + 1 + 5 = 2 * (m + 3) by ring, preNormEDS'_even]
        apply mul_left_cancel₀ hB
        rw [show 2 * (m + 3) = 2 * m + 6 by ring]
        have := w_even t i h8 m
        rw [← hBd, ← ih _ (by omega), ← ih _ (by omega), ← ih _ (by omega), ← ih _ (by omega),
          ← ih _ (by omega)] at this
        rw [← this]
        by_cases hm : Even m
        · have e1 : ¬ Even (m + 1) := by simp [Nat.even_add_one, hm]
          have e2 : Even (m + 2) := by simp [Nat.even_add, hm]
          have e3 : ¬ Even (m + 3) := by simp [Nat.even_add, hm, show ¬ Even 3 by decide]
          have e4 : Even (m + 4) := by simp [Nat.even_add, hm, show Even 4 by decide]
          have e5 : ¬ Even (m + 5) := by simp [Nat.even_add, hm, show ¬ Even 5 by decide]
          simp only [e1, e2, e3, e4, e5, if_true, if_false]
          ring
        · have e1 : Even (m + 1) := by simp [Nat.even_add_one, hm]
          have e2 : ¬ Even (m + 2) := by simp [Nat.even_add, hm]
          have e3 : Even (m + 3) := by simp [Nat.even_add, hm, show ¬ Even 3 by decide]
          have e4 : ¬ Even (m + 4) := by simp [Nat.even_add, hm, show Even 4 by decide]
          have e5 : Even (m + 5) := by simp [Nat.even_add, hm, show ¬ Even 5 by decide]
          simp only [e1, e2, e3, e4, e5, if_true, if_false]
          ring
end seq

lemma comp_inj {K : Type} [Field K] (f g : K[X]) (h : f.comp (X ^ 2 - 1) = g.comp (X ^ 2 - 1)) : f = g := by
  have h0 : (f - g).comp (X ^ 2 - 1) = 0 := by rw [sub_comp, h, sub_self]
  rcases comp_eq_zero_iff.1 h0 with h1 | ⟨-, h2⟩
  · exact sub_eq_zero.1 h1
  · have := congrArg natDegree h2
    rw [natDegree_C, show (X ^ 2 - 1 : K[X]) = X ^ 2 - C 1 by simp, natDegree_X_pow_sub_C] at this
    omega

theorem nodal (l : ℕ) (K : Type) [Field K] [CharP K l] (hl : l.Prime) (h2 : l ≠ 2) :
    (cv (1 : K) 0).preΨ' l = X ^ (l * ((l - 1) / 2)) := by
  have : Fact l.Prime := ⟨hl⟩
  have hodd : Odd l := hl.odd_of_ne_two h2
  have h2K : (2 : K) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff K l 2).1 h'
    exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 this)
  set i : K[X] := C 2⁻¹ with hi
  have hi2 : 2 * i = 1 := by
    rw [hi, show (2 : K[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, mul_inv_cancel₀ h2K, C_1]
  have hB : 2 * (X : K[X]) * (X ^ 2 - 1) ≠ 0 := by
    have e1 : (2 : K[X]) ≠ 0 := by
      rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm]; exact C_ne_zero.2 h2K
    have e2 : (X ^ 2 - 1 : K[X]) ≠ 0 := by
      rw [show (X ^ 2 - 1 : K[X]) = X ^ 2 - C 1 by simp]; exact X_pow_sub_C_ne_zero two_pos _
    exact mul_ne_zero (mul_ne_zero e1 X_ne_zero) e2
  have hb : (compRingHom (X ^ 2 - 1 : K[X])) ((cv (1 : K) 0).Ψ₂Sq ^ 2) = (2 * X * (X ^ 2 - 1)) ^ 4 := by
    simp [Ψ₂Sq, cv, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    rw [show (C 4 : K[X]) = 4 from map_ofNat C 4]; ring
  have hc : (compRingHom (X ^ 2 - 1 : K[X])) (cv (1 : K) 0).Ψ₃ = w X i 3 := by
    simp [Ψ₃, cv, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, w, U, T]
    rw [show (C 4 : K[X]) = 4 from map_ofNat C 4]
    linear_combination (-(X ^ 2 - 1) ^ 3 * (3 * X ^ 2 + 1)) * hi2
  have hd : (compRingHom (X ^ 2 - 1 : K[X])) (cv (1 : K) 0).preΨ₄ * (2 * X * (X ^ 2 - 1)) = w X i 4 := by
    simp [preΨ₄, cv, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, w, U, T]
    rw [show (C 4 : K[X]) = 4 from map_ofNat C 4, show Nat.choose 4 2 = 6 by decide]
    linear_combination (-(X ^ 2 - 1) ^ 6 * (4 * X ^ 3 + 4 * X)) * hi2
  have hk := key X i _ _ hi2 hB hc hd l
  rw [if_neg (Nat.not_even_iff_odd.2 hodd), mul_one, ← hb, ← map_preNormEDS'] at hk
  have hU : U (X : K[X]) i l = 1 := by
    have h1 := add_pow_char (X : K[X]) 1 (p := l)
    have h3 := sub_pow_char (X : K[X]) 1 (p := l)
    rw [U, h1, h3]
    simp only [one_pow]
    linear_combination hi2
  have hT : T l = l * ((l - 1) / 2) := by
    obtain ⟨q, rfl⟩ := hodd
    simp [T, Nat.choose_two_right, mul_comm 2 q]
    rw [show (q * 2 + 1) * (q * 2) = (q * 2 + 1) * q * 2 by ring]
    exact Nat.mul_div_cancel _ two_pos
  apply comp_inj
  have e : (cv (1 : K) 0).preΨ' l = preNormEDS' ((cv (1 : K) 0).Ψ₂Sq ^ 2) (cv (1 : K) 0).Ψ₃ (cv (1 : K) 0).preΨ₄ l := rfl
  rw [← hT, X_pow_comp, e]
  have hk' : (preNormEDS' ((cv (1 : K) 0).Ψ₂Sq ^ 2) (cv (1 : K) 0).Ψ₃ (cv (1 : K) 0).preΨ₄ l).comp (X ^ 2 - 1) = w X i l := hk
  rw [hk']
  simp [w, hU]

theorem two' : Two := by
  refine ⟨eval_zero_preDivisionPolynomial_odd, fun l K _ _ hl h2 => ?_⟩
  rw [hs, nodal l K hl h2]
  simp
end TotallyRealModularity.P.D
end
end
section
open scoped Classical
open Polynomial WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule
noncomputable section
namespace TotallyRealModularity.P.F

theorem eq_or_eq_neg_of_xCoord_eq {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : Pt W} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : xc P = xc Q) : Q = P ∨ Q = -P := by
  rcases P with _ | ⟨x, y, hp⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x', y', hq⟩
  · exact absurd rfl hQ
  have hx : x = x' := h
  subst hx
  rcases Y_eq_of_X_eq hq.1 hp.1 rfl with e | e
  · subst e; exact Or.inl rfl
  · subst e; exact Or.inr rfl

theorem odd_ne {A : Type} [AddCommGroup A] {l : ℕ} (hl : Odd l) {P : A} (h : l • P = 0) (h0 : P ≠ 0) : P ≠ -P := by
  intro e
  obtain ⟨k, rfl⟩ := hl
  have h2 : P + P = 0 := eq_neg_iff_add_eq_zero.mp e
  have : (2 * k + 1) • P = k • (P + P) + P := by
    rw [add_smul, mul_comm 2 k, mul_smul, two_smul, one_smul]
  rw [this, h2, smul_zero, zero_add] at h
  exact h0 h

section sq
variable {K : Type} [Field K] {W : WeierstrassCurve K} (T : Finset (Pt W))

theorem fib (h0 : ∀ P ∈ T, P ≠ 0) (hn : ∀ P ∈ T, -P ∈ T) (h2 : ∀ P ∈ T, P ≠ -P) :
    ∀ z ∈ T.image xc, (T.filter (fun P => xc P = z)).card = 2 := by
  intro z hz
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hz
  have : T.filter (fun Q => xc Q = xc P) = {P, -P} := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hQ, e⟩
      exact eq_or_eq_neg_of_xCoord_eq (h0 P hP) (h0 Q hQ) e.symm
    · rintro (rfl | rfl)
      · exact ⟨hP, rfl⟩
      · refine ⟨hn _ hP, ?_⟩
        rcases P with _ | ⟨x, y, h⟩
        · rfl
        · rfl
  rw [this, Finset.card_pair (h2 P hP)]

theorem sq_card (h0 : ∀ P ∈ T, P ≠ 0) (hn : ∀ P ∈ T, -P ∈ T) (h2 : ∀ P ∈ T, P ≠ -P) :
    T.card = 2 * (T.image xc).card := by
  rw [Finset.card_eq_sum_card_image xc T, Finset.sum_congr rfl (fib T h0 hn h2)]
  simp [mul_comm]

theorem sq_prod {M : Type} [CommMonoid M] (f : K → M) (h0 : ∀ P ∈ T, P ≠ 0) (hn : ∀ P ∈ T, -P ∈ T)
    (h2 : ∀ P ∈ T, P ≠ -P) : ∏ P ∈ T, f (xc P) = (∏ z ∈ T.image xc, f z) ^ 2 := by
  rw [Finset.prod_comp f xc, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun z hz => by rw [fib T h0 hn h2 z hz]

end sq

section gp
variable {A B M : Type} [AddCommGroup A] [AddCommGroup B] [CommMonoid M] (s : Finset A) (f : A →+ B)

theorem fib_card (hs : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ s) (h0 : (0 : A) ∈ s) {a : A} (ha : a ∈ s) :
    (s.filter (fun x => f x = f a)).card = (s.filter (fun x => f x = 0)).card := by
  have hadd : ∀ b ∈ s, b + a ∈ s := fun b hb => by
    have := hs b hb _ (by simpa using hs 0 h0 a ha : -a ∈ s)
    simpa using this
  refine Finset.card_nbij' (fun x => x - a) (fun x => x + a) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hs x hx.1 a ha, by rw [map_sub, hx.2, sub_self]⟩
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hadd x hx.1, by rw [map_add, hx.2, zero_add]⟩
  · intro x _; simp
  · intro x _; simp

theorem card_eq_card_image_mul_card_kernel (hs : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ s) (h0 : (0 : A) ∈ s) :
    s.card = (s.image f).card * (s.filter (fun x => f x = 0)).card := by
  rw [Finset.card_eq_sum_card_image f s]
  rw [Finset.sum_congr rfl (g := fun _ => (s.filter (fun x => f x = 0)).card)]
  · simp
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact fib_card s f hs h0 ha

theorem prod_filter_ne_zero_eq_prod_image_pow (g : B → M) (hs : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ s) (h0 : (0 : A) ∈ s) :
    ∏ x ∈ s.filter (fun x => f x ≠ 0), g (f x) =
      ∏ b ∈ (s.image f).erase 0, g b ^ (s.filter (fun x => f x = 0)).card := by
  have him : (s.filter (fun x => f x ≠ 0)).image f = (s.image f).erase 0 := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩
      exact ⟨h, a, ha, rfl⟩
    · rintro ⟨h, a, ha, rfl⟩
      exact ⟨a, ⟨ha, h⟩, rfl⟩
  rw [Finset.prod_comp g f, him]
  refine Finset.prod_congr rfl fun b hb => ?_
  obtain ⟨hb0, hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  rw [← fib_card s f hs h0 ha, Finset.filter_filter]
  congr 2
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, -, e⟩; exact ⟨hx, e⟩
  · rintro ⟨hx, e⟩; exact ⟨hx, by rw [e]; exact hb0, e⟩

end gp
end TotallyRealModularity.P.F
end
end
section
open Polynomial EllipticTateModule
open scoped Classical Nat
noncomputable section
namespace TotallyRealModularity.P.N
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {π : K → K'}
def U (v : Valuation K Γ) (a : K) : Prop := v (a - 1) < 1
theorem U.val {a : K} (h : U v a) : v a = 1 := by
  have := v.map_one_add_of_lt h
  rwa [add_sub_cancel] at this
theorem U.ne {a : K} (h : U v a) : a ≠ 0 := fun e => by simpa [e] using h.val
theorem U.one : U v 1 := by simp [U]
theorem U.mul {a b : K} (h : U v a) (g : U v b) : U v (a * b) := by
  rw [U, show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact v.map_add_lt (by rw [map_mul, h.val, one_mul]; exact g) h
theorem U.inv {a : K} (h : U v a) : U v a⁻¹ := by
  have := h.ne
  rw [U, show a⁻¹ - 1 = -((a - 1) / a) by field_simp; ring, v.map_neg, map_div₀, h.val, div_one]; exact h
theorem U.pow {a : K} (h : U v a) (n : ℕ) : U v (a ^ n) := by
  induction n with
  | zero => simpa using U.one
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem U.prod {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, U v (f i)) : U v (∏ i ∈ s, f i) :=
  Finset.prod_induction f (U v) (fun _ _ => U.mul) U.one h
theorem U.of {a b : K} (h : v (a - b) < v b) : U v (a / b) := by
  have n : b ≠ 0 := fun e => by simp [e] at h
  rw [U, div_sub_one n, map_div₀, div_lt_one₀ (zero_le.trans_lt h)]; exact h
theorem U.lt {a b : K} (h : U v (a / b)) : v (a - b) < v b := by
  have n : b ≠ 0 := fun e => h.ne (by simp [e])
  rwa [U, div_sub_one n, map_div₀, div_lt_one₀ (v.pos_iff.2 n)] at h
theorem valuation_mul_lt_one₂ {a b : K} (h : v a ≤ 1) (g : v b < 1) : v (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_left' h).trans_lt g
theorem mul_le1 {a b : K} (h : v a ≤ 1) (g : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' h g
theorem pow_le1 {a : K} (h : v a ≤ 1) (n : ℕ) : v (a ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' h n
theorem valuation_intCast_le_one₅ (v : Valuation K Γ) (n : ℤ) : v n ≤ 1 := (intCast_mem v.integer n : _)
theorem valuation_natCast_le_one₆ (v : Valuation K Γ) (n : ℕ) : v n ≤ 1 := (natCast_mem v.integer n : _)

theorem cyc {l : ℕ} (hl : l.Prime) (h2 : l ≠ 2) {ζ : K} (hz : IsPrimitiveRoot ζ l) (vl : v l < 1) (l0 : (l : K) ≠ 0) :
    v (ζ - 1) < 1 ∧ U v ((ζ - 1) ^ (l - 1) / -l) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (X : ℤ[X]) 1
  have r0 : r.coeff 0 = 1 := by
    have := congrArg (fun p => p.coeff 1) hr
    simp only [coeff_X_add_one_pow, Nat.choose_one_right, one_pow, mul_one, coeff_add, coeff_X_pow, coeff_one,
      mul_assoc, coeff_natCast_mul] at this
    rw [if_neg hl.one_lt.ne, if_neg one_ne_zero, show 1 = 0 + 1 from rfl, coeff_X_mul] at this
    have h0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    exact mul_left_cancel₀ h0 (by simpa using this.symm)
  have vz : v ζ = 1 := by
    have := congrArg v hz.pow_eq_one
    rwa [map_pow, map_one, pow_eq_one_iff_left hl.ne_zero] at this
  have vp : v (ζ - 1) ≤ 1 := v.map_sub_le vz.le v.map_one.le
  have vs : v (aeval (ζ - 1) r.divX) ≤ 1 := by
    rw [aeval_eq_sum_range]
    exact v.map_sum_le fun i _ => by rw [zsmul_eq_mul]; exact mul_le1 (valuation_intCast_le_one₅ v _) (pow_le1 vp _)
  have p0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hz.ne_one hl.one_lt)
  rw [← X_mul_divX_add r, r0] at hr
  have e := congrArg (aeval (ζ - 1)) hr
  simp only [map_add, map_mul, map_pow, aeval_X, map_one, map_natCast, sub_add_cancel, hz.pow_eq_one, one_pow] at e
  generalize aeval (ζ - 1) r.divX = s at *
  generalize ζ - 1 = p at *
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
  have e2 : p ^ (k + 2 - 1) = -((k + 2 : ℕ) : K) * (p * s + 1) :=
    mul_left_cancel₀ p0 (by rw [show k + 2 - 1 = k + 1 from rfl]; linear_combination -e)
  have p1 : v p < 1 := by
    refine pow_lt_one_iff_of_nonneg (n := k + 2 - 1) zero_le (by omega) |>.1 ?_
    rw [← map_pow, e2, mul_comm]
    exact valuation_mul_lt_one₂ (v.map_add_le (mul_le1 vp vs) v.map_one.le) (by rwa [v.map_neg])
  refine ⟨p1, ?_⟩
  rw [e2, mul_div_cancel_left₀ _ (neg_ne_zero.2 l0), U, add_sub_cancel_right, mul_comm]
  exact valuation_mul_lt_one₂ vs p1

theorem r0 (h : IsResidueEmbedding v π) : π 0 = 0 := (h.ker 0 (by simp)).2 (by simp)
theorem residue_natCast₃ (h : IsResidueEmbedding v π) (n : ℕ) : π n = n := by
  induction n with
  | zero => simpa using r0 h
  | succ n ih => rw [Nat.cast_succ, h.add _ _ (valuation_natCast_le_one₆ v n) v.map_one.le, ih, h.one, Nat.cast_succ]
theorem rpow (h : IsResidueEmbedding v π) {x : K} (hx : v x ≤ 1) (n : ℕ) : π (x ^ n) = π x ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h.mul _ _ (pow_le1 hx n) hx, ih, pow_succ]
theorem req (h : IsResidueEmbedding v π) {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : π x = π y ↔ v (x - y) < 1 := by
  have := v.map_sub_le hx hy
  rw [← h.ker _ this, ← sub_eq_zero, show π (x - y) = π x - π y by
    rw [eq_sub_iff_add_eq, ← h.add _ _ this hy, sub_add_cancel]]
theorem chr (h : IsResidueEmbedding v π) {l : ℕ} (hl : l.Prime) (vl : v l < 1) : CharP K' l := by
  have := Fact.mk hl
  rw [CharP.charP_iff_prime_eq_zero hl, ← residue_natCast₃ h]; exact (h.ker _ vl.le).2 vl
theorem valuation_natCast_eq_one_of_not_dvd₄ (h : IsResidueEmbedding v π) {l a : ℕ} (hl : l.Prime) (vl : v l < 1) (ha : ¬ l ∣ a) : v a = 1 := by
  have := chr h hl vl
  refine (valuation_natCast_le_one₆ v a).antisymm (not_lt.1 fun c => ha ?_)
  rwa [← h.ker _ c.le, residue_natCast₃ h, CharP.cast_eq_zero_iff K' l] at c
theorem fermat (h : IsResidueEmbedding v π) {l : ℕ} (hl : l.Prime) (vl : v l < 1) {u : K} (hu : U v (u ^ (l - 1))) :
    ∃ b : ℕ, ¬ l ∣ b ∧ U v (b * u) := by
  have := chr h hl vl
  have := Fact.mk hl
  have u1 : v u⁻¹ = 1 := by
    have := hu.val
    rw [map_pow, pow_eq_one_iff_left (by have := hl.two_le; omega)] at this
    simp [this]
  have e : π u⁻¹ ^ (l - 1) = 1 := by
    rw [← rpow h u1.le, ← h.one, req h (pow_le1 u1.le _) v.map_one.le, inv_pow]; exact hu.inv
  obtain ⟨n, hn⟩ := (mem_bot_iff_intCast l K').1 ((Subfield.mem_bot_iff_pow_eq_self K' l (x := π u⁻¹)).2 (by
    conv_lhs => rw [← Nat.sub_add_cancel hl.one_le, pow_succ, e, one_mul]))
  have hb : (((n : ZMod l).val : ℕ) : K') = n := by
    rw [← Int.cast_natCast, CharP.intCast_eq_intCast K' l, ZMod.val_intCast]; exact Int.mod_modEq _ _
  rw [← hb, ← residue_natCast₃ h, req h (valuation_natCast_le_one₆ v _) u1.le] at hn
  have hU := U.of (hn.trans_eq u1.symm)
  rw [div_inv_eq_mul] at hU
  refine ⟨_, ?_, hU⟩
  rintro ⟨c, hc⟩
  have := hU.val
  rw [hc, Nat.cast_mul, mul_assoc, mul_comm] at this
  exact (valuation_mul_lt_one₂ (mul_le1 (valuation_natCast_le_one₆ v c) (by simpa using u1 : v u = 1).le) vl).ne this
theorem wilson {l m : ℕ} (hl : l.Prime) (vl : v l < 1) (hm : l = 2 * m + 1) : U v (-(-1) ^ m * (m ! : K) ^ 2) := by
  have := Fact.mk hl
  have e : ((-(-1) ^ m * (m ! : ℤ) ^ 2 - 1 : ℤ) : ZMod l) = 0 := by
    have a := ZMod.wilsons_lemma l
    rw [← Nat.factorial_mul_descFactorial (show m ≤ l - 1 by omega), Nat.cast_mul,
      ZMod.cast_descFactorial (by omega), show l - 1 - m = m by omega] at a
    push_cast; linear_combination -a
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 e
  have := congrArg (Int.cast : ℤ → K) hc
  push_cast at this
  rw [U, this, mul_comm]; exact valuation_mul_lt_one₂ (valuation_intCast_le_one₅ v c) vl

theorem gauss (S L : Finset K) (hS : ∀ x ∈ S, v x ≤ 1) (hL : ∀ x ∈ L, 1 < v x) :
    (∀ k, v (((∏ x ∈ S, (X - C x)) * ∏ x ∈ L, (1 - C x⁻¹ * X)).coeff k) ≤ 1) ∧
    U v (((∏ x ∈ S, (X - C x)) * ∏ x ∈ L, (1 - C x⁻¹ * X)).coeff S.card) := by
  induction L using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    constructor
    · induction S using Finset.induction_on with
      | empty => intro k; simp only [Finset.prod_empty, coeff_one]; split_ifs <;> simp
      | insert a s ha ih =>
        have ih := ih fun x hx => hS x (Finset.mem_insert_of_mem hx)
        have := hS a (Finset.mem_insert_self _ _)
        rw [Finset.prod_insert ha, sub_mul]
        rintro (_ | k) <;> rw [coeff_sub, coeff_C_mul] <;> refine v.map_sub_le ?_ (mul_le1 this (ih _))
        · simp
        · rw [coeff_X_mul]; exact ih _
    · have := (monic_prod_X_sub_C (fun x : K => x) S).coeff_natDegree
      rw [natDegree_finsetProd_X_sub_C_eq_card] at this
      rw [this]; exact U.one
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun x hx => hL x (Finset.mem_insert_of_mem hx)
    have : v a⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (hL a (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert ha, mul_left_comm, sub_mul, one_mul, mul_assoc]
    generalize ((∏ x ∈ S, (X - C x)) * ∏ x ∈ s, (1 - C x⁻¹ * X)) = f at *
    have : ∀ k, v ((C a⁻¹ * (X * f)).coeff k) < 1 := by
      rintro (_ | k) <;> rw [coeff_C_mul, mul_comm] <;> refine valuation_mul_lt_one₂ ?_ this
      · simp
      · rw [coeff_X_mul]; exact i1 _
    refine ⟨fun k => by rw [coeff_sub]; exact v.map_sub_le (i1 k) (this k).le, ?_⟩
    rw [U, coeff_sub, sub_right_comm]; exact v.map_sub_lt i2 (this _)
theorem fac (Z : Finset K) (a x₀ : K) (ψ : K[X]) (e : ψ = C a * ∏ x ∈ Z, (X - C x)) (hi : ∀ k, v (ψ.coeff k) ≤ 1) (k : ℕ)
    (hk : v (ψ.coeff k) = 1) (c : K) (hc : c = a * ∏ x ∈ Z.filter (fun x => ¬ v x ≤ 1), (-x)) :
    v c = 1 ∧ U v (ψ.coeff (Z.filter fun x => v x ≤ 1).card / c) ∧
      (v x₀ ≤ 1 → v (ψ.eval x₀) < 1 → ∃ x ∈ Z, v (x - x₀) < 1) := by
  have hL : ∀ x ∈ Z.filter (fun x => ¬ v x ≤ 1), 1 < v x := fun x hx => not_le.1 (Finset.mem_filter.1 hx).2
  obtain ⟨g1, g2⟩ := gauss (v := v) (Z.filter fun x => v x ≤ 1) _ (fun x hx => (Finset.mem_filter.1 hx).2) hL
  have e2 : ψ = C c * ((∏ x ∈ Z.filter (fun x => v x ≤ 1), (X - C x)) *
      ∏ x ∈ Z.filter (fun x => ¬ v x ≤ 1), (1 - C x⁻¹ * X)) := by
    rw [e, hc, ← Finset.prod_filter_mul_prod_filter_not Z (fun x => v x ≤ 1), map_mul, map_prod, mul_assoc, mul_left_comm (∏ _ ∈ _, C _),
      ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun x hx => ?_
    have : x ≠ 0 := fun h => by simpa [h] using hL x hx
    rw [mul_sub, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ this]; simp; ring
  have c1 : v c = 1 := by
    have a1 := hi (Z.filter fun x => v x ≤ 1).card
    rw [e2, coeff_C_mul, map_mul, g2.val, mul_one] at a1
    rw [e2, coeff_C_mul, map_mul] at hk
    exact a1.antisymm (hk.ge.trans (mul_le_of_le_one_right' (g1 k)))
  have c0 : c ≠ 0 := fun h => by simp [h] at c1
  refine ⟨c1, by rwa [e2, coeff_C_mul, mul_div_cancel_left₀ _ c0], fun h0 h1 => ?_⟩
  by_contra! h
  refine h1.not_ge ?_
  rw [e2, eval_mul, eval_mul, eval_prod, eval_prod, eval_C, map_mul, map_mul, c1, one_mul, map_prod, map_prod]
  refine one_le_mul (Finset.one_le_prod' fun x hx => ?_) (Finset.one_le_prod' fun x hx => ?_)
  · rw [eval_sub, eval_X, eval_C, v.map_sub_swap]; exact h x (Finset.mem_filter.1 hx).1
  · refine (U.val ?_).ge
    rw [U, eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_sub_cancel_left, v.map_neg, mul_comm]
    exact valuation_mul_lt_one₂ h0 (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (hL x hx))
end TotallyRealModularity.P.N
end
end
section
open Polynomial CharactersWithLocalConditions IsDedekindDomain NumberField WithZero
open scoped Classical
noncomputable section
namespace TotallyRealModularity.P.G

section val
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {ϖ : K}

lemma val_far (hϖ : v ϖ < 1) (a : K) (R : Multiset K) (ha : a ∉ R) : ∃ N : ℕ, ∀ n, N ≤ n →
    v (R.map (fun b => a + ϖ ^ n - b)).prod = v (R.map (fun b => a - b)).prod := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨0, fun _ _ => by simp⟩
  | cons b R ih =>
    obtain ⟨N, hN⟩ := ih (fun h => ha (Multiset.mem_cons_of_mem h))
    have hab : a - b ≠ 0 := sub_ne_zero.2 fun e => ha (e ▸ Multiset.mem_cons_self _ _)
    obtain ⟨N', hN'⟩ := exists_pow_lt₀ hϖ (Units.mk0 (v (a - b)) ((map_ne_zero v).2 hab))
    refine ⟨max N N', fun n hn => ?_⟩
    have h1 : v (ϖ ^ n) < v (a - b) := by
      rw [map_pow]
      exact (pow_le_pow_right_of_le_one' hϖ.le (le_of_max_le_right hn)).trans_lt hN'
    have h2 : v (a + ϖ ^ n - b) = v (a - b) := by
      rw [show a + ϖ ^ n - b = (a - b) + ϖ ^ n by ring]
      rw [add_comm]; exact Valuation.map_add_eq_of_lt_right v h1
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, h2, hN n (le_of_max_le_left hn)]

lemma infinite_setOf_not_square_odd_root (hϖ : v ϖ = exp (-1 : ℤ)) (c a : K) (hc : c ≠ 0) (R : Multiset K) (ha : a ∉ R) (m : ℕ) (hm : Odd m) :
    {s | ¬ ∃ z, c * ((s - a) ^ m * (R.map (fun b => s - b)).prod) = z ^ 2}.Infinite := by
  have hlt : v ϖ < 1 := by
    rw [hϖ, ← exp_zero, exp_lt_exp]
    exact Multiplicative.ofAdd_lt.2 (by norm_num)
  have hϖ0 : ϖ ≠ 0 := fun h => by
    rw [h, map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hlog : ∀ n : ℕ, log (v (ϖ ^ n)) = -(n : ℤ) := fun n => by
    rw [map_pow, hϖ, log_pow, log_exp]
    simp
  obtain ⟨N, hN⟩ := val_far v hlt a R ha
  have hD : v (R.map (fun b => a - b)).prod ≠ 0 := by
    rw [_root_.map_ne_zero, Ne, Multiset.prod_eq_zero_iff]
    intro h
    obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 h
    exact ha (sub_eq_zero.1 e ▸ hb)
  set L : ℤ := log (v c * v (R.map (fun b => a - b)).prod) with hL
  obtain ⟨n₀, hn₀, t, ht⟩ : ∃ n₀ : ℕ, N ≤ n₀ ∧ ∃ t : ℤ, L - n₀ = 2 * t + 1 := by
    rcases Int.even_or_odd' (L - N) with ⟨t, h | h⟩
    · exact ⟨N + 1, by omega, t - 1, by push_cast; omega⟩
    · exact ⟨N, le_rfl, t, h⟩
  obtain ⟨q, rfl⟩ := hm
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => a + ϖ ^ (2 * j + n₀)) ?_ ?_
  · intro i j h
    have h1 : ϖ ^ (2 * i + n₀) = ϖ ^ (2 * j + n₀) := add_left_cancel h
    have h2 := congrArg (fun x => log (v x)) h1
    simp only [hlog] at h2
    omega
  · rintro j ⟨z, hz⟩
    set n := 2 * j + n₀ with hn
    have hv := congrArg v hz
    rw [add_sub_cancel_left, map_mul, map_mul, hN n (by omega), map_pow v z, map_pow v (ϖ ^ n)] at hv
    have h0 : v (ϖ ^ n) ≠ 0 := (map_ne_zero v).2 (pow_ne_zero _ hϖ0)
    have hc0 : v c ≠ 0 := (map_ne_zero v).2 hc
    have hz0 : v z ≠ 0 := by
      intro h
      rw [h] at hv
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hv
      exact mul_ne_zero hc0 (mul_ne_zero (pow_ne_zero _ h0) hD) hv
    have hl := congrArg log hv
    rw [show v c * (v (ϖ ^ n) ^ (2 * q + 1) * v (R.map (fun b => a - b)).prod) =
      (v c * v (R.map (fun b => a - b)).prod) * v (ϖ ^ n) ^ (2 * q + 1) by
        rw [mul_comm (v (ϖ ^ n) ^ (2 * q + 1)), mul_assoc],
      log_mul (mul_ne_zero hc0 hD) (pow_ne_zero _ h0), log_pow, log_pow, hlog, ← hL] at hl
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hl
    push_cast at hl
    have : 2 * (log (v z) - t + (j : ℤ) * (2 * q + 1) + n₀ * q) = 1 := by
      rw [hn] at hl
      push_cast at hl
      linear_combination ht - hl
    omega
end val

lemma exists_eq_add_self_of_even_count {A : Type} (s : Multiset A) (h : ∀ a, Even (s.count a)) : ∃ T, s = T + T := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases Multiset.empty_or_exists_mem s with rfl | ⟨a, ha⟩
    · exact ⟨0, rfl⟩
    obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem ha
    have h1 : a ∈ s₁ := by
      have := h a
      rw [Multiset.count_cons_self] at this
      refine Multiset.count_pos.1 (Nat.pos_of_ne_zero fun e => ?_)
      rw [e] at this
      simp at this
    obtain ⟨s₂, rfl⟩ := Multiset.exists_cons_of_mem h1
    obtain ⟨T, hT⟩ := ih s₂.card (by simp at hn; omega) s₂ (fun b => by
      have := h b
      by_cases e : b = a
      · subst e
        rw [Multiset.count_cons_self, Multiset.count_cons_self] at this
        rcases this with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      · rwa [Multiset.count_cons_of_ne e, Multiset.count_cons_of_ne e] at this) rfl
    refine ⟨a ::ₘ T, ?_⟩
    rw [hT, Multiset.cons_add, Multiset.add_cons]

lemma sq_of_even (g : Qb[X]) (h : ∀ a, Even (g.roots.count a)) : IsSquare g := by
  obtain ⟨T, hT⟩ := exists_eq_add_self_of_even_count _ h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq g.leadingCoeff (n := 2) (by norm_num)
  refine ⟨C w * (T.map fun a => X - C a).prod, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits g).eq_prod_roots, hT, Multiset.map_add, Multiset.prod_add, ← hw, C_pow]
  ring

lemma eval_roots (g : Qb[X]) (s : Qb) : g.eval s = g.leadingCoeff * (g.roots.map fun b => s - b).prod := by
  conv_lhs => rw [(IsAlgClosed.splits g).eq_prod_roots]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  simp

lemma exists_val (K : Type) [Field K] [NumberField K] :
    ∃ (v : Valuation K (WithZero (Multiplicative ℤ))) (ϖ : K), v ϖ = exp (-1 : ℤ) := by
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField K)
  obtain ⟨ϖ, h⟩ := (⟨p, hp, hp0⟩ : HeightOneSpectrum (𝓞 K)).valuation_exists_uniformizer K
  exact ⟨_, ϖ, h⟩

theorem sq' : PolynomialSquareValuesStatement := by
  intro g k hk H
  by_contra hg
  have g0 : g ≠ 0 := fun h => hg (h ▸ IsSquare.zero)
  obtain ⟨a, ha⟩ : ∃ a, Odd (g.roots.count a) := by
    by_contra hh
    exact hg (sq_of_even g fun a => Nat.not_odd_iff_even.1 fun e => hh ⟨a, e⟩)
  set S : Set Qb := ((g.roots.toFinset ∪ {g.leadingCoeff} : Finset Qb) : Set Qb) with hS
  let K : Fld := k ⊔ IntermediateField.adjoin ℚ S
  have hfd : FiniteDimensional ℚ K := by
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact IntermediateField.finiteDimensional_sup _ _
  have hSK : ∀ x ∈ S, x ∈ K := fun x hx => (le_sup_right : _ ≤ K) (IntermediateField.subset_adjoin _ _ hx)
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  obtain ⟨v, ϖ, hϖ⟩ := exists_val K
  have hc : g.leadingCoeff ∈ K := hSK _ (by simp [hS])
  set R := g.roots.filter (· ≠ a) with hR
  have hRK : ∀ b ∈ R, b ∈ K := fun b hb => hSK _ (by
    simp only [hS, Finset.coe_union, Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset]
    exact Or.inl (Multiset.mem_of_mem_filter hb))
  have hroots : g.roots = Multiset.replicate (g.roots.count a) a + R := by
    rw [hR, ← Multiset.filter_eq', Multiset.filter_add_not]
  have haK : a ∈ K := hSK _ (by
    simp only [hS, Finset.coe_union, Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset]
    exact Or.inl (Multiset.count_pos.1 ha.pos))
  generalize g.roots.count a = m at ha hroots
  lift R to Multiset K using hRK with R' hR'
  have hinf := infinite_setOf_not_square_odd_root v hϖ ⟨g.leadingCoeff, hc⟩ ⟨a, haK⟩ (fun h => g0 (leadingCoeff_eq_zero.1 (congrArg Subtype.val h)))
    R' (fun h => ?_) _ ha
  · refine hinf (Set.Finite.of_finite_image (f := ((↑) : K → Qb)) ((H K le_sup_left hfd).subset ?_) Subtype.val_injective.injOn)
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨s.2, fun ⟨z, hz, e⟩ => hs ⟨⟨z, hz⟩, Subtype.ext ?_⟩⟩
    push_cast
    rw [← e, eval_roots, hroots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
    simp [Multiset.map_map]
  · have h1 := Multiset.mem_map_of_mem Subtype.val h
    rw [hR] at h1
    exact (Multiset.mem_filter.1 h1).2 rfl

end TotallyRealModularity.P.G
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions Polynomial WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant)
open MoretBaillyTheory (yc IsTorsionBasis₂)
noncomputable section
namespace TotallyRealModularity.P.S
def fp {R : Type} [CommRing R] (π μ x₀ y₀ a b c d : R) : R[X] :=
  C (π ^ 2 * a - μ ^ 2) + C (π ^ 3 * b - μ ^ 3) * X + C (π ^ 2 * a * (c - x₀)) * X ^ 2 +
    C (π ^ 3 * b * (d - y₀)) * X ^ 3
def fw {R : Type} [CommRing R] (π μ x₀ y₀ u a b c d : R) : R :=
  (π ^ 2 * a - μ ^ 2) + (π ^ 3 * b - μ ^ 3) * u + π ^ 2 * a * (c - x₀) * u ^ 2 + π ^ 3 * b * (d - y₀) * u ^ 3

lemma fp_eval {R : Type} [CommRing R] (π μ x₀ y₀ u a b c d : R) :
    (fp π μ x₀ y₀ a b c d).eval u = fw π μ x₀ y₀ u a b c d := by simp [fp, fw]

lemma map_fw {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (π μ x₀ y₀ u a b c d : R) :
    f (fw π μ x₀ y₀ u a b c d) = fw (f π) (f μ) (f x₀) (f y₀) (f u) (f a) (f b) (f c) (f d) := by simp [fw]

variable {l : ℕ} {O : ValuationSubring Qb} {ζ μ x₀ y₀ : Qb} {W : WeierstrassCurve Qb}

lemma valuation_natCast_lt_one_iff_dvd (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) (a : ℕ) : O.valuation a < 1 ↔ l ∣ a := by
  have hz : ∀ z : ℤ, O.valuation z ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem O z)
  constructor
  · intro ha
    by_contra hd
    obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd h.prime).2 hd)
    have e' : (l : Qb) * x + a * y = 1 := by exact_mod_cast (by rw [← e]; ring : (l : ℤ) * x + a * y = 1)
    have := O.valuation.map_add_lt (x := l * x) (y := a * y) (g := 1)
      (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h.vl (hz x))
      (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ha (hz y))
    simp [e'] at this
  · rintro ⟨b, rfl⟩
    rw [Nat.cast_mul, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h.vl (by simpa only [Int.cast_natCast] using hz b)

lemma valuation_natCast_eq_one_of_not_dvd (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) {a : ℕ} (ha : ¬ l ∣ a) : O.valuation a = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O a)) (not_lt.1 fun e => ha ((valuation_natCast_lt_one_iff_dvd h a).1 e))

lemma valuation_zeta_sub_one_lt_one (n : Nrm) (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) : O.valuation (ζ - 1) < 1 := by
  by_contra hc
  have := one_le_pow_of_one_le' (not_lt.1 hc) (l - 1)
  rw [(n _ _ _ _ _ _ _ h).2.1] at this
  exact absurd h.vl (not_lt.2 this)

lemma valuation_mu_pow_eq_one (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) (k : ℕ) : O.valuation (μ ^ k) = 1 := by rw [map_pow, h.mu.1, one_pow]

lemma dvd_zero {A : Type} [AddCommGroup A] {T : A} {a : ℕ} (hT : l • T = 0) (ha : l ∣ a) : a • T = 0 := by
  obtain ⟨b, rfl⟩ := ha
  rw [mul_nsmul, hT, nsmul_zero]

lemma tor (n : Nrm) (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) (P : Pt W) (hP : l • P = 0) :
    O.valuation ((ζ - 1) ^ 2 * xc P) ≤ 1 ∧ O.valuation ((ζ - 1) ^ 3 * yc P) ≤ 1 ∧
      (¬ E1 O.valuation P → O.valuation (xc P) ≤ 1 ∧ O.valuation (yc P) ≤ 1) := by
  obtain ⟨-, -, T, Q, hT, -, -, h1, h2, -, h3⟩ := n _ _ _ _ _ _ _ h
  have hπ := fun k => pow_le_one' (valuation_zeta_sub_one_lt_one n h).le k
  by_cases hE : E1 O.valuation P
  · obtain ⟨a, rfl⟩ := (h1 P hP).1 hE
    refine and_assoc.1 ⟨?_, fun e => absurd hE e⟩
    by_cases ha : l ∣ a
    · rw [dvd_zero hT.1 ha]
      exact ⟨by change O.valuation (_ * 0) ≤ 1; simp, by change O.valuation (_ * 0) ≤ 1; simp⟩
    · have e1 := one_of O (valuation_mu_pow_eq_one h 2) (h2 a ha).1
      have e2 := one_of O (valuation_mu_pow_eq_one h 3) (h2 a ha).2
      simp only [map_mul, map_pow, valuation_natCast_eq_one_of_not_dvd h ha, one_mul] at e1 e2 ⊢
      exact ⟨e1.le, e2.le⟩
  · obtain ⟨e1, e2, -⟩ := h3 P 0 hP hE
    simp only [map_mul, map_pow]
    exact ⟨mul_le_one' (hπ 2) e2, mul_le_one' (hπ 3) e1.le, fun _ => ⟨e2, e1.le⟩⟩

lemma valuation_torsionFunction_le_one (n : Nrm) (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) {P Q : Pt W} (hP : l • P = 0) (hQ : l • Q = 0)
    (hE : ¬ (E1 O.valuation P ∧ E1 O.valuation Q)) {u : Qb} (hu : u ∈ O) :
    O.valuation (fw (ζ - 1) μ x₀ y₀ u (xc P) (yc P) (xc Q) (yc Q)) ≤ 1 := by
  obtain ⟨p1, p2, p3⟩ := tor n h P hP
  obtain ⟨q1, q2, q3⟩ := tor n h Q hQ
  have hπ := (valuation_zeta_sub_one_lt_one n h).le
  have hμ := h.mu.1.le
  have hx := h.x.1
  have hy := h.y.1
  simp only [O.valuation_le_one_iff] at *
  have : (ζ - 1) ^ 2 * xc P * (xc Q - x₀) ∈ O ∧ (ζ - 1) ^ 3 * yc P * (yc Q - y₀) ∈ O := by
    by_cases e : E1 O.valuation Q
    · obtain ⟨r1, r2⟩ := p3 fun e' => hE ⟨e', e⟩
      constructor
      · convert mul_mem r1 (sub_mem q1 (mul_mem (pow_mem hπ 2) hx)) using 1; ring
      · convert mul_mem r2 (sub_mem q2 (mul_mem (pow_mem hπ 3) hy)) using 1; ring
    · exact ⟨mul_mem p1 (sub_mem (q3 e).1 hx), mul_mem p2 (sub_mem (q3 e).2 hy)⟩
  exact add_mem (add_mem (add_mem (sub_mem p1 (pow_mem hμ 2)) (mul_mem (sub_mem p2 (pow_mem hμ 3)) hu))
    (mul_mem this.1 (pow_mem hu 2))) (mul_mem this.2 (pow_mem hu 3))

lemma valuation_fw_lt_one (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) {P Q : Pt W} (hP : IsNormalizedCanonicalGenerator l O ζ μ P) (hQ : IsTorsionPointLifting l O x₀ y₀ Q) {u : Qb} (hu : u ∈ O) :
    O.valuation (fw (ζ - 1) μ x₀ y₀ u (xc P) (yc P) (xc Q) (yc Q)) < 1 := by
  have hu := fun k => pow_le_one' ((O.valuation_le_one_iff _).2 hu) k
  refine O.valuation.map_add_lt (O.valuation.map_add_lt (O.valuation.map_add_lt hP.2.1 ?_) ?_) ?_
  · rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hP.2.2 (by simpa using hu 1)
  · rw [map_mul, map_mul, one_of O (valuation_mu_pow_eq_one h 2) hP.2.1, one_mul, map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hQ.2.1 (hu 2)
  · rw [map_mul, map_mul, one_of O (valuation_mu_pow_eq_one h 3) hP.2.2, one_mul, map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hQ.2.2 (hu 3)

lemma of_fp (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) {P Q : Pt W} (hP : l • P = 0) (hQ : l • Q = 0)
    (H : ∀ k, O.valuation ((fp (ζ - 1) μ x₀ y₀ (xc P) (yc P) (xc Q) (yc Q)).coeff k) < 1) :
    IsNormalizedCanonicalGenerator l O ζ μ P ∧ IsTorsionPointLifting l O x₀ y₀ Q := by
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  simp only [fp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0 h1 h2 h3
  norm_num only [if_true, if_false, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
  rw [map_mul, one_of O (valuation_mu_pow_eq_one h 2) h0, one_mul] at h2
  rw [map_mul, one_of O (valuation_mu_pow_eq_one h 3) h1, one_mul] at h3
  exact ⟨⟨hP, h0, h1⟩, hQ, h2, h3⟩

lemma cancel {a z m : Qb} (hm : O.valuation m = 1) (h1 : O.valuation (z - m) < 1) (h2 : O.valuation (a * z - m) < 1) :
    O.valuation (a - 1) < 1 := by
  have := O.valuation.map_sub_lt h2 h1
  rwa [show a * z - m - (z - m) = (a - 1) * z by ring, map_mul, one_of O hm h1, mul_one] at this

lemma ne_zero_of_normalizedTorsion (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) {P : Pt W} (hP : IsNormalizedCanonicalGenerator l O ζ μ P) : P ≠ 0 := by
  rintro rfl
  have : O.valuation (_ * 0) = 1 := one_of O (valuation_mu_pow_eq_one h 2) hP.2.1
  simp at this

lemma loc (n : Nrm) (h : OrdinaryReductionData l O ζ μ x₀ y₀ W) (β : (Fin 2 → ZMod l) →+ Pt W) (hβ : IsTorsionBasis₂ W l β) :
    (∃ g : Matrix (Fin 2) (Fin 2) (ZMod l), g.det ≠ 0 ∧ IsNormalizedCanonicalGenerator l O ζ μ (β (g *ᵥ ![1, 0])) ∧
      IsTorsionPointLifting l O x₀ y₀ (β (g *ᵥ ![0, 1]))) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) (ZMod l), g.det ≠ 0 →
      ¬ (E1 O.valuation (β (g *ᵥ ![1, 0])) ∧ E1 O.valuation (β (g *ᵥ ![0, 1])))) ∧
    ∀ g : Matrix (Fin 2) (Fin 2) (ZMod l), IsNormalizedCanonicalGenerator l O ζ μ (β (g *ᵥ ![1, 0])) → IsTorsionPointLifting l O x₀ y₀ (β (g *ᵥ ![0, 1])) →
      ∀ T Q, IsNormalizedCanonicalGenerator l O ζ μ T → IsTorsionPointLifting l O x₀ y₀ Q → ∃ g' : Matrix (Fin 2) (Fin 2) (ZMod l),
        β (g' *ᵥ ![1, 0]) = T ∧ β (g' *ᵥ ![0, 1]) = Q ∧ g'.det = g.det := by
  have : Fact l.Prime := ⟨h.prime⟩
  obtain ⟨-, -, T, Q, hT, hQ, hE, h1, h2, h3, -⟩ := n _ _ _ _ _ _ _ h
  obtain ⟨m, rfl⟩ := hβ.2 T hT.1
  obtain ⟨m', rfl⟩ := hβ.2 Q hQ.1
  have uq : ∀ T', IsNormalizedCanonicalGenerator l O ζ μ T' → T' = β m := by
    intro T' hT'
    obtain ⟨a, rfl⟩ := (h1 T' hT'.1).1 (Or.inr (not_le.1 fun e => by
      have := one_of O (valuation_mu_pow_eq_one h 2) hT'.2.1
      rw [map_mul, map_pow] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one' (valuation_zeta_sub_one_lt_one n h) two_ne_zero) e).ne this))
    have ha : ¬ l ∣ a := fun e => ne_zero_of_normalizedTorsion h hT' (dvd_zero hT.1 e)
    have e2 := cancel (a := (a : Qb) ^ 2) (valuation_mu_pow_eq_one h 2) hT'.2.1 (by rw [← mul_assoc, ← mul_pow]; exact (h2 a ha).1)
    have e3 := cancel (a := (a : Qb) ^ 3) (valuation_mu_pow_eq_one h 3) hT'.2.2 (by rw [← mul_assoc, ← mul_pow]; exact (h2 a ha).2)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun e : a = 0 => ha (e ▸ Nat.dvd_zero l))
    have := O.valuation.map_sub_lt e3 (y := (b.succ : Qb) * ((b.succ : Qb) ^ 2 - 1))
      (by rw [map_mul, valuation_natCast_eq_one_of_not_dvd h ha, one_mul]; exact e2)
    rw [show ((b.succ : ℕ) : Qb) ^ 3 - 1 - (b.succ : ℕ) * ((b.succ : ℕ) ^ 2 - 1) = b by push_cast; ring] at this
    rw [succ_nsmul, S.dvd_zero hT.1 ((valuation_natCast_lt_one_iff_dvd h b).1 this), zero_add]
  refine ⟨⟨!![m 0, m' 0; m 1, m' 1], fun e => hE ((h1 _ hQ.1).2 ?_), ?_, ?_⟩, fun g hg ⟨e1, e2⟩ => hg ?_,
    fun g hg hg' T Q hT' hQ' => ?_⟩
  · have hm : m ≠ 0 := fun e => ne_zero_of_normalizedTorsion h hT (by rw [e, map_zero])
    rw [Matrix.det_fin_two_of] at e
    obtain ⟨c, hc⟩ : ∃ c : ZMod l, m' = c • m := by
      by_cases h0 : m 0 = 0
      · have h1 : m 1 ≠ 0 := fun h1 => hm (by ext i; fin_cases i <;> simp [h0, h1])
        refine ⟨m' 1 / m 1, ?_⟩
        ext i
        fin_cases i
        · simpa [h0, h1] using e
        · simp [h1]
      · refine ⟨m' 0 / m 0, ?_⟩
        ext i
        fin_cases i
        · simp [h0]
        · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination e
    exact ⟨c.val, by rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_zmod_val, hc]⟩
  · convert hT using 2
    ext i; fin_cases i <;> simp
  · convert hQ using 2
    ext i; fin_cases i <;> simp
  · obtain ⟨a, ha⟩ := (h1 _ (MoretBaillyTheory.TwistedCurvePlaneModel.tors _ _)).1 e1
    obtain ⟨b, hb⟩ := (h1 _ (MoretBaillyTheory.TwistedCurvePlaneModel.tors _ _)).1 e2
    rw [← map_nsmul] at ha hb
    have a0 := congrFun (hβ.1 ha) 0
    have a1 := congrFun (hβ.1 ha) 1
    have b0 := congrFun (hβ.1 hb) 0
    have b1 := congrFun (hβ.1 hb) 1
    simp [Matrix.mulVec, dotProduct] at a0 a1 b0 b1
    rw [Matrix.det_fin_two, a0, a1, b0, b1]
    ring
  · obtain ⟨a, rfl⟩ := (h3 _).1 hQ'
    obtain ⟨b, hb⟩ := (h3 _).1 hg'
    have hm := hβ.1 (uq _ hg)
    refine ⟨g * !![1, (a : ZMod l) - b; 0, 1], ?_, ?_, by simp⟩
    · rw [uq _ hT', ← hm, ← Matrix.mulVec_mulVec]
      congr 2
      ext i; fin_cases i <;> simp
    · rw [← Matrix.mulVec_mulVec, show !![1, (a : ZMod l) - b; 0, 1] *ᵥ ![0, 1] =
        ![0, 1] + a • ![1, 0] - b • ![1, 0] by ext i; fin_cases i <;> simp, Matrix.mulVec_sub, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hm, map_sub, map_add, map_nsmul, map_nsmul, hb]
      abel
end TotallyRealModularity.P.S
end
end
section
open Polynomial Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement MoretBaillyTheory MoretBaillyTheory.TwistedCurvePlaneModel MoretBaillyTheory.WeierstrassNormalFormTorsion
open scoped Classical
noncomputable section
namespace TotallyRealModularity.P.G

section th
variable {l : ℕ} [Fact l.Prime]
abbrev GG (l : ℕ) : Type := GL (Fin 2) (ZMod l)
local instance : Fintype (GG l) := Fintype.ofFinite _
def sg (g : GG l) : Prop := IsSquare g.val.det

lemma det_ne (g : GG l) : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma qc (g : GG l) : (sg g → quadraticChar (ZMod l) g.val.det = 1) ∧ (¬ sg g → quadraticChar (ZMod l) g.val.det = -1) :=
  ⟨(quadraticChar_one_iff_isSquare (det_ne g)).2, quadraticChar_neg_one_iff_not_isSquare.2⟩

lemma qc_mul (u g : GG l) : quadraticChar (ZMod l) (u * g).val.det =
    quadraticChar (ZMod l) u.val.det * quadraticChar (ZMod l) g.val.det := by
  rw [Units.val_mul, Matrix.det_mul, map_mul]

lemma subgroupCondition_mul_iff {u : GG l} (g : GG l) (hu : sg u) : sg (u * g) ↔ sg g := by
  by_cases h : sg g
  · refine iff_of_true ?_ h
    by_contra h'
    have := (qc (u * g)).2 h'
    rw [qc_mul, (qc u).1 hu, (qc g).1 h] at this
    norm_num at this
  · refine iff_of_false (fun h' => h ?_) h
    exfalso
    have := (qc (u * g)).1 h'
    rw [qc_mul, (qc u).1 hu, (qc g).2 h] at this
    norm_num at this

lemma sg_mul_iff_not_sg_of_not_sg {u : GG l} (g : GG l) (hu : ¬ sg u) : sg (u * g) ↔ ¬ sg g := by
  by_cases h : sg g
  · refine iff_of_false (fun h' => ?_) (not_not.2 h)
    have := (qc (u * g)).1 h'
    rw [qc_mul, (qc u).2 hu, (qc g).1 h] at this
    norm_num at this
  · refine iff_of_true ?_ h
    by_contra h'
    have := (qc (u * g)).2 h'
    rw [qc_mul, (qc u).2 hu, (qc g).2 h] at this
    norm_num at this

variable {R S : Type} [CommRing R] [CommRing S]
def pl (y : R) (e : GG l → R) : R := ∏ g, if sg g then y - e g else 1
def mi (y : R) (e : GG l → R) : R := ∏ g, if sg g then 1 else y - e g
def th (y : R) (e : GG l → R) : R := pl y e - mi y e

lemma map_th (f : R →+* S) (y : R) (e : GG l → R) : f (th y e) = th (f y) fun g => f (e g) := by
  simp only [th, pl, mi, map_sub, map_prod]
  congr 1 <;> refine Finset.prod_congr rfl fun g _ => ?_ <;> split_ifs <;> simp

lemma auxFunction_translate_eq (y : R) (e : GG l → R) {u : GG l} (hu : sg u) : th y (fun g => e (u * g)) = th y e := by
  simp only [th, pl, mi]
  congr 1
  · refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ fun g => ?_
    simp [subgroupCondition_mul_iff g hu]
  · refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ fun g => ?_
    simp [subgroupCondition_mul_iff g hu]

lemma th_notSign (y : R) (e : GG l → R) {u : GG l} (hu : ¬ sg u) : th y (fun g => e (u * g)) = - th y e := by
  have h1 : pl y (fun g => e (u * g)) = mi y e := by
    refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ fun g => ?_
    by_cases h : sg g <;> simp [sg_mul_iff_not_sg_of_not_sg g hu, h]
  have h2 : mi y (fun g => e (u * g)) = pl y e := by
    refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ fun g => ?_
    by_cases h : sg g <;> simp [sg_mul_iff_not_sg_of_not_sg g hu, h]
  rw [th, th, h1, h2]
  ring

lemma th_ne {K : Type} [Field K] (e : GG l → K) (he : Function.Injective e) : th (e 1) e ≠ 0 := by
  have h1 : pl (e 1) e = 0 := Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [sg])
  rw [th, h1, zero_sub, neg_ne_zero, mi, Finset.prod_ne_zero_iff]
  intro g _
  split_ifs with h
  · exact one_ne_zero
  · refine sub_ne_zero.2 fun e' => h ?_
    rw [← he e']
    simp [sg]

lemma pi_th {K : Type} [Field K] {a : K} (p : PlaceOverPoint₂ a) (y : AlgClosureRatFunc K) (e : GG l → AlgClosureRatFunc K) (hy : y ∈ p.O)
    (he : ∀ g, e g ∈ p.O) : th y e ∈ p.O ∧ p.π (th y e) = th (p.π y) fun g => p.π (e g) := by
  have h1 : th y e = p.O.subtype (th ⟨y, hy⟩ fun g => ⟨e g, he g⟩) := by
    rw [map_th]
    rfl
  rw [h1]
  refine ⟨SetLike.coe_mem _, ?_⟩
  change ph p _ = _
  rw [map_th]
  rfl
end th

lemma det_one (existenceProperty : T.TateModuleExistence) (tdet : T.TateDeterminantCyclotomic) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) {l : ℕ} [Fact l.Prime] {K : Fld} {U : WeierstrassCurve Qb}
    (hU : IsEllipticCurveOver K U) {β : (Fin 2 → ZMod l) →+ Pt U} (hβ : IsTorsionBasis₂ U l β) {σ : G} (hσ : σ ∈ Gal K)
    {u : Matrix (Fin 2) (Fin 2) (ZMod l)} (hu : Eqv U β 1 σ u) (hz : ∀ z : Qb, z ^ l = 1 → σ z = z) : u.det = 1 := by
  obtain ⟨hadd, -, -, -, h5⟩ := existenceProperty K U hU
  obtain ⟨⟨e, ρ, hT⟩, -⟩ := h5 l
  obtain ⟨β₀, hβ₀, hE⟩ := tate_basis hT hadd
  obtain ⟨Y, hY⟩ := ((torsionBasisReduction_of.1 Qb U l Fact.out hU.ne).2.2 _ hβ₀).1 β hβ
  have h1 : Y.val * u = (md ρ σ).val * Y.val := by
    refine mat_ext fun m => hβ₀.1 ?_
    have k1 := hu m
    have k2 := hE σ hσ (Y.val *ᵥ m)
    rw [one_mulVec, one_mulVec] at k1 k2
    rw [← mulVec_mulVec, ← mulVec_mulVec, k2, ← hY, k1, hY]
  have h2 : (md ρ σ).val.det = 1 := by
    rw [det_reduction_eq_toZMod_det, tdet l K U e ρ hU hT σ hσ]
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ 1)
    have hs := cyclotomicCharacter.spec l (L := Qb) (n := 1) σ.toRingEquiv ζ hζ.pow_eq_one
    set k := ((cyclotomicCharacter Qb l σ.toRingEquiv).val.toZModPow 1).val with hk
    have hl : ζ ^ l = 1 := by simpa using hζ.pow_eq_one
    have hf : ζ = ζ ^ k := (hz ζ hl).symm.trans hs
    have hp := (Fact.out : l.Prime).pos
    have h3 : ζ ^ (k + (l - 1)) = 1 := by
      rw [pow_add, ← hf, ← pow_succ', Nat.sub_add_cancel hp, hl]
    have h4 := (hζ.pow_eq_one_iff_dvd _).1 h3
    rw [pow_one] at h4
    have h5 : ((k + (l - 1) : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h4
    rw [Nat.cast_add, Nat.cast_sub hp, ZMod.natCast_self] at h5
    show PadicInt.toZMod (cyclotomicCharacter Qb l σ.toRingEquiv).val = 1
    rw [← val_toZModPow_one, ← hk]
    push_cast at h5
    linear_combination h5
  have h3 := congrArg Matrix.det h1
  rw [det_mul, det_mul, h2, one_mul] at h3
  exact (mul_eq_left₀ (det_ne Y)).1 h3

section ok
variable (W : WeierstrassCurve Qb[X])

lemma discriminant_specialization (a : Qb) : (spc Qb W a).Δ = W.Δ.eval a := by
  rw [spc, WeierstrassCurve.map_Δ]
  simp [eval₂_id]

lemma Ok_gen_of_map_eq (s : Qb →+* Qb) (g : AlgClosureRatFunc Qb ≃+* AlgClosureRatFunc Qb)
    (hg : ∀ q, g (algebraMap Qb[X] (AlgClosureRatFunc Qb) q) = algebraMap Qb[X] (AlgClosureRatFunc Qb) (q.map s))
    (hW : W.map (mapRingHom s) = W) : Ok (gen Qb W) g := by
  refine ⟨g, rfl, ?_⟩
  rw [MoretBaillyTheory.gen, WeierstrassCurve.map_map]
  conv_lhs => rw [← hW]
  rw [WeierstrassCurve.map_map]
  congr 1
  refine RingHom.ext fun q => ?_
  change algebraMap Qb[X] (AlgClosureRatFunc Qb) ((q.map s).map _) = g (algebraMap Qb[X] (AlgClosureRatFunc Qb) (q.map _))
  rw [hg]
  simp

lemma Ok_spc_of_map_eq (s : Qb →+* Qb) {a : Qb} (ha : s a = a) (hW : W.map (mapRingHom s) = W) : Ok (spc Qb W a) s := by
  refine ⟨s, rfl, ?_⟩
  rw [spc, WeierstrassCurve.map_map]
  conv_lhs => rw [← hW]
  rw [WeierstrassCurve.map_map]
  congr 1
  refine Polynomial.ringHom_ext (fun x => ?_) ?_
  · simp
  · simp [ha]

lemma map_fix (s : Qb →+* Qb) (q : Qb[X]) (h : ∀ z ∈ q.coeffs, s z = z) : q.map s = q := by
  ext n
  rw [coeff_map]
  by_cases e : q.coeff n = 0
  · rw [e, map_zero]
  · exact h _ (coeff_mem_coeffs e)
end ok

variable {l : ℕ} [Fact l.Prime]

lemma exists_c1 (sep : MoretBaillyTheory.T.EquivariantSeparatingFunctions) (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) {U : WeierstrassCurve Qb} (hU : U.Δ ≠ 0) :
    ∃ c : TorsionCoordIndex (fun _ : Fin 2 => l) → Qb, Function.Injective (TorsionCoordCombination c : Tp U (fun _ : Fin 2 => l) → Qb) := by
  have hl : ∀ _ : Fin 2, l.Prime := fun _ => Fact.out
  have := finite_torsionBasisTuples (l := fun _ : Fin 2 => l) torsionBasisReduction_of hl hU
  obtain ⟨c, -, hs⟩ := sep Qb Qb (TorsionCoordIndex (fun _ : Fin 2 => l))
    {q : Tp U (fun _ : Fin 2 => l) × Tp U (fun _ : Fin 2 => l) // q.1 ≠ q.2} 1 ⊥ inferInstance (fun _ _ => rfl)
    (fun j => co j.1.1 - co j.1.2) (fun j h => j.2 (co_inj (sub_eq_zero.1 h)))
  refine ⟨c, fun α α' h => ?_⟩
  by_contra hne
  apply hs ⟨(α, α'), hne⟩
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.2 h

lemma exists_A (torsionBasisReduction_of : MoretBaillyTheory.T.TorsionBasisReduction) {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {V : WeierstrassCurve K}
    (hV : V.Δ ≠ 0) {α : (Fin 2 → ZMod l) →+ Pt V} (hα : IsTorsionBasis₂ V l α) :
    ∃ A : GG l → Tp V (fun _ : Fin 2 => l), ∀ g i m, (A g).1 i m = α (g.val *ᵥ m) := by
  have hl : ∀ _ : Fin 2, l.Prime := fun _ => Fact.out
  choose A hA using fun g : GG l => exists_torsionBases_mulVec_gl (l := fun _ : Fin 2 => l) torsionBasisReduction_of hl hV ⟨fun _ => α, fun _ => hα⟩ fun _ => g
  exact ⟨A, hA⟩

lemma tw_e (hpm : EllipticTateModule.T.PointMapAdditive) {K : Type} [Field K] {V : WeierstrassCurve K} {α : (Fin 2 → ZMod l) →+ Pt V}
    {A : GG l → Tp V (fun _ : Fin 2 => l)} (hA : ∀ g i m, (A g).1 i m = α (g.val *ᵥ m))
    {f : K → K} (hf : Ok V f) {c : TorsionCoordIndex (fun _ : Fin 2 => l) → K} (hc : ∀ μ, f (c μ) = c μ) {u : GG l}
    (hu : ∀ m, pm V V f (α m) = α (u.val *ᵥ m)) (g : GG l) : f (TorsionCoordCombination c (A g)) = TorsionCoordCombination c (A (u * g)) := by
  refine (yy_eq_apply_of_tw hpm (G := Unit) (fun _ => 1) 1 hf (fun μ => ?_) fun i m => ?_).symm
  · rw [hc, map_one]
    rfl
  · simp only [map_one, Units.val_one, one_mulVec]
    rw [hA, hA, hu, mulVec_mulVec, Units.val_mul]
end TotallyRealModularity.P.G
end
end
