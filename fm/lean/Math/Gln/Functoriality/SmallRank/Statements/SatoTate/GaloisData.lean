import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
structure Pre {R B : Type} [CommRing R] (D : Dat R B) (n : ℕ) where
  k : R →+* IntLaurentPolynomialRing n
  v : W n → B
  sh : D.Sh k
  star : ∀ x, k (D.θ x) = bar (k x)
  mul : ∀ x, ∀ᶠ M in deep n, x * D.b (v M) = (k x).coeff.sum fun w c => c • D.b (v (M + w))
  lead : ∀ᶠ M in deep n, Lead (k (D.b (v M))) M
def Kills {A : Type} [CommRing A] (P : Polynomial A) (a : ℕ → A) : Prop := ∀ j, P.sum (fun l c => c * a (j + l)) = 0
def BasedRingDualityBasics : Prop := ∀ (R B : Type) [CommRing R] (D : Dat R B), (∀ x, D.θ (D.θ x) = x) ∧ (∀ c, 0 ≤ D.b.repr (D.θ D.π) c) ∧
  (∀ x a, D.b.repr (D.θ x) (D.d a) = D.b.repr x a) ∧ (∀ x a, D.ip x (D.b a) = D.b.repr x a) ∧
  (∀ x y, D.ip x y = (D.b.repr x).sum fun a c => c * D.b.repr y a) ∧
  (∀ x a c, D.b.repr (x * D.b a) c = D.b.repr (D.θ x * D.b c) a) ∧
  (∀ (n : ℕ) (φ : R →+* IntLaurentPolynomialRing n) (s : Perm (Fin n)), D.Sh φ → D.Sh ((act s).comp φ)) ∧
  ∀ (n : ℕ) (φ : R →+* IntLaurentPolynomialRing n) (v : W n → B), D.toBased.IsLatticeLabelling D.π φ v →
    ∀ᶠ M in deep n, D.θ D.π * D.b (v M) = ∑ r, D.b (v (M - er r))
def LaurentMaximumPrinciple : Prop := ∀ (n : ℕ) (κ : W n → IntLaurentPolynomialRing n) (S : Finset (IntLaurentPolynomialRing n)), 0 < n →
  (∀ᶠ M in deep n, κ M ∈ S ∧ e1 n * κ M = ∑ r, laurentMonomial₃ (er r) * κ (M + er r) ∧
    bar (e1 n) * κ M = ∑ r, laurentMonomial₃ (-er r) * κ (M - er r)) → ∃ c, ∀ᶠ M in deep n, κ M = c
def SheetPredatumExists : Prop := ForAllBasedRingData fun n R _ _ D => ∀ (φ : R →+* IntLaurentPolynomialRing n) v, D.Sh φ → D.toBased.IsLatticeLabelling D.π φ v →
  ∃ p : Pre D n, p.v = v ∧ ∀ x, p.k x = 0 ↔ φ x = 0
def PositiveHarmonicRigidity : Prop := ∀ (n : ℕ) (F : W n → ℝ), 0 < n →
  (∀ᶠ M in deep n, 0 < F M ∧ ∑ r, F (M + er r) = n * F M ∧ ∑ r, F (M - er r) = n * F M) →
  ∀ ε : ℝ, 0 < ε → ∀ r, ∀ᶠ M in deep n, F (M + er r) ≤ (1 + ε) * F M
def RelationsHoldOnDeepSets : Prop := ForAllBasedRingData fun n R _ _ D => ∀ (p : Pre D n) (y : W n →₀ R), (y.sum fun g c => p.k c * laurentMonomial₃ g) = 0 →
  ∀ᶠ M in deep n, (y.sum fun g c => c * D.b (p.v (M + g))) = 0
def IntegralityBranchBound : Prop := ∀ (n : ℕ) (P : Polynomial (IntLaurentPolynomialRing n)) (Ω : Type) [Field Ω] (ι : IntLaurentPolynomialRing n →+* Ω) (ξ : Ω), Function.Injective ι → P ≠ 0 →
  P.eval₂ ι ξ = 0 →
  (∀ ε : ℝ, 0 < ε → ∃ (a : ℕ → IntLaurentPolynomialRing n) (C : ℝ), Kills P a ∧ (∀ j t, ‖ev t (a j)‖ ≤ C * (1 + ε) ^ j) ∧
    ∀ Q : Polynomial Ω, Q ≠ 0 → Kills Q (fun j => ι (a j)) → P.natDegree ≤ Q.natDegree) →
  ∃ Q : Polynomial (IntLaurentPolynomialRing n), Q.Monic ∧ Q.eval₂ ι ξ = 0 ∧ ∀ (t : T n) (η : ℂ), Q.eval₂ (ev t) η = 0 → ‖η‖ ≤ 1
def RayLeadingTermsGiveRoot : Prop := ∀ (n : ℕ) (P : Polynomial (IntLaurentPolynomialRing n)) (a : ℕ → IntLaurentPolynomialRing n) (M e : W n), P ≠ 0 → Kills P a →
  (∀ j : ℕ, Lead (a j) (M + j • e)) →
  (∀ (Ω : Type) [Field Ω] (ι : IntLaurentPolynomialRing n →+* Ω) (ξ : Ω), Function.Injective ι → ξ ≠ 0 → P.eval₂ ι ξ = 0 →
    ∃ (m : ℕ) (w : W n), 0 < m ∧ ξ ^ m = ι (laurentMonomial₃ w)) → P.eval (laurentMonomial₃ e) = 0
def MonomialRootsPermutation : Prop := ∀ (n : ℕ) (Ω : Type) [Field Ω] (ι : IntLaurentPolynomialRing n →+* Ω) (ξ : Fin n → Ω), Function.Injective ι →
  (∀ i, ∃ (m : ℕ) (w : W n), 0 < m ∧ ξ i ^ m = ι (laurentMonomial₃ w)) → ∑ i, ξ i = ι (e1 n) →
  ∃ s : Perm (Fin n), ∀ i, ξ i = ι (laurentMonomial₃ (er (s i)))
def LaurentAlgebraicOverImage : Prop := ∀ (n : ℕ) (R : Type) [CommRing R] (k : R →+* IntLaurentPolynomialRing n),
  (∀ᶠ M in deep n, ∃ x, Lead (k x) M) → ∀ q : IntLaurentPolynomialRing n, ∃ P : Polynomial R, P.map k ≠ 0 ∧ P.eval₂ k q = 0
def MinpolyIsMinimalRecurrence : Prop := ∀ (R L : Type) [CommRing R] [CommRing L] [IsDomain L] (k : R →+* L) (q : L),
  (∃ P : Polynomial R, P.map k ≠ 0 ∧ P.eval₂ k q = 0) → ∃ P : Polynomial R, P.map k ≠ 0 ∧ P.eval₂ k q = 0 ∧
    ∀ (Ω : Type) [Field Ω] (χ : R →+* Ω) (a : ℕ → R), (∀ x, χ x = 0 ↔ k x = 0) → χ (a 0) ≠ 0 → Kills P a →
      ∀ Q : Polynomial Ω, Q ≠ 0 → Kills Q (fun j => χ (a j)) → (P.map χ).natDegree ≤ Q.natDegree
def SameKer {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (p : Pre D n) : Prop :=
  ∀ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ → ∀ x, φ x = 0 ↔ p.k x = 0
def GRoots : Prop := ForAllBasedRingData fun n R _ _ D => ∀ (p : Pre D n) (i₀ : Fin n), i₀.val = 0 → SameKer p → ∃ P : Polynomial R,
  (∀ᶠ M in deep n, Kills P fun j => D.b (p.v (M + j • er i₀))) ∧ ∀ ψ : R →+* IntLaurentPolynomialRing n, D.Sh ψ → P.map ψ ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] (ι : IntLaurentPolynomialRing n →+* Ω) (ξ : Ω), Function.Injective ι → ξ ≠ 0 → (P.map ψ).eval₂ ι ξ = 0 →
      ∃ (m : ℕ) (w : W n), 0 < m ∧ ξ ^ m = ι (laurentMonomial₃ w)
def SheetExtensionIsPermutation : Prop := ForAllBasedRingData fun n R _ _ D => ∀ p : Pre D n, SameKer p ∧
  ∀ (φ : R →+* IntLaurentPolynomialRing n) (Ω : Type) [Field Ω] (ι σ : IntLaurentPolynomialRing n →+* Ω), D.Sh φ → Function.Injective ι →
    (∀ x, σ (p.k x) = ι (φ x)) → ∃ s : Perm (Fin n), ∀ f, σ f = ι (act s f)
def Fix {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (p : Pre D n) (G : Subgroup (Perm (Fin n))) : Prop :=
  (∀ s ∈ G, ∀ x, act s (p.k x) = p.k x) ∧
    ∀ q : IntLaurentPolynomialRing n, (∀ s ∈ G, act s q = q) → ∃ y y', p.k y ≠ 0 ∧ p.k y * q = p.k y'
def SheetsConjugateAndFixingGroup : Prop := ForAllBasedRingData fun n R _ _ D => ∀ p : Pre D n,
  (∀ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ → ∃ s, ∀ x, φ x = act s (p.k x)) ∧ ∃ G, Fix p G
def VanishingOperatorsAnnihilate : Prop := ForAllBasedRingData fun n _ _ _ D => ∀ (p : Pre D n) G, Fix p G → ∀ F : W n →₀ IntLaurentPolynomialRing n,
  (∀ s ∈ G, (F.sum fun g c => c * act s (laurentMonomial₃ g)) = 0) →
  ∀ᶠ M in deep n, (F.sum fun g c => c * p.k (D.b (p.v (M + g)))) = 0
def GTr : Prop := ForAllBasedRingData fun n _ _ _ D => ∀ (p : Pre D n) G, Fix p G → ∃ (h : IntLaurentPolynomialRing n) (m : ℕ), h ≠ 0 ∧
  ∀ᶠ M in deep n, Del n ^ m * p.k (D.b (p.v M)) = ∑ s : G, act s (h * laurentMonomial₃ M)
def DeepDivisibilityExtends : Prop := ∀ (n : ℕ) (G : Subgroup (Perm (Fin n))) (h d : IntLaurentPolynomialRing n),
  (∀ᶠ M in deep n, d ∣ ∑ s : G, act s (h * laurentMonomial₃ M)) → ∀ M, d ∣ ∑ s : G, act s (h * laurentMonomial₃ M)
def GCond : Prop := ForAllBasedRingData fun n R _ _ D => ∀ (p : Pre D n) G, Fix p G → ∀ (h : IntLaurentPolynomialRing n) (m : ℕ), h ≠ 0 →
  (∀ᶠ M in deep n, Del n ^ m * p.k (D.b (p.v M)) = ∑ s : G, act s (h * laurentMonomial₃ M)) →
  ∃ f : R, p.k f ≠ 0 ∧ ∀ l, ∃ y, p.k y = p.k f * ∑ s : G, act s (laurentMonomial₃ l)
end SchurFunctorLifts
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace RayAnnihilatorNorm
variable {n : ℕ}

def S : Module.End (IntLaurentPolynomialRing n) (ℕ → IntLaurentPolynomialRing n) := LinearMap.funLeft (IntLaurentPolynomialRing n) (IntLaurentPolynomialRing n) (· + 1)

theorem S_apply (c : ℕ → IntLaurentPolynomialRing n) (j : ℕ) : S c j = c (j + 1) := rfl

theorem S_pow_apply (l : ℕ) (c : ℕ → IntLaurentPolynomialRing n) (j : ℕ) : ((S ^ l) c) j = c (j + l) := by
  induction l generalizing j with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', Module.End.mul_apply, S_apply, ih]
    ring_nf

def T (P : Polynomial (IntLaurentPolynomialRing n)) : Module.End (IntLaurentPolynomialRing n) (ℕ → IntLaurentPolynomialRing n) := aeval S P

theorem T_apply (P : Polynomial (IntLaurentPolynomialRing n)) (c : ℕ → IntLaurentPolynomialRing n) (j : ℕ) :
    T P c j = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * c (j + i) := by
  rw [T, aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  simp [S_pow_apply]

theorem kills_iff (P : Polynomial (IntLaurentPolynomialRing n)) (c : ℕ → IntLaurentPolynomialRing n) : Kills P c ↔ T P c = 0 := by
  unfold Kills
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  rw [T_apply, Polynomial.sum_over_range]
  · rfl
  · intro; simp

theorem T_mul (P Q : Polynomial (IntLaurentPolynomialRing n)) (c : ℕ → IntLaurentPolynomialRing n) : T (P * Q) c = T P (T Q c) := by
  simp [T, map_mul, Module.End.mul_apply]

theorem T_C (d : IntLaurentPolynomialRing n) (c : ℕ → IntLaurentPolynomialRing n) (j : ℕ) : T (C d) c j = d * c j := by
  simp [T, Algebra.algebraMap_eq_smul_one]

theorem T_X (c : ℕ → IntLaurentPolynomialRing n) (j : ℕ) : T X c j = c (j + 1) := by
  simpa [T] using S_pow_apply 1 c j

theorem recurrence_X_pow_sub_C (m : ℕ) (d : IntLaurentPolynomialRing n) (c : ℕ → IntLaurentPolynomialRing n) (j : ℕ) :
    T (X ^ m - C d) c j = c (j + m) - d * c j := by
  simp only [T, map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply, S_pow_apply]
  simp [Algebra.algebraMap_eq_smul_one]

theorem T_geom (m : ℕ) (c : ℕ → IntLaurentPolynomialRing n) (j : ℕ) :
    T (∑ i ∈ Finset.range m, X ^ i) c j = ∑ i ∈ Finset.range m, c (j + i) := by
  simp only [T, map_sum, map_pow, aeval_X]
  rw [LinearMap.sum_apply, Finset.sum_apply]
  simp [S_pow_apply]

def LCs (c : ℕ → IntLaurentPolynomialRing n) (E : W n) (l : ℤ) : Prop :=
  ∀ j, (c j).coeff E = l ∧ ∀ w, (c j).coeff w ≠ 0 → toLex w ≤ toLex E

def Good (Q : Polynomial (IntLaurentPolynomialRing n)) : Prop :=
  ∀ c E l, l ≠ 0 → LCs c E l → ∃ E' l', l' ≠ 0 ∧ LCs (T Q c) E' l'

theorem good_one : Good (1 : Polynomial (IntLaurentPolynomialRing n)) := fun c E l hl h => ⟨E, l, hl, by simpa [T] using h⟩

theorem good_mul {P Q : Polynomial (IntLaurentPolynomialRing n)} (hP : Good P) (hQ : Good Q) : Good (P * Q) := by
  intro c E l hl h
  obtain ⟨E', l', hl', h'⟩ := hQ c E l hl h
  obtain ⟨E'', l'', hl'', h''⟩ := hP _ E' l' hl' h'
  exact ⟨E'', l'', hl'', by rw [T_mul]; exact h''⟩

theorem good_X : Good (X : Polynomial (IntLaurentPolynomialRing n)) := by
  intro c E l hl h
  refine ⟨E, l, hl, fun j => ?_⟩
  rw [T_X]; exact h (j + 1)

theorem lex_add (a b : W n) : toLex (a + b) = toLex a + toLex b := rfl

end RayAnnihilatorNorm
end SchurFunctorLifts
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace RayAnnihilatorNorm
variable {n : ℕ}

theorem coeff_sub' (f g : IntLaurentPolynomialRing n) (w : W n) : (f - g).coeff w = f.coeff w - g.coeff w := by
  simp

theorem coeff_sum' (s : Finset ℕ) (f : ℕ → IntLaurentPolynomialRing n) (w : W n) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp

theorem lex_sub (a b : W n) : toLex (a - b) = toLex a - toLex b := rfl

theorem good_X_pow_sub_C_monomial (m : ℕ) {w : W n} (hw : w ≠ 0) : Good (X ^ m - C (laurentMonomial₃ w)) := by
  intro c E l hl h
  have hw' : toLex w ≠ 0 := fun h0 => hw (by simpa using congrArg ofLex h0)
  rcases lt_or_gt_of_ne hw' with hw | hw
  · refine ⟨E, l, hl, fun j => ⟨?_, fun u hu => ?_⟩⟩
    · rw [recurrence_X_pow_sub_C, coeff_sub', coeff_laurentMonomial_mul, (h (j + m)).1]
      have : (c j).coeff (E - w) = 0 := by
        by_contra hne
        have h1 := (h j).2 _ hne
        rw [lex_sub] at h1
        have : toLex E < toLex E - toLex w := lt_sub_iff_add_lt.2 (CompatibilityTheory.add_lt_iff_neg_left.2 hw)
        exact absurd h1 (not_le.2 this)
      rw [this, sub_zero]
    · rw [recurrence_X_pow_sub_C, coeff_sub', coeff_laurentMonomial_mul] at hu
      by_cases h1 : (c (j + m)).coeff u = 0
      · rw [h1, zero_sub, neg_ne_zero] at hu
        have h2 := (h j).2 _ hu
        rw [lex_sub] at h2
        have h3 : toLex u ≤ toLex E + toLex w := sub_le_iff_le_add.1 h2
        exact (h3.trans_lt (CompatibilityTheory.add_lt_iff_neg_left.2 hw)).le
      · exact (h (j + m)).2 _ h1
  · refine ⟨E + w, -l, neg_ne_zero.2 hl, fun j => ⟨?_, fun u hu => ?_⟩⟩
    · rw [recurrence_X_pow_sub_C, coeff_sub', coeff_laurentMonomial_mul, add_sub_cancel_right, (h j).1]
      have : (c (j + m)).coeff (E + w) = 0 := by
        by_contra hne
        have h1 := (h (j + m)).2 _ hne
        rw [lex_add] at h1
        exact absurd h1 (not_le.2 (CompatibilityTheory.lt_add_of_pos_right _ hw))
      rw [this, zero_sub]
    · rw [recurrence_X_pow_sub_C, coeff_sub', coeff_laurentMonomial_mul] at hu
      rw [lex_add]
      by_cases h1 : (c (j + m)).coeff u = 0
      · rw [h1, zero_sub, neg_ne_zero] at hu
        have h2 := (h j).2 _ hu
        rw [lex_sub] at h2
        exact sub_le_iff_le_add.1 h2
      · exact ((h (j + m)).2 _ h1).trans (le_add_of_nonneg_right hw.le)

theorem good_geom {m : ℕ} (hm : 0 < m) : Good (∑ i ∈ Finset.range m, (X : Polynomial (IntLaurentPolynomialRing n)) ^ i) := by
  intro c E l hl h
  refine ⟨E, m * l, mul_ne_zero (by exact_mod_cast hm.ne') hl, fun j => ⟨?_, fun u hu => ?_⟩⟩
  · rw [T_geom, coeff_sum']
    simp [(h _).1]
  · rw [T_geom, coeff_sum'] at hu
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    exact (h _).2 _ hi

end RayAnnihilatorNorm
end SchurFunctorLifts
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace RayAnnihilatorNorm
variable {n : ℕ}

abbrev Fr (n : ℕ) := FractionRing (IntLaurentPolynomialRing n)
abbrev LaurentAlgebraicClosure (n : ℕ) := AlgebraicClosure (Fr n)
def ι : IntLaurentPolynomialRing n →+* LaurentAlgebraicClosure n := (algebraMap (Fr n) (LaurentAlgebraicClosure n)).comp (algebraMap (IntLaurentPolynomialRing n) (Fr n))

theorem ι_inj : Function.Injective (ι (n := n)) :=
  (algebraMap (Fr n) (LaurentAlgebraicClosure n)).injective.comp (IsFractionRing.injective (IntLaurentPolynomialRing n) (Fr n))

theorem exists_good_prod (s : Multiset (LaurentAlgebraicClosure n)) (h : ∀ η ∈ s, ∃ Q, Good Q ∧ (Q.map ι).IsRoot η) :
    ∃ Q, Good Q ∧ (s.map fun η => X - C η).prod ∣ Q.map ι := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, good_one, by simp⟩
  | cons η s ih =>
    obtain ⟨Q1, g1, r1⟩ := h η (Multiset.mem_cons_self _ _)
    obtain ⟨Q2, g2, d2⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    refine ⟨Q1 * Q2, good_mul g1 g2, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul]
    exact mul_dvd_mul (dvd_iff_isRoot.2 r1) d2

theorem exists_good_mul {P : Polynomial (IntLaurentPolynomialRing n)} (hP : P ≠ 0)
    (h : ∀ η ∈ (P.map ι).roots, ∃ Q, Good Q ∧ (Q.map ι).IsRoot η) :
    ∃ Q d H, Good Q ∧ d ≠ 0 ∧ C d * Q = P * H := by
  obtain ⟨Q, gQ, hd⟩ := exists_good_prod _ h
  have hP' : P.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι_inj).2 hP
  have hPQ : P.map ι ∣ Q.map ι := by
    rw [(IsAlgClosed.splits (P.map ι)).eq_prod_roots]
    exact (isUnit_C.2 (IsUnit.mk0 _ (leadingCoeff_ne_zero.2 hP'))).mul_left_dvd.2 hd
  rw [ι, ← Polynomial.map_map, ← Polynomial.map_map, Polynomial.map_dvd_map'] at hPQ
  obtain ⟨H, hH⟩ := hPQ
  obtain ⟨b, hb, hbH⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (IntLaurentPolynomialRing n)) H
  refine ⟨Q, b, IsLocalization.integerNormalization (nonZeroDivisors (IntLaurentPolynomialRing n)) H, gQ,
    nonZeroDivisors.ne_zero hb, ?_⟩
  apply Polynomial.map_injective (algebraMap (IntLaurentPolynomialRing n) (Fr n)) (IsFractionRing.injective _ _)
  rw [Polynomial.map_mul, Polynomial.map_mul, hbH, Polynomial.map_C, hH, Algebra.smul_def,
    Polynomial.algebraMap_apply]
  ring

end RayAnnihilatorNorm
end SchurFunctorLifts
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace RayAnnihilatorNorm
variable {n : ℕ}

theorem monomial_pow_eq_monomial_nsmul (e : W n) (m : ℕ) : laurentMonomial₃ e ^ m = laurentMonomial₃ (m • e) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, succ_nsmul, laurentMonomial_add]

theorem kills_norm (P : Polynomial (IntLaurentPolynomialRing n)) (a : ℕ → IntLaurentPolynomialRing n) (M e : W n) (hK : Kills P a) :
    T (P.comp (C (laurentMonomial₃ e) * X)) (fun j => laurentMonomial₃ (-(M + j • e)) * a j) = 0 := by
  funext j
  have hk := congrFun ((kills_iff P a).1 hK) j
  rw [T_apply] at hk
  rw [T_apply, natDegree_comp, natDegree_C_mul_X _ (laurentMonomial_ne_zero e), mul_one, Pi.zero_apply]
  have : ∑ i ∈ Finset.range (P.natDegree + 1), (P.comp (C (laurentMonomial₃ e) * X)).coeff i *
      (laurentMonomial₃ (-(M + (j + i) • e)) * a (j + i)) =
      laurentMonomial₃ (-(M + j • e)) * ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * a (j + i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : laurentMonomial₃ e ^ i * laurentMonomial₃ (-(M + (j + i) • e)) = laurentMonomial₃ (-(M + j • e)) := by
      rw [monomial_pow_eq_monomial_nsmul, ← laurentMonomial_add]; congr 1; rw [add_nsmul]; abel
    rw [comp_C_mul_X_coeff]
    linear_combination (P.coeff i * a (j + i)) * hz
  rw [this, hk, Pi.zero_apply, mul_zero]

theorem lcs_norm (a : ℕ → IntLaurentPolynomialRing n) (M e : W n) (hL : ∀ j : ℕ, Lead (a j) (M + j • e)) :
    LCs (fun j => laurentMonomial₃ (-(M + j • e)) * a j) 0 1 := by
  intro j
  refine ⟨?_, fun w hw => ?_⟩
  · simp only [coeff_laurentMonomial_mul, zero_sub, neg_neg]; exact (hL j).1
  · simp only [coeff_laurentMonomial_mul, sub_neg_eq_add] at hw
    have h1 := (hL j).2 _ hw
    rw [lex_add] at h1
    exact add_le_iff_nonpos_left.1 h1

end RayAnnihilatorNorm
open RayAnnihilatorNorm

theorem gRay : RayLeadingTermsGiveRoot := by
  intro n P a M e _ hK hL hR
  by_contra h0
  set Pt := P.comp (C (laurentMonomial₃ e) * X) with hPt
  have hev : Pt.eval 1 = P.eval (laurentMonomial₃ e) := by simp [hPt, eval_comp]
  have hPt0 : Pt ≠ 0 := fun h => h0 (by rw [← hev, h, eval_zero])
  have hz : ι (laurentMonomial₃ e) ≠ 0 := (map_ne_zero_iff _ ι_inj).2 (laurentMonomial_ne_zero e)
  have hev2 : ∀ x, (Pt.map ι).eval x = P.eval₂ ι (ι (laurentMonomial₃ e) * x) := by
    intro x; rw [eval_map, hPt, eval₂_comp]; simp
  have hroots : ∀ η ∈ (Pt.map ι).roots, ∃ Q, Good Q ∧ (Q.map ι).IsRoot η := by
    intro η hη
    have hη0 := isRoot_of_mem_roots hη
    by_cases hη1 : η = 0
    · exact ⟨X, good_X, by simp [hη1]⟩
    obtain ⟨m, w, hm, hw⟩ := hR (LaurentAlgebraicClosure n) ι (ι (laurentMonomial₃ e) * η) ι_inj (mul_ne_zero hz hη1)
      (by rw [← hev2]; exact hη0)
    have hηm : η ^ m = ι (laurentMonomial₃ (w - m • e)) := by
      apply mul_left_cancel₀ (pow_ne_zero m hz)
      rw [← mul_pow, hw, ← map_pow, ← map_mul, monomial_pow_eq_monomial_nsmul, ← laurentMonomial_add]
      congr 2; abel
    by_cases hw0 : w - m • e = 0
    · rw [hw0, laurentMonomial_zero₄, map_one] at hηm
      refine ⟨∑ i ∈ Finset.range m, X ^ i, good_geom hm, ?_⟩
      have h1 : η ≠ 1 := by
        rintro rfl
        rw [IsRoot, eval_map, eval₂_at_one, map_eq_zero_iff _ ι_inj] at hη0
        exact hPt0 (by simp_all)
      have hg := geom_sum_mul η m
      rw [hηm, sub_self] at hg
      simpa [IsRoot, Polynomial.map_sum, eval_finsetSum] using
        (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 h1)
    · exact ⟨X ^ m - C (laurentMonomial₃ (w - m • e)), good_X_pow_sub_C_monomial m hw0, by simp [IsRoot, hηm]⟩
  obtain ⟨Q, d, H, gQ, hd, hQ⟩ := exists_good_mul hPt0 hroots
  obtain ⟨E', l', hl', hc⟩ := gQ _ 0 1 one_ne_zero (lcs_norm a M e hL)
  have hT : RayAnnihilatorNorm.T (C d * Q) (fun j => laurentMonomial₃ (-(M + j • e)) * a j) = 0 := by
    rw [hQ, mul_comm, T_mul, show RayAnnihilatorNorm.T Pt (fun j => laurentMonomial₃ (-(M + j • e)) * a j) = 0 from
      kills_norm P a M e hK, map_zero]
  have h00 := congrFun hT 0
  rw [T_mul, T_C, Pi.zero_apply] at h00
  have h2 := (mul_eq_zero.1 h00).resolve_left hd
  have h3 := (hc 0).1
  rw [h2] at h3
  exact hl' (by simpa using h3.symm)

end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LaurentShiftRelation
variable {n : ℕ} {R : Type} [CommRing R]

def L (u : W n → R) : IntLaurentPolynomialRing n →+ R :=
  AddMonoidHom.mk' (fun f => f.coeff.sum fun w c => c • u w) fun a b => by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_smul _ _ _)

theorem L_apply (u : W n → R) (f : IntLaurentPolynomialRing n) : L u f = f.coeff.sum fun w c => c • u w := rfl

theorem linearExtension_monomial (u : W n → R) (w : W n) : L u (laurentMonomial₃ w) = u w := by
  rw [L_apply]
  have : (laurentMonomial₃ w : IntLaurentPolynomialRing n).coeff = Finsupp.single w 1 := by
    ext a
    rw [coeff_laurentMonomial, Finsupp.single_apply]
  rw [this, Finsupp.sum_single_index (by simp), one_smul]

theorem linearExtension_monomial_mul (u : W n → R) (g : W n) (f : IntLaurentPolynomialRing n) :
    L u (laurentMonomial₃ g * f) = L (fun w => u (g + w)) f := by
  conv_lhs => rw [eq_sum_smul_laurentMonomial f]
  rw [Finsupp.sum, Finset.mul_sum, map_sum, L_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_smul_comm, ← laurentMonomial_add, map_zsmul, linearExtension_monomial]

end LaurentShiftRelation
open LaurentShiftRelation

theorem gRel : RelationsHoldOnDeepSets := by
  intro n R B _ D _ p y hy
  have h1 : ∀ᶠ M in deep n, ∀ g ∈ y.support,
      y g * D.b (p.v (M + g)) = L (fun w => D.b (p.v (M + g + w))) (p.k (y g)) :=
    (eventually_all_finset y.support).2 fun g _ => deep_shift_ev g (p.mul (y g))
  filter_upwards [h1] with M hM
  have h2 := congrArg (L fun w => D.b (p.v (M + w))) hy
  rw [Finsupp.sum, map_sum, map_zero] at h2
  rw [Finsupp.sum, ← h2]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [hM g hg, mul_comm (p.k (y g)), linearExtension_monomial_mul]
  simp only [add_assoc]

end SchurFunctorLifts
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.LatticePermutationAssembly
variable {n : ℕ} {R B : Type} [CommRing R]

theorem additive_eq_sum_repr (𝓑 : Based R B) (g : R →+ ℤ) (x : R) :
    g x = (𝓑.b.repr x).sum fun c m => m * g (𝓑.b c) := by
  conv_lhs => rw [← 𝓑.b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_zsmul, smul_eq_mul]

def rc (𝓑 : Based R B) (y : R) (e : B) : R →+ ℤ :=
  AddMonoidHom.mk' (fun x => 𝓑.b.repr (x * y) e) (by intro a b; simp [add_mul])
def lc (𝓑 : Based R B) (y : R) (e : B) : R →+ ℤ :=
  AddMonoidHom.mk' (fun x => 𝓑.b.repr (y * x) e) (by intro a b; simp [mul_add])
def cl (d : W n) : IntLaurentPolynomialRing n →+ ℤ :=
  AddMonoidHom.mk' (fun f => f.coeff d) (by intro a b; simp [AddMonoidAlgebra.coeff_add])

theorem e1_coeff (f : IntLaurentPolynomialRing n) (d : W n) : (e1 n * f).coeff d = ∑ r, f.coeff (d - er r) := by
  unfold e1
  rw [Finset.sum_mul]
  change cl d _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ => coeff_laurentMonomial_mul _ _ _

section
variable (𝓑 : Based R B) (π π' : R)

theorem repr_nn (hπ : ∀ c, 0 ≤ 𝓑.b.repr π c) (a c : B) : 0 ≤ 𝓑.b.repr (π * 𝓑.b a) c := by
  have := additive_eq_sum_repr 𝓑 (rc 𝓑 (𝓑.b a) c) π
  change 𝓑.b.repr (π * 𝓑.b a) c = _ at this
  rw [this]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hπ e) (𝓑.pos e a c)

theorem hb_eq (φ : R →+* IntLaurentPolynomialRing n) (hφ : φ π = e1 n) (a : B) (d : W n) :
    ∑ c ∈ (𝓑.b.repr (π * 𝓑.b a)).support, 𝓑.b.repr (π * 𝓑.b a) c * (φ (𝓑.b c)).coeff d =
      ∑ r, (φ (𝓑.b a)).coeff (d - er r) := by
  have := additive_eq_sum_repr 𝓑 ((cl d).comp φ.toAddMonoidHom) (π * 𝓑.b a)
  change (φ (π * 𝓑.b a)).coeff d = _ at this
  rw [map_mul, hφ, e1_coeff] at this
  rw [this]; rfl

theorem hc_eq (a a' e : B) :
    ∑ c ∈ (𝓑.b.repr (π * 𝓑.b a)).support, 𝓑.b.repr (π * 𝓑.b a) c * 𝓑.b.repr (𝓑.b c * 𝓑.b a') e =
      ∑ w ∈ (𝓑.b.repr (𝓑.b a * 𝓑.b a')).support, 𝓑.b.repr (𝓑.b a * 𝓑.b a') w * 𝓑.b.repr (π * 𝓑.b w) e := by
  have h1 := additive_eq_sum_repr 𝓑 (rc 𝓑 (𝓑.b a') e) (π * 𝓑.b a)
  have h2 := additive_eq_sum_repr 𝓑 (lc 𝓑 π e) (𝓑.b a * 𝓑.b a')
  change 𝓑.b.repr (π * 𝓑.b a * 𝓑.b a') e = _ at h1
  change 𝓑.b.repr (π * (𝓑.b a * 𝓑.b a')) e = _ at h2
  rw [mul_assoc, h2] at h1
  exact h1.symm

theorem norm_eq (hr : ∀ a c, 𝓑.b.repr (π * 𝓑.b a) c = 𝓑.b.repr (π' * 𝓑.b c) a) (a : B) :
    ∑ c ∈ (𝓑.b.repr (π * 𝓑.b a)).support, 𝓑.b.repr (π * 𝓑.b a) c * 𝓑.b.repr (π * 𝓑.b a) c =
      ∑ c ∈ (𝓑.b.repr (π' * 𝓑.b a)).support, 𝓑.b.repr (π' * 𝓑.b a) c * 𝓑.b.repr (π' * 𝓑.b a) c := by
  have h1 := additive_eq_sum_repr 𝓑 (lc 𝓑 π' a) (π * 𝓑.b a)
  have h2 := additive_eq_sum_repr 𝓑 (lc 𝓑 π a) (π' * 𝓑.b a)
  change 𝓑.b.repr (π' * (π * 𝓑.b a)) a = _ at h1
  change 𝓑.b.repr (π * (π' * 𝓑.b a)) a = _ at h2
  rw [mul_left_comm, h2] at h1
  simp only [Finsupp.sum] at h1
  have e1 : ∀ c, (lc 𝓑 π' a) (𝓑.b c) = 𝓑.b.repr (π * 𝓑.b a) c := fun c => (hr a c).symm
  have e2 : ∀ c, (lc 𝓑 π a) (𝓑.b c) = 𝓑.b.repr (π' * 𝓑.b a) c := fun c => hr c a
  simp only [e1, e2] at h1
  exact h1.symm

theorem tsum_nat {ι : Type} (s : Finset ι) (f g : ι → ℕ) (h : ∀ c ∉ s, f c * g c = 0) :
    ∑' c, (f c : ℝ≥0∞) * (g c : ℝ≥0∞) = ((∑ c ∈ s, f c * g c : ℕ) : ℝ≥0∞) := by
  simp only [← Nat.cast_mul]
  rw [tsum_eq_sum (s := s) (fun c hc => by simp [h c hc])]
  push_cast; rfl

def B0 (φ : R →+* IntLaurentPolynomialRing n) (hπ' : ∀ c, 0 ≤ 𝓑.b.repr π' c) (hs : 𝓑.Sheet π π' φ) : Lv0 n where
  R := R
  B := B
  inst := inferInstance
  𝓑 := 𝓑
  β := φ
  I := univ
  p := π'
  pp := hπ'
  βp := hs.2.2
  βn := hs.1
  βI := fun _ _ _ i hi => absurd (mem_univ i) hi

variable {π π'} (φ : R →+* IntLaurentPolynomialRing n) (hπ : ∀ c, 0 ≤ 𝓑.b.repr π c) (hπ' : ∀ c, 0 ≤ 𝓑.b.repr π' c)
  (hr : ∀ a c, 𝓑.b.repr (π * 𝓑.b a) c = 𝓑.b.repr (π' * 𝓑.b c) a) (hs : 𝓑.Sheet π π' φ)
include hπ hr

theorem T_z (a c : B) : ((B0 𝓑 π π' φ hπ' hs).T a c : ℤ) = 𝓑.b.repr (π * 𝓑.b a) c := by
  change (((𝓑.b.repr (π' * 𝓑.b c) a).toNat : ℕ) : ℤ) = _
  rw [← hr, Int.toNat_of_nonneg (repr_nn 𝓑 π hπ a c)]
omit hπ hr
theorem bt_B0_cast_eq_coeff (a : B) (d : W n) : ((B0 𝓑 π π' φ hπ' hs).bt a d : ℤ) = (φ (𝓑.b a)).coeff d := by
  change ((((φ (𝓑.b a)).coeff d).toNat : ℕ) : ℤ) = _
  rw [Int.toNat_of_nonneg ((hs.1 a).1 d)]
theorem N_z (a c e : B) : ((B0 𝓑 π π' φ hπ' hs).N a c e : ℤ) = 𝓑.b.repr (𝓑.b a * 𝓑.b c) e := by
  change (((𝓑.b.repr (𝓑.b a * 𝓑.b c) e).toNat : ℕ) : ℤ) = _
  rw [Int.toNat_of_nonneg (𝓑.pos a c e)]
include hπ hr

theorem T_supp (a c : B) (h : c ∉ (𝓑.b.repr (π * 𝓑.b a)).support) : (B0 𝓑 π π' φ hπ' hs).T a c = 0 := by
  have := T_z 𝓑 φ hπ hπ' hr hs a c
  rw [Finsupp.notMem_support_iff.1 h] at this
  exact_mod_cast this

theorem T_supp' (a c : B) (h : c ∉ (𝓑.b.repr (π' * 𝓑.b a)).support) : (B0 𝓑 π π' φ hπ' hs).T c a = 0 := by
  have := T_z 𝓑 φ hπ hπ' hr hs c a
  rw [hr, Finsupp.notMem_support_iff.1 h] at this
  exact_mod_cast this

theorem base_tsum_adjacency_mul_weightMult_le (a : B) (d : W n) :
    ∑' c, ((B0 𝓑 π π' φ hπ' hs).T a c : ℝ≥0∞) * (B0 𝓑 π π' φ hπ' hs).bt c d ≤ (B0 𝓑 π π' φ hπ' hs).eb a d := by
  refine (tsum_nat (ι := B) (𝓑.b.repr (π * 𝓑.b a)).support (fun c => (B0 𝓑 π π' φ hπ' hs).T a c)
    (fun c => (B0 𝓑 π π' φ hπ' hs).bt c d)
    (fun c hc => Nat.mul_eq_zero.2 (Or.inl (T_supp 𝓑 φ hπ hπ' hr hs a c hc)))).le.trans (le_of_eq (congrArg _ ?_))
  have := hb_eq 𝓑 π φ hs.2.1 a d
  zify
  simp only [T_z 𝓑 φ hπ hπ' hr hs, bt_B0_cast_eq_coeff 𝓑 φ hπ' hs]
  rw [this]
  change _ = (((∑ i ∈ univ, (B0 𝓑 π π' φ hπ' hs).bt a (d - er i) : ℕ)) : ℤ)
  push_cast
  exact Finset.sum_congr rfl fun r _ => (bt_B0_cast_eq_coeff 𝓑 φ hπ' hs a _).symm

theorem base_hc (a a' e : B) :
    ∑' c, ((B0 𝓑 π π' φ hπ' hs).T a c : ℝ≥0∞) * (B0 𝓑 π π' φ hπ' hs).N c a' e ≤
      ∑' w, ((B0 𝓑 π π' φ hπ' hs).N a a' w : ℝ≥0∞) * (B0 𝓑 π π' φ hπ' hs).T w e := by
  refine (tsum_nat (ι := B) (𝓑.b.repr (π * 𝓑.b a)).support (fun c => (B0 𝓑 π π' φ hπ' hs).T a c)
    (fun c => (B0 𝓑 π π' φ hπ' hs).N c a' e)
    (fun c hc => Nat.mul_eq_zero.2 (Or.inl (T_supp 𝓑 φ hπ hπ' hr hs a c hc)))).le.trans (le_of_eq ?_)
  refine Eq.trans ?_ (tsum_nat (ι := B) (𝓑.b.repr (𝓑.b a * 𝓑.b a')).support (fun c => (B0 𝓑 π π' φ hπ' hs).N a a' c)
    (fun c => (B0 𝓑 π π' φ hπ' hs).T c e)
    (fun c hc => by
      have h0 := N_z 𝓑 φ hπ' hs a a' c
      rw [Finsupp.notMem_support_iff.1 hc] at h0
      have h1 : (B0 𝓑 π π' φ hπ' hs).N a a' c = 0 := by exact_mod_cast h0
      exact Nat.mul_eq_zero.2 (Or.inl h1))).symm
  refine congrArg _ ?_
  zify
  simp only [T_z 𝓑 φ hπ hπ' hr hs, N_z 𝓑 φ hπ' hs]
  exact hc_eq 𝓑 π a a' e

def BaseLevel₃ (hπ : ∀ c, 0 ≤ 𝓑.b.repr π c) (hπ' : ∀ c, 0 ≤ 𝓑.b.repr π' c)
    (hr : ∀ a c, 𝓑.b.repr (π * 𝓑.b a) c = 𝓑.b.repr (π' * 𝓑.b c) a) (hs : 𝓑.Sheet π π' φ) : Lev n where
  toLv0 := B0 𝓑 π π' φ hπ' hs
  Tb := fun a c => ((B0 𝓑 π π' φ hπ' hs).T a c : ℝ≥0∞)
  ha := fun _ _ => le_rfl
  hb := base_tsum_adjacency_mul_weightMult_le 𝓑 φ hπ hπ' hr hs
  hc := base_hc 𝓑 φ hπ hπ' hr hs

theorem base_norm (a : B) :
    ∑' c, ((B0 𝓑 π π' φ hπ' hs).T a c : ℝ≥0∞) ^ 2 = ∑' c, ((B0 𝓑 π π' φ hπ' hs).T c a : ℝ≥0∞) ^ 2 := by
  simp only [pow_two]
  refine (tsum_nat (ι := B) (𝓑.b.repr (π * 𝓑.b a)).support (fun c => (B0 𝓑 π π' φ hπ' hs).T a c)
    (fun c => (B0 𝓑 π π' φ hπ' hs).T a c)
    (fun c hc => Nat.mul_eq_zero.2 (Or.inl (T_supp 𝓑 φ hπ hπ' hr hs a c hc)))).trans ?_
  refine Eq.trans ?_ (tsum_nat (ι := B) (𝓑.b.repr (π' * 𝓑.b a)).support (fun c => (B0 𝓑 π π' φ hπ' hs).T c a)
    (fun c => (B0 𝓑 π π' φ hπ' hs).T c a)
    (fun c hc => Nat.mul_eq_zero.2 (Or.inl (T_supp' 𝓑 φ hπ hπ' hr hs a c hc)))).symm
  refine congrArg _ ?_
  zify
  simp only [T_z 𝓑 φ hπ hπ' hr hs, hr _ a]
  simp only [← hr]
  have := norm_eq 𝓑 π π' hr a
  simp only [← hr] at this
  exact this

omit hπ hr in
theorem coeff_esymmOne_unitVector (i : Fin n) : (e1 n).coeff (er i) = 1 := by
  unfold e1
  change cl (er i) _ = 1
  rw [map_sum]
  change ∑ r, (laurentMonomial₃ (er r) : IntLaurentPolynomialRing n).coeff (er i) = 1
  simp [coeff_laurentMonomial, basisWeight_injective.eq_iff]

theorem base_y (i : Fin n) : ∃ y, 1 ≤ (B0 𝓑 π π' φ hπ' hs).T 𝓑.o y ∧ (B0 𝓑 π π' φ hπ' hs).bt y (er i) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h := additive_eq_sum_repr 𝓑 ((cl (er i)).comp φ.toAddMonoidHom) π
  change (φ π).coeff (er i) = _ at h
  rw [hs.2.1, coeff_esymmOne_unitVector, Finsupp.sum, Finset.sum_eq_zero] at h
  · exact one_ne_zero h
  · intro c hc'
    have h1 : 1 ≤ (B0 𝓑 π π' φ hπ' hs).T 𝓑.o c := by
      have h2 := T_z 𝓑 φ hπ hπ' hr hs 𝓑.o c
      rw [𝓑.bo, mul_one] at h2
      have h3 := Finsupp.mem_support_iff.1 hc'
      have h4 := hπ c
      have : (0 : ℤ) < ((B0 𝓑 π π' φ hπ' hs).T 𝓑.o c : ℤ) := by rw [h2]; omega
      exact_mod_cast this
    have h5 := bt_B0_cast_eq_coeff 𝓑 φ hπ' hs c (er i)
    rw [hc c h1] at h5
    change _ * (φ (𝓑.b c)).coeff (er i) = 0
    rw [← h5]; simp
end
end SchurFunctorLifts.LL.LatticePermutationAssembly
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.LatticePermutationAssembly
variable {n : ℕ}

abbrev NextLevel (L : Lev n) := Σ L' : Lev n, PreLevelTowerStep L.toLv0 L'.toLv0

def IsNextVariable (L : Lev n) (x : Fin n) : Prop := x ∈ L.I ∧ ∃ y, 1 ≤ L.T L.𝓑.o y ∧ L.bt y (er x) ≠ 0

theorem ex_step (hK : StepLemmas) (Λ : Lim) (hS : StepEx) (h2 : NextLevelIdentity) (h3 : L2c) (L : Lev n) (x : Fin n) (h : IsNextVariable L x) :
    ∃ q : NextLevel L, q.2.x = x ∧ q.2.Ok ∧ IsAveragedAdjacency Λ q.2 := by
  obtain ⟨hxI, y, hy1, hy2⟩ := h
  obtain ⟨hb0, hb1, -, hder, -⟩ := hK
  have b1 := hb1 n L x y hxI hy1 hy2
  obtain ⟨L', S, hx, -, hok⟩ := hS n L.toLv0 x y hxI hy1 b1.2.1 b1.1 b1.2.2.1
  have ab := h2 n Λ L L' S hb0 hb1 hder hok
  have cc := h3 n Λ L L' S hb0 hb1 hder hok
  exact ⟨⟨⟨L', _, ab.1, ab.2, cc⟩, S⟩, hx, hok, fun a c => rfl⟩

def stp (i0 : Fin n) (Λ : Lim) (l : ℕ) (L : Lev n) : NextLevel L :=
  if h : ∃ q : NextLevel L, (l = 0 → q.2.x = i0) ∧ q.2.Ok ∧ IsAveragedAdjacency Λ q.2 then h.choose
  else ⟨L, ⟨i0, L.𝓑.o, fun c _ => c, fun a => L.𝓑.b a⟩⟩

theorem stp_ok_and_av_of_exists (i0 : Fin n) (Λ : Lim) (l : ℕ) (L : Lev n)
    (h : ∃ q : NextLevel L, (l = 0 → q.2.x = i0) ∧ q.2.Ok ∧ IsAveragedAdjacency Λ q.2) :
    (l = 0 → (stp i0 Λ l L).2.x = i0) ∧ (stp i0 Λ l L).2.Ok ∧ IsAveragedAdjacency Λ (stp i0 Λ l L).2 := by
  unfold stp
  rw [dif_pos h]
  exact h.choose_spec

def G (i0 : Fin n) (Λ : Lim) (L0 : Lev n) : ℕ → Lev n
  | 0 => L0
  | l + 1 => (stp i0 Λ l (G i0 Λ L0 l)).1

def tw (i0 : Fin n) (Λ : Lim) (L0 : Lev n) : LevelTower₂ n where
  Λ := Λ
  L := G i0 Λ L0
  S := fun l => (stp i0 Λ l (G i0 Λ L0 l)).2

theorem tw_up (hK : StepLemmas) (Λ : Lim) (hS : StepEx) (h2 : NextLevelIdentity) (h3 : L2c) (h5 : BaseLevelAdjacencyFormula) (hI : Ind)
    (i0 : Fin n) (L0 : Lev n) (hB : (tw i0 Λ L0).Base) (h0 : IsNextVariable L0 i0) :
    ∀ m ≤ n, (tw i0 Λ L0).Up m ∧ (0 < m → (tw i0 Λ L0).x 0 = i0) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun l hl => absurd hl (Nat.not_lt_zero l), fun h => absurd h (lt_irrefl 0)⟩
  | succ m ih =>
    intro hm
    obtain ⟨hU, hx⟩ := ih (by omega)
    have hC : ∃ x, (m = 0 → x = i0) ∧ IsNextVariable (G i0 Λ L0 m) x := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · exact ⟨i0, fun _ => rfl, h0⟩
      · obtain ⟨c, j, hj, h1, h2'⟩ := (h5 n (tw i0 Λ L0) m hK hU (hI n _ m hK hU hB)).2 hB (by omega)
        exact ⟨j, fun h => absurd h (by omega), hj, c, h1, h2'⟩
    obtain ⟨x, hx0, hc⟩ := hC
    obtain ⟨q, hq1, hq2, hq3⟩ := ex_step hK Λ hS h2 h3 _ x hc
    have hs := stp_ok_and_av_of_exists i0 Λ m _ ⟨q, fun h => hq1.trans (hx0 h), hq2, hq3⟩
    refine ⟨fun l hl => ?_, fun _ => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | rfl
      · exact hU l h
      · exact hs.2
    · rcases Nat.eq_zero_or_pos m with rfl | hp
      · exact hs.1 rfl
      · exact hx hp

theorem no_adj (hK : StepLemmas) (t : LevelTower₂ n) (hI : (t.L n).I = ∅) (i : Fin n) (c : (t.L n).B) :
    (t.L n).T (t.L n).𝓑.o c = 0 := by
  obtain ⟨hb0, -⟩ := hK
  by_contra hc
  obtain ⟨-, h2, -, -, -, h6⟩ := hb0 n (t.L n).toLv0 i
  obtain ⟨⟨w, hw, -⟩, -⟩ := h2 (t.L n).𝓑.o
  have := h6 _ c (Nat.pos_of_ne_zero hc) w
  rw [hI] at this
  simp at this
  exact hw this

theorem I_empty (t : LevelTower₂ n) (h0 : (t.L 0).I = univ)
    (h1 : (t.L n).I = (t.L 0).I \ (range n).image t.x) (hi : Set.InjOn t.x (range n)) : (t.L n).I = ∅ := by
  rw [h1, h0]
  have : (range n).image t.x = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hi]
    simp
  rw [this]; simp
end SchurFunctorLifts.LL.LatticePermutationAssembly
end
end
section
open Filter Finset Equiv
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.LatticePermutationAssembly
variable {n : ℕ} {R B : Type} [CommRing R]

def ex (k l : ℕ) (w : W k) (M0 : ℕ → ℤ) : ℕ → ℤ :=
  fun q => if h : l ≤ q ∧ q < l + k then w ⟨q - l, by omega⟩ else M0 q

theorem ex_succ (k l : ℕ) (w : W k) (j : ℤ) (M0 : ℕ → ℤ) :
    ex (k + 1) l (Fin.cons j w : W (k + 1)) M0 = Function.update (ex k (l + 1) w M0) l j := by
  funext q
  by_cases hq : q = l
  · subst hq
    simp [ex]
  · rw [Function.update_of_ne hq]
    unfold ex
    by_cases h : l + 1 ≤ q ∧ q < l + 1 + k
    · rw [dif_pos h, dif_pos (by omega)]
      have : (⟨q - l, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨q - (l + 1), by omega⟩ := by
        ext; simp; omega
      rw [this, Fin.cons_succ]
    · rw [dif_neg h, dif_neg (by omega)]

theorem dp_deep : ∀ (k l : ℕ) (M0 : ℕ → ℤ) (p : (ℕ → ℤ) → Prop), (∀ᶠ M in dp k l M0, p M) →
    ∀ᶠ w in deep k, p (ex k l w M0)
  | 0, l, M0, p, h => by
    have h0 : p M0 := h
    rw [eventually_deep_zero]
    intro w
    have : ex 0 l w M0 = M0 := by
      funext q
      unfold ex
      rw [dif_neg (by omega)]
    rwa [this]
  | k + 1, l, M0, p, h => by
    have h' := dp_deep k (l + 1) M0 (fun M' => ∀ᶠ j in atTop, p (Function.update M' l j)) (by
      have h1 : ∀ᶠ M' in dp k (l + 1) M0, ∀ᶠ y in atTop.map (fun j => Function.update M' l j), p y :=
        eventually_bind.1 h
      exact h1)
    rw [mem_deep_succ]
    filter_upwards [h'] with w hw
    filter_upwards [hw] with j hj
    rwa [ex_succ]

theorem ex_lt (M : W n) (q : ℕ) (h : q < n) : ex n 0 M 0 q = M ⟨q, h⟩ := by
  unfold ex
  rw [dif_pos (by omega)]
  simp

theorem ex_add (M : W n) (r : Fin n) : ex n 0 (M + er r) 0 = ex n 0 M 0 + dl r.val := by
  funext q
  by_cases h : q < n
  · simp only [Pi.add_apply, ex_lt _ q h, dl, er, Pi.single_apply, Fin.ext_iff]
  · have h1 : q ≠ r.val := by omega
    simp only [Pi.add_apply, dl, Pi.single_apply, if_neg h1]
    unfold ex
    rw [dif_neg (by omega), dif_neg (by omega)]
    simp

theorem wt_at (x : ℕ → Fin n) (hi : Set.InjOn x (range n)) (N : ℕ → ℤ) (q0 : ℕ) (h : q0 < n) :
    (∑ q ∈ Ico 0 (0 + n), N q • er (x q)) (x q0) = N q0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single q0]
  · simp [er]
  · intro q hq hne
    have h1 : x q0 ≠ x q := fun e => hne (hi (by simp; omega) (by simpa using (Finset.mem_Ico.1 hq).2 |>.trans_le (by omega)) e).symm
    simp [er, h1]
  · intro hc
    exact absurd (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩) hc

theorem ex_perm (x : ℕ → Fin n) (hi : Set.InjOn x (range n)) :
    ∃ s : Perm (Fin n), ∀ q : Fin n, s (x q.val) = q := by
  have inj : Function.Injective fun q : Fin n => x q.val := fun a b e =>
    Fin.ext (hi (by simp) (by simp) e)
  refine ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)).symm, fun q => ?_⟩
  exact (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)).symm_apply_apply q

theorem assemble (𝓑 : Based R B) (π : R) (φ : R →+* IntLaurentPolynomialRing n) (hn : ∀ a, HasNonnegCoeffs (φ (𝓑.b a))) (x : ℕ → Fin n)
    (hi : Set.InjOn x (range n)) (sv : (ℕ → ℤ) → B)
    (hA : ∀ᶠ M in D n 0,
      (∀ w, 𝓑.b.repr (π * 𝓑.b (sv M)) w = ∑ r ∈ range n, if w = sv (M + dl r) then 1 else 0) ∧
      (φ (𝓑.b (sv M))).coeff (∑ q ∈ Ico 0 (0 + n), M q • er (x q)) = 1 ∧
      ∀ w, (φ (𝓑.b (sv M))).coeff w ≠ 0 → (∀ q ∈ Ico 0 (0 + n), w (x q) = M q) ∨
        ∃ r ∈ Ico 0 (0 + n), (∀ q ∈ Ico 0 r, w (x q) = M q) ∧ w (x r) < M r) :
    ∃ s : Perm (Fin n), (∀ q : Fin n, s (x q.val) = q) ∧ ∃ v, 𝓑.IsLatticeLabelling π ((act s).comp φ) v := by
  obtain ⟨s, hs⟩ := ex_perm x hi
  refine ⟨s, hs, fun M => sv (ex n 0 M 0), ?_⟩
  have hD := dp_deep n 0 0 _ ((eventually_iSup.1 hA) 0)
  unfold Based.IsLatticeLabelling
  filter_upwards [hD] with M hM
  obtain ⟨h1, h2, h3⟩ := hM
  have hu : ∀ (w : W n) (q : Fin n), (pw s⁻¹ w) (x q.val) = w q := fun w q => by
    change w (s (x q.val)) = w q
    rw [hs]
  have hy : ∀ y : Fin n, ∃ q : Fin n, x q.val = y := fun y => by
    refine ⟨s y, ?_⟩
    have := hs (s y)
    exact s.injective this
  refine ⟨⟨?_, fun w hw => ?_⟩, ?_⟩
  · rw [RingHom.comp_apply, coeff_act]
    have : pw s⁻¹ M = ∑ q ∈ Ico 0 (0 + n), ex n 0 M 0 q • er (x q) := by
      funext y
      obtain ⟨q, rfl⟩ := hy y
      rw [hu, wt_at x hi _ q.val q.isLt, ex_lt _ _ q.isLt]
    rw [this]
    exact h2
  · rw [RingHom.comp_apply, coeff_act] at hw
    rcases h3 _ hw with h | ⟨r, hr, hlt, hr2⟩
    · have : w = M := by
        funext y
        have := h y.val (Finset.mem_Ico.2 ⟨Nat.zero_le _, by have := y.isLt; omega⟩)
        rw [hu w y, ex_lt _ _ y.isLt] at this
        exact this
      rw [this]
    · have rn : r < n := by have := (Finset.mem_Ico.1 hr).2; omega
      have e : (pw s⁻¹ w) (x r) = w ⟨r, rn⟩ := hu w ⟨r, rn⟩
      rw [e, ex_lt _ _ rn] at hr2
      refine le_of_lt ⟨⟨r, rn⟩, fun j hj => ?_, hr2⟩
      have := hlt j.val (Finset.mem_Ico.2 ⟨Nat.zero_le _, hj⟩)
      rw [hu w j, ex_lt _ _ j.isLt] at this
      exact this
  · apply 𝓑.b.repr.injective
    ext w
    rw [h1 w, map_sum, Finsupp.finset_sum_apply, Finset.sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    change _ = (𝓑.b.repr (𝓑.b (sv (ex n 0 (M + er r) 0)))) w
    rw [ex_add, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases e : w = sv (ex n 0 M 0 + dl r.val)
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (Ne.symm e)]
end SchurFunctorLifts.LL.LatticePermutationAssembly
end
end
section
open Filter Finset Equiv
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

theorem LatticePermutationAssembly.weightMult_one_zero {n : ℕ} (L : Lv0 n) : L.bt L.𝓑.o 0 = 1 := by
  unfold Lv0.bt
  rw [L.𝓑.bo, map_one]
  have : (1 : IntLaurentPolynomialRing n) = laurentMonomial₃ 0 := rfl
  rw [this, coeff_laurentMonomial_self]
  rfl

open LatticePermutationAssembly in
theorem build : Build := by
  intro hK _ hXI hLat _ hLim hS h2 h3 h5 hI n R B _ 𝓑 π π' φ hπ hπ' hr hs i
  obtain ⟨Λ⟩ := hLim
  let L0 := BaseLevel₃ 𝓑 φ hπ hπ' hr hs
  let t := tw i Λ L0
  have hB : t.Base := ⟨rfl, fun _ _ => rfl, base_norm 𝓑 φ hπ hπ' hr hs⟩
  have h0 : IsNextVariable L0 i := ⟨mem_univ _, base_y 𝓑 φ hπ hπ' hr hs i⟩
  have hU := tw_up hK Λ hS h2 h3 h5 hI i L0 hB h0 n le_rfl
  have hH := hI n t n hK hU.1 hB
  obtain ⟨hI1, -, hinj⟩ := hXI n t n hK hU.1
  have hE := I_empty t hB.1 (hI1 n le_rfl) hinj
  have hC := (h5 n t n hK hU.1 hH).1 (fun c => no_adj hK t hE i c)
  have hL := hLat n t n hK hU.1 (fun l => (t.L l).𝓑.o) n 0 (by omega)
  let sv : (ℕ → ℤ) → B := fun M => t.s n 0 M
  have hA : ∀ᶠ M in D n 0,
      (∀ w, 𝓑.b.repr (π * 𝓑.b (sv M)) w = ∑ r ∈ range n, if w = sv (M + dl r) then 1 else 0) ∧
      (φ (𝓑.b (sv M))).coeff (∑ q ∈ Ico 0 (0 + n), M q • er (t.x q)) = 1 ∧
      ∀ w, (φ (𝓑.b (sv M))).coeff w ≠ 0 → (∀ q ∈ Ico 0 (0 + n), w (t.x q) = M q) ∨
        ∃ r ∈ Ico 0 (0 + n), (∀ q ∈ Ico 0 r, w (t.x q) = M q) ∧ w (t.x r) < M r := by
    filter_upwards [hC, hL] with M a b
    refine ⟨fun w => ?_, ?_, fun w hw => ?_⟩
    · have a' : (B0 𝓑 π π' φ hπ' hs).T (sv M) w = ∑ r ∈ range n, if w = sv (M + dl r) then 1 else 0 := a w
      rw [← T_z 𝓑 φ hπ hπ' hr hs (sv M) w, a']
      push_cast
      rfl
    · have b2 : (B0 𝓑 π π' φ hπ' hs).bt (sv M) (∑ q ∈ Ico 0 (0 + n), M q • er (t.x q)) = 1 := by
        have := b.2.1 0 (fun _ _ => rfl)
        rw [add_zero] at this
        exact this.trans (weightMult_one_zero _)
      rw [← bt_B0_cast_eq_coeff 𝓑 φ hπ' hs, b2]
      rfl
    · have hbt : (B0 𝓑 π π' φ hπ' hs).bt (sv M) w ≠ 0 := fun h => hw (by
        rw [← bt_B0_cast_eq_coeff 𝓑 φ hπ' hs, h]; rfl)
      exact b.2.2 w hbt
  obtain ⟨s, hs1, v, hv⟩ := assemble 𝓑 π φ (fun a => (hs.1 a).1) t.x hinj sv hA
  refine ⟨s, ?_, v, hv⟩
  have hn : 0 < n := Fin.pos i
  have h1 := hs1 ⟨0, hn⟩
  have h2' : t.x 0 = i := hU.2 hn
  change s (t.x 0) = _ at h1
  rw [h2'] at h1
  rw [h1]

theorem ltOf (h1 : StepLemmas) (h2 : DpL) (h3 : TowerVariableSets) (h4 : Lat) (h5 : GrownLatticeAdjacent) (h6 : LimEx) (h7 : StepEx) (h8 : NextLevelIdentity)
    (h9 : L2c) (h10 : BaseLevelAdjacencyFormula) (h11 : Ind) : SchurFunctorLifts.LatticeTheorem :=
  build h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeInductionHypothesis
variable {n : ℕ}

theorem hyp_of (hK : StepLemmas) (t : LevelTower₂ n) {m l : ℕ} (hU : t.Up m) (hl : l < m) :
    Hyp t.Λ (t.L l) (t.L (l + 1)) (t.S l) :=
  ⟨hK.1, hK.2.1, hK.2.2.2.1, (hU l hl).1, (hU l hl).2⟩

theorem adjacency_rep_of_adjacency_class {Λ : Lim} {L L' : Lev n} {S : PreLevelTowerStep L.toLv0 L'.toLv0} (hH : Hyp Λ L L' S) (hS : Star)
    (h3 : L3) (h4 : StepL4) (a' : L'.B) (hc : L'.Cov a') (ι : Finset ℕ) (u : ℕ → L'.B)
    (hI : ∀ c, L'.T a' c = ∑ r ∈ ι, if c = u r then 1 else 0) :
    ∀ᶠ j in atTop, 1 ≤ L.T (S.rep a' j) (S.rep a' (j + 1)) → ∀ w, L.T (S.rep a' j) w =
      (if w = S.rep a' (j + 1) then 1 else 0) + ∑ r ∈ ι, if w = S.rep (u r) j then 1 else 0 := by
  have e4 := h4 n Λ L L' S hH hS h3 a' hc
  obtain ⟨b0, b1, der, ok, -⟩ := hH
  have eR := ok.repl a'
  have eR1 : ∀ᶠ j : ℤ in atTop, L.h S.x (S.rep a' (j + 1)) = j + 1 :=
    (tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_id).eventually (eR.mono fun _ h => h.1)
  have eU : ∀ᶠ j in atTop, ∀ r ∈ ι, L.h S.x (S.rep (u r) j) = j :=
    (Finset.eventually_all ι).2 fun r _ => (ok.repl (u r)).mono fun _ h => h.1
  have eD : ∀ᶠ j in atTop, ∀ r ∈ ι, L'.T a' (u r) = L.T (S.rep a' j) (S.rep (u r) j) :=
    (Finset.eventually_all ι).2 fun r _ => (der n _ _ S ok).1 a' (u r)
  have eI : ∀ᶠ j in atTop, ∀ r ∈ ι, ∀ r' ∈ ι, u r ≠ u r' → S.rep (u r) j ≠ S.rep (u r') j :=
    (Finset.eventually_all ι).2 fun r _ => (Finset.eventually_all ι).2 fun r' _ => by
      by_cases e : u r = u r'
      · exact Eventually.of_forall fun _ h => absurd e h
      · exact ((der n _ _ S ok).2.2.1 _ _ e).mono fun _ h _ => h
  have hb : L.bt S.y (er S.x) ≠ 0 := (LevelAdjacencyFiniteness.weightMult_ne_zero_iff _ _ _).2 ok.yx
  obtain ⟨-, -, -, hTop, hEq, -⟩ := b1 n L S.x S.y ok.xI ok.one_le_T_unit hb
  filter_upwards [e4, eR, eR1, eU, eD, eI] with j h4j hR hR1 hU hD hI' hadj w
  obtain ⟨-, hlev, -⟩ := h4j
  obtain ⟨hRh, -, hRN⟩ := hR
  have hTN : ∀ w, L.h S.x w = j + 1 → L.T (S.rep a' j) w ≤ if w = S.rep a' (j + 1) then 1 else 0 := by
    intro w hw
    have h1 := L.ha (S.rep a' j) w
    rw [hEq _ _ (by rw [hRh, hw])] at h1
    rw [← hRN w hw]
    exact_mod_cast h1
  by_cases hw : L.h S.x w = j
  · have h1 : w ≠ S.rep a' (j + 1) := fun e => by rw [e, hR1] at hw; omega
    rw [if_neg h1, zero_add]
    by_cases hT : 0 < L.T (S.rep a' j) w
    · obtain ⟨c, rfl, -, hcT⟩ := hlev w hw hT
      have hc0 : L'.T a' c ≠ 0 := by omega
      rw [hI c] at hc0
      obtain ⟨r0, hr0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
      have hcr : c = u r0 := by
        by_contra e
        exact hne (if_neg e)
      rw [← hcT, hI c]
      refine Finset.sum_congr rfl fun r hr => ?_
      by_cases e : c = u r
      · rw [if_pos e, if_pos (by rw [e])]
      · rw [if_neg e, if_neg]
        rw [hcr] at e ⊢
        exact hI' r0 hr0 r hr e
    · have hT0 : L.T (S.rep a' j) w = 0 := by omega
      rw [hT0]
      refine (Finset.sum_eq_zero fun r hr => if_neg fun e => ?_).symm
      have h2 := hD r hr
      rw [← e, hT0, hI (u r)] at h2
      have h3' := (Finset.sum_eq_zero_iff.1 h2) r hr
      simp at h3'
  · have hz : (∑ r ∈ ι, if w = S.rep (u r) j then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => if_neg fun e => hw (by rw [e, hU r hr])
    rw [hz, add_zero]
    by_cases e : w = S.rep a' (j + 1)
    · rw [if_pos e]
      have h1 := hTN w (by rw [e, hR1])
      rw [if_pos e] at h1
      rw [e] at h1 ⊢
      omega
    · rw [if_neg e]
      by_contra hT
      have hT' : 0 < L.T (S.rep a' j) w := Nat.pos_of_ne_zero hT
      have h5 := (b0 n L.toLv0 S.x).2.2.2.2.1 _ _ hT'
      rw [hRh] at h5
      rcases eq_or_lt_of_le (show j + 1 ≤ L.h S.x w by omega) with h6 | h6
      · have h1 := hTN w h6.symm
        rw [if_neg e] at h1
        omega
      · have h1 := L.ha (S.rep a' j) w
        rw [hTop _ _ (by rw [hRh]; omega)] at h1
        have : L.T (S.rep a' j) w = 0 := by exact_mod_cast le_antisymm h1 bot_le
        omega

theorem latticePoint_congr_Ico (t : LevelTower₂ n) (c : ∀ l, (t.L l).B) : ∀ (k l : ℕ) (M M' : ℕ → ℤ),
    (∀ q ∈ Ico l (l + k), M q = M' q) → t.sg c k l M = t.sg c k l M'
  | 0, _, _, _, _ => rfl
  | k + 1, l, M, M', h => by
    have h1 := latticePoint_congr_Ico t c k (l + 1) M M' fun q hq => h q (by
      rw [Finset.mem_Ico] at hq ⊢
      omega)
    have h2 := h l (by rw [Finset.mem_Ico]; omega)
    show (t.S l).rep (t.sg c k (l + 1) M) (M l) = (t.S l).rep (t.sg c k (l + 1) M') (M' l)
    rw [h1, h2]

theorem s_congr (t : LevelTower₂ n) (k l : ℕ) (M M' : ℕ → ℤ) (h : ∀ q ∈ Ico l (l + k), M q = M' q) :
    t.s k l M = t.s k l M' := latticePoint_congr_Ico t _ k l M M' h

theorem s_succ (t : LevelTower₂ n) (k l : ℕ) (M : ℕ → ℤ) :
    t.s (k + 1) l M = (t.S l).rep (t.s k (l + 1) M) (M l) := rfl

theorem eventually_adjacency_eq_sum_shift (hK : StepLemmas) (hD : DpL) (t : LevelTower₂ n) (m : ℕ) (hU : t.Up m) (hH : t.H m)
    (hz : ∀ c, (t.L m).T (t.L m).𝓑.o c = 0) : ∀ (k l : ℕ), l + k = m → ∀ᶠ M in D k l, ∀ w,
      (t.L l).T (t.s k l M) w = ∑ r ∈ Ico l (l + k), if w = t.s k l (M + dl r) then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro l hl
    obtain rfl : l = m := by omega
    refine Eventually.of_forall fun M w => ?_
    show (t.L l).T (t.L l).𝓑.o w = _
    rw [hz]
    simp
  | succ k ih =>
    intro l hl
    have hlm : l < m := by omega
    have hk : m - (l + 1) = k := by omega
    have hk0 : m - l = k + 1 := by omega
    have e1 := ih (l + 1) (by omega)
    have e2 := hH (l + 1) (by omega)
    rw [hk] at e2
    have e3 := hH l (by omega)
    rw [hk0] at e3
    have e3' := (hD.2.2.2.2.1 k l _).1 e3
    refine (hD.2.2.2.2.1 k l _).2 ?_
    filter_upwards [e1, e2, e3'] with M h1 h2 h3
    have st := adjacency_rep_of_adjacency_class (hyp_of hK t hU hlm) hK.2.2.2.2.1 hK.2.2.2.2.2.1 hK.2.2.2.2.2.2.1
      (t.s k (l + 1) M) h2.2 (Ico (l + 1) (l + 1 + k)) (fun r => t.s k (l + 1) (M + dl r)) h1
    filter_upwards [st, h3] with j hj hP w
    have hcoord : ∀ r : ℕ, r ≠ l → ∀ q ∈ Ico (l + 1) (l + 1 + k),
        (Function.update M l j + dl r) q = (M + dl r) q := by
      intro r _ q hq
      rw [Finset.mem_Ico] at hq
      simp only [Pi.add_apply]
      rw [Function.update_of_ne (by omega)]
    have eq0 : t.s (k + 1) l (Function.update M l j) = (t.S l).rep (t.s k (l + 1) M) j := by
      rw [s_succ, Function.update_self, s_congr t k (l + 1) _ M]
      intro q hq
      rw [Finset.mem_Ico] at hq
      rw [Function.update_of_ne (by omega)]
    have eq1 : t.s (k + 1) l (Function.update M l j + dl l) = (t.S l).rep (t.s k (l + 1) M) (j + 1) := by
      rw [s_succ, s_congr t k (l + 1) _ M]
      · simp [dl]
      · intro q hq
        rw [Finset.mem_Ico] at hq
        have : q ≠ l := by omega
        simp [dl, this]
    have eq2 : ∀ r ∈ Ico (l + 1) (l + 1 + k), t.s (k + 1) l (Function.update M l j + dl r) =
        (t.S l).rep (t.s k (l + 1) (M + dl r)) j := by
      intro r hr
      have hrl : r ≠ l := by
        rw [Finset.mem_Ico] at hr
        omega
      rw [s_succ, s_congr t k (l + 1) _ (M + dl r) (hcoord r hrl)]
      simp [dl, hrl.symm]
    have hadj := hP.1 l (by rw [Finset.mem_Ico]; omega)
    rw [eq0, eq1] at hadj
    have hs := Finset.sum_eq_sum_Ico_succ_bot (show l < l + (k + 1) by omega)
      (fun r => if w = t.s (k + 1) l (Function.update M l j + dl r) then (1 : ℕ) else 0)
    beta_reduce at hs
    rw [eq0, hj hadj w, hs, eq1, show l + (k + 1) = l + 1 + k by omega]
    congr 1
    exact Finset.sum_congr rfl fun r hr => by rw [eq2 r hr]

end LatticeInductionHypothesis
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace LatticeInductionHypothesis
variable {n : ℕ}

theorem weightMult_one_eq_ite (L : Lv0 n) (d : W n) : L.bt L.𝓑.o d = if d = 0 then 1 else 0 := by
  unfold Lv0.bt
  rw [L.𝓑.bo, map_one, ← laurentMonomial_zero₄, coeff_laurentMonomial]
  by_cases h : d = 0
  · simp [h]
  · simp [h, Ne.symm h]

theorem exists_weightMult_unitVector_ne_zero_of_adjacent (L : Lev n) (c : L.B) (h : 1 ≤ L.T L.𝓑.o c) : ∃ j ∈ L.I, L.bt c (er j) ≠ 0 := by
  obtain ⟨d, hd⟩ := LevelAdjacencyFiniteness.exists_weightMult_ne_zero L.toLv0 c
  have h1 : (1 : ℝ≥0∞) ≤ L.Tb L.𝓑.o c :=
    le_trans (by exact_mod_cast h) (L.ha L.𝓑.o c)
  have h2 : (1 : ℝ≥0∞) ≤ (L.bt c d : ℝ≥0∞) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  have h3 : L.Tb L.𝓑.o c * (L.bt c d : ℝ≥0∞) ≤ (L.eb L.𝓑.o d : ℝ≥0∞) :=
    le_trans (ENNReal.le_tsum (f := fun c => L.Tb L.𝓑.o c * (L.bt c d : ℝ≥0∞)) c) (L.hb L.𝓑.o d)
  have h4 : (1 : ℝ≥0∞) ≤ (L.eb L.𝓑.o d : ℝ≥0∞) :=
    le_trans (by simpa using mul_le_mul' h1 h2) h3
  have h5 : L.eb L.𝓑.o d ≠ 0 := by
    have : 1 ≤ L.eb L.𝓑.o d := by exact_mod_cast h4
    omega
  unfold Lv0.eb at h5
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
  rw [weightMult_one_eq_ite] at hne
  have hdi : d = er i := by
    by_contra e
    exact hne (if_neg fun e' => e (sub_eq_zero.1 e'))
  exact ⟨i, hi, hdi ▸ hd⟩

theorem extra (L : Lv0 n) (v : L.B) (u : W n) (j : Fin n) (hj : j ∈ L.I) (hb : L.bt v u ≠ 0) :
    ∃ a, 1 ≤ L.T a v ∧ L.bt a (u - er j) ≠ 0 := by
  have h1 : (L.β (L.p * L.𝓑.b v)).coeff (u - er j) ≠ 0 := by
    rw [LevelAdjacencyFiniteness.beta_p_mul]
    have h2 := Finset.single_le_sum (f := fun i => (L.β (L.𝓑.b v)).coeff (u - er j + er i))
      (fun i _ => (L.βn v).1 _) hj
    have h3 : 0 < (L.β (L.𝓑.b v)).coeff u :=
      lt_of_le_of_ne ((L.βn v).1 u) (Ne.symm ((LevelAdjacencyFiniteness.weightMult_ne_zero_iff L v u).1 hb))
    simp only [sub_add_cancel] at h2
    omega
  rw [LevelAdjacencyFiniteness.expand] at h1
  obtain ⟨a, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨a, ?_, (LevelAdjacencyFiniteness.weightMult_ne_zero_iff L a _).2 (right_ne_zero_of_mul hne)⟩
  have h4 := LevelAdjacencyFiniteness.T_cast L a v
  have h5 := left_ne_zero_of_mul hne
  omega

def F (t : LevelTower₂ n) (m : ℕ) (M : ℕ → ℤ) : Prop :=
  (t.L 0).bt (t.s m 0 M) (t.wt m 0 M) ≠ 0 ∧ ∀ w, (t.L 0).bt (t.s m 0 M) w ≠ 0 →
    (∀ q < m, w (t.x q) = M q) ∨ ∃ r < m, (∀ q < r, w (t.x q) = M q) ∧ w (t.x r) < M r

theorem F_ev (hK : StepLemmas) (hL : Lat) (t : LevelTower₂ n) (m : ℕ) (hU : t.Up m) : ∀ᶠ M in D m 0, F t m M := by
  filter_upwards [hL n t m hK hU (fun l => (t.L l).𝓑.o) m 0 (by omega)] with M h
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨?_, fun w hw => ?_⟩
  · have h4 := h2 0 (fun _ _ => rfl)
    rw [add_zero] at h4
    have h5 : (t.L 0).bt (t.s m 0 M) (t.wt m 0 M) = 1 := by
      refine h4.trans ?_
      rw [weightMult_one_eq_ite]
      simp
    rw [h5]
    exact one_ne_zero
  · rcases h3 w hw with h | ⟨r, hr, h4, h5⟩
    · exact Or.inl fun q hq => h q (by rw [Finset.mem_Ico]; omega)
    · rw [Finset.mem_Ico] at hr
      exact Or.inr ⟨r, by omega, fun q hq => h4 q (by rw [Finset.mem_Ico]; omega), h5⟩

theorem wt_x (t : LevelTower₂ n) (m : ℕ) (M : ℕ → ℤ) (hi : Set.InjOn t.x (range m)) (q : ℕ) (hq : q < m) :
    t.wt m 0 M (t.x q) = M q := by
  unfold LevelTower₂.wt
  rw [Finset.sum_apply, Finset.sum_eq_single q]
  · simp [er]
  · intro b hb hbq
    rw [Finset.mem_Ico] at hb
    have : t.x q ≠ t.x b := fun e => hbq
      (hi (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
        (Finset.mem_coe.2 (Finset.mem_range.2 hq)) e.symm)
    simp [er, this]
  · intro h
    exact absurd (Finset.mem_Ico.2 (by omega)) h

theorem F_lex (t : LevelTower₂ n) (m : ℕ) (hi : Set.InjOn t.x (range m)) {A B : ℕ → ℤ} (hA : F t m A)
    (hB : F t m B) (e : t.s m 0 A = t.s m 0 B) :
    (∀ q < m, A q = B q) ∨ ∃ r < m, (∀ q < r, A q = B q) ∧ A r < B r := by
  rcases hB.2 _ (e ▸ hA.1) with h | ⟨r, hr, h1, h2⟩
  · exact Or.inl fun q hq => by rw [← h q hq, wt_x t m A hi q hq]
  · refine Or.inr ⟨r, hr, fun q hq => ?_, ?_⟩
    · rw [← h1 q hq, wt_x t m A hi q (by omega)]
    · rw [wt_x t m A hi r hr] at h2
      exact h2

theorem F_inj (t : LevelTower₂ n) (m : ℕ) (hi : Set.InjOn t.x (range m)) {M M' : ℕ → ℤ} (h : F t m M)
    (h' : F t m M') (e : t.s m 0 M = t.s m 0 M') : ∀ q < m, M q = M' q := by
  rcases F_lex t m hi h h' e with a | ⟨r, hr, a1, a2⟩
  · exact a
  rcases F_lex t m hi h' h e.symm with c | ⟨r', hr', b1, b2⟩
  · exact fun q hq => (c q hq).symm
  exfalso
  rcases lt_trichotomy r r' with h1 | h1 | h1
  · have := b1 r h1
    omega
  · subst h1
    omega
  · have := a1 r' h1
    omega

theorem kroneckerDelta_self (r : ℕ) : dl r r = 1 := by simp [dl]

theorem kroneckerDelta_of_ne {r q : ℕ} (h : q ≠ r) : dl r q = 0 := by simp [dl, h]

theorem kroneckerDelta_nonneg (r q : ℕ) : 0 ≤ dl r q := by
  by_cases h : q = r
  · rw [h, kroneckerDelta_self]
    omega
  · rw [kroneckerDelta_of_ne h]

theorem exists_adjacent_weightMult_unitVector_ne_zero (hK : StepLemmas) (hD : DpL) (hL : Lat) (hX : TowerVariableSets) (t : LevelTower₂ n) (m : ℕ) (hU : t.Up m)
    (hH : t.H m) (hB : t.Base) (hmn : m < n) :
    ∃ c, ∃ j ∈ (t.L m).I, 1 ≤ (t.L m).T (t.L m).𝓑.o c ∧ (t.L m).bt c (er j) ≠ 0 := by
  by_contra hno
  have hz : ∀ c, (t.L m).T (t.L m).𝓑.o c = 0 := by
    intro c
    by_contra hc
    have h1 := Nat.one_le_iff_ne_zero.2 hc
    obtain ⟨j, hj, hb⟩ := exists_weightMult_unitVector_ne_zero_of_adjacent (t.L m) c h1
    exact hno ⟨c, j, hj, h1, hb⟩
  obtain ⟨-, -, hi⟩ := hX n t m hK hU
  obtain ⟨j, hj⟩ : ∃ j, ∀ q < m, t.x q ≠ j := by
    have h1 : ((range m).image t.x).card < (univ : Finset (Fin n)).card := by
      have := Finset.card_image_le (s := range m) (f := t.x)
      rw [Finset.card_range] at this
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    exact ⟨j, fun q hq e => hj (Finset.mem_image.2 ⟨q, Finset.mem_range.2 hq, e⟩)⟩
  have mem : ∀ r ∈ range m, r ∈ Ico 0 (0 + m) := fun r hr => by
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Ico]
    omega
  have sup : ∀ r ∈ range m, ∀ q, (-dl r) q ≠ 0 → q ∈ Ico 0 (0 + m) := fun r hr q hq => by
    have : q = r := by
      by_contra e
      exact hq (by simp [kroneckerDelta_of_ne e])
    exact this ▸ mem r hr
  have eA := eventually_adjacency_eq_sum_shift hK hD t m hU hH hz m 0 (by omega)
  have eF := F_ev hK hL t m hU
  have eP : ∀ᶠ M in D m 0, t.P m 0 M := hH 0 (by omega)
  have eFp : ∀ᶠ M in D m 0, ∀ r ∈ range m, F t m (M + dl r) :=
    (Finset.eventually_all _).2 fun r hr => hD.2.1 m 0 _ eF r (mem r hr)
  have eFm : ∀ᶠ M in D m 0, ∀ r ∈ range m, F t m (M + -dl r) :=
    (Finset.eventually_all _).2 fun r hr => hD.2.2.1 m 0 _ eF (-dl r) (sup r hr)
  have ePm : ∀ᶠ M in D m 0, ∀ r ∈ range m, t.P m 0 (M + -dl r) :=
    (Finset.eventually_all _).2 fun r hr => hD.2.2.1 m 0 _ eP (-dl r) (sup r hr)
  haveI := hD.1 m 0
  obtain ⟨M, hA, hF, hFp, hFm, hPm⟩ := (eA.and (eF.and (eFp.and (eFm.and ePm)))).exists
  have hA' : ∀ w, (t.L 0).T (t.s m 0 M) w =
      ∑ r ∈ range m, if w = t.s m 0 (M + dl r) then 1 else 0 := by
    intro w
    rw [hA w, zero_add, ← Finset.range_eq_Ico]
  obtain ⟨a, ha, hab⟩ := extra (t.L 0).toLv0 (t.s m 0 M) (t.wt m 0 M) j
    (by rw [hB.1]; exact Finset.mem_univ _) hF.1
  have hw : ∀ q < m, (t.wt m 0 M - er j) (t.x q) = M q := by
    intro q hq
    have : (er j : W n) (t.x q) = 0 := by simp [er, hj q hq]
    rw [Pi.sub_apply, this, sub_zero, wt_x t m M hi q hq]
  have hu : Set.InjOn (fun r => t.s m 0 (M + dl r)) (range m) := by
    intro r hr r' hr' e
    by_contra ne
    have h1 := F_inj t m hi (hFp r hr) (hFp r' hr') e r (Finset.mem_range.1 hr)
    simp only [Pi.add_apply, kroneckerDelta_self, kroneckerDelta_of_ne ne] at h1
    omega
  have hv : Set.InjOn (fun r => t.s m 0 (M + -dl r)) (range m) := by
    intro r hr r' hr' e
    by_contra ne
    have h1 := F_inj t m hi (hFm r hr) (hFm r' hr') e r (Finset.mem_range.1 hr)
    simp only [Pi.add_apply, Pi.neg_apply, kroneckerDelta_self, kroneckerDelta_of_ne ne] at h1
    omega
  have hnot : a ∉ (range m).image fun r => t.s m 0 (M + -dl r) := by
    intro h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
    have hr' := Finset.mem_range.1 hr
    rcases (hFm r hr).2 _ hab with h1 | ⟨r', hr2, -, h2⟩
    · have h2 := h1 r hr'
      rw [hw r hr'] at h2
      simp only [Pi.add_apply, Pi.neg_apply, kroneckerDelta_self] at h2
      omega
    · rw [hw r' hr2] at h2
      simp only [Pi.add_apply, Pi.neg_apply] at h2
      have := kroneckerDelta_nonneg r r'
      omega
  have hrow : ∑' c, ((t.L 0).T (t.s m 0 M) c : ℝ≥0∞) ^ 2 = m := by
    rw [tsum_eq_sum (s := (range m).image fun r => t.s m 0 (M + dl r))]
    · have h1 : ∀ c ∈ (range m).image (fun r => t.s m 0 (M + dl r)),
          ((t.L 0).T (t.s m 0 M) c : ℝ≥0∞) ^ 2 = 1 := by
        intro c hc
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
        have h2 : (t.L 0).T (t.s m 0 M) (t.s m 0 (M + dl r)) = 1 := by
          rw [hA', Finset.sum_eq_single_of_mem r hr, if_pos rfl]
          intro r' hr' hne
          exact if_neg fun e => hne (hu hr' hr e.symm)
        rw [h2]
        simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_image_of_injOn hu,
        Finset.card_range]
      simp
    · intro c hc
      have h2 : (t.L 0).T (t.s m 0 M) c = 0 := by
        rw [hA']
        exact Finset.sum_eq_zero fun r hr => if_neg fun e =>
          hc (Finset.mem_image.2 ⟨r, hr, e.symm⟩)
      rw [h2]
      simp
  have hcol : ((m + 1 : ℕ) : ℝ≥0∞) ≤ ∑' c, ((t.L 0).T c (t.s m 0 M) : ℝ≥0∞) ^ 2 := by
    have hge : ∀ c ∈ insert a ((range m).image fun r => t.s m 0 (M + -dl r)),
        (1 : ℝ≥0∞) ≤ ((t.L 0).T c (t.s m 0 M) : ℝ≥0∞) ^ 2 := by
      intro c hc
      have h1 : 1 ≤ (t.L 0).T c (t.s m 0 M) := by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact ha
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hc
          have h2 := (hPm r hr).1 r (mem r hr)
          rwa [show M + -dl r + dl r = M by simp] at h2
      have h3 : 1 ≤ (t.L 0).T c (t.s m 0 M) ^ 2 := Nat.one_le_pow _ _ h1
      exact_mod_cast h3
    refine le_trans ?_ (ENNReal.sum_le_tsum (insert a ((range m).image fun r => t.s m 0 (M + -dl r))))
    refine le_trans ?_ (Finset.sum_le_sum hge)
    rw [Finset.sum_const, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hv,
      Finset.card_range]
    simp
  rw [← hB.2.2, hrow] at hcol
  have : m + 1 ≤ m := by exact_mod_cast hcol
  omega

end LatticeInductionHypothesis
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
noncomputable section
namespace SchurFunctorLifts.LL

theorem baseLevelAdjacencyFormula_of_towerVariableSets (h : DpL) (h' : Lat) (h2 : TowerVariableSets) : BaseLevelAdjacencyFormula := fun n t m hK hU hH =>
  ⟨fun hz => by
    filter_upwards [LatticeInductionHypothesis.eventually_adjacency_eq_sum_shift hK h t m hU hH hz m 0 (by omega)] with M hM w
    rw [hM w, zero_add, ← Finset.range_eq_Ico],
   fun hB hmn => LatticeInductionHypothesis.exists_adjacent_weightMult_unitVector_ne_zero hK h h' h2 t m hU hH hB hmn⟩

end SchurFunctorLifts.LL
end
end
