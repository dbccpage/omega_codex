import Gln.AutomorphicForms.GeneralLinear.RankinSelbergDefinitions.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def tR (a b : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := a.bind fun x => b.map (x + ·)
def pR (a : Multiset (ℤ × ℂ)) : Multiset ℂ := a.map fun x => (x.1 : ℂ) / 2 + x.2
def lR (a : Multiset (ℤ × ℂ)) : Multiset ℂ := a.map fun x => ((|x.1| : ℤ) : ℂ) / 2 + x.2
def rg (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun p => (Gammaℂ (s + p))⁻¹).prod
def tF (a b : Multiset (ℕ × ℂ)) : Multiset (ℕ × ℂ) := a.bind fun x => b.bind fun y =>
  (Multiset.range (min x.1 y.1 + 1)).map fun i => (x.1 + y.1 - 2 * i, x.2 * y.2)
def seg (r : ℝ) (x : ℕ × ℂ) : List ℂ := (List.range (x.1 + 1)).map fun i : ℕ => x.2 * (r : ℂ) ^ ((x.1 : ℤ) - 2 * i)
def pF (r : ℝ) (a : Multiset (ℕ × ℂ)) : Multiset ℂ := a.bind fun x => (seg r x : Multiset ℂ)
def lF (r : ℝ) (a : Multiset (ℕ × ℂ)) : Multiset ℂ := a.map fun x => x.2 / (r : ℂ) ^ x.1
def sc (a : Multiset (ℕ × ℂ)) (c : ℂ) : Multiset (ℕ × ℂ) := a.map fun x => (x.1, x.2 * c)
def IsEntireFiniteOrderInStrips (E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ ∀ A : ℝ, ∃ C ρ : ℝ, ∀ s : ℂ, |s.re| ≤ A → ‖E s‖ ≤ C * Real.exp ((1 + ‖s‖) ^ ρ)

section
variable {R : Type} [CommRing R] {K : Type} [NormedField K] {n : ℕ}
def wl (n : ℕ) : GL (Fin n) R := ⟨(1 : Matrix _ _ R).submatrix Fin.revPerm (Equiv.refl _), (1 : Matrix _ _ R).submatrix (Equiv.refl _) Fin.revPerm,
  by rw [submatrix_mul_equiv]; simp, by rw [submatrix_mul_equiv]; simp⟩
def Ind (χ : ℕ → Kˣ → ℂ) (f : GL (Fin n) K → ℂ) : Prop := ∀ y t g, Uni y →
  f (y * dg t * g) = (∏ i : Fin n, χ i (t i) * ((‖(t i : K)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) * f g
def IsWhittakerCoefficient (ψ : K → ℂ) (V : Set (GL (Fin n) K → ℂ)) (c : ((GL (Fin n) K → ℂ) →ₗ[ℂ] ℂ) → Prop) (W : GL (Fin n) K → ℂ) : Prop :=
  ∃ l : (GL (Fin n) K → ℂ) →ₗ[ℂ] ℂ, c l ∧ (∀ f ∈ V, ∀ y, Uni y → l (fun x => f (x * y)) = ψ (sup 0 y) * l f) ∧
    ∃ f ∈ V, ∀ g, W g = l fun x => f (x * g)
def IsBoundedByDerivativesOnOrthogonal (V : Set (GL (Fin n) ℝ → ℂ)) (l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ) : Prop := ∃ (N : ℕ) (C : ℝ), ∀ f ∈ V, ∀ B : ℝ,
  (∀ w : List (Fin n × Fin n), w.length ≤ N → ∀ x, transposeInverse₃ x = x → ‖w.foldr (fun p h => elementaryLieDerivative (MonoidHom.id _) p.1 p.2 h) f x‖ ≤ B) →
    ‖l f‖ ≤ C * B
def chR (L : List (ℤ × ℂ)) (i : ℕ) (t : ℝˣ) : ℂ :=
  let c := (L.flatMap fun x => [(x.1.natAbs + 1, x.2 - (x.1.natAbs : ℂ) / 2), (0, x.2 + (x.1.natAbs : ℂ) / 2)]).getD i 0
  ((SignType.sign t.val : ℝ) : ℂ) ^ c.1 * exp (c.2 * Real.log |t.val|)
def WhR (a : Multiset (ℤ × ℂ)) (W : GL (Fin n) ℝ → ℂ) : Prop := ∃ L : List (ℤ × ℂ), ↑L = a ∧
  L.Pairwise (fun x y => y.2.re ≤ x.2.re) ∧ IsWhittakerCoefficient (fun x : ℝ => exp (2 * Real.pi * I * x)) {f | Ind (chR L) f ∧ SmoothAt (MonoidHom.id _) f}
    (IsBoundedByDerivativesOnOrthogonal {f | Ind (chR L) f ∧ SmoothAt (MonoidHom.id _) f}) W
end

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
def chF (v : Pl k) (L : List (ℕ × ℂ)) (i : ℕ) (t : (v.adicCompletion k)ˣ) : ℂ :=
  (L.flatMap (seg √(q v))).getD i 1 ^ ((-Real.log ‖t.val‖ / Real.log (q v) : ℝ) : ℂ)
def WhF (v : Pl k) (a : Multiset (ℕ × ℂ)) (W : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := ∃ L : List (ℕ × ℂ), ↑L = a ∧
  L.Pairwise (fun x y => ‖x.2‖ ≤ ‖y.2‖) ∧
    IsWhittakerCoefficient (fun x => psi (ev v x)) {f | Ind (chF v L) f ∧ IsOpen {x | ∀ g, f (g * x) = f g}} (fun _ => True) W

variable (k) in
structure LocalParameterData where
  R : (k →+* ℂ) → Multiset (ℤ × ℂ)
  F : Pl k → Multiset (ℕ × ℂ)
def LocalParameterData.sup (X : LocalParameterData k) (v : Pl k) : Multiset ℂ := pF √(q v) (X.F v)
def LocalParameterData.IsAdmissibleParameterData (X : LocalParameterData k) (T : Finset (Pl k)) (n : ℕ) : Prop :=
  (∀ τ, 2 * (X.R τ).card = n ∧ (X.R τ).map (fun x => (-x.1, x.2)) = X.R τ) ∧
  (∀ v ∉ T, (X.sup v).card = n ∧ ∀ x ∈ X.F v, (q v)⁻¹ ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ q v) ∧ ∀ᶠ v in cofinite, ∀ x ∈ X.F v, x.1 = 0
def gr [IsTotallyReal k] (τ : k →+* ℂ) : G k n →* GL (Fin n) ℝ := GeneralLinearGroup.map
  ((Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp ((RingHom.fst _ _).comp pinf))
def IsWhittakerProduct [IsTotallyReal k] (T : Finset (Pl k)) (X : LocalParameterData k) (W : G k n → ℂ) : Prop :=
  ∃ (a : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (b : ∀ v : Pl k, GL (Fin n) (v.adicCompletion k) → ℂ), (∀ τ, WhR (X.R τ) (a τ)) ∧
    (∀ v ∉ T, WhF v (X.F v) (b v)) ∧ (∀ᶠ v in cofinite, b v 1 = 1 ∧ ∀ x ∈ KO v n, ∀ g, b v (g * x) = b v g) ∧
    ∀ g, W g = (∏ τ, a τ (gr τ g)) * ∏ᶠ v : {v // v ∉ T}, b v (gv v.1 g)
def IsTrivialOffPlaces (T : Finset (Pl k)) (y : G k n) : Prop := glInfiniteComponent y = 1 ∧ IsTrivialOff T y
structure IsWhittakerTypeWeight (T : Finset (Pl k)) (c : k) (a : G k m → ℂ) : Prop where
  dep : ∀ g h, (∀ v ∈ T, gv v g = gv v h) → a g = a h
  eqv : ∀ y g, Uni y → IsTrivialOffPlaces T y → a (y * g) = psi (algebraMap k _ c * sup 0 y) * a g
  lev : ∃ M, IsModulus₂ T M ∧ Lev T M a
  cpt : ∃ C : Set (G k m), IsCompact C ∧ ∀ g, a g ≠ 0 → ∃ y, ∃ x ∈ C, Uni y ∧ ∀ v ∈ T, gv v g = gv v (y * x)
def IsGaugeDominated (A : G k m → ℂ) : Prop := Continuous A ∧ ∃ r : ℝ, ∀ (C : ℝ) (N : ℕ), ∃ (M : (Ad k)ˣ) (B : ℝ), ∀ y t o, Uni y → o ∈ BoundedEntriesSet₂ C →
  ‖A (y * dg t * o)‖ ≤ B * ∏ i, gz N M (rt t i).val * Real.exp (-r * ln (rt t i))
def du (W : G k n → ℂ) : G k n → ℂ := fun g => W (wl n * transposeInverse₃ g)
def rs (W : G k (m + 1) → ℂ) (a : G k m → ℂ) : G k m → ℂ := fun h => W (up m.le_succ h) * a h
def sumOverUnipotentCosets (A : G k m → ℂ) (h : G k m) : ℂ :=
  ∑' γ : Quotient (QuotientGroup.rightRel (Subgroup.closure {y : GL (Fin m) k | Uni y})), A (rat γ.out * h)
def Cong (T : Finset (Pl k)) (M : (Ad k)ˣ) (y : G k n) : Prop :=
  ∀ v ∈ T, gv v y ∈ KO v n ∧ ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v M.val‖
def Aut (T : Finset (Pl k)) (a : G k m → ℂ) (𝒲 : Set (G k (m + 1) → ℂ)) : Prop := ∃ M, IsModulus₂ T M ∧ ∀ W ∈ 𝒲, ∀ γ, Cong T M (rat γ) →
  sumOverUnipotentCosets (rs (fun g => W (g * rat γ)) a) 1 = sumOverUnipotentCosets (rs W a) 1
def zt [AdeleTopologyProperties k] (c : k) (A φ : G k m → ℂ) (s : ℂ) : ℂ := ∫ h, A h * co c 0 φ h * exp (s * lnd h) ∂qm k m 0
def Pure (f : Form k) : Prop := Eigen f ∧ (∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M f.φ) ∧
  FiniteDimensional ℂ (Submodule.span ℂ {ψ : G k f.n → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => f.φ (g * jE o)})

section
variable (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ)
def HasAddCharConductorMaximalIdeal : Prop := (∀ x, ‖x‖ < 1 → psi (ev v (δ * x)) = 1) ∧ ∃ x, ‖x‖ ≤ 1 ∧ psi (ev v (δ * x)) ≠ 1
def InJ (u : v.adicCompletion k) (x : GL (Fin m) (v.adicCompletion k)) : Prop := ‖u‖ = 1 ∧ ∀ a b : Fin m,
  if a < b then ‖x.val a b‖ ≤ ‖δ.val‖ ^ ((b.val : ℤ) - a.val) else if a = b then ‖x.val a b - u‖ < 1
  else ‖x.val a b‖ < ‖δ.val‖ ^ ((b.val : ℤ) - a.val)
def chi (u : v.adicCompletion k) (x : GL (Fin m) (v.adicCompletion k)) : ℂ := psi (ev v ((sup 0 x +
  ∑ a : Fin m, ∑ b : Fin m, if a.val + 1 = m ∧ b.val = 0 then x.val a b * δ ^ m / ϖ else 0) / u))
def IsUniformiserRootMatrix (g : GL (Fin m) (v.adicCompletion k)) : Prop := ∀ a b : Fin m, g.val a b =
  if a.val + 1 = b.val then δ.val else if a.val + 1 = m ∧ b.val = 0 then ϖ * δ / δ ^ m else 0
end

end GeneralLinearForms.ConverseTheoremPreliminaries
