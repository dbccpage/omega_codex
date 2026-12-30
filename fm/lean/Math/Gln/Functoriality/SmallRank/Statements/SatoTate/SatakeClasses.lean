import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Statements.SatoTate.Statement
import Gln.Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Gln.Functoriality.SmallRank.Statements.SatoTate.GenericForms
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
import Gln.Functoriality.SmallRank.Statements.SatoTate.OnePlace
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
structure ExactSatakeClassSystem (ι : Type) (q : ι → ℝ) where
  C : Type
  rk : C → ℕ
  sa : C → ι → Multiset ℂ
  one : C
  dual : C → C
  ten : C → C → Multiset C
  card : ∀ A v, (sa A v).card = rk A ∧ ∀ z ∈ sa A v, ‖z‖ = 1
  pos : ∀ A, 0 < rk A
  one_sa : ∀ v, sa one v = {1}
  dual_sa : ∀ A v, sa (dual A) v = (sa A v).map conj
  tensor_satake : ∀ A B v, (ten A B).bind (sa · v) = tn (sa A v) (sa B v)
  orth : ∀ A B, CyclicBaseChange.A.Mean q (fun v => (sa A v).sum * conj (sa B v).sum) (if A = B then 1 else 0)
structure Loc {R B : Type} [CommRing R] (D : Dat R B) (n : ℕ) (ι : Type) where
  π : B
  deg : B → ℤ
  rk : B → ℕ
  α : ι → Fin n → ℂˣ
  ψ : ι → B → Multiset ℂ
  hπ : D.π = D.b π
  unit : ∀ p i, ‖(α p i : ℂ)‖ = 1
  card : ∀ p ρ, (ψ p ρ).card = rk ρ
  pos : ∀ ρ, 0 < rk ρ
  one : ∀ p, ψ p D.o = {1}
  mul : ∀ p a c, tn (ψ p a) (ψ p c) = (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ p e
  ψπ : ∀ p, ψ p π = Finset.univ.val.map fun i => (α p i : ℂ)
  dual : ∀ p a, ψ p (D.d a) = (ψ p a).map conj
  degπ : deg π = 1
  degOne₂ : deg D.o = 0
  degDual : ∀ a, deg (D.d a) = -deg a
  degm : ∀ a c e, D.b.repr (D.b a * D.b c) e ≠ 0 → deg e = deg a + deg c
def AllL (P : ∀ (n : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (ι : Type), Loc D n ι → Prop) : Prop :=
  ∀ (n : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (ι : Type) (L : Loc D n ι), P n R B D ι L
def Ring : Prop := CyclicBaseChange.A.DirichletMeanRules₂ → ∀ (ι : Type) (q : ι → ℝ) (X : ExactSatakeClassSystem ι q) (n : ℕ) (α : ι → Fin n → ℂˣ) (π : X.C), CyclicBaseChange.A.IsSummableNormSystem q →
  CyclicBaseChange.A.Mean q (fun _ => 1) 1 → (∀ p, X.sa π p = Finset.univ.val.map fun i => (α p i : ℂ)) →
  ∃ (R B : Type) (_ : CommRing R) (D : Dat R B) (L : Loc D n ι) (cl : B → X.C), L.α = α ∧
    (∀ p ρ, L.ψ p ρ = X.sa (cl ρ) p) ∧ (∀ ρ, L.rk ρ = X.rk (cl ρ)) ∧
    ∀ ρ, L.deg ρ = 0 → CyclicBaseChange.A.Mean q (fun p => (L.ψ p ρ).sum) (if ρ = D.o then 1 else 0)
def Indep {n : ℕ} {ι : Type} (α : ι → Fin n → ℂˣ) (𝓕 : Filter ι) : Prop :=
  ∀ β : W n, β ≠ 0 → ∑ i, β i = 0 → ∀ᶠ p in 𝓕, evC (α p) (laurentMonomial₃ β) ≠ 1
def UltralimitsAreSheets : Prop := AllL fun n R _ _ D ι L => (∀ p ρ, ∀ y ∈ L.ψ p ρ, ∃ w, y = evC (L.α p) (laurentMonomial₃ w)) ∧
  ∀ 𝒰 : Ultrafilter ι, Indep L.α 𝒰 → ∃ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ ∧ ∀ ρ,
    (∀ w, (φ (D.b ρ)).coeff w ≠ 0 → ∑ i, w i = L.deg ρ) ∧
    ∀ᶠ p in (𝒰 : Filter ι), L.ψ p ρ = (weightMultiset₂ (φ (D.b ρ))).map fun w => evC (L.α p) (laurentMonomial₃ w)
section
variable {n : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} (L : Loc D n ι) (k : R →+* IntLaurentPolynomialRing n)
def Loc.Hom : Prop := ∀ ρ, mass (k (D.b ρ)) = L.rk ρ ∧ ∀ w, (k (D.b ρ)).coeff w ≠ 0 → ∑ i, w i = L.deg ρ
def Loc.A3 (𝓕 : Filter ι) : Prop := ∀ F0 : Finset B, ∀ᶠ p in 𝓕, ∃ s : Perm (Fin n), ∀ ρ ∈ F0,
  L.ψ p ρ = (weightMultiset₂ (k (D.b ρ))).map fun w => evC (L.α p ∘ s) (laurentMonomial₃ w)
end
def A3 : Prop := UltralimitsAreSheets → AllL fun n R _ _ D ι L => ∀ 𝓕 : Filter ι, 𝓕.NeBot → Indep L.α 𝓕 →
  (∃ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ) ∧ ∀ g : Gal D n, L.Hom g.k ∧ L.A3 g.k 𝓕
def DirichletDensityZero {ι : Type} (q : ι → ℝ) (A : Set ι) : Prop := CyclicBaseChange.A.Mean q (fun p => if p ∈ A then 1 else 0) 0
def DensityFilterExists : Prop := CyclicBaseChange.A.DirichletMeanRules₂ → ∀ (ι : Type) (q : ι → ℝ), CyclicBaseChange.A.IsSummableNormSystem q → CyclicBaseChange.A.Mean q (fun _ => 1) 1 →
  ∃ 𝓕 : Filter ι, 𝓕.NeBot ∧ (∀ A, A ∈ 𝓕 ↔ DirichletDensityZero q Aᶜ) ∧
    ∀ (n : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (L : Loc D n ι) (g : Gal D n), L.Hom g.k → L.A3 g.k 𝓕 →
      (∀ ρ, L.deg ρ = 0 → CyclicBaseChange.A.Mean q (fun p => (L.ψ p ρ).sum) (if ρ = D.o then 1 else 0)) → g.HasMu
def ch {n : ℕ} (l : W n) : IntLaurentPolynomialRing n := ((gelfandTsetlinWeights n l).map laurentMonomial₃).sum
def GelfandTsetlinWeylFormula : Prop := ∀ (n : ℕ) (l : Dominant n), ch l.1 * alt (fun _ => 0) (del fun _ => 0) = alt (fun _ => 0) (l.1 + del fun _ => 0)
def GT2 : Prop := GelfandTsetlinWeylFormula → WeylCharacterFormula ∧ LittlewoodRichardsonUnique ∧ (∀ (n : ℕ) (l : Dominant n), weightMultiset₂ (ch l.1) = gelfandTsetlinWeights n l.1 ∧
    (∀ w ∈ gelfandTsetlinWeights n l.1, ∑ i, w i = ∑ i, l.1 i) ∧ l.1 ∈ gelfandTsetlinWeights n l.1 ∧ (∑ i, l.1 i = 0 → l.1 ≠ 0 → 2 ≤ (gelfandTsetlinWeights n l.1).card) ∧
    ((l.1 = fun i => if i.val = 0 then 1 else 0) → 0 < n → ch l.1 = e1 n) ∧
    ∀ x : Fin n → ℂˣ, evC x (ch l.1) = (eig l fun i => x i).sum ∧ ∀ w, evC x (laurentMonomial₃ w) = mon (fun i => x i) w) ∧
  ∀ (n : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (k : R →+* IntLaurentPolynomialRing n) lam, IsSch D k (fun _ => 0) lam →
    ∃ e : Dominant n ≃ B, (∀ l, k (D.b (e l)) = ch l.1) ∧ ∀ l m, LR l m
      ((D.b.repr (D.b (e l) * D.b (e m))).sum fun c j => j.toNat • ({e.symm c} : Multiset (Dominant n)))
def WeylOrthonormalityReduction : Prop := GelfandTsetlinWeylFormula → WeylOrthonormality
def WeylCharacterDensity : Prop := GelfandTsetlinWeylFormula → ∀ (n : ℕ) (Φ : (Fin n → Circle) → ℂ), IsClass Φ → ∀ ε > (0 : ℝ),
  ∃ (s : Finset (Dominant n)) (c : Dominant n → ℂ), (∀ l ∈ s, ∑ i, l.1 i = 0) ∧
    ∀ x, ‖Φ x - ∑ l ∈ s, c l * (eig l fun i => x i).sum‖ ≤ ε
def IsWeylEquidistributed {n : ℕ} {ι : Type} (T : ℕ → Finset ι) (x : ι → Fin n → Circle) : Prop :=
  ∀ Φ, IsClass Φ → Mean T (fun v => Φ (x v)) (weylIntegral Φ)
def DensityZeroAlong {ι : Type} (T : ℕ → Finset ι) (P : ι → Prop) : Prop :=
  Tendsto (fun X => (((T X).filter P).card : ℝ) / (T X).card) atTop (𝓝 0)
def WeylCriterion : Prop := GelfandTsetlinWeylFormula → WeylOrthonormality → WeylCharacterDensity → ∀ (n : ℕ) (ι : Type) (T : ℕ → Finset ι) (x : ι → Fin n → Circle),
  Tendsto (fun X => (T X).card) atTop atTop →
  ((∀ l : Dominant n, ∑ i, l.1 i = 0 → l.1 ≠ 0 → Mean T (fun v => (eig l fun i => x v i).sum) 0) → IsWeylEquidistributed T x) ∧
  (IsWeylEquidistributed T x → ∀ M : ℕ, 0 < M → DensityZeroAlong T fun v => ∃ i j, i ≠ j ∧ (x v i / x v j) ^ M = 1) ∧
  (IsWeylEquidistributed T x → ∀ (y : ι → Fin n → Circle) (P : ι → Prop), DensityZeroAlong T P →
    (∀ᶠ v in cofinite, P v ∨ ∃ s : Perm (Fin n), y v = x v ∘ s) → IsWeylEquidistributed T y)
def multisetTensorPower (a : Multiset ℂ) : ℕ → Multiset ℂ
  | 0 => a
  | k + 1 => tn (multisetTensorPower a k) a
def JacquetShalikaBound₃ (q : ℝ) (a : Multiset ℂ) : Prop := (∀ z ∈ a, z ≠ 0 ∧ ‖z‖ ^ 2 < q ∧ ‖z⁻¹‖ ^ 2 < q) ∧ a.map conj = a.map (·⁻¹)
def TA : Prop := ∀ (ι : Type) (q : ι → ℝ) (n : ℕ) (t : ι → Fin n → ℂ), CyclicBaseChange.A.IsSummableNormSystem q → CyclicBaseChange.A.Mean q (fun _ => 1) 1 →
  (∀ p, JacquetShalikaBound₃ (q p) (Finset.univ.val.map (t p))) → (∀ s : ℝ, 1 < s → Summable fun p => ‖∑ i, t p i‖ ^ 2 * q p ^ (-s)) →
  (∀ k, ∃ (r : ℕ) (m : Fin r → ℕ) (x : Fin r → ℝ) (b : Fin r → ι → Multiset ℂ), ∀ p,
    (∀ i, (b i p).card = m i ∧ JacquetShalikaBound₃ (q p) (b i p)) ∧ multisetTensorPower (Finset.univ.val.map (t p)) k =
      ∑ i, (b i p).map fun z : ℂ => z * (q p ^ (-x i) : ℝ)) →
  (∀ p i, ‖t p i‖ = 1) ∨ ∃ β : Fin n → ℤ, β ≠ 0 ∧ ∑ i, β i = 0 ∧ ∀ p, ∃ s : Perm (Fin n), mon (t p ∘ s) β = 1
section
variable (F : Type) [Field F] [NumberField F]
abbrev Out (S : Finset (Pl F)) := {v : Pl F // v ∉ S}
variable {F}
abbrev qo (S : Finset (Pl F)) : Out F S → ℝ := fun v => q v.1
def Fam (S : Finset (Pl F)) (f : Form F) (a : Out F S → Multiset ℂ) : Prop := ∀ v : Out F S, Sat v.1 f.φ (a v)
def IsUnitModulusFamily {ι : Type} (a : ι → Multiset ℂ) : Prop := ∀ v, ∀ z ∈ a v, ‖z‖ = 1
variable (F)
def AnalyticInputsForForms : Prop := (∀ (f : Form F) v a, Sat v f.φ a → JacquetShalikaBound₃ (q v) a) ∧
  (∀ f : Form F, ∃ g : Form F, g.n = f.n ∧ ∀ v a, Sat v f.φ a → Sat v g.φ (a.map conj)) ∧
  (∃ o : Form F, o.n = 1 ∧ ∀ v, Sat v o.φ {1}) ∧ ∀ S : Finset (Pl F), CyclicBaseChange.A.IsSummableNormSystem (qo S) ∧ CyclicBaseChange.A.Mean (qo S) (fun _ => 1) 1 ∧
  (∀ f a, Fam S f a → ∀ s : ℝ, 1 < s → Summable fun v => ‖(a v).sum‖ ^ 2 * qo S v ^ (-s)) ∧
  (∀ f g a c, Fam S f a → Fam S g c → IsUnitModulusFamily a → IsUnitModulusFamily c →
    CyclicBaseChange.A.Mean (qo S) (fun v => (a v).sum * conj (c v).sum) (if a = c then 1 else 0)) ∧
  ∀ f a, Fam S f a → IsUnitModulusFamily a → 2 ≤ f.n → ∀ c : Pl F → Multiset ℂ, (∀ v : Out F S, c v.1 = a v) → Nice (PlaceNorm₃ F) c 0
def ExistsSatakeSystem : Prop := AnalyticInputsForForms F → C2 F → ∀ S : Finset (Pl F), ∃ X : ExactSatakeClassSystem (Out F S) (qo S),
  (∀ A, ∃ f : Form F, f.n = X.rk A ∧ Fam S f (X.sa A)) ∧ ∀ f a, Fam S f a → IsUnitModulusFamily a → ∃ A, X.sa A = a
def TensorPowersIsobaric : Prop := C2 F → ∀ (S : Finset (Pl F)) f a, Fam S f a → ∀ k, ∃ I : RealIsobaricSum F, ∀ v : Out F S, I.HasIsobaricSatakeParameters v.1 (multisetTensorPower (a v) k)
def UpperDensityComparison : Prop := CyclicBaseChange.A.DirichletMeanRules₂ → ∀ S : Finset (Pl F), CyclicBaseChange.A.IsSummableNormSystem (qo S) → CyclicBaseChange.A.Mean (qo S) (fun _ => 1) 1 →
  (∀ A : Set (Pl F), upperDens A = 0 ↔ DirichletDensityZero (qo S) {v | v.1 ∈ A}) ∧ upperDens (Set.univ : Set (Pl F)) = 1
end
def ForAllNumberFields₂ (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F], P F
def AllR (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], P F
def SatakeSystemsAndTensorProducts : Prop := ForAllNumberFields₂ ExistsSatakeSystem ∧ ForAllNumberFields₂ TensorPowersIsobaric
def AllUpperDensityComparison : Prop := ForAllNumberFields₂ UpperDensityComparison
def TemperednessOfSatakeRelations : Prop := AllForms fun _ _ _ f S t => SatakeRelationsDensityZero S t → f.Tempered ∧ ∀ v ∉ S, ∀ i, ‖t v i‖ = 1
def TemperednessImplication : Prop := TotallyRealFunctorialityTheorem → AllR AnalyticInputsForForms → CyclicBaseChange.A.DirichletMeanRules₂ → SatakeSystemsAndTensorProducts → AllUpperDensityComparison → TA → TemperednessOfSatakeRelations
def WordRingClassification : Prop := AllForms fun F _ _ f S t => SatakeRelationsDensityZero S t → (∀ v ∉ S, ∀ i, ‖t v i‖ = 1) →
  ∃ (R B : Type) (_ : CommRing R) (D : Dat R B) (L : Loc D f.n (Out F S)) (k : R →+* IntLaurentPolynomialRing f.n) (lam : _),
    IsSch D k (fun _ => 0) lam ∧ L.Hom k ∧ (∀ v i, (L.α v i : ℂ) = t v.1 i) ∧
    ∀ ρ, ∃ g : Form F, g.n = L.rk ρ ∧ Fam S g (L.ψ · ρ) ∧ IsUnitModulusFamily (L.ψ · ρ)
def UltralimitSheetImplication : Prop := TotallyRealFunctorialityTheorem → AllR AnalyticInputsForForms → CyclicBaseChange.A.DirichletMeanRules₂ → SatakeSystemsAndTensorProducts → AllUpperDensityComparison → Ring → UltralimitsAreSheets → A3 → DensityFilterExists → GaloisDataExist → MeasureDeterminesStructure → GaloisDataChamberImplication → SchurBlockClassification → WordRingClassification
def WeylCharacterImplication : Prop := AllR AnalyticInputsForForms → TraceMeanPrimeNumberTheorem → PlN → PlaceCountRealVersusNatural → UltralimitsAreSheets → N9 → GelfandTsetlinWeylFormula → GT2 → WeylOrthonormality → WeylCharacterDensity → WeylCriterion → TemperednessOfSatakeRelations → WordRingClassification → TemperedSatoTateOfGeneric ∧ Dichotomy
end SchurFunctorLifts
end
end
section
open NumberField
namespace SchurFunctorLifts
def SatakeParameterUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F) v a b, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v f.φ b → a = b
def Bridge : Prop := GelfandTsetlinWeylFormula → GT2 → CyclicBaseChange.A.DirichletMeanRules₂ → AllR AnalyticInputsForForms → AllUpperDensityComparison → CyclicBaseChange.PlN → TemperedSatoTateOfGeneric → SatoTateFromGenericity.Theorem1
end SchurFunctorLifts
end
section
open Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace LaurentMonomialIdentities

def Sg (c : ℝ) (a : Multiset ℂ) : ℝ := (a.map fun z => ‖z‖ ^ c).sum

theorem normRpowSum_add (c : ℝ) (a b : Multiset ℂ) : Sg c (a + b) = Sg c a + Sg c b := by simp [Sg]

def SgH (c : ℝ) : Multiset ℂ →+ ℝ := { toFun := Sg c, map_zero' := by simp [Sg], map_add' := normRpowSum_add c }

theorem Sg_map_mul_eq_norm_rpow_mul (c : ℝ) (a : Multiset ℂ) (u : ℂ) : Sg c (a.map (u * ·)) = ‖u‖ ^ c * Sg c a := by
  simp only [Sg, Multiset.map_map, Function.comp_def, norm_mul]
  rw [← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl fun z _ => Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

theorem Sg_tn_eq_mul (c : ℝ) (a b : Multiset ℂ) : Sg c (tn a b) = Sg c a * Sg c b := by
  induction a using Multiset.induction_on with
  | empty => simp [tn, Sg]
  | cons x a ih =>
    have h1 : tn (x ::ₘ a) b = b.map (x * ·) + tn a b := by simp [tn]
    have h2 : Sg c (x ::ₘ a) = ‖x‖ ^ c + Sg c a := by simp [Sg]
    rw [h1, normRpowSum_add, ih, Sg_map_mul_eq_norm_rpow_mul, h2]
    ring

theorem Sg_pwr_eq_pow (c : ℝ) (a : Multiset ℂ) (k : ℕ) : Sg c (multisetTensorPower a k) = Sg c a ^ (k + 1) := by
  induction k with
  | zero => simp [multisetTensorPower]
  | succ k ih => rw [multisetTensorPower, Sg_tn_eq_mul, ih]; ring

theorem norm_rpow_div_log_bounds {Q y : ℝ} (hQ : 1 < Q) {z : ℂ} (hz : z ≠ 0 ∧ ‖z‖ ^ 2 < Q ∧ ‖z⁻¹‖ ^ 2 < Q) :
    Real.exp (-(|y| / 2)) ≤ ‖z‖ ^ (y / Real.log Q) ∧ ‖z‖ ^ (y / Real.log Q) ≤ Real.exp (|y| / 2) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz.1
  have hL : 0 < Real.log Q := Real.log_pos hQ
  have h1 : 2 * Real.log ‖z‖ < Real.log Q := by
    have := Real.log_lt_log (pow_pos hn 2) hz.2.1
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have h2 : -(2 * Real.log ‖z‖) < Real.log Q := by
    have := Real.log_lt_log (pow_pos (norm_pos_iff.2 (inv_ne_zero hz.1)) 2) hz.2.2
    rw [Real.log_pow, norm_inv, Real.log_inv] at this
    push_cast at this
    linarith
  have h3 : |Real.log ‖z‖ * (y / Real.log Q)| ≤ |y| / 2 := by
    rw [abs_mul, abs_div, abs_of_pos hL]
    have h4 : |Real.log ‖z‖| ≤ Real.log Q / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    calc |Real.log ‖z‖| * (|y| / Real.log Q) ≤ Real.log Q / 2 * (|y| / Real.log Q) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = |y| / 2 := by field_simp
  rw [Real.rpow_def_of_pos hn]
  exact ⟨Real.exp_le_exp.2 (by linarith [neg_abs_le (Real.log ‖z‖ * (y / Real.log Q))]),
    Real.exp_le_exp.2 (le_of_abs_le h3)⟩

theorem Sg_bounds_of_norm_rpow_bounds {c lo hi : ℝ} (b : Multiset ℂ) (h : ∀ z ∈ b, lo ≤ ‖z‖ ^ c ∧ ‖z‖ ^ c ≤ hi) :
    (b.card : ℝ) * lo ≤ Sg c b ∧ Sg c b ≤ b.card * hi := by
  constructor
  · have := Multiset.card_nsmul_le_sum (s := b.map fun z => ‖z‖ ^ c) (a := lo)
      (fun x hx => by obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx; exact (h z hz).1)
    simpa [Sg, nsmul_eq_mul] using this
  · have := Multiset.sum_le_card_nsmul (b.map fun z => ‖z‖ ^ c) hi
      (fun x hx => by obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx; exact (h z hz).2)
    simpa [Sg, nsmul_eq_mul] using this

theorem two_side {Q y : ℝ} (hQ : 1 < Q) {r : ℕ} (m : Fin r → ℕ) (x : Fin r → ℝ) (b : Fin r → Multiset ℂ)
    (hb : ∀ i, (b i).card = m i ∧ ∀ z ∈ b i, z ≠ 0 ∧ ‖z‖ ^ 2 < Q ∧ ‖z⁻¹‖ ^ 2 < Q) :
    Real.exp (-(|y| / 2)) * ∑ i, (m i : ℝ) * Real.exp (-(x i * y)) ≤
      Sg (y / Real.log Q) (∑ i, (b i).map fun z : ℂ => z * ((Q ^ (-x i) : ℝ) : ℂ)) ∧
    Sg (y / Real.log Q) (∑ i, (b i).map fun z : ℂ => z * ((Q ^ (-x i) : ℝ) : ℂ)) ≤
      Real.exp (|y| / 2) * ∑ i, (m i : ℝ) * Real.exp (-(x i * y)) := by
  have hL : 0 < Real.log Q := Real.log_pos hQ
  have e : Sg (y / Real.log Q) (∑ i, (b i).map fun z : ℂ => z * ((Q ^ (-x i) : ℝ) : ℂ)) =
      ∑ i, Real.exp (-(x i * y)) * Sg (y / Real.log Q) (b i) := by
    rw [show Sg (y / Real.log Q) (∑ i, (b i).map fun z : ℂ => z * ((Q ^ (-x i) : ℝ) : ℂ)) =
      SgH (y / Real.log Q) (∑ i, (b i).map fun z : ℂ => z * ((Q ^ (-x i) : ℝ) : ℂ)) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show Sg _ ((b i).map _) = _
    have h1 : (b i).map (fun z : ℂ => z * ((Q ^ (-x i) : ℝ) : ℂ)) = (b i).map (((Q ^ (-x i) : ℝ) : ℂ) * ·) :=
      Multiset.map_congr rfl fun z _ => mul_comm _ _
    rw [h1, Sg_map_mul_eq_norm_rpow_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 2
    field_simp
  rw [e, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have h2 := (Sg_bounds_of_norm_rpow_bounds (b i) (fun z hz => norm_rpow_div_log_bounds (y := y) hQ ((hb i).2 z hz))).1
    rw [(hb i).1] at h2
    have hE := Real.exp_pos (-(x i * y))
    calc Real.exp (-(|y| / 2)) * ((m i : ℝ) * Real.exp (-(x i * y)))
        = Real.exp (-(x i * y)) * ((m i : ℝ) * Real.exp (-(|y| / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE.le
  · refine Finset.sum_le_sum fun i _ => ?_
    have h2 := (Sg_bounds_of_norm_rpow_bounds (b i) (fun z hz => norm_rpow_div_log_bounds (y := y) hQ ((hb i).2 z hz))).2
    rw [(hb i).1] at h2
    have hE := Real.exp_pos (-(x i * y))
    calc Real.exp (-(x i * y)) * Sg (y / Real.log Q) (b i)
        ≤ Real.exp (-(x i * y)) * ((m i : ℝ) * Real.exp (|y| / 2)) := mul_le_mul_of_nonneg_left h2 hE.le
      _ = _ := by ring

end LaurentMonomialIdentities
end SchurFunctorLifts
end
end
section
open Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace LaurentMonomialIdentities

def ee {ι : Type} {n : ℕ} (q : ι → ℝ) (t : ι → Fin n → ℂ) (p : ι) (i : Fin n) : ℝ :=
  Real.log ‖t p i‖ / Real.log (q p)

theorem normRpowSum_eq_sum_exp {ι : Type} {n : ℕ} (q : ι → ℝ) (t : ι → Fin n → ℂ) (p : ι) (ht : ∀ i, t p i ≠ 0) (y : ℝ) :
    Sg (y / Real.log (q p)) (Finset.univ.val.map (t p)) = ∑ i, Real.exp (ee q t p i * y) := by
  simp only [Sg, Multiset.map_map, Function.comp_def]
  show (Finset.univ.val.map _).sum = (Finset.univ.val.map _).sum
  congr 1
  refine Multiset.map_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 (ht i)), ee]
  congr 1
  ring

theorem f_le {ι : Type} {q : ι → ℝ} {n : ℕ} {t : ι → Fin n → ℂ} (hP : CyclicBaseChange.A.IsSummableNormSystem q)
    (hJ : ∀ p, JacquetShalikaBound₃ (q p) (Finset.univ.val.map (t p)))
    (hW : ∀ k, ∃ (r : ℕ) (m : Fin r → ℕ) (x : Fin r → ℝ) (b : Fin r → ι → Multiset ℂ), ∀ p,
      (∀ i, (b i p).card = m i ∧ JacquetShalikaBound₃ (q p) (b i p)) ∧ multisetTensorPower (Finset.univ.val.map (t p)) k =
        ∑ i, (b i p).map fun z : ℂ => z * (q p ^ (-x i) : ℝ))
    [Nonempty (Fin n)] (p p' : ι) (y : ℝ) :
    ∑ i, Real.exp (ee q t p i * y) ≤ ∑ i, Real.exp (ee q t p' i * y) := by
  have hq : ∀ p, 1 < q p := fun p => by linarith [hP.1 p]
  have ht : ∀ p i, t p i ≠ 0 := fun p i =>
    ((hJ p).1 (t p i) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))).1
  rw [← normRpowSum_eq_sum_exp q t p (ht p), ← normRpowSum_eq_sum_exp q t p' (ht p')]
  have hpos : 0 < Sg (y / Real.log (q p')) (Finset.univ.val.map (t p')) := by
    rw [normRpowSum_eq_sum_exp q t p' (ht p')]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hnn : 0 ≤ Sg (y / Real.log (q p)) (Finset.univ.val.map (t p)) :=
    Multiset.sum_nonneg fun x hx => by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hx
      exact Real.rpow_nonneg (norm_nonneg _) _
  refine pow_le_of (C := Real.exp (|y| / 2) / Real.exp (-(|y| / 2))) hnn hpos fun k => ?_
  obtain ⟨r, m, x, b, hb⟩ := hW k
  have hb' : ∀ p i, (b i p).card = m i ∧ ∀ z ∈ b i p, z ≠ 0 ∧ ‖z‖ ^ 2 < q p ∧ ‖z⁻¹‖ ^ 2 < q p :=
    fun p i => ⟨((hb p).1 i).1, ((hb p).1 i).2.1⟩
  have h1 := two_side (y := y) (hq p) m x (b · p) (hb' p)
  have h2 := two_side (y := y) (hq p') m x (b · p') (hb' p')
  rw [← Sg_pwr_eq_pow, ← Sg_pwr_eq_pow, (hb p).2, (hb p').2]
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
  have e1 := Real.exp_pos (-(|y| / 2))
  have e2 := Real.exp_pos (|y| / 2)
  have h3 := mul_le_mul_of_nonneg_right h1.2 e1.le
  have h4 := mul_le_mul_of_nonneg_left h2.1 e2.le
  linarith

theorem mon_single {n : ℕ} (x : Fin n → ℂ) (a : Fin n) : mon x (Pi.single a 1) = x a := by
  unfold mon
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

theorem mon_add {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) (u v : Fin n → ℤ) :
    mon x (u + v) = mon x u * mon x v := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hx i)]

theorem mon_neg {n : ℕ} (x : Fin n → ℂ) (u : Fin n → ℤ) : mon x (-u) = (mon x u)⁻¹ := by
  unfold mon
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]

theorem mon_four {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) (a b c d : Fin n) :
    mon x (Pi.single a 1 + -Pi.single b 1 + -Pi.single c 1 + Pi.single d 1) =
      x a * (x b)⁻¹ * (x c)⁻¹ * x d := by
  rw [mon_add x hx, mon_add x hx, mon_add x hx, mon_neg, mon_neg, mon_single, mon_single, mon_single, mon_single]

end LaurentMonomialIdentities

open LaurentMonomialIdentities in
theorem ta : TA := by
  intro ι q n t hP hM hJ hS hW
  by_cases hne : Nonempty (ι × Fin n)
  swap
  · left
    intro p i
    exact absurd ⟨(p, i)⟩ hne
  obtain ⟨⟨p0, i00⟩⟩ := hne
  have : Nonempty (Fin n) := ⟨i00⟩
  have hq : ∀ p, 1 < q p := fun p => by linarith [hP.1 p]
  have ht : ∀ p i, t p i ≠ 0 := fun p i =>
    ((hJ p).1 (t p i) (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))).1
  have hσ : ∀ p, ∃ σ : Perm (Fin n), ∀ i, ee q t p0 (σ i) = ee q t p i := by
    intro p
    apply perm_of_map
    apply multiset_eq_of_sum_exp_eq
    intro y
    simp only [Multiset.map_map, Function.comp_def]
    exact le_antisymm (f_le hP hJ hW p p0 y) (f_le hP hJ hW p0 p y)
  have hτ : ∀ p, ∃ τ : Perm (Fin n), ∀ i, (t p (τ i))⁻¹ = conj (t p i) := by
    intro p
    have h := (hJ p).2
    rw [Multiset.map_map, Multiset.map_map] at h
    obtain ⟨τ, hτ⟩ := perm_of_map _ _ h
    exact ⟨τ, fun i => by simpa using hτ i⟩
  have hτe : ∀ p (τ : Perm (Fin n)), (∀ i, (t p (τ i))⁻¹ = conj (t p i)) → ∀ i, ee q t p (τ i) = -ee q t p i := by
    intro p τ h i
    have h1 : ‖t p (τ i)‖ = ‖t p i‖⁻¹ := by
      have := congrArg norm (h i)
      rw [norm_inv, Complex.norm_conj] at this
      rw [← this, inv_inv]
    simp only [ee, h1, Real.log_inv, neg_div]
  have hneg : ∀ p i, ∃ j, ee q t p j = -ee q t p i := fun p i => by
    obtain ⟨τ, h⟩ := hτ p
    exact ⟨τ i, hτe p τ h i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (ee q t p0)
  have hle : ∀ p i, ee q t p i ≤ ee q t p0 i0 := fun p i => by
    obtain ⟨σ, h⟩ := hσ p
    rw [← h i]
    exact hi0 _
  have hnorm : ∀ p i, ‖t p i‖ = q p ^ ee q t p i := fun p i => by
    rw [Real.rpow_def_of_pos (by linarith [hq p]), ee, mul_div_cancel₀ _ (Real.log_pos (hq p)).ne',
      Real.exp_log (norm_pos_iff.2 (ht p i))]
  by_cases hM0 : ee q t p0 i0 ≤ 0
  · left
    intro p i
    have h1 : ee q t p i = 0 := by
      obtain ⟨j, hj⟩ := hneg p i
      linarith [hle p i, hle p j]
    rw [hnorm, h1, Real.rpow_zero]
  push Not at hM0
  by_cases h2 : ∃ j, j ≠ i0 ∧ ee q t p0 j = ee q t p0 i0
  · obtain ⟨j0, hj0, hj0M⟩ := h2
    obtain ⟨τ0, hτ0⟩ := hτ p0
    have hτ0e := hτe p0 τ0 hτ0
    have d1 : i0 ≠ τ0 i0 := fun h => by have := hτ0e i0; rw [← h] at this; linarith
    have d2 : i0 ≠ j0 := fun h => hj0 h.symm
    have d3 : i0 ≠ τ0 j0 := fun h => by have := hτ0e j0; rw [← h] at this; linarith
    have d4 : τ0 i0 ≠ j0 := fun h => by have := hτ0e i0; rw [h] at this; linarith
    have d5 : τ0 i0 ≠ τ0 j0 := τ0.injective.ne d2
    have d6 : j0 ≠ τ0 j0 := fun h => by have := hτ0e j0; rw [← h] at this; linarith
    right
    refine ⟨Pi.single i0 1 + -Pi.single (τ0 i0) 1 + -Pi.single j0 1 + Pi.single (τ0 j0) 1, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h i0
      simp [Pi.single_apply, d1, d2, d3] at this
    · simp [Finset.sum_add_distrib]
    · intro p
      obtain ⟨σ, hσp⟩ := hσ p
      obtain ⟨τ, hτp⟩ := hτ p
      have hτpe := hτe p τ hτp
      set i := σ.symm i0
      set j := σ.symm j0
      have hi : ee q t p i = ee q t p0 i0 := by rw [← hσp, Equiv.apply_symm_apply]
      have hj : ee q t p j = ee q t p0 i0 := by rw [← hσp, Equiv.apply_symm_apply, hj0M]
      have c1 : i ≠ τ i := fun h => by have := hτpe i; rw [← h] at this; linarith
      have c2 : i ≠ j := fun h => d2 (σ.symm.injective h)
      have c3 : i ≠ τ j := fun h => by have := hτpe j; rw [← h] at this; linarith
      have c4 : τ i ≠ j := fun h => by have := hτpe i; rw [h] at this; linarith
      have c5 : τ i ≠ τ j := τ.injective.ne c2
      have c6 : j ≠ τ j := fun h => by have := hτpe j; rw [← h] at this; linarith
      obtain ⟨s, hs⟩ := ext_inj (injective_vec_four d1 d2 d3 d4 d5 d6) (injective_vec_four c1 c2 c3 c4 c5 c6)
      refine ⟨s, ?_⟩
      have s0 : s i0 = i := hs 0
      have s1 : s (τ0 i0) = τ i := hs 1
      have s2 : s j0 = j := hs 2
      have s3 : s (τ0 j0) = τ j := hs 3
      rw [mon_four (t p ∘ s) (fun k => ht p (s k))]
      simp only [Function.comp_apply, s0, s1, s2, s3]
      have e1 : t p (τ j) = (conj (t p j))⁻¹ := by rw [← hτp j, inv_inv]
      rw [hτp i, e1]
      have hn : Complex.normSq (t p i) = Complex.normSq (t p j) := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm, hnorm, hi, hj]
      have hn0 : (Complex.normSq (t p j) : ℂ) ≠ 0 := by
        exact_mod_cast (Complex.normSq_pos.2 (ht p j)).ne'
      rw [mul_assoc (t p i * conj (t p i)), ← mul_inv, Complex.mul_conj, Complex.mul_conj, hn]
      exact mul_inv_cancel₀ hn0
  · push Not at h2
    obtain ⟨M', hM'lt, hM'⟩ := gap (Finset.univ.erase i0) (ee q t p0) (ee q t p0 i0)
      (fun j hj => lt_of_le_of_ne (hi0 j) (h2 j (Finset.ne_of_mem_erase hj)))
    exfalso
    refine no_single t hP hM (hS (1 + ee q t p0 i0) (by linarith)) hM0 hM'lt fun p => ?_
    obtain ⟨σ, hσp⟩ := hσ p
    refine ⟨σ.symm i0, ?_, fun j hj => ?_⟩
    · rw [hnorm, ← hσp, Equiv.apply_symm_apply]
    · rw [hnorm]
      apply Real.rpow_le_rpow_of_exponent_le (hq p).le
      rw [← hσp j]
      refine hM' _ (Finset.mem_erase.2 ⟨fun h => hj ?_, Finset.mem_univ _⟩)
      rw [← h, Equiv.symm_apply_apply]

end SchurFunctorLifts

end
end
section
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace AutomorphicBasedRingConstruction
open CyclicBaseChange
variable {ι : Type} {q : ι → ℝ} (X : ExactSatakeClassSystem ι q)
def tr (A : X.C) : ι → ℂ := fun v => (X.sa A v).sum
abbrev Alg (ι : Type) := AddMonoidAlgebra (ι → ℂ) ℤ
def β (x : X.C × ℤ) : Alg ι := AddMonoidAlgebra.single x.2 (tr X x.1)
def P (x y : X.C × ℤ) : Multiset (X.C × ℤ) := (X.ten x.1 y.1).map fun E => (E, x.2 + y.2)
def dd (x : X.C × ℤ) : X.C × ℤ := (X.dual x.1, -x.2)
def θ : Alg ι →+* Alg ι := (AddMonoidAlgebra.mapDomainRingHom (ι → ℂ) (negAddMonoidHom : ℤ →+ ℤ)).comp
  (AddMonoidAlgebra.mapRingHom ℤ ((starRingEnd ℂ).compLeft ι))
theorem norm_sum_le (m : Multiset ℂ) (h : ∀ z ∈ m, ‖z‖ = 1) : ‖m.sum‖ ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have ha := h a (Multiset.mem_cons_self a s)
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ _ := by rw [ha]; push_cast; linarith
theorem bdd (A D : X.C) : CyclicBaseChange.A.Bdd fun v => tr X A v * conj (tr X D v) :=
  ⟨X.rk A * X.rk D, Filter.Eventually.of_forall fun v => by
    rw [norm_mul, Complex.norm_conj]
    have h1 := norm_sum_le _ (X.card A v).2
    have h2 := norm_sum_le _ (X.card D v).2
    rw [(X.card A v).1] at h1; rw [(X.card D v).1] at h2
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)⟩
theorem tr_dual (A : X.C) : tr X (X.dual A) = fun v => conj (tr X A v) := by
  funext v; simp only [tr, X.dual_sa, map_multiset_sum]
theorem mean_zero (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (Z : ExactSatakeClassSystem ι q) : CyclicBaseChange.A.Mean q (fun _ => 0) 0 := by
  have := (hB ι q hq).2.2.1 _ _ 0 (Z.orth Z.one Z.one)
  simpa using this
theorem mc (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (S : Multiset (X.C × ℤ)) (D : X.C) (i : ℤ) :
    CyclicBaseChange.A.Mean q (fun v => (S.map fun x => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0).sum)
      (S.count (D, i) : ℂ) := by
  have key := (hB ι q hq).2.2.2.2.2.2.1 (X.C × ℤ) S (fun x v => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0)
    (fun x => if x = (D, i) then 1 else 0) (fun x _ => by
      by_cases h : x.2 = i
      · simp only [h, if_true]
        refine ⟨bdd X _ _, ?_⟩
        have e : (x = (D, i)) ↔ x.1 = D := ⟨fun e => by rw [e], fun e => Prod.ext e h⟩
        simp only [e]; exact X.orth x.1 D
      · simp only [h, if_false]
        refine ⟨⟨0, Filter.Eventually.of_forall fun v => by simp⟩, ?_⟩
        have e : ¬ x = (D, i) := fun e => h (by rw [e])
        simp only [e, if_false]; exact mean_zero hB hq X)
  convert key using 1
  clear key
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
    by_cases h : a = (D, i)
    · simp [h]; ring
    · simp [h, Ne.symm h]
theorem coeff_sum (S : Multiset (X.C × ℤ)) (i : ℤ) (D : X.C) (v : ι) :
    ((S.map (β X)).sum.coeff i) v * conj (tr X D v) =
      (S.map fun x => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Pi.add_apply, add_mul, ih,
      Multiset.map_cons, Multiset.sum_cons]
    congr 1
    simp only [β, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
theorem hiC (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (S T : Multiset (X.C × ℤ))
    (h : (S.map (β X)).sum = (T.map (β X)).sum) : S = T := by
  ext x
  have h1 := mc X hB hq S x.1 x.2
  have h2 := mc X hB hq T x.1 x.2
  have e : (fun v => (S.map fun y => if y.2 = x.2 then tr X y.1 v * conj (tr X x.1 v) else 0).sum) =
      (fun v => (T.map fun y => if y.2 = x.2 then tr X y.1 v * conj (tr X x.1 v) else 0).sum) :=
    funext fun v => by rw [← coeff_sum, ← coeff_sum, h]
  rw [e] at h1
  exact_mod_cast (hB ι q hq).2.2.2.2.1 _ _ _ h1 h2
theorem multiset_sum_pi_apply (s : Multiset (ι → ℂ)) (v : ι) : s.sum v = (s.map fun f => f v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.sum_cons, Pi.add_apply, ih, Multiset.map_cons, Multiset.sum_cons]
theorem sum_multisetTensor (a b : Multiset ℂ) : (tn a b).sum = a.sum * b.sum := by
  have hl : ∀ (x : ℂ) (c : Multiset ℂ), (c.map (x * ·)).sum = x * c.sum := fun x c => by
    induction c using Multiset.induction_on with
    | empty => simp
    | cons y c ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, mul_add]
  unfold tn
  rw [Multiset.sum_bind]
  induction a using Multiset.induction_on with
  | empty => simp
  | cons y c ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, hl, add_mul]
theorem sum_satake_tensor_eq_mul (A A' : X.C) (v : ι) :
    ((X.ten A A').map fun E => (X.sa E v).sum).sum = (X.sa A v).sum * (X.sa A' v).sum := by
  rw [← sum_multisetTensor, ← X.tensor_satake, Multiset.sum_bind]
theorem single_sum (k : ℤ) (s : Multiset X.C) :
    (s.map fun E => (AddMonoidAlgebra.single k (tr X E) : Alg ι)).sum = AddMonoidAlgebra.single k (s.map (tr X)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.single_add]
theorem hP (x y : X.C × ℤ) : β X x * β X y = ((P X x y).map (β X)).sum := by
  simp only [β, P, AddMonoidAlgebra.single_mul_single, Multiset.map_map, Function.comp_def]
  rw [single_sum]
  congr 1
  funext v
  rw [multiset_sum_pi_apply, Multiset.map_map, Pi.mul_apply]
  exact (sum_satake_tensor_eq_mul X _ _ v).symm
theorem hθ (x : X.C × ℤ) : θ (β X x) = β X (dd X x) := by
  simp only [θ, β, dd, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, tr_dual]
  rfl
theorem dual_dual_class (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (A : X.C) : X.dual (X.dual A) = A := by
  have h1 := X.orth (X.dual (X.dual A)) (X.dual (X.dual A))
  have h2 := X.orth A (X.dual (X.dual A))
  have e : ∀ v, (X.sa (X.dual (X.dual A)) v).sum = (X.sa A v).sum := fun v => by
    simp [X.dual_sa, Multiset.map_map]
  simp only [e] at h1 h2
  rw [if_pos trivial] at h1
  have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 h2
  by_contra hne
  rw [if_neg (Ne.symm hne)] at this
  exact one_ne_zero this
theorem dual_dual_int_graded (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (x : X.C × ℤ) : dd X (dd X x) = x := by
  simp [dd, dual_dual_class X hB hq]
theorem ho : β X (X.one, 0) = 1 := by
  show AddMonoidAlgebra.single 0 (fun v => (X.sa X.one v).sum) = 1
  simp only [X.one_sa, Multiset.sum_singleton]
  rfl
theorem htr (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (x y : X.C × ℤ) :
    (P X x y).count (X.one, 0) = if y = dd X x then 1 else 0 := by
  obtain ⟨A, i⟩ := x
  obtain ⟨A', j⟩ := y
  have h1 := mc X hB hq (P X (A, i) (A', j)) X.one 0
  have t1 : ∀ v, tr X X.one v = 1 := fun v => by simp [tr, X.one_sa]
  by_cases hij : i + j = 0
  · have h2 := X.orth A (X.dual A')
    have e2 : ∀ v, conj (X.sa (X.dual A') v).sum = (X.sa A' v).sum := fun v => by
      rw [X.dual_sa, ← map_multiset_sum, Complex.conj_conj]
    simp only [e2] at h2
    have e : (fun v => ((P X (A, i) (A', j)).map fun x => if x.2 = 0 then tr X x.1 v * conj (tr X X.one v) else 0).sum) =
        fun v => (X.sa A v).sum * (X.sa A' v).sum := funext fun v => by
      simp only [P, Multiset.map_map, Function.comp_def, hij, if_true, t1, map_one, mul_one]
      exact sum_satake_tensor_eq_mul X A A' v
    rw [e] at h1
    have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 h2
    by_cases hA : A = X.dual A'
    · rw [if_pos hA] at this
      rw [if_pos (Prod.ext (by simp [dd, hA, dual_dual_class X hB hq]) (by simp [dd]; omega))]
      exact_mod_cast this
    · rw [if_neg hA] at this
      rw [if_neg (fun e => hA (by simp [dd, Prod.ext_iff] at e; rw [e.1, dual_dual_class X hB hq]))]
      exact_mod_cast this
  · have e : (fun v => ((P X (A, i) (A', j)).map fun x => if x.2 = 0 then tr X x.1 v * conj (tr X X.one v) else 0).sum) =
        fun _ => 0 := funext fun v => by
      simp [P, Multiset.map_map, hij]
    rw [e] at h1
    have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 (mean_zero hB hq X)
    rw [if_neg (fun e => hij (by simp [dd, Prod.ext_iff] at e; omega))]
    exact_mod_cast this
end AutomorphicBasedRingConstruction
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
def EventuallyNoNontrivialRootOfUnity {n : ℕ} {ι : Type} (α : ι → Fin n → ℂˣ) (𝓕 : Filter ι) : Prop :=
  ∀ β : W n, ∑ i, β i = 0 → ∀ᶠ p in 𝓕, IsOfFinOrder (evC (α p) (laurentMonomial₃ β)) → evC (α p) (laurentMonomial₃ β) = 1
def A3' : Prop := A1 → AllL fun n _ _ _ D ι L => 2 ≤ n → ∀ (g : Gal D n) (𝓕 : Filter ι), EventuallyNoNontrivialRootOfUnity L.α 𝓕 → L.Hom g.k →
  L.A3 g.k 𝓕
def ClassificationFromIndependentIndex : Prop := ∀ (ι : Type) (q : ι → ℝ) (X : ExactSatakeClassSystem ι q) (n : ℕ) (α : ι → Fin n → ℂˣ) (π : X.C) (p₀ : ι), 2 ≤ n →
  CyclicBaseChange.A.IsSummableNormSystem q → CyclicBaseChange.A.Mean q (fun _ => 1) 1 → (∀ p, X.sa π p = Finset.univ.val.map fun i => (α p i : ℂ)) →
  Indep α (pure p₀) → (∀ β : W n, ∑ i, β i = 0 →
    DirichletDensityZero q {p | IsOfFinOrder (evC (α p) (laurentMonomial₃ β)) ∧ evC (α p) (laurentMonomial₃ β) ≠ 1}) →
  ∃ (R B : Type) (_ : CommRing R) (D : Dat R B) (L : Loc D n ι) (cl : B → X.C) (k : R →+* IntLaurentPolynomialRing n) (lam : _),
    IsSch D k (fun _ => 0) lam ∧ L.Hom k ∧ L.α = α ∧ (∀ p ρ, L.ψ p ρ = X.sa (cl ρ) p) ∧ (∀ ρ, L.rk ρ = X.rk (cl ρ)) ∧
    ∀ ρ (l : Dominant n), k (D.b ρ) = ch l.1 → L.ψ p₀ ρ = eig l fun i => α p₀ i
def CoreOf : Prop := CyclicBaseChange.A.DirichletMeanRules₂ → Ring → UltralimitsAreSheets → A3 → DensityFilterExists → A1 → A3' → GaloisDataExist → MeasureDeterminesStructure → GaloisDataChamberImplication → SchurBlockClassification → N9 → GelfandTsetlinWeylFormula → GT2 → ClassificationFromIndependentIndex
def StQ : Prop := TraceMeanPrimeNumberTheorem → PlN → PlaceCountRealVersusNatural → UltralimitsAreSheets → N9 → GelfandTsetlinWeylFormula → GT2 → WeylOrthonormality → WeylCharacterDensity → WeylCriterion →
  ∀ (F : Type) [Field F] [NumberField F], AnalyticInputsForForms F → ∀ (n : ℕ) (S : Finset (Pl F)) (t : Pl F → Fin n → ℂ)
    (Q : Dominant n → Form F → Prop) (R B : Type) [CommRing R] (D : Dat R B) (L : Loc D n (Out F S)) (k : R →+* IntLaurentPolynomialRing n) lam,
    2 ≤ n → (∀ v ∉ S, ∀ i, ‖t v i‖ = 1) → IsSch D k (fun _ => 0) lam → L.Hom k → (∀ v i, (L.α v i : ℂ) = t v.1 i) →
    (∀ ρ, ∃ g : Form F, g.n = L.rk ρ ∧ Fam S g (L.ψ · ρ) ∧ IsUnitModulusFamily (L.ψ · ρ) ∧ ∀ l : Dominant n, k (D.b ρ) = ch l.1 → Q l g) →
    SatoTateWith S t Q
def IndependentIndexImplication : Prop := TotallyRealFunctorialityTheorem → AllR AnalyticInputsForForms → CyclicBaseChange.A.DirichletMeanRules₂ → SatakeSystemsAndTensorProducts → AllUpperDensityComparison → ClassificationFromIndependentIndex → StQ → TraceMeanPrimeNumberTheorem → PlN → PlaceCountRealVersusNatural → UltralimitsAreSheets → N9 → GelfandTsetlinWeylFormula → GT2 →
  WeylOrthonormality → WeylCharacterDensity → WeylCriterion → OnePlaceCriterionFinite
section
variable (F : Type) [Field F] [NumberField F]
def InfinitesimalCharacterProperties : Prop := ∀ τ : F →+* ℂ,
  (∀ (S : Finset (Pl F)) (f f' : Form F) a l l', Fam S f a → Fam S f' a → HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → l = l') ∧
  (∀ (f : Form F) l, HasInfinitesimalCharacter τ f.φ l → ∃ g : Form F, g.n = f.n ∧ (∀ v a, Sat v f.φ a → Sat v g.φ (a.map conj)) ∧
    HasInfinitesimalCharacter τ g.φ (l.map (-·))) ∧ ∃ o : Form F, o.n = 1 ∧ (∀ v, Sat v o.φ {1}) ∧ HasInfinitesimalCharacter τ o.φ {0}
variable {F}
def qx (S : Finset (Pl F)) : Option (Out F S) → ℝ := fun p => p.elim 2 (qo S)
variable (F)
def SatakeSystemInfinitesimalChar : Prop := CyclicBaseChange.A.DirichletMeanRules₂ → AnalyticInputsForForms F → InfinitesimalCharacterProperties F → C2 F → ∀ (S : Finset (Pl F)) (τ : F →+* ℂ) (H : AddSubgroup ℂ)
  (χ : AddChar ℂ Circle), CyclicBaseChange.A.IsSummableNormSystem (qx S) ∧ CyclicBaseChange.A.Mean (qx S) (fun _ => 1) 1 ∧
    (∀ A : Set (Option (Out F S)), DirichletDensityZero (qo S) (some ⁻¹' A) → DirichletDensityZero (qx S) A) ∧
    ∃ (X : ExactSatakeClassSystem (Option (Out F S)) (qx S)) (inf : X.C → Multiset ℂ),
    (∀ A, X.sa A none = (inf A).map (fun z => (χ z : ℂ)) ∧ (∀ z ∈ inf A, z ∈ H) ∧
      ∃ f : Form F, f.n = X.rk A ∧ Fam S f (fun v => X.sa A (some v)) ∧ HasInfinitesimalCharacter τ f.φ (inf A)) ∧
    ∀ (f : Form F) a l, Fam S f a → IsUnitModulusFamily a → HasInfinitesimalCharacter τ f.φ l → (∀ z ∈ l, z ∈ H) → ∃ A, (∀ v, X.sa A (some v) = a v) ∧ inf A = l
end
def Chi : Prop := ∀ H : AddSubgroup ℂ, (H : Set ℂ).Countable → ∃ χ : AddChar ℂ Circle, ∀ z ∈ H, χ z = 1 → z = 0
def AllSatakeSystemInfinitesimalChar : Prop := ForAllNumberFields₂ SatakeSystemInfinitesimalChar
def InfinitesimalCharacterImplication : Prop := TotallyRealFunctorialityTheorem → AllR AnalyticInputsForForms → AllR InfinitesimalCharacterProperties → CyclicBaseChange.A.DirichletMeanRules₂ → AllSatakeSystemInfinitesimalChar → Chi → AllUpperDensityComparison → ClassificationFromIndependentIndex → StQ → TraceMeanPrimeNumberTheorem → PlN → PlaceCountRealVersusNatural →
  UltralimitsAreSheets → N9 → GelfandTsetlinWeylFormula → GT2 → WeylOrthonormality → WeylCharacterDensity → WeylCriterion → OnePlaceCriterionReal
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace SatakeSystemMeans
variable {F : Type} [Field F] [NumberField F]

theorem q_one (v : Pl F) : 1 ≤ q v := by
  have h : v.asIdeal ≠ ⊥ := v.ne_bot
  have h2 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  unfold q
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h2

theorem nonempty_of_mean {ι : Type} {q : ι → ℝ} (h : CyclicBaseChange.A.Mean q (fun _ => 1) 1) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h0 : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    refine Tendsto.congr (fun s => ?_) h
    simp [tsum_empty]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h0)

theorem multisetTensor_finset_sum_left {κ : Type} (s : Finset κ) (b : κ → Multiset ℂ) (a : Multiset ℂ) :
    tn (∑ i ∈ s, b i) a = ∑ i ∈ s, tn (b i) a := by
  induction s using Finset.induction_on with
  | empty => simp [tn]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp [tn, Multiset.add_bind]

theorem tn_map_mul_const (b a : Multiset ℂ) (c : ℂ) :
    tn (b.map fun z => z * c) a = (tn b a).map fun z => z * c := by
  simp only [tn, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  congr 1
  funext z
  refine Multiset.map_congr rfl fun y _ => ?_
  simp only [Function.comp]
  ring

theorem map_sum' {κ : Type} (s : Finset κ) (g : κ → Multiset ℂ) (φ : ℂ → ℂ) :
    (∑ i ∈ s, g i).map φ = ∑ i ∈ s, (g i).map φ :=
  map_sum (Multiset.mapAddMonoidHom φ) g s

theorem exists_isob_sat_sum_twists {κ : Type} [Fintype κ] (f : κ → Form F) (x : κ → ℝ) :
    ∃ I : RealIsobaricSum F, ∀ (v : Pl F) (b : κ → Multiset ℂ), (∀ i, RamanujanSelberg.Sat v (f i).φ (b i)) →
      I.HasIsobaricSatakeParameters v (∑ i, (b i).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) := by
  let e := Fintype.equivFin κ
  refine ⟨⟨Fintype.card κ, f ∘ e.symm, x ∘ e.symm⟩, fun v b hb => ⟨b ∘ e.symm, fun i => hb _, ?_⟩⟩
  exact (Equiv.sum_comp e.symm fun i => (b i).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)).symm

theorem tp (hC : C2 F) (S : Finset (Pl F)) (f : Form F) (a : Out F S → Multiset ℂ) (h : Fam S f a) (k : ℕ) :
    ∃ I : RealIsobaricSum F, ∀ v : Out F S, I.HasIsobaricSatakeParameters v.1 (multisetTensorPower (a v) k) := by
  induction k with
  | zero =>
    obtain ⟨I, hI⟩ := exists_isob_sat_sum_twists (κ := Unit) (fun _ => f) (fun _ => 0)
    refine ⟨I, fun v => ?_⟩
    have h1 := hI v.1 (fun _ => a v) (fun _ => h v)
    simpa [multisetTensorPower] using h1
  | succ k ih =>
    obtain ⟨I, hI⟩ := ih
    have hh := fun i : Fin I.r => hC (I.f i) f
    choose J hJ using hh
    obtain ⟨K, hK⟩ := exists_isob_sat_sum_twists (κ := Σ i : Fin I.r, Fin (J i).r) (fun p => (J p.1).f p.2)
      (fun p => (J p.1).x p.2 + I.x p.1)
    refine ⟨K, fun v => ?_⟩
    obtain ⟨b, hb, hab⟩ := hI v
    have h2 : ∀ i, ∃ c : Fin (J i).r → Multiset ℂ, (∀ j, RamanujanSelberg.Sat v.1 ((J i).f j).φ (c j)) ∧
        tn (b i) (a v) = ∑ j, (c j).map fun z : ℂ => z * (q v.1 ^ (-(J i).x j) : ℝ) :=
      fun i => (hJ i).2.1 v.1 (b i) (a v) (hb i) (h v)
    choose c hc hbc using h2
    have h3 := hK v.1 (fun p => c p.1 p.2) (fun p => hc p.1 p.2)
    convert h3 using 1
    rw [show multisetTensorPower (a v) (k + 1) = tn (multisetTensorPower (a v) k) (a v) from rfl, hab, multisetTensor_finset_sum_left, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tn_map_mul_const, hbc i, map_sum']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    have hq : 0 < q v.1 := lt_of_lt_of_le one_pos (q_one v.1)
    simp only [Function.comp, neg_add, Real.rpow_add hq, Complex.ofReal_mul]
    ring

abbrev Cl (S : Finset (Pl F)) := {a : Out F S → Multiset ℂ // IsUnitModulusFamily a ∧ ∃ f, Fam S f a}

theorem temperedAE_of_unitary_family {S : Finset (Pl F)} {f : Form F} {a : Out F S → Multiset ℂ} (hf : Fam S f a) (ha : IsUnitModulusFamily a) :
    f.IsTemperedAtAlmostAllPlaces := by
  unfold Form.IsTemperedAtAlmostAllPlaces
  rw [Filter.eventually_cofinite]
  refine S.finite_toSet.subset fun v hv => ?_
  by_contra hS
  exact hv ⟨a ⟨v, hS⟩, hf ⟨v, hS⟩, ha ⟨v, hS⟩⟩

theorem exists_unitarySatakeFamily_tensor_decomposition (S : Finset (Pl F)) (hC : C2 F) (A B : Cl S) :
    ∃ m : Multiset (Cl S), ∀ v, m.bind (fun c => c.1 v) = tn (A.1 v) (B.1 v) := by
  obtain ⟨hA, f, hf⟩ := A.2
  obtain ⟨hB, g, hg⟩ := B.2
  obtain ⟨I, -, hI, hU⟩ := hC f g
  obtain ⟨hx, -⟩ := hU (Or.inl (temperedAE_of_unitary_family hf hA))
  have h1 : ∀ v : Out F S, ∃ b : Fin I.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat v.1 (I.f i).φ (b i)) ∧
      tn (A.1 v) (B.1 v) = ∑ i, b i := by
    intro v
    obtain ⟨b, hb, e⟩ := hI v.1 _ _ (hf v) (hg v)
    refine ⟨b, hb, ?_⟩
    have h2 : ∀ i, (b i).map (fun z : ℂ => z * (q v.1 ^ (-I.x i) : ℝ)) = b i := by
      intro i
      rw [hx i]
      simp
    simp only [h2] at e
    exact e
  choose b hb e using h1
  have hu : ∀ i, IsUnitModulusFamily fun v => b v i := by
    intro i v z hz
    have h3 : z ∈ tn (A.1 v) (B.1 v) := by
      rw [e v]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hz⟩
    obtain ⟨x, hx1, h4⟩ := Multiset.mem_bind.1 h3
    obtain ⟨y, hy1, rfl⟩ := Multiset.mem_map.1 h4
    rw [norm_mul, hA v x hx1, hB v y hy1, one_mul]
  refine ⟨Finset.univ.val.map fun i => ⟨fun v => b v i, hu i, I.f i, fun v => hb v i⟩, fun v => ?_⟩
  rw [e v, Multiset.bind_map]
  rfl

theorem exists_xs_covering_families (hF : AnalyticInputsForForms F) (hC : C2 F) (S : Finset (Pl F)) : ∃ X : ExactSatakeClassSystem (Out F S) (qo S),
    (∀ A, ∃ f : Form F, f.n = X.rk A ∧ Fam S f (X.sa A)) ∧ ∀ f a, Fam S f a → IsUnitModulusFamily a → ∃ A, X.sa A = a := by
  obtain ⟨-, h2, ⟨o, -, ho⟩, h4⟩ := hF
  obtain ⟨-, hM, -, hO, -⟩ := h4 S
  obtain ⟨v0⟩ := nonempty_of_mean hM
  choose ten hten using exists_unitarySatakeFamily_tensor_decomposition S hC
  have hd : ∀ A : Cl S, ∃ B : Cl S, ∀ v, B.1 v = (A.1 v).map conj := by
    rintro ⟨a, hu, f, hf⟩
    obtain ⟨g, -, hg⟩ := h2 f
    refine ⟨⟨fun v => (a v).map conj, ?_, g, fun v => hg v.1 _ (hf v)⟩, fun v => rfl⟩
    intro v z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [RCLike.norm_conj]
    exact hu v y hy
  choose dual hdual using hd
  refine ⟨{ C := Cl S, rk := fun A => (A.1 v0).card, sa := fun A => A.1,
            one := ⟨fun _ => {1}, ?_, o, fun v => ho v.1⟩, dual := dual, ten := ten,
            card := ?_, pos := ?_, one_sa := fun _ => rfl, dual_sa := hdual, tensor_satake := hten, orth := ?_ }, ?_, ?_⟩
  · intro v z hz
    rw [Multiset.mem_singleton.1 hz]
    simp
  · rintro ⟨a, hu, f, hf⟩ v
    exact ⟨(hf v).1.trans (hf v0).1.symm, hu v⟩
  · rintro ⟨a, hu, f, hf⟩
    show 0 < (a v0).card
    rw [(hf v0).1]
    exact f.pos
  · rintro ⟨a, hu, f, hf⟩ ⟨c, hu', g, hg⟩
    have h5 := hO f g a c hf hg hu hu'
    by_cases h : a = c
    · subst h
      simpa using h5
    · have h6 : ¬ ((⟨a, hu, f, hf⟩ : Cl S) = ⟨c, hu', g, hg⟩) := fun e => h (congrArg Subtype.val e)
      rw [if_neg h] at h5
      rw [if_neg h6]
      exact h5
  · rintro ⟨a, hu, f, hf⟩
    exact ⟨f, (hf v0).1.symm, hf⟩
  · intro f a hf hu
    exact ⟨⟨a, hu, f, hf⟩, rfl⟩

end SatakeSystemMeans
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace SatakeSystemMeans
variable {F : Type} [Field F] [NumberField F]

def LogPoleNormaliser (s : ℝ) : ℝ := Real.log (1 / (s - 1))
def rr (S : Finset (Pl F)) (A : Set (Pl F)) (s : ℝ) : ℝ :=
  (∑' v : Out F S, (if v.1 ∈ A then (1 : ℝ) else 0) * q v.1 ^ (-s)) / LogPoleNormaliser s
def hh (A : Set (Pl F)) (s : ℝ) : ℝ≥0∞ :=
  (∑' v : A, ENNReal.ofReal (q v.1 ^ (-s))) / ENNReal.ofReal (Real.log (1 / (s - 1)))

theorem logPoleNormaliser_pos {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : 0 < LogPoleNormaliser s :=
  Real.log_pos (one_lt_one_div (by linarith) (by linarith))

theorem tendsto_logPoleNormaliser_atTop : Tendsto LogPoleNormaliser (𝓝[>] 1) atTop := by
  have h1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    have h3 : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_id.sub_const (1 : ℝ) : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)))
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h3.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with s hs; simpa using hs)
  have h2 := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)
  refine h2.congr fun s => ?_
  simp [LogPoleNormaliser, Function.comp, one_div]

theorem term_le (v : Pl F) {s : ℝ} (hs : 0 ≤ s) : q v ^ (-s) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (q_one v) (by linarith)

theorem ind_nonneg (A : Set (Pl F)) (v : Pl F) (s : ℝ) : 0 ≤ (if v ∈ A then (1 : ℝ) else 0) * q v ^ (-s) :=
  mul_nonneg (by split_ifs <;> norm_num) (Real.rpow_nonneg (le_trans zero_le_one (q_one v)) _)

theorem ind_le (A : Set (Pl F)) (v : Pl F) (s : ℝ) : (if v ∈ A then (1 : ℝ) else 0) * q v ^ (-s) ≤ q v ^ (-s) := by
  have h := Real.rpow_nonneg (le_trans zero_le_one (q_one v)) (-s)
  split_ifs <;> linarith

theorem compl_eq (S : Finset (Pl F)) (G : Pl F → ℝ≥0∞) :
    ∑' v : ((S : Set (Pl F))ᶜ : Set (Pl F)), G v = ∑' v : Out F S, G v.1 := rfl

theorem split (S : Finset (Pl F)) (hP : CyclicBaseChange.A.IsSummableNormSystem (qo S)) (A : Set (Pl F)) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ≥0∞, C ≤ S.card ∧ ∑' v : A, ENNReal.ofReal (q v.1 ^ (-s)) =
      C + ENNReal.ofReal (∑' v : Out F S, (if v.1 ∈ A then (1 : ℝ) else 0) * q v.1 ^ (-s)) := by
  let G : Pl F → ℝ≥0∞ := A.indicator fun v => ENNReal.ofReal (q v ^ (-s))
  have e1 : ∑' v : A, ENNReal.ofReal (q v.1 ^ (-s)) = ∑' v, G v :=
    tsum_subtype A (fun v => ENNReal.ofReal (q v ^ (-s)))
  have e2 : ∑' v : (S : Set (Pl F)), G v + ∑' v : ((S : Set (Pl F))ᶜ : Set (Pl F)), G v = ∑' v, G v := by
    rw [tsum_subtype, tsum_subtype, ← ENNReal.tsum_add]
    exact tsum_congr fun v => Set.indicator_self_add_compl_apply _ _ _
  refine ⟨∑' v : (S : Set (Pl F)), G v, ?_, ?_⟩
  · rw [Finset.tsum_subtype' S G]
    calc ∑ v ∈ S, G v ≤ ∑ v ∈ S, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [G, Set.indicator]
          split_ifs
          · exact ENNReal.ofReal_le_one.2 (term_le v (by linarith))
          · exact zero_le_one
      _ = S.card := by simp
  · rw [e1, ← e2, compl_eq]
    congr 1
    have hsum : Summable fun v : Out F S => (if v.1 ∈ A then (1 : ℝ) else 0) * q v.1 ^ (-s) :=
      Summable.of_nonneg_of_le (fun v => ind_nonneg A v.1 s) (fun v => ind_le A v.1 s) (hP.2 s hs)
    rw [ENNReal.ofReal_tsum_of_nonneg (f := fun v : Out F S => (if v.1 ∈ A then (1 : ℝ) else 0) * q v.1 ^ (-s))
      (fun v => ind_nonneg A v.1 s) hsum]
    refine tsum_congr fun v => ?_
    by_cases h : v.1 ∈ A
    · simp only [G, Set.indicator_of_mem h, if_pos h, one_mul]
    · simp only [G, Set.indicator_of_notMem h, if_neg h, zero_mul, ENNReal.ofReal_zero]

theorem key (S : Finset (Pl F)) (hP : CyclicBaseChange.A.IsSummableNormSystem (qo S)) (A : Set (Pl F)) :
    ∀ᶠ s in 𝓝[>] (1 : ℝ), ENNReal.ofReal (rr S A s) ≤ hh A s ∧
      hh A s ≤ ENNReal.ofReal (rr S A s) + ENNReal.ofReal (S.card / LogPoleNormaliser s) := by
  filter_upwards [Ioo_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with s hs
  obtain ⟨C, hC, e⟩ := split S hP A hs.1
  have hL := logPoleNormaliser_pos hs.1 hs.2
  unfold LogPoleNormaliser at hL
  unfold hh rr LogPoleNormaliser
  rw [e, add_comm C, ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hL]
  refine ⟨le_self_add, add_le_add le_rfl ?_⟩
  rw [ENNReal.ofReal_div_of_pos hL]
  gcongr
  simpa using hC
end SatakeSystemMeans
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace SatakeSystemMeans
variable {F : Type} [Field F] [NumberField F]

theorem rr_nonneg_of_one_lt_of_lt_two (S : Finset (Pl F)) (A : Set (Pl F)) {s : ℝ} (h1 : 1 < s) (h2 : s < 2) : 0 ≤ rr S A s :=
  div_nonneg (tsum_nonneg fun v => ind_nonneg A v.1 s) (logPoleNormaliser_pos h1 h2).le

theorem mean_iff (S : Finset (Pl F)) (A : Set (Pl F)) (m : ℂ) :
    CyclicBaseChange.A.Mean (qo S) (fun p => if p ∈ {v : Out F S | v.1 ∈ A} then 1 else 0) m ↔
      Tendsto (fun s => ((rr S A s : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 m) := by
  unfold CyclicBaseChange.A.Mean
  have e : ∀ s : ℝ, (∑' v : Out F S, (if v ∈ {v : Out F S | v.1 ∈ A} then (1 : ℂ) else 0) *
      ((qo S v ^ (-s) : ℝ) : ℂ)) / ((Real.log (s - 1)⁻¹ : ℝ) : ℂ) = ((rr S A s : ℝ) : ℂ) := by
    intro s
    unfold rr LogPoleNormaliser
    rw [one_div, Complex.ofReal_div, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun v => ?_
    by_cases h : v.1 ∈ A
    · have h' : v ∈ {v : Out F S | v.1 ∈ A} := h
      rw [if_pos h', if_pos h]
      simp
    · have h' : v ∉ {v : Out F S | v.1 ∈ A} := h
      rw [if_neg h', if_neg h]
      simp
  simp only [e]

theorem tendsto_ofReal_nhdsGT_one_iff (r : ℝ → ℝ) (x : ℝ) :
    Tendsto (fun s => (r s : ℂ)) (𝓝[>] 1) (𝓝 (x : ℂ)) ↔ Tendsto r (𝓝[>] 1) (𝓝 x) := by
  constructor
  · intro h
    have h2 := (Complex.continuous_re.tendsto _).comp h
    exact h2.congr fun s => Complex.ofReal_re (r s)
  · intro h
    exact (Complex.continuous_ofReal.tendsto _).comp h

theorem limsup_zero {f : ℝ → ℝ≥0∞} (h : limsup f (𝓝[>] 1) = 0) : Tendsto f (𝓝[>] 1) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hl : limsup f (𝓝[>] 1) < ε := h ▸ hε
  exact (eventually_lt_of_limsup_lt hl).mono fun x hx => hx.le

theorem err_zero (S : Finset (Pl F)) :
    Tendsto (fun s => ENNReal.ofReal (S.card / LogPoleNormaliser s)) (𝓝[>] 1) (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (Tendsto.div_atTop (tendsto_const_nhds (x := (S.card : ℝ))) tendsto_logPoleNormaliser_atTop)
  rwa [ENNReal.ofReal_zero] at h

theorem squeeze (S : Finset (Pl F)) (hP : CyclicBaseChange.A.IsSummableNormSystem (qo S)) (A : Set (Pl F)) (x : ℝ)
    (h : Tendsto (rr S A) (𝓝[>] 1) (𝓝 x)) : Tendsto (hh A) (𝓝[>] 1) (𝓝 (ENNReal.ofReal x)) := by
  have h4 := ENNReal.tendsto_ofReal h
  have h5 := h4.add (err_zero S)
  rw [add_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h5 ((key S hP A).mono fun s hs => hs.1)
    ((key S hP A).mono fun s hs => hs.2)

theorem ind_all (S : Finset (Pl F)) (A : Set (Pl F)) (h : ∀ p : Out F S, p.1 ∈ A) :
    (fun p : Out F S => if p ∈ {v : Out F S | v.1 ∈ A} then (1 : ℂ) else 0) = fun _ => 1 :=
  funext fun p => if_pos (h p)

theorem ud (S : Finset (Pl F)) (hP : CyclicBaseChange.A.IsSummableNormSystem (qo S)) (hM : CyclicBaseChange.A.Mean (qo S) (fun _ => 1) 1) :
    (∀ A : Set (Pl F), upperDens A = 0 ↔ DirichletDensityZero (qo S) {v | v.1 ∈ A}) ∧
      upperDens (Set.univ : Set (Pl F)) = 1 := by
  refine ⟨fun A => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have h1 : Tendsto (hh A) (𝓝[>] 1) (𝓝 0) := limsup_zero h
    have h2 : Tendsto (fun s => ENNReal.ofReal (rr S A s)) (𝓝[>] 1) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (Eventually.of_forall fun _ => bot_le) ((key S hP A).mono fun s hs => hs.1)
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    rw [ENNReal.toReal_zero] at h3
    have h4 : Tendsto (rr S A) (𝓝[>] 1) (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with s hs
      exact ENNReal.toReal_ofReal (rr_nonneg_of_one_lt_of_lt_two S A hs.1 hs.2)
    have h5 := (tendsto_ofReal_nhdsGT_one_iff _ 0).2 h4
    rw [Complex.ofReal_zero] at h5
    exact (mean_iff S A 0).2 h5
  · have h1 := (mean_iff S A 0).1 h
    rw [← Complex.ofReal_zero] at h1
    have h2 := squeeze S hP A 0 ((tendsto_ofReal_nhdsGT_one_iff _ 0).1 h1)
    rw [ENNReal.ofReal_zero] at h2
    exact h2.limsup_eq
  · have h1 := (mean_iff S Set.univ 1).1 (by rw [ind_all S Set.univ fun _ => trivial]; exact hM)
    rw [← Complex.ofReal_one] at h1
    have h2 := squeeze S hP _ 1 ((tendsto_ofReal_nhdsGT_one_iff _ 1).1 h1)
    rw [ENNReal.ofReal_one] at h2
    exact h2.limsup_eq

end SatakeSystemMeans
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange

theorem xsAll : SatakeSystemsAndTensorProducts :=
  ⟨fun _ _ _ hF hC S => SatakeSystemMeans.exists_xs_covering_families hF hC S, fun _ _ _ hC S f a h k => SatakeSystemMeans.tp hC S f a h k⟩

theorem equidistributionAllRanks_holds : AllUpperDensityComparison := fun _ _ _ _ S hP hM => SatakeSystemMeans.ud S hP hM

theorem temperednessImplication_holds : TemperednessImplication := by
  intro hT hFI hB hX hU hA F _ _ _ f S t hn hs hG
  obtain ⟨hJ, -, -, h4⟩ := hFI F
  obtain ⟨hP, hM, hSum, -, -⟩ := h4 S
  have hC2 : C2 F := (hT F).1
  have hfam : Fam S f (fun v => Finset.univ.val.map (t v.1)) := fun v => hs v.1 v.2
  obtain ⟨v0⟩ := SatakeSystemMeans.nonempty_of_mean hM
  have hk : ∀ k, ∃ (r : ℕ) (m : Fin r → ℕ) (x : Fin r → ℝ) (b : Fin r → Out F S → Multiset ℂ), ∀ p,
      (∀ i, (b i p).card = m i ∧ JacquetShalikaBound₃ (qo S p) (b i p)) ∧ multisetTensorPower (Finset.univ.val.map fun i => t p.1 i) k =
        ∑ i, (b i p).map fun z : ℂ => z * (qo S p ^ (-x i) : ℝ) := by
    intro k
    obtain ⟨I, hI⟩ := hX.2 F hC2 S f _ hfam k
    have h5 : ∀ p : Out F S, ∃ b : Fin I.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat p.1 (I.f i).φ (b i)) ∧
        multisetTensorPower (Finset.univ.val.map fun i => t p.1 i) k = ∑ i, (b i).map fun z : ℂ => z * (q p.1 ^ (-I.x i) : ℝ) :=
      fun p => hI p
    choose b hb e using h5
    exact ⟨I.r, fun i => (I.f i).n, I.x, fun i p => b p i,
      fun p => ⟨fun i => ⟨(hb p i).1, hJ _ _ _ (hb p i)⟩, e p⟩⟩
  have main := hA (Out F S) (qo S) f.n (fun p => t p.1) hP hM (fun p => hJ f p.1 _ (hs p.1 p.2))
    (fun s h1 => hSum f _ hfam s h1) hk
  rcases main with h | ⟨β, h0, h1, h2⟩
  · refine ⟨(hT F).2.1 f (Or.inl ⟨v0.1, _, hs v0.1 v0.2, fun z hz => ?_⟩), fun v hv i => h ⟨v, hv⟩ i⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact h v0 i
  · exfalso
    have z := hG β h0 h1
    have d := ((hU F hB S hP hM).1 _).1 z
    unfold DirichletDensityZero at d
    rw [SatakeSystemMeans.ind_all S (Rel S t β) fun p => ⟨p.2, h2 p⟩] at d
    exact zero_ne_one (tendsto_nhds_unique d hM)

end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace SatakeSystemExistence
variable {F : Type} [Field F] [NumberField F]

theorem inf_card (τ : F →+* ℂ) {n : ℕ} (φ : G F n → ℂ) (l : Multiset ℂ) (h : HasInfinitesimalCharacter τ φ l) : l.card = n := by
  by_cases hr : (InfinitePlace.mk τ).IsReal
  · exact (h.1 (ringEquivRealOfIsReal hr)).1
  · have c := not_isReal_iff_isComplex.1 hr
    have cE : Continuous (ringEquivComplexOfIsComplex c) := (isometry_extensionEmbedding _).continuous
    have eE : ∀ x : F, ringEquivComplexOfIsComplex c (algebraMap F _ x) = (InfinitePlace.mk τ).embedding x :=
      fun x => extensionEmbedding_coe _ _
    by_cases t : τ = (InfinitePlace.mk τ).embedding
    · exact (h.2 _ cE fun x => (eE x).trans (DFunLike.congr_fun t x).symm).1
    · have t' : ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ :=
        (mk_eq_iff.1 (mk_embedding (InfinitePlace.mk τ))).resolve_left fun q => t q.symm
      refine (h.2 ((ringEquivComplexOfIsComplex c).trans starRingAut)
        (Complex.continuous_conj.comp cE) fun x => ?_).1
      have q := DFunLike.congr_fun t' x
      rw [ComplexEmbedding.conjugate_coe_eq, ← eE x] at q
      exact q

theorem opt_hs {α E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (f : Option α → E) {T : E} (h : HasSum (fun a => f (some a)) T) : HasSum f (f none + T) := by
  have h1 : HasSum (fun o : Option α => o.elim 0 (fun a => f (some a))) T := by
    refine ((Option.some_injective α).hasSum_iff ?_).1 h
    intro x hx
    cases x with
    | none => rfl
    | some a => exact absurd ⟨a, rfl⟩ hx
  have h2 : HasSum (fun o : Option α => if o = none then f none else 0) (f none) := hasSum_ite_eq none (f none)
  have e : f = fun o : Option α => (if o = none then f none else 0) + o.elim 0 (fun a => f (some a)) := by
    funext x
    cases x <;> simp
  rw [e]
  simpa using h2.add h1

theorem places_x (S : Finset (Pl F)) (hP : CyclicBaseChange.A.IsSummableNormSystem (qo S)) : CyclicBaseChange.A.IsSummableNormSystem (qx S) := by
  refine ⟨fun o => ?_, fun s hs => ?_⟩
  · cases o with
    | none => exact le_rfl
    | some v => exact hP.1 v
  · exact (opt_hs (fun o => qx S o ^ (-s)) (hP.2 s hs).hasSum).summable

theorem log_top : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop :=
  SatakeSystemMeans.tendsto_logPoleNormaliser_atTop.congr fun s => by simp [SatakeSystemMeans.LogPoleNormaliser, one_div]

theorem small (c : ℂ) :
    Tendsto (fun s : ℝ => c * (((2 : ℝ) ^ (-s) : ℝ) : ℂ) / (Real.log (s - 1)⁻¹ : ℝ)) (𝓝[>] 1) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s => ‖c‖ / Real.log (s - 1)⁻¹) ?_
    (Tendsto.div_atTop tendsto_const_nhds log_top)
  filter_upwards [Ioo_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with s hs
  have hL : 0 < Real.log (s - 1)⁻¹ := by
    have := SatakeSystemMeans.logPoleNormaliser_pos hs.1 hs.2
    simpa [SatakeSystemMeans.LogPoleNormaliser, one_div] using this
  have h1 : (2 : ℝ) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [hs.1])
  have h0 : 0 ≤ (2 : ℝ) ^ (-s) := Real.rpow_nonneg zero_le_two _
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0, Real.norm_of_nonneg hL.le]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) h1

theorem mean_opt (S : Finset (Pl F)) (hP : CyclicBaseChange.A.IsSummableNormSystem (qo S)) (g : Option (Out F S) → ℂ) (m : ℂ) (C : ℝ)
    (hg : ∀ v, ‖g (some v)‖ ≤ C) (h : CyclicBaseChange.A.Mean (qo S) (fun v => g (some v)) m) : CyclicBaseChange.A.Mean (qx S) g m := by
  unfold CyclicBaseChange.A.Mean at h ⊢
  have h2 := (small (g none)).add h
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : (1 : ℝ) < s := hs
  have hsum : Summable fun v : Out F S => g (some v) * ((qo S v ^ (-s) : ℝ) : ℂ) := by
    refine Summable.of_norm_bounded (g := fun v => C * qo S v ^ (-s)) ((hP.2 s hs1).mul_left C) fun v => ?_
    have h0 : 0 ≤ qo S v ^ (-s) := Real.rpow_nonneg (le_trans zero_le_two (hP.1 v)) _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hg v) h0
  have e := (opt_hs (fun o => g o * ((qx S o ^ (-s) : ℝ) : ℂ)) hsum.hasSum).tsum_eq
  rw [e, add_div]
  rfl

end SatakeSystemExistence
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace SatakeSystemExistence
variable {F : Type} [Field F] [NumberField F]

def Mem (S : Finset (Pl F)) (τ : F →+* ℂ) (H : AddSubgroup ℂ) (a : Out F S → Multiset ℂ) (f : Form F)
    (l : Multiset ℂ) : Prop := Fam S f a ∧ HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, z ∈ H

abbrev Cx (S : Finset (Pl F)) (τ : F →+* ℂ) (H : AddSubgroup ℂ) :=
  {a : Out F S → Multiset ℂ // IsUnitModulusFamily a ∧ ∃ f l, Mem S τ H a f l}

variable {S : Finset (Pl F)} {τ : F →+* ℂ} {H : AddSubgroup ℂ}

def fo (A : Cx S τ H) : Form F := A.2.2.choose
def li (A : Cx S τ H) : Multiset ℂ := A.2.2.choose_spec.choose
theorem mem_fo_li (A : Cx S τ H) : Mem S τ H A.1 (fo A) (li A) := A.2.2.choose_spec.choose_spec

theorem infinitesimalChar_eq_of_family (h2 : InfinitesimalCharacterProperties F) (A : Cx S τ H) {f : Form F} {l : Multiset ℂ} (h : Fam S f A.1) (hl : HasInfinitesimalCharacter τ f.φ l) :
    li A = l :=
  (h2 τ).1 S _ _ _ _ _ (mem_fo_li A).1 h (mem_fo_li A).2.1 hl

theorem card_infinitesimalChar (A : Cx S τ H) : (li A).card = (fo A).n := inf_card τ _ _ (mem_fo_li A).2.1

def cc (χ : AddChar ℂ Circle) (z : ℂ) : ℂ := (χ z : ℂ)

theorem tn_map_addChar_eq_map_bind (χ : AddChar ℂ Circle) (l l' : Multiset ℂ) :
    tn (l.map (cc χ)) (l'.map (cc χ)) = (l.bind fun z => l'.map (z + ·)).map (cc χ) := by
  simp only [tn, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  congr 1
  funext z
  refine Multiset.map_congr rfl fun y _ => ?_
  simp [cc, AddChar.map_add_eq_mul]

theorem cc_neg (χ : AddChar ℂ Circle) (z : ℂ) : cc χ (-z) = conj (cc χ z) := by
  unfold cc
  rw [AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem exists_tensor_decomposition_infinitesimalChar (hC : C2 F) (h2 : InfinitesimalCharacterProperties F) (χ : AddChar ℂ Circle) (A B : Cx S τ H) :
    ∃ m : Multiset (Cx S τ H), (∀ v, m.bind (fun c => c.1 v) = tn (A.1 v) (B.1 v)) ∧
      m.bind (fun c => (li c).map (cc χ)) = tn ((li A).map (cc χ)) ((li B).map (cc χ)) := by
  have hA := A.2.1
  have hB := B.2.1
  obtain ⟨hf, hlf, hHf⟩ := mem_fo_li A
  obtain ⟨hg, hlg, hHg⟩ := mem_fo_li B
  obtain ⟨I, -, hI, hU⟩ := hC (fo A) (fo B)
  obtain ⟨hx, hinf⟩ := hU (Or.inl (SatakeSystemMeans.temperedAE_of_unitary_family hf hA))
  obtain ⟨c, hc, ec⟩ := hinf τ _ _ hlf hlg
  have hc0 : ∀ i, (c i).map (fun z : ℂ => z + (I.x i : ℂ)) = c i := by
    intro i
    rw [hx i]
    simp
  simp only [hc0] at ec
  have h1 : ∀ v : Out F S, ∃ b : Fin I.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat v.1 (I.f i).φ (b i)) ∧
      tn (A.1 v) (B.1 v) = ∑ i, b i := by
    intro v
    obtain ⟨b, hb, e⟩ := hI v.1 _ _ (hf v) (hg v)
    refine ⟨b, hb, ?_⟩
    have h3 : ∀ i, (b i).map (fun z : ℂ => z * (q v.1 ^ (-I.x i) : ℝ)) = b i := by
      intro i
      rw [hx i]
      simp
    simp only [h3] at e
    exact e
  choose b hb e using h1
  have hu : ∀ i, IsUnitModulusFamily fun v => b v i := by
    intro i v z hz
    have h3 : z ∈ tn (A.1 v) (B.1 v) := by
      rw [e v]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hz⟩
    obtain ⟨x, hx1, h4⟩ := Multiset.mem_bind.1 h3
    obtain ⟨y, hy1, rfl⟩ := Multiset.mem_map.1 h4
    rw [norm_mul, hA v x hx1, hB v y hy1, one_mul]
  have hcH : ∀ i, ∀ z ∈ c i, z ∈ H := by
    intro i z hz
    have h3 : z ∈ (li A).bind fun z => (li B).map (z + ·) := by
      rw [ec]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hz⟩
    obtain ⟨x, hx1, h4⟩ := Multiset.mem_bind.1 h3
    obtain ⟨y, hy1, rfl⟩ := Multiset.mem_map.1 h4
    exact H.add_mem (hHf x hx1) (hHg y hy1)
  let E : Fin I.r → Cx S τ H := fun i => ⟨fun v => b v i, hu i, I.f i, c i, fun v => hb v i, hc i, hcH i⟩
  have hE : ∀ i, li (E i) = c i := fun i => infinitesimalChar_eq_of_family h2 (E i) (f := I.f i) (fun v => hb v i) (hc i)
  refine ⟨Finset.univ.val.map E, fun v => ?_, ?_⟩
  · rw [e v, Multiset.bind_map]
    rfl
  · rw [tn_map_addChar_eq_map_bind, ec, Multiset.bind_map, SatakeSystemMeans.map_sum']
    simp only [hE]
    rfl

theorem dual_ex (h2 : InfinitesimalCharacterProperties F) (A : Cx S τ H) :
    ∃ B : Cx S τ H, (∀ v, B.1 v = (A.1 v).map conj) ∧ li B = (li A).map (-·) := by
  obtain ⟨hf, hl, hH⟩ := mem_fo_li A
  obtain ⟨g, -, hs, hi⟩ := (h2 τ).2.1 (fo A) (li A) hl
  have hg : Fam S g fun v => (A.1 v).map conj := fun v => hs v.1 _ (hf v)
  have hu : IsUnitModulusFamily fun v => (A.1 v).map conj := by
    intro v z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [RCLike.norm_conj]
    exact A.2.1 v y hy
  have hH' : ∀ z ∈ (li A).map (-·), z ∈ H := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    exact H.neg_mem (hH y hy)
  exact ⟨⟨fun v => (A.1 v).map conj, hu, g, _, hg, hi, hH'⟩, fun _ => rfl,
    infinitesimalChar_eq_of_family h2 ⟨fun v => (A.1 v).map conj, hu, g, _, hg, hi, hH'⟩ hg hi⟩

theorem one_ex (h2 : InfinitesimalCharacterProperties F) : ∃ O : Cx S τ H, (∀ v, O.1 v = {1}) ∧ li O = {0} := by
  obtain ⟨o, -, ho, hi⟩ := (h2 τ).2.2
  have hg : Fam S o fun _ => {1} := fun v => ho v.1
  have hu : IsUnitModulusFamily fun _ : Out F S => ({1} : Multiset ℂ) := by
    intro v z hz
    rw [Multiset.mem_singleton.1 hz]
    simp
  have hH : ∀ z ∈ ({0} : Multiset ℂ), z ∈ H := by
    intro z hz
    rw [Multiset.mem_singleton.1 hz]
    exact H.zero_mem
  exact ⟨⟨fun _ => {1}, hu, o, _, hg, hi, hH⟩, fun _ => rfl, infinitesimalChar_eq_of_family h2 ⟨fun _ => {1}, hu, o, _, hg, hi, hH⟩ hg hi⟩

theorem sum_le (a : Multiset ℂ) (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.sum‖ ≤ a.card := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have h2 := h x (Multiset.mem_cons_self x s)
    have h3 := norm_add_le x s.sum
    push_cast
    linarith

end SatakeSystemExistence
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace SatakeSystemExistence
variable {F : Type} [Field F] [NumberField F]

theorem exists_satakeSystem_infinitesimalChar (hF : AnalyticInputsForForms F) (hC : C2 F) (h2 : InfinitesimalCharacterProperties F) (S : Finset (Pl F)) (τ : F →+* ℂ) (H : AddSubgroup ℂ)
    (χ : AddChar ℂ Circle) : ∃ (X : ExactSatakeClassSystem (Option (Out F S)) (qx S)) (inf : X.C → Multiset ℂ),
    (∀ A, X.sa A none = (inf A).map (fun z => (χ z : ℂ)) ∧ (∀ z ∈ inf A, z ∈ H) ∧
      ∃ f : Form F, f.n = X.rk A ∧ Fam S f (fun v => X.sa A (some v)) ∧ HasInfinitesimalCharacter τ f.φ (inf A)) ∧
    ∀ (f : Form F) a l, Fam S f a → IsUnitModulusFamily a → HasInfinitesimalCharacter τ f.φ l → (∀ z ∈ l, z ∈ H) →
      ∃ A, (∀ v, X.sa A (some v) = a v) ∧ inf A = l := by
  obtain ⟨-, -, -, h4⟩ := hF
  obtain ⟨hP, -, -, hO, -⟩ := h4 S
  choose ten hten1 hten2 using exists_tensor_decomposition_infinitesimalChar (S := S) (τ := τ) (H := H) hC h2 χ
  choose dual hdual1 hdual2 using dual_ex (S := S) (τ := τ) (H := H) h2
  obtain ⟨O, hO1, hO2⟩ := one_ex (S := S) (τ := τ) (H := H) h2
  refine ⟨{ C := Cx S τ H, rk := fun A => (fo A).n, sa := fun A o => o.elim ((li A).map (cc χ)) A.1,
            one := O, dual := dual, ten := ten, card := ?_, pos := fun A => (fo A).pos, one_sa := ?_,
            dual_sa := ?_, tensor_satake := ?_, orth := ?_ }, li,
    fun A => ⟨rfl, (mem_fo_li A).2.2, fo A, rfl, (mem_fo_li A).1, (mem_fo_li A).2.1⟩, ?_⟩
  · intro (A : Cx S τ H) o
    cases o with
    | none =>
      refine ⟨(Multiset.card_map _ _).trans (card_infinitesimalChar A), fun z hz => ?_⟩
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hz
      exact Circle.norm_coe _
    | some v => exact ⟨((mem_fo_li A).1 v).1, A.2.1 v⟩
  · intro o
    cases o with
    | none =>
      show (li O).map (cc χ) = {1}
      rw [hO2]
      simp [cc]
    | some v => exact hO1 v
  · intro (A : Cx S τ H) o
    cases o with
    | none =>
      show (li (dual A)).map (cc χ) = ((li A).map (cc χ)).map conj
      rw [hdual2, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => cc_neg χ z
    | some v => exact hdual1 A v
  · intro (A : Cx S τ H) (B : Cx S τ H) o
    cases o with
    | none => exact hten2 A B
    | some v => exact hten1 A B v
  · intro (A : Cx S τ H) (B : Cx S τ H)
    have h5 := hO (fo A) (fo B) A.1 B.1 (mem_fo_li A).1 (mem_fo_li B).1 A.2.1 B.2.1
    refine mean_opt S hP _ _ (((fo A).n * (fo B).n : ℕ)) (fun v => ?_) ?_
    · show ‖(A.1 v).sum * conj (B.1 v).sum‖ ≤ _
      rw [norm_mul, RCLike.norm_conj]
      have a1 := sum_le _ (A.2.1 v)
      have b1 := sum_le _ (B.2.1 v)
      rw [((mem_fo_li A).1 v).1] at a1
      rw [((mem_fo_li B).1 v).1] at b1
      push_cast
      exact mul_le_mul a1 b1 (norm_nonneg _) (Nat.cast_nonneg _)
    · by_cases h : A = B
      · subst h
        rw [if_pos rfl] at h5
        rw [if_pos rfl]
        exact h5
      · have h6 : A.1 ≠ B.1 := fun e => h (Subtype.ext e)
        rw [if_neg h6] at h5
        rw [if_neg h]
        exact h5
  · intro f a l hf hu hl hH
    exact ⟨⟨a, hu, f, l, hf, hl, hH⟩, fun v => rfl, infinitesimalChar_eq_of_family h2 ⟨a, hu, f, l, hf, hl, hH⟩ hf hl⟩

end SatakeSystemExistence

theorem xsInfAll : AllSatakeSystemInfinitesimalChar := by
  intro F _ _ hB hF h2 hC S τ H χ
  obtain ⟨hP, hM, -, -, -⟩ := hF.2.2.2 S
  refine ⟨SatakeSystemExistence.places_x S hP, SatakeSystemExistence.mean_opt S hP _ _ 1 (by simp) hM,
    fun A h => SatakeSystemExistence.mean_opt S hP _ _ 1 (fun v => ?_) h, SatakeSystemExistence.exists_satakeSystem_infinitesimalChar hF hC h2 S τ H χ⟩
  split_ifs <;> simp

end SchurFunctorLifts
end
end
