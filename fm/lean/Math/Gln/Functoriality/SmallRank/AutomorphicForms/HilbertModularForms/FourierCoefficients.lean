import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.SerreConjecture
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
section mat
variable {A : Type} [CommRing A]
def nn (x : A) : GL (Fin 2) A := ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
def dd (a d : Aˣ) : GL (Fin 2) A := ⟨!![a, 0; 0, d], !![↑a⁻¹, 0; 0, ↑d⁻¹], by simp [one_fin_two], by simp [one_fin_two]⟩
end mat
variable (F : Type) [Field F] [NumberField F]
abbrev FiniteAdelicGL2₂ : Type := GL (Fin 2) (FiniteAdeles₄ F)
abbrev Pt : Type := RP F → ℂ
abbrev FourierCoefficientFamily : Type := FiniteAdelicGL2₂ F → F → ℂ
variable {F}
def ι : GL (Fin 2) F →* FiniteAdelicGL2₂ F := GeneralLinearGroup.map (algebraMap F (FiniteAdeles₄ F))
def localToFiniteAdelicGL2₂ (v : RamanujanSelberg.Pl F) : GLv (Fin 2) v →* FiniteAdelicGL2₂ F := Units.map (jM v)
def Up (z : Pt F) : Prop := ∀ w, 0 < (z w).im
def Pos (x : F) : Prop := ∀ w, 0 < reE w x
def moebiusAction₃ (g : GL (Fin 2) ℝ) (s : ℂ) : ℂ := (g.val 0 0 * s + g.val 0 1) / (g.val 1 0 * s + g.val 1 1)
def jj (g : GL (Fin 2) ℝ) (s : ℂ) : ℂ := (g.val 1 0 * s + g.val 1 1) / (√g.val.det : ℝ)
def re2 (γ : GL (Fin 2) F) (w : RP F) : GL (Fin 2) ℝ := GeneralLinearGroup.map (reE w) γ
def act (g : RP F → GL (Fin 2) ℝ) (z : Pt F) : Pt F := fun w => moebiusAction₃ (g w) (z w)
def jk (k : ℕ) (g : RP F → GL (Fin 2) ℝ) (z : Pt F) : ℂ := (∏ w, jj (g w) (z w)) ^ k
def ee (ξ : F) (z : Pt F) : ℂ := exp (2 * Real.pi * I * ∑ w, (reE w ξ : ℂ) * z w)
def ser (c : F → ℂ) (z : Pt F) : ℂ := ∑' ξ, c ξ * ee ξ z
def HasPolynomialGrowthCoeffs (c : F → ℂ) : Prop := ∃ (N A : ℕ) (C : ℝ), 0 < N ∧ ∀ ξ, (c ξ ≠ 0 → (ξ = 0 ∨ Pos ξ) ∧ IsIntegral ℤ ((N : F) * ξ)) ∧
  ‖c ξ‖ ≤ C * (1 + ∑ w, |reE w ξ|) ^ A
def IsParallelWeightModularForm (k : ℕ) (a : FourierCoefficientFamily F) : Prop := (∀ g, HasPolynomialGrowthCoeffs (a g)) ∧ ∀ γ : GL (Fin 2) F, Pos γ.val.det → ∀ g z, Up z →
  ser (a (ι γ * g)) (act (re2 γ) z) = jk k (re2 γ) z * ser (a g) z
def Lev (S : Finset (RamanujanSelberg.Pl F)) (K : Subgroup (FiniteAdelicGL2₂ F)) : Prop := IsOpen (K : Set (FiniteAdelicGL2₂ F)) ∧ ∀ v ∉ S, (∀ u ∈ RamanujanSelberg.KO v 2, localToFiniteAdelicGL2₂ v u ∈ K) ∧
  ∀ u ∈ K, GeneralLinearGroup.map (ev v) u ∈ RamanujanSelberg.KO v 2
def IsHilbertCuspForm (k : ℕ) (K : Subgroup (FiniteAdelicGL2₂ F)) (ω : (FiniteAdeles₄ F)ˣ →* ℂˣ) (a : FourierCoefficientFamily F) : Prop := IsParallelWeightModularForm k a ∧ (∀ g, a g 0 = 0) ∧
  (∀ u ∈ K, ∀ g, a (g * u) = a g) ∧ ∀ z g, a (dd z z * g) = (ω z : ℂ) • a g
def ab (y : (FiniteAdeles₄ F)ˣ) : ℝ := ∏ᶠ v, ‖ev v y.val‖
def AA (k : ℕ) (a : FourierCoefficientFamily F) (y : (FiniteAdeles₄ F)ˣ) : ℂ := a (dd y 1) 1 / ((√(ab y) : ℝ) : ℂ) ^ k
def at1 (v : RamanujanSelberg.Pl F) (x : (Fv F v)ˣ) : (FiniteAdeles₄ F)ˣ := (localIdeleEmbedding₂ v x).2
def TT {H : Type} [Group H] {V : Type} [AddCommMonoid V] (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (j : GLv (Fin 2) v →* H) (φ : H → V) (g : H) : V :=
  (∑ᶠ b : 𝓞 F ⧸ v.asIdeal, φ (g * j (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1))) + φ (g * j (dd 1 ϖ))
def NormalisedHeckeOperator₃ (k : ℕ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (a : FourierCoefficientFamily F) : FourierCoefficientFamily F := fun g => (((√(q v) : ℝ) : ℂ) ^ k / (q v : ℂ)) • TT v ϖ (localToFiniteAdelicGL2₂ v) a g
def mulC (a b : FourierCoefficientFamily F) : FourierCoefficientFamily F := fun g ξ => ∑ᶠ η, a g η * b g (ξ - η)
def IsUnitaryFiniteIdeleCharacter (ω : (FiniteAdeles₄ F)ˣ →* ℂˣ) : Prop := ∀ z, ‖(ω z : ℂ)‖ = 1
def mz (s : ℂ) : GL (Fin 2) ℝ := if h : s.im ≠ 0 then nn s.re * dd (Units.mk0 s.im h) 1 else 1
def cl (k : ℕ) (φ : GK F 2 → ℂ) (g : FiniteAdelicGL2₂ F) (z : Pt F) : ℂ := φ ((fun w => mz (z w), 1), g) / (∏ w, ((√(z w).im : ℝ) : ℂ)) ^ k
def IsHolomorphicOfParallelWeight (k : ℕ) (φ : GK F 2 → ℂ) : Prop :=
  (∀ g : GK F 2, (∀ w, 0 < (g.1.1 w).val.det) → φ g * jk k g.1.1 (fun _ => I) = cl k φ g.2 (act g.1.1 fun _ => I)) ∧
  ∀ g z w, Up z → DifferentiableOn ℂ (fun s => cl k φ g (Function.update z w s)) {s | 0 < s.im}
def finitePartInclusionGL2 : FiniteAdelicGL2₂ F →* GK F 2 := MonoidHom.inr _ _
def rd {k : Type} [Field k] (red : ComplexAlgebraicIntegers →+* k) (x : ℂ) : k := if h : IsIntegral ℤ x then red ⟨x, h⟩ else 0
variable (F)
def ForallTotallyReal (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], P F
def FourierSeriesBasicProperties : Prop := ForallTotallyReal fun F _ _ => (∀ (c : F → ℂ) z, HasPolynomialGrowthCoeffs c → Up z → Summable fun ξ => ‖c ξ * ee ξ z‖) ∧
  (∀ c c' : F → ℂ, HasPolynomialGrowthCoeffs c → HasPolynomialGrowthCoeffs c' → (∀ z, Up z → ser c z = ser c' z) → c = c') ∧
  (∀ (c : F → ℂ) (y : RP F → ℝ) (B : ℝ), HasPolynomialGrowthCoeffs c → (∀ w, 0 < y w) → (∀ x : RP F → ℝ, ‖ser c fun w => x w + y w * I‖ ≤ B) →
    ∀ ξ, ‖c ξ‖ ≤ B * Real.exp (2 * Real.pi * ∑ w, reE w ξ * y w)) ∧
  (∀ c c' : F → ℂ, HasPolynomialGrowthCoeffs c → HasPolynomialGrowthCoeffs c' → (HasPolynomialGrowthCoeffs fun ξ => ∑ᶠ η, c η * c' (ξ - η)) ∧ (∀ ξ, {η | c η * c' (ξ - η) ≠ 0}.Finite) ∧
    ∀ z, Up z → ser (fun ξ => ∑ᶠ η, c η * c' (ξ - η)) z = ser c z * ser c' z) ∧
  (∀ (c c' : F → ℂ) (t : ℂ), HasPolynomialGrowthCoeffs c → HasPolynomialGrowthCoeffs c' → HasPolynomialGrowthCoeffs (c + t • c')) ∧
  (∀ c : F → ℂ, HasPolynomialGrowthCoeffs c → ContinuousOn (ser c) {z | Up z} ∧
    ∀ z w, Up z → DifferentiableOn ℂ (fun s => ser c (Function.update z w s)) {s | 0 < s.im}) ∧
  ∀ (N k : ℕ) (δ ε : ℝ), 0 < N → 0 < δ → 0 < ε → ∃ (X : Finset F) (C : ℝ), ∀ z : Pt F, (∀ w, δ ≤ (z w).im) → ∀ (c : F → ℂ) (B : ℝ), 0 ≤ B →
    (∀ ξ, (c ξ ≠ 0 → Pos ξ ∧ IsIntegral ℤ ((N : F) * ξ)) ∧ ‖c ξ‖ ≤ B * (∏ w, √|reE w ξ|) ^ k) →
    ‖ser c z‖ * (∏ w, √(z w).im) ^ k ≤ C * B ∧ ((∀ ξ ∈ X, c ξ = 0) → ‖ser c z‖ * (∏ w, √(z w).im) ^ k ≤ ε * B)
def CuspidalFourierExpansion : Prop := ForallTotallyReal fun F _ _ => ∀ (f : Pt F → ℂ) (k N : ℕ) (B : ℝ), 0 < N → ContinuousOn f {z | Up z} →
  (∀ z w, Up z → DifferentiableOn ℂ (fun s => f (Function.update z w s)) {s | 0 < s.im}) →
  (∀ (x : 𝓞 F) z, Up z → f (fun w => z w + (reE w ((N : F) * x) : ℝ)) = f z) → (∀ z, Up z → ‖f z‖ * (∏ w, √(z w).im) ^ k ≤ B) → 0 < k →
  ∃ c : F → ℂ, HasPolynomialGrowthCoeffs c ∧ c 0 = 0 ∧ ∀ z, Up z → ser c z = f z
def StrongApproximationReduction : Prop := ForallTotallyReal fun F _ _ => ∀ K : Subgroup (FiniteAdelicGL2₂ F), IsOpen (K : Set (FiniteAdelicGL2₂ F)) →
  (∀ s : FiniteAdelicGL2₂ F, s.val.det = 1 → ∃ γ : GL (Fin 2) F, γ.val.det = 1 ∧ (ι γ)⁻¹ * s ∈ K) ∧
  ∀ g : FiniteAdelicGL2₂ F, ∃ (γ : GL (Fin 2) F) (y : (FiniteAdeles₄ F)ˣ), γ.val.det = 1 ∧ (ι γ * dd y 1)⁻¹ * g ∈ K
def Red : Prop := ForallTotallyReal fun F _ _ => ∀ K : Subgroup (FiniteAdelicGL2₂ F), IsOpen (K : Set (FiniteAdelicGL2₂ F)) → ∃ (T : Finset (FiniteAdelicGL2₂ F)) (δ : ℝ), 0 < δ ∧
  ∀ (g : FiniteAdelicGL2₂ F) (z : Pt F), Up z → ∃ (γ : GL (Fin 2) F) (t : FiniteAdelicGL2₂ F) (c : (FiniteAdeles₄ F)ˣ), Pos γ.val.det ∧ t ∈ T ∧
    (dd c c * t)⁻¹ * (ι γ * g) ∈ K ∧ ∀ w, δ ≤ (act (re2 γ) z w).im
def HkE : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (ψ : GLv (Fin 2) v → ℂ), Unif v ϖ →
  (∀ u ∈ RamanujanSelberg.KO v 2, ∀ g, ψ (g * u) = ψ g) →
  (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v 2) ((RamanujanSelberg.blockScalarDiagonal 1 ϖ : GLv (Fin 2) v) : _ ⧸ RamanujanSelberg.KO v 2), ψ h.out) = TT v ϖ (MonoidHom.id _) ψ 1 ∧
  (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v 2) ((RamanujanSelberg.blockScalarDiagonal 2 ϖ : GLv (Fin 2) v) : _ ⧸ RamanujanSelberg.KO v 2), ψ h.out) = ψ (dd ϖ ϖ) ∧
  (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v 2) ((RamanujanSelberg.blockScalarDiagonal 0 ϖ : GLv (Fin 2) v) : _ ⧸ RamanujanSelberg.KO v 2), ψ h.out) = ψ 1 ∧
  ∀ u ∈ RamanujanSelberg.KO v 2, TT v ϖ (MonoidHom.id _) ψ u = TT v ϖ (MonoidHom.id _) ψ 1
def HkC : Prop := ForallTotallyReal fun F _ _ => ∃ S₀ : Finset (RamanujanSelberg.Pl F), ∀ k S K ω (a : FourierCoefficientFamily F), Lev S K → IsHilbertCuspForm k K ω a →
  (∀ (y : (FiniteAdeles₄ F)ˣ) (ξ : Fˣ), Pos (ξ : F) → a (dd y 1) ξ = ((√(ab y) : ℝ) : ℂ) ^ k * AA k a (FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ * y)) ∧
  ((∀ y, AA k a y = 0) → a = 0) ∧
  ∀ v ∉ S ∪ S₀, ∀ ϖ, Unif v ϖ → IsHilbertCuspForm k K ω (NormalisedHeckeOperator₃ k v ϖ a) ∧ (∀ y : (FiniteAdeles₄ F)ˣ, 1 < ‖ev v y.val‖ → AA k a y = 0) ∧
    (∀ y : (FiniteAdeles₄ F)ˣ, AA k (NormalisedHeckeOperator₃ k v ϖ a) y = (if ‖ev v y.val‖ ≤ 1 then AA k a (y * at1 v ϖ) else 0) +
      (q v : ℂ) ^ k / (q v : ℂ) * ω (at1 v ϖ) * AA k a (y * (at1 v ϖ)⁻¹)) ∧
    ∀ v' ∉ S ∪ S₀, ∀ ϖ', Unif v' ϖ' → NormalisedHeckeOperator₃ k v ϖ (NormalisedHeckeOperator₃ k v' ϖ' a) = NormalisedHeckeOperator₃ k v' ϖ' (NormalisedHeckeOperator₃ k v ϖ a)
def ExistsLevelSubgroup : Prop := ∀ (F : Type) [Field F] [NumberField F] (K₀ : Subgroup (FiniteAdelicGL2₂ F)) (S₀ : Finset (RamanujanSelberg.Pl F)), IsOpen (K₀ : Set (FiniteAdelicGL2₂ F)) →
  ∃ S K, S₀ ⊆ S ∧ K ≤ K₀ ∧ Lev S K
def CuspFormBoundedFiniteDetermination : Prop := ForallTotallyReal fun F _ _ => ∀ k (K : Subgroup (FiniteAdelicGL2₂ F)) ω, IsOpen (K : Set (FiniteAdelicGL2₂ F)) → IsUnitaryFiniteIdeleCharacter ω →
  (∀ a, IsHilbertCuspForm k K ω a → ∃ B : ℝ, ∀ g z, Up z → ‖ser (a g) z‖ * (∏ w, √(z w).im) ^ k ≤ B) ∧
  ∃ W : Submodule ℂ (FourierCoefficientFamily F), (∀ a, a ∈ W ↔ IsHilbertCuspForm k K ω a) ∧ FiniteDimensional ℂ W
def CuspFormMulModularForm : Prop := ForallTotallyReal fun F _ _ => ∀ k w (K : Subgroup (FiniteAdelicGL2₂ F)) ω (a b : FourierCoefficientFamily F), IsHilbertCuspForm k K ω a → IsParallelWeightModularForm w b → (∀ u ∈ K, ∀ g, b (g * u) = b g) →
  (∀ z g, b (dd z z * g) = b g) → IsHilbertCuspForm (k + w) K ω (mulC a b)
section theta
variable {F} {J : Type} [Fintype J]
def GramQuadraticForm (S : Matrix J J ℤ) (x : J → F) : F := x ⬝ᵥ (S.map (Int.cast : ℤ → F)) *ᵥ x
def cf (S : Matrix J J ℤ) (φ : (J → F) → ℂ) (ξ : F) : ℂ := ∑ᶠ x ∈ {x | GramQuadraticForm S x = ξ}, φ x
def HasSchwartzLevel (N : ℕ) (φ : (J → F) → ℂ) : Prop := 0 < N ∧ (∀ x, φ x ≠ 0 → ∀ j, IsIntegral ℤ ((N : F) * x j)) ∧
  ∀ x (u : J → 𝓞 F), φ (x + fun j => (N : F) * u j) = φ x
def HasSomeSchwartzLevel (φ : (J → F) → ℂ) : Prop := ∃ N, HasSchwartzLevel N φ
def BB (S : Matrix J J ℤ) (x y : J → F) : F := GramQuadraticForm S (x + y) - GramQuadraticForm S x - GramQuadraticForm S y
def e1 (x : F) : ℂ := ee x fun _ => 1
variable (F) in
def IntegralVectorLattice (J : Type) : AddSubgroup (J → F) := AddSubgroup.closure {x | ∀ j, IsIntegral ℤ (x j)}
variable (F) in
def DualIntegralVectorLattice (S : Matrix J J ℤ) : AddSubgroup (J → F) := AddSubgroup.closure {y | ∀ u : J → 𝓞 F, e1 (BB S (fun j => (u j : F)) y) = 1}
def FT (S : Matrix J J ℤ) (N : ℕ) (φ : (J → F) → ℂ) (y : J → F) : ℂ := if ∀ u : J → 𝓞 F, e1 (BB S (fun j => (N : F) * u j) y) = 1 then
  ∑ᶠ x : J → 𝓞 F ⧸ Ideal.span {(N : 𝓞 F) ^ 2}, φ (fun j => ((x j).out : F) / N) * e1 (-BB S (fun j => ((x j).out : F) / N) y) else 0
def lat (J : Type) (t : (FiniteAdeles₄ F)ˣ) (x : J → F) : ℂ := if ∀ j v, ‖ev v (t.val * algebraMap F (FiniteAdeles₄ F) (x j))‖ ≤ 1 then 1 else 0
def IsPosDefIntMatrix (S : Matrix J J ℤ) : Prop := (S.map (Int.cast : ℤ → ℝ)).PosDef
def S8 {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r × Fin 8) (Fin r × Fin 8) ℤ := blockDiagonal fun _ => S
def K0 (N : ℕ) (u : FiniteAdelicGL2₂ F) : Prop := (∀ i j v, ‖ev v (u.val i j)‖ ≤ 1) ∧ ∀ v, ‖ev v (u.val 1 0)‖ ≤ ‖(N : Fv F v)‖
end theta
def ThP : Prop := ForallTotallyReal fun F _ _ => ∀ (J : Type) [Fintype J] (S : Matrix J J ℤ) (w : ℕ), IsPosDefIntMatrix S → Fintype.card J = 2 * w →
  (∀ φ : (J → F) → ℂ, HasSomeSchwartzLevel φ → HasPolynomialGrowthCoeffs (cf S φ) ∧ ∀ z, Up z → HasSum (fun x => φ x * ee (GramQuadraticForm S x) z) (ser (cf S φ) z)) ∧
  ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 * ((IntegralVectorLattice F J).relIndex (DualIntegralVectorLattice F S) : ℝ) = 1 ∧ ∀ (N : ℕ) (φ : (J → F) → ℂ), HasSchwartzLevel N φ → HasSomeSchwartzLevel (FT S N φ) ∧
    ∀ z, Up z → ser (cf S φ) (fun w' => -(z w')⁻¹) =
      κ / (N : ℂ) ^ (Module.finrank ℚ F * Fintype.card J) * (∏ w', z w' / I) ^ w * ser (cf S (FT S N φ)) z
def ThetaSeriesSL2Stable : Prop := ForallTotallyReal fun F _ _ => ∀ (J : Type) [Fintype J] (S : Matrix J J ℤ) (w : ℕ) (φ : (J → F) → ℂ), IsPosDefIntMatrix S → Fintype.card J = 2 * w →
  HasSomeSchwartzLevel φ → ∀ γ : GL (Fin 2) F, γ.val.det = 1 → ∃ φ', HasSomeSchwartzLevel φ' ∧ ∀ z, Up z → ser (cf S φ') (act (re2 γ) z) = jk w (re2 γ) z * ser (cf S φ) z
def ThK : Prop := ForallTotallyReal fun F _ _ => ∀ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsPosDefIntMatrix S → ∃ N : ℕ, 0 < N ∧ ∀ (t : (FiniteAdeles₄ F)ˣ) (γ : GL (Fin 2) F),
  γ.val.det = 1 → K0 N ((ι γ)⁻¹ * dd t t⁻¹) → ∀ z, Up z →
    (ab t : ℂ) ^ (4 * r) * ser (cf (S8 S) (lat _ t)) (act (re2 γ) z) = jk (4 * r) (re2 γ) z * ser (cf (S8 S) (lat _ 1)) z
def CyclotomicFormAutomorphism : Prop := ∀ p : ℕ, p.Prime → ∃ A S : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ, IsPosDefIntMatrix S ∧ Aᵀ * S * A = S ∧ A ^ p = 1 ∧ (A - 1).det ≠ 0 ∧
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (t : (FiniteAdeles₄ F)ˣ), HasSomeSchwartzLevel (lat (Fin (p - 1) × Fin 8) t) ∧ cf (S8 S) (lat _ t) 0 = 1 ∧
    ∀ ξ ≠ 0, ∃ m : ℤ, cf (S8 S) (lat _ t) ξ = p * m
def OpenSubgroupDetectsSquares : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ U : Subgroup (FiniteAdeles₄ F)ˣ, IsOpen (U : Set (FiniteAdeles₄ F)ˣ) ∧ (∀ u ∈ U, ∀ v, ‖ev v u.val‖ = 1) ∧
  ∀ (ξ : Fˣ) (z : (FiniteAdeles₄ F)ˣ), FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ * z ^ 2 ∈ U → IsSquare ξ
def ThE : Prop := ForallTotallyReal fun F _ _ => ∀ p : ℕ, p.Prime → ∃ (b : FourierCoefficientFamily F) (K : Subgroup (FiniteAdelicGL2₂ F)), IsParallelWeightModularForm (4 * (p - 1)) b ∧ IsOpen (K : Set (FiniteAdelicGL2₂ F)) ∧
  (∀ u ∈ K, ∀ g, b (g * u) = b g) ∧ (∀ z g, b (dd z z * g) = b g) ∧ ∀ y : (FiniteAdeles₄ F)ˣ,
    b (dd y 1) 0 = ((√(ab y) : ℝ) : ℂ) ^ (4 * (p - 1)) ∧ ∀ ξ ≠ 0, ∃ m : ℤ, b (dd y 1) ξ = ((√(ab y) : ℝ) : ℂ) ^ (4 * (p - 1)) * (p * m)
def WeightOneHolomorphy : Prop := ForallTotallyReal fun F _ _ => ∀ π : Cusp F (Fin 2), π.Unitary → (∀ τ, π.inf τ = {0, 0}) →
  (∀ w, ∀ φ ∈ π.1, SymplecticTransfer.rt (jR w (-1 : GL (Fin 2) ℝ)) φ = -φ) → ∃ φ ∈ π.fin, φ ≠ 0 ∧ IsHolomorphicOfParallelWeight 1 φ
def FiniteVectorHeckeData : Prop := ForallTotallyReal fun F _ _ => ∀ π : Cusp F (Fin 2), π.Unitary → ∀ φ ∈ π.fin, φ ≠ 0 → Cb φ ∧
  ∃ (S : Finset (RamanujanSelberg.Pl F)) (K : Subgroup (FiniteAdelicGL2₂ F)) (ω : (FiniteAdeles₄ F)ˣ →* ℂˣ), Lev S K ∧ IsUnitaryFiniteIdeleCharacter ω ∧ (∀ u ∈ K, ∀ g, φ (g * finitePartInclusionGL2 u) = φ g) ∧
    (∀ z g, φ (finitePartInclusionGL2 (dd z z) * g) = ω z * φ g) ∧ ∀ v ∉ S, (π.loc v).Sph ∧ (RamanujanSelberg.satR π v).card = 2 ∧ ∀ ϖ, Unif v ϖ →
      (ω (at1 v ϖ) : ℂ) = (RamanujanSelberg.satR π v).prod ∧ ∀ g, TT v ϖ (finitePlaceEmbeddingGL v) φ g = (√(q v) : ℝ) * (RamanujanSelberg.satR π v).sum * φ g
def CoefficientsOfHolomorphicFunction : Prop := ForallTotallyReal fun F _ _ => ∀ k (φ : GK F 2 → ℂ) (K : Subgroup (FiniteAdelicGL2₂ F)), 0 < k → Cb φ → IsHolomorphicOfParallelWeight k φ → IsOpen (K : Set (FiniteAdelicGL2₂ F)) →
  (∀ u ∈ K, ∀ g, φ (g * finitePartInclusionGL2 u) = φ g) → ∃ a : FourierCoefficientFamily F, a ≠ 0 ∧ IsParallelWeightModularForm k a ∧ (∀ g, a g 0 = 0) ∧ ∀ g z, Up z → ser (a g) z = cl k φ g z
def IsHeckeEigenform₂ (k : ℕ) (S : Finset (RamanujanSelberg.Pl F)) (a : FourierCoefficientFamily F) (lam : RamanujanSelberg.Pl F → ℂ) : Prop := ∀ v ∉ S, ∀ ϖ, Unif v ϖ → NormalisedHeckeOperator₃ k v ϖ a = lam v • a
def EigenformNormalization : Prop := ForallTotallyReal fun F _ _ => ∀ k S K ω (a : FourierCoefficientFamily F) lam (R : Subring ℂ), 0 < k → Lev S K → IsHilbertCuspForm k K ω a → a ≠ 0 → IsHeckeEigenform₂ F k S a lam →
  (∀ v ∉ S, lam v ∈ R ∧ ∀ ϖ, Unif v ϖ → (ω (at1 v ϖ) : ℂ) ∈ R) → ∃ S' K' a', S ⊆ S' ∧ Lev S' K' ∧ IsHilbertCuspForm k K' ω a' ∧ IsHeckeEigenform₂ F k S' a' lam ∧
    (∀ y, AA k a' y ∈ R) ∧ ∃ y, AA k a' y = 1
def Out : Prop := ForallTotallyReal fun F _ _ => ∀ k (K : Subgroup (FiniteAdelicGL2₂ F)) ω (a : FourierCoefficientFamily F), IsOpen (K : Set (FiniteAdelicGL2₂ F)) → IsUnitaryFiniteIdeleCharacter ω → IsHilbertCuspForm k K ω a → a ≠ 0 →
  ∃ φ : GK F 2 → ℂ, Cb φ ∧ IsHolomorphicOfParallelWeight k φ ∧ (∀ g z, Up z → cl k φ g z = ser (a g) z) ∧
    ∀ (J : Type) [Fintype J] (c : J → ℂ) (h : J → FiniteAdelicGL2₂ F), (∀ g, ∑ j, c j • a (g * h j) = 0) → ∀ g, ∑ j, c j * φ (g * finitePartInclusionGL2 (h j)) = 0
def HolomorphicInfinitesimalCharacter : Prop := ForallTotallyReal fun F _ _ => ∀ k (φ : GK F 2 → ℂ), Cb φ → IsHolomorphicOfParallelWeight k φ → ∀ τ, RamanujanSelberg.HasInfCharProductModel τ φ {((k : ℂ) - 1) / 2, (1 - (k : ℂ)) / 2}
def DeligneSerreLifting₂ : Prop := ∀ (W Y I : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (R : Subring ℂ) (c : W →ₗ[ℂ] (Y → ℂ))
  (T : I → Module.End ℂ W) (p : ℕ) (k : Type) [Field k] [CharP k p] (red : ComplexAlgebraicIntegers →+* k) (G : W) (t : I → ℂ), p.Prime →
  Module.Finite ℤ R → Function.Injective c → (∀ i j, Commute (T i) (T j)) →
  (∀ i y, ∃ l : Y →₀ ℂ, (∀ y', l y' ∈ R) ∧ ∀ x, c (T i x) y = l.sum fun y' u => u * c x y') → (∀ y, c G y ∈ R) →
  (∃ y, rd red (c G y) ≠ 0) → (∀ i, t i ∈ R ∧ ∀ y, rd red (c (T i G) y) = rd red (t i * c G y)) →
  ∃ x : W, x ≠ 0 ∧ ∀ i, ∃ l : ComplexAlgebraicIntegers, T i x = (l : ℂ) • x ∧ red l = rd red (t i)
def RaiseC : Prop := ForallTotallyReal fun F _ _ => ∀ S K ω (a : FourierCoefficientFamily F) lam (R : Subring ℂ) (p : ℕ) (k : Type) [Field k] [CharP k p] (red : ComplexAlgebraicIntegers →+* k),
  p.Prime → Module.Finite ℤ R → Lev S K → IsUnitaryFiniteIdeleCharacter ω → IsHilbertCuspForm 1 K ω a → a ≠ 0 → IsHeckeEigenform₂ F 1 S a lam →
  (∀ v ∉ S, lam v ∈ R ∧ ∀ ϖ, Unif v ϖ → (ω (at1 v ϖ) : ℂ) ∈ R) → ∃ (S' : _) (K' : _) (a' : _) (l : RamanujanSelberg.Pl F → ComplexAlgebraicIntegers), S ⊆ S' ∧ Lev S' K' ∧
    IsHilbertCuspForm (1 + 4 * (p - 1)) K' ω a' ∧ a' ≠ 0 ∧ IsHeckeEigenform₂ F (1 + 4 * (p - 1)) S' a' (fun v => l v) ∧ ∀ v ∉ S', red (l v) = rd red (lam v)
def Raise : Prop := ForallTotallyReal fun F _ _ => ∀ (π : Cusp F (Fin 2)) (m p : ℕ) (k : Type) [Field k] [CharP k p] (red : ComplexAlgebraicIntegers →+* k), π.Unitary →
  (∀ τ, π.inf τ = {0, 0}) → (∀ w, ∀ φ ∈ π.1, SymplecticTransfer.rt (jR w (-1 : GL (Fin 2) ℝ)) φ = -φ) → 0 < m → (∀ᶠ v in cofinite, ∀ z ∈ RamanujanSelberg.satR π v, z ^ m = 1) →
  p.Prime → ∃ f : RamanujanSelberg.Form F, f.n = 2 ∧ (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {(((1 + 4 * (p - 1) : ℕ) : ℂ) - 1) / 2, (1 - ((1 + 4 * (p - 1) : ℕ) : ℂ)) / 2}) ∧
    ∀ᶠ v in cofinite, ∃ (α β : ℂ) (l : ComplexAlgebraicIntegers), RamanujanSelberg.Sat v f.φ {α, β} ∧ α * β = (RamanujanSelberg.satR π v).prod ∧
      (l : ℂ) = (√(q v) : ℂ) ^ (4 * (p - 1)) * (α + β) ∧ red l = rd red (RamanujanSelberg.satR π v).sum
def GL2RepresentationLifting : Prop := ∀ (G : Type) [Group G] (p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (red : ComplexAlgebraicIntegers →+* k) (r : G →* GL (Fin 2) k),
  p.Prime → Finite r.range → Group.IsSolvable r.range → (∀ W : Submodule k (Fin 2 → k), (∀ σ, ∀ y ∈ W, (r σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∃ (H : Subgroup G) (χ : H →* ℂˣ) (s : G), H.index = 2 ∧ s ∉ H ∧ r.ker ≤ H ∧ (∀ h : H, r h = 1 → χ h = 1) ∧ (∀ h, ∃ n, ¬ p ∣ n ∧ χ h ^ n = 1) ∧
    (∃ (h : H) (hs : s * h * s⁻¹ ∈ H), χ ⟨_, hs⟩ ≠ χ h) ∧ (∀ g ∉ H, (r g).val.trace = 0 ∧ ∀ hg : g * g ∈ H, (r g).val.det = -rd red (χ ⟨_, hg⟩)) ∧
    ∀ (h : H) (hs : s * h * s⁻¹ ∈ H), (r h).val.trace = rd red (χ h) + rd red (χ ⟨_, hs⟩) ∧ (r h).val.det = rd red (χ h) * rd red (χ ⟨_, hs⟩)) ∨
  (p ≠ 2 ∧ ∃ ρ : G →* GL (Fin 2) ℂ, r.ker ≤ ρ.ker ∧ (∀ W : Submodule ℂ (Fin 2 → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∀ g, rd red (ρ g).val.trace = (r g).val.trace ∧ rd red (ρ g).val.det = (r g).val.det)
def LiftG : Prop := ForallTotallyReal fun F _ _ => ∀ (p : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (red : ComplexAlgebraicIntegers →+* k)
  (r : Gal(AlgebraicClosure F/F) →* GL (Fin 2) k), p.Prime → IsOpen (r.ker : Set Gal(AlgebraicClosure F/F)) →
  (∀ W : Submodule k (Fin 2 → k), (∀ σ, ∀ y ∈ W, (r σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) → Group.IsSolvable r.range →
  (∀ (φ : AlgebraicClosure F →+* ℂ) c, ComplexEmbedding.IsConj φ c → (r c).val.det = -1) →
  ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)) ∧ Group.IsSolvable ρ.range ∧
    (∀ W : Submodule ℂ (Fin 2 → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ (φ : AlgebraicClosure F →+* ℂ) c, ComplexEmbedding.IsConj φ c → (ρ c).val.det = -1) ∧
    ∀ g, rd red (ρ g).val.trace = (r g).val.trace ∧ rd red (ρ g).val.det = (r g).val.det
def CentralCharacterAtRealPlaces : Prop := ForallTotallyReal fun F _ _ => ∀ (π : Cusp F (Fin 2)) (χ : Gal(AlgebraicClosure F/F) →* ℂˣ), π.Unitary →
  IsOpen (χ.ker : Set Gal(AlgebraicClosure F/F)) → (∀ (φ : AlgebraicClosure F →+* ℂ) c, ComplexEmbedding.IsConj φ c → χ c = -1) →
  (∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ (P : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)), P.IsPrime → P.under (𝓞 F) = v.asIdeal →
    (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) → (RamanujanSelberg.satR π v).prod = χ σ) → ∀ w, ∀ φ ∈ π.1, SymplecticTransfer.rt (jR w (-1 : GL (Fin 2) ℝ)) φ = -φ
end SolubleTowers.H
end
end
section
open NumberField Filter MeasureTheory Finset
open scoped Classical
noncomputable section
namespace SolubleTowers.HilbertFourierSeries₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk

theorem polyExp (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ A ≤ K * Real.exp (c * t) := by
  have hA : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  set a := c / ((A : ℝ) + 1) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨(1 + 1 / a) ^ A, by positivity, fun t ht => ?_⟩
  have h1 : 1 + t ≤ (1 + 1 / a) * Real.exp (a * t) := by
    have h2 : a * t + 1 ≤ Real.exp (a * t) := Real.add_one_le_exp _
    have h3 : (1 + 1 / a) * (a * t + 1) = a * t + 1 + t + 1 / a := by field_simp; ring
    have h4 : 1 + t ≤ (1 + 1 / a) * (a * t + 1) := by
      rw [h3]
      have := mul_nonneg ha0.le ht
      have : 0 < 1 / a := by positivity
      linarith
    exact h4.trans (by gcongr)
  calc (1 + t) ^ A ≤ ((1 + 1 / a) * Real.exp (a * t)) ^ A := by gcongr
    _ = (1 + 1 / a) ^ A * Real.exp (A * (a * t)) := by rw [mul_pow, ← Real.exp_nat_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h5 : (A : ℝ) * a ≤ c := by
        rw [ha, mul_div_assoc', div_le_iff₀ hA]
        nlinarith
      nlinarith

theorem summable_prod_pi_int {ι : Type} [Fintype ι] {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable fun m : ι → ℤ => ∏ i, f (m i) := by
  refine summable_of_sum_le (c := (∑' n, f n) ^ Fintype.card ι)
    (fun m => Finset.prod_nonneg fun _ _ => h0 _) fun s => ?_
  let t : Finset ℤ := s.biUnion fun m => Finset.univ.image m
  have hsub : s ⊆ Fintype.piFinset fun _ : ι => t := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨m, hm, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  calc ∑ m ∈ s, ∏ i, f (m i) ≤ ∑ m ∈ Fintype.piFinset (fun _ : ι => t), ∏ i, f (m i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => Finset.prod_nonneg fun _ _ => h0 _
    _ = ∏ _i : ι, ∑ n ∈ t, f n := (Finset.prod_univ_sum _ _).symm
    _ = (∑ n ∈ t, f n) ^ Fintype.card ι := by simp
    _ ≤ _ := by
      have := hf.sum_le_tsum t (fun n _ => h0 n)
      have h2 : 0 ≤ ∑ n ∈ t, f n := Finset.sum_nonneg fun n _ => h0 n
      gcongr

theorem summable_exp_neg_mul_abs_int₂ {c : ℝ} (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-c * |(n : ℝ)|) := by
  have hg : Summable fun n : ℕ => Real.exp (-c) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; linarith)
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    simp [mul_comm]
  · refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    simp [mul_comm]

set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F]

def T (ξ : F) : ℝ := ∑ w, |reE w ξ|
theorem T_nonneg (ξ : F) : 0 ≤ T ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
def sv (ξ : F) : RP F → ℝ := fun w => reE w ξ
def Lat (M : ℕ) : Set F := {ξ | IsIntegral ℤ ((M : F) * ξ)}
abbrev RingOfIntegersBasisIndex (F : Type) [Field F] [NumberField F] := Module.Free.ChooseBasisIndex ℤ (𝓞 F)

variable [IsTotallyReal F]
instance : IsEmpty (CP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
instance : Nonempty (RP F) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact ⟨⟨w, IsTotallyReal.isReal w⟩⟩

def β : Module.Basis (RingOfIntegersBasisIndex F) ℝ (RP F → ℝ) :=
  (mixedEmbedding.latticeBasis F).map (LinearEquiv.prodUnique (R := ℝ))

theorem β_apply (i : RingOfIntegersBasisIndex F) : β i = sv (integralBasis F i) := by
  funext w
  simp [β, mixedEmbedding.latticeBasis_apply, sv, reE]

theorem sv_injective : Function.Injective (sv (F := F)) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (RP F))
  intro a b h
  exact (reE w).injective (congrFun h w)

theorem sv_map_add (a b : F) : sv (a + b) = sv a + sv b := by funext w; simp [sv]
theorem sv_natCast_mul_eq_smul (M : ℕ) (a : F) : sv ((M : F) * a) = (M : ℝ) • sv a := by funext w; simp [sv]

theorem sv_algebraMap_eq_sum_basis_repr (x : 𝓞 F) :
    sv (algebraMap (𝓞 F) F x) = ∑ i, (((RingOfIntegers.basis F).repr x i : ℤ) : ℝ) • β i := by
  conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
  funext w
  simp [sv, β_apply, integralBasis_apply, Finset.sum_apply, map_sum]

theorem repr_int {M : ℕ} {ξ : F} (h : ξ ∈ Lat M) :
    ∃ m : RingOfIntegersBasisIndex F → ℤ, ∀ i, (m i : ℝ) = M * β.repr (sv ξ) i := by
  obtain ⟨x, hx⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 h
  refine ⟨fun i => (RingOfIntegers.basis F).repr x i, fun i => ?_⟩
  have h1 : sv ((M : F) * ξ) = ∑ i, (((RingOfIntegers.basis F).repr x i : ℤ) : ℝ) • β i := by
    rw [← hx, sv_algebraMap_eq_sum_basis_repr]
  rw [sv_natCast_mul_eq_smul] at h1
  have h2 := congrArg (fun v => β.repr v i) h1
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  rw [h2, map_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem coordBound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ξ : F) i, |β.repr (sv ξ) i| ≤ K * T ξ := by
  let f : RingOfIntegersBasisIndex F → ((RP F → ℝ) →L[ℝ] ℝ) := fun i => LinearMap.toContinuousLinearMap (β.coord i)
  refine ⟨∑ i, ‖f i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ i => ?_⟩
  have h1 : ‖sv ξ‖ ≤ T ξ := by
    refine (pi_norm_le_iff_of_nonneg (T_nonneg ξ)).2 fun w => ?_
    exact Finset.single_le_sum (f := fun w => |reE w ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
  have h2 : |β.repr (sv ξ) i| ≤ ‖f i‖ * ‖sv ξ‖ := by
    simpa [f, Real.norm_eq_abs] using (f i).le_opNorm (sv ξ)
  have h3 : ‖f i‖ ≤ ∑ i, ‖f i‖ :=
    Finset.single_le_sum (f := fun i => ‖f i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  calc _ ≤ ‖f i‖ * ‖sv ξ‖ := h2
    _ ≤ _ := by gcongr

theorem latCoord {M : ℕ} (hM : 0 < M) : ∃ (K : ℝ) (m : F → RingOfIntegersBasisIndex F → ℤ), 0 ≤ K ∧
    (∀ ξ ∈ Lat M, ∀ ξ' ∈ Lat M, m ξ = m ξ' → ξ = ξ') ∧ ∀ ξ ∈ Lat M, ∀ i, |(m ξ i : ℝ)| ≤ K * T ξ := by
  obtain ⟨K, hK, hb⟩ := coordBound (F := F)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let m : F → RingOfIntegersBasisIndex F → ℤ := fun ξ i => ⌊(M : ℝ) * β.repr (sv ξ) i⌋
  have hm : ∀ ξ ∈ Lat M, ∀ i, (m ξ i : ℝ) = M * β.repr (sv ξ) i := by
    intro ξ h i
    obtain ⟨n, hn⟩ := repr_int h
    simp only [m, ← hn, Int.floor_intCast]
  refine ⟨M * K, m, by positivity, fun ξ h ξ' h' e => sv_injective (β.repr.injective ?_), fun ξ h i => ?_⟩
  · ext i
    have h1 := hm ξ h i
    have h2 := hm ξ' h' i
    rw [e, h2] at h1
    exact (mul_left_cancel₀ hMr.ne' h1).symm
  · rw [hm ξ h i, abs_mul, abs_of_pos hMr, mul_assoc]
    gcongr
    exact hb ξ i

theorem count {M : ℕ} (hM : 0 < M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∃ S : Finset F,
    (∀ ξ ∈ Lat M, T ξ ≤ R → ξ ∈ S) ∧ (S.card : ℝ) ≤ C * (1 + R) ^ Fintype.card (RingOfIntegersBasisIndex F) := by
  obtain ⟨K, m, hK, hi, hb⟩ := latCoord (F := F) hM
  refine ⟨(2 * K + 3) ^ Fintype.card (RingOfIntegersBasisIndex F), by positivity, fun R hR => ?_⟩
  let n : ℕ := ⌈K * R⌉₊
  let P : Finset (RingOfIntegersBasisIndex F → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n
  let B : Set F := {ξ | ξ ∈ Lat M ∧ T ξ ≤ R}
  have hmaps : Set.MapsTo m B (P : Set (RingOfIntegersBasisIndex F → ℤ)) := by
    rintro ξ ⟨h, h'⟩
    simp only [P, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : |(m ξ i : ℝ)| ≤ n :=
      ((hb ξ h i).trans (by gcongr)).trans (Nat.le_ceil _)
    have h2 : |m ξ i| ≤ (n : ℤ) := by exact_mod_cast h1
    exact abs_le.1 h2
  have hinj : Set.InjOn m B := fun a ha b hb' e => hi a ha.1 b hb'.1 e
  have hfin : B.Finite := Set.Finite.of_injOn hmaps hinj P.finite_toSet
  refine ⟨hfin.toFinset, fun ξ h h' => hfin.mem_toFinset.2 ⟨h, h'⟩, ?_⟩
  have hc : hfin.toFinset.card ≤ P.card :=
    Finset.card_le_card_of_injOn m (fun a ha => hmaps (hfin.mem_toFinset.1 ha))
      (fun a ha b hb' e => hinj (hfin.mem_toFinset.1 ha) (hfin.mem_toFinset.1 hb') e)
  have hP : P.card = (2 * n + 1) ^ Fintype.card (RingOfIntegersBasisIndex F) := by
    show (Fintype.piFinset _).card = _
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  have hn : (n : ℝ) ≤ K * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc (hfin.toFinset.card : ℝ) ≤ ((2 * n + 1) ^ Fintype.card (RingOfIntegersBasisIndex F) : ℕ) := by
        rw [← hP]; exact_mod_cast hc
    _ = (2 * (n : ℝ) + 1) ^ Fintype.card (RingOfIntegersBasisIndex F) := by push_cast; rfl
    _ ≤ ((2 * K + 3) * (1 + R)) ^ Fintype.card (RingOfIntegersBasisIndex F) := by
        gcongr
        nlinarith [mul_nonneg hK hR]
    _ = _ := by rw [mul_pow]

theorem sumLat {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 0 < a) :
    Summable ((Lat M : Set F).indicator fun ξ => Real.exp (-a * T ξ)) := by
  obtain ⟨K, m, hK, hi, hb⟩ := latCoord (F := F) hM
  set D : ℝ := (Fintype.card (RingOfIntegersBasisIndex F)) * K + 1 with hD
  have hD0 : 0 < D := by positivity
  have hs := summable_prod_pi_int (ι := RingOfIntegersBasisIndex F) (f := fun n : ℤ => Real.exp (-(a / D) * |(n : ℝ)|))
    (fun _ => (Real.exp_pos _).le) (summable_exp_neg_mul_abs_int₂ (by positivity))
  have hinj : Function.Injective fun x : (Lat M : Set F) => m x :=
    fun x y e => Subtype.ext (hi x x.2 y y.2 e)
  rw [← summable_subtype_iff_indicator]
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_) (hs.comp_injective hinj)
  simp only [Function.comp_apply]
  rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
  have h1 : ∑ i, |(m x i : ℝ)| ≤ D * T (x : F) := by
    calc ∑ i, |(m x i : ℝ)| ≤ ∑ _i : RingOfIntegersBasisIndex F, K * T (x : F) := Finset.sum_le_sum fun i _ => hb x x.2 i
      _ = (Fintype.card (RingOfIntegersBasisIndex F)) * K * T (x : F) := by simp [mul_assoc]
      _ ≤ _ := by
        rw [hD]; have := T_nonneg (x : F); nlinarith
  have h2 : (a / D) * ∑ i, |(m x i : ℝ)| ≤ a * T (x : F) := by
    calc _ ≤ (a / D) * (D * T (x : F)) := by gcongr
      _ = _ := by field_simp
  linarith

end SolubleTowers.HilbertFourierSeries₂
end
end
section
open NumberField Filter MeasureTheory Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F]

theorem norm_fourierExp (ξ : F) (z : Pt F) :
    ‖ee ξ z‖ = Real.exp (-(2 * Real.pi) * ∑ w, reE w ξ * (z w).im) := by
  rw [ee, Complex.norm_exp]
  congr 1
  have h : (∑ w, ((reE w ξ : ℝ) : ℂ) * z w).im = ∑ w, reE w ξ * (z w).im := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun w _ => Complex.im_ofReal_mul _ _
  rw [← h]
  simp [Complex.mul_re, Complex.mul_im]

theorem fourierExp_add (a b : F) (z : Pt F) : ee (a + b) z = ee a z * ee b z := by
  rw [ee, ee, ee, ← Complex.exp_add]
  congr 1
  simp only [map_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  ring

theorem lat_mul_left {N : ℕ} (N' : ℕ) {ξ : F} (h : ξ ∈ Lat N) : ξ ∈ Lat (N' * N) := by
  have h1 : IsIntegral ℤ ((N' : F)) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (N' : ℤ))
  have h2 := h1.mul h
  show IsIntegral ℤ (((N' * N : ℕ) : F) * ξ)
  rwa [Nat.cast_mul, mul_assoc]

theorem lat_mul_right {N : ℕ} (N' : ℕ) {ξ : F} (h : ξ ∈ Lat N) : ξ ∈ Lat (N * N') := by
  rw [mul_comm]; exact lat_mul_left N' h

theorem lat_add {M : ℕ} {a b : F} (h : a ∈ Lat M) (h' : b ∈ Lat M) : a + b ∈ Lat M := by
  show IsIntegral ℤ ((M : F) * (a + b))
  rw [mul_add]; exact IsIntegral.add h h'

theorem gr_out {c : F → ℂ} (h : HasPolynomialGrowthCoeffs c) : ∃ (N A : ℕ) (C : ℝ), 0 < N ∧ 0 ≤ C ∧
    (∀ ξ, c ξ ≠ 0 → (ξ = 0 ∨ Pos ξ) ∧ ξ ∈ Lat N) ∧ ∀ ξ, ‖c ξ‖ ≤ C * (1 + T ξ) ^ A := by
  obtain ⟨N, A, C, hN, h⟩ := h
  refine ⟨N, A, C, hN, ?_, fun ξ hξ => (h ξ).1 hξ, fun ξ => (h ξ).2⟩
  have := (norm_nonneg _).trans (h 0).2
  simpa using this

theorem gr_mk {c : F → ℂ} (N A : ℕ) (C : ℝ) (hN : 0 < N) (h1 : ∀ ξ, c ξ ≠ 0 → (ξ = 0 ∨ Pos ξ) ∧ ξ ∈ Lat N)
    (h2 : ∀ ξ, ‖c ξ‖ ≤ C * (1 + T ξ) ^ A) : HasPolynomialGrowthCoeffs c := ⟨N, A, C, hN, fun ξ => ⟨h1 ξ, h2 ξ⟩⟩

theorem supp_nonneg {ξ : F} (h : ξ = 0 ∨ Pos ξ) (w : RP F) : 0 ≤ reE w ξ := by
  rcases h with rfl | h
  · simp
  · exact (h w).le

theorem supp_add {a b : F} (h : a = 0 ∨ Pos a) (h' : b = 0 ∨ Pos b) : a + b = 0 ∨ Pos (a + b) := by
  rcases h with rfl | h
  · simpa using h'
  · rcases h' with rfl | h'
    · right; simpa using h
    · right; intro w; rw [map_add]; exact add_pos (h w) (h' w)

theorem T_eq {ξ : F} (h : ∀ w, 0 ≤ reE w ξ) : T ξ = ∑ w, reE w ξ :=
  Finset.sum_congr rfl fun w _ => abs_of_nonneg (h w)

theorem pair_ge {ξ : F} (h : ∀ w, 0 ≤ reE w ξ) {δ : ℝ} {y : RP F → ℝ} (hy : ∀ w, δ ≤ y w) :
    δ * T ξ ≤ ∑ w, reE w ξ * y w := by
  rw [T_eq h, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => by nlinarith [h w, hy w]

theorem T_le {ξ η : F} (h : ∀ w, 0 ≤ reE w η) (h' : ∀ w, 0 ≤ reE w (ξ - η)) : T η ≤ T ξ := by
  rw [T_eq h]
  refine Finset.sum_le_sum fun w _ => ?_
  have := h' w
  rw [map_sub] at this
  exact (by linarith : reE w η ≤ reE w ξ).trans (le_abs_self _)

variable [IsTotallyReal F]

theorem exists_delta {z : Pt F} (hz : Up z) : ∃ δ : ℝ, 0 < δ ∧ ∀ w, δ ≤ (z w).im := by
  obtain ⟨w0, -, h⟩ := Finset.exists_min_image Finset.univ (fun w => (z w).im) Finset.univ_nonempty
  exact ⟨_, hz w0, fun w => h w (Finset.mem_univ w)⟩

theorem dom {c : F → ℂ} (h : HasPolynomialGrowthCoeffs c) {δ : ℝ} (hδ : 0 < δ) : ∃ g : F → ℝ, Summable g ∧
    ∀ z : Pt F, (∀ w, δ ≤ (z w).im) → ∀ ξ, ‖c ξ * ee ξ z‖ ≤ g ξ := by
  obtain ⟨N, A, C, hN, hC, h1, h2⟩ := gr_out h
  have hπ := Real.pi_pos
  obtain ⟨K, hK, hp⟩ := polyExp A (c := Real.pi * δ) (by positivity)
  have hs := sumLat (F := F) hN (a := Real.pi * δ) (by positivity)
  refine ⟨fun ξ => C * K * (Lat N : Set F).indicator (fun ξ => Real.exp (-(Real.pi * δ) * T ξ)) ξ,
    hs.mul_left _, fun z hz ξ => ?_⟩
  by_cases h0 : c ξ = 0
  · rw [h0, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
  obtain ⟨hp1, hp2⟩ := h1 ξ h0
  simp only [Set.indicator_of_mem hp2]
  rw [norm_mul, norm_fourierExp]
  have hT := T_nonneg ξ
  have e1 : ‖c ξ‖ ≤ C * (K * Real.exp (Real.pi * δ * T ξ)) :=
    (h2 ξ).trans (mul_le_mul_of_nonneg_left (hp _ hT) hC)
  have e2 : Real.exp (-(2 * Real.pi) * ∑ w, reE w ξ * (z w).im) ≤ Real.exp (-(2 * Real.pi) * (δ * T ξ)) := by
    rw [Real.exp_le_exp]
    have := pair_ge (supp_nonneg hp1) (y := fun w => (z w).im) hz
    nlinarith
  calc _ ≤ C * (K * Real.exp (Real.pi * δ * T ξ)) * Real.exp (-(2 * Real.pi) * (δ * T ξ)) := by gcongr
    _ = C * K * (Real.exp (Real.pi * δ * T ξ) * Real.exp (-(2 * Real.pi) * (δ * T ξ))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem summable_norm_fourier_term {c : F → ℂ} (h : HasPolynomialGrowthCoeffs c) {z : Pt F} (hz : Up z) : Summable fun ξ => ‖c ξ * ee ξ z‖ := by
  obtain ⟨δ, hδ, hd⟩ := exists_delta hz
  obtain ⟨g, hg, hb⟩ := dom h hδ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb z hd) hg

theorem gr_add {c c' : F → ℂ} (t : ℂ) (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') : HasPolynomialGrowthCoeffs (c + t • c') := by
  obtain ⟨N, A, C, hN, hC, h1, h2⟩ := gr_out h
  obtain ⟨N', A', C', hN', hC', h1', h2'⟩ := gr_out h'
  refine gr_mk (N * N') (A + A') (C + ‖t‖ * C') (Nat.mul_pos hN hN') (fun ξ hξ => ?_) fun ξ => ?_
  · by_cases h0 : c ξ = 0
    · have h3 : c' ξ ≠ 0 := fun h3 => hξ (by simp [h0, h3])
      exact ⟨(h1' ξ h3).1, lat_mul_left N (h1' ξ h3).2⟩
    · exact ⟨(h1 ξ h0).1, lat_mul_right N' (h1 ξ h0).2⟩
  · have hT : 1 ≤ 1 + T ξ := by linarith [T_nonneg ξ]
    have e1 : (1 + T ξ) ^ A ≤ (1 + T ξ) ^ (A + A') := pow_le_pow_right₀ hT (by omega)
    have e2 : (1 + T ξ) ^ A' ≤ (1 + T ξ) ^ (A + A') := pow_le_pow_right₀ hT (by omega)
    calc ‖(c + t • c') ξ‖ ≤ ‖c ξ‖ + ‖t‖ * ‖c' ξ‖ := by
          simpa using norm_add_le (c ξ) (t * c' ξ)
      _ ≤ C * (1 + T ξ) ^ (A + A') + ‖t‖ * (C' * (1 + T ξ) ^ (A + A')) := by
          have := (h2 ξ).trans (mul_le_mul_of_nonneg_left e1 hC)
          have := (h2' ξ).trans (mul_le_mul_of_nonneg_left e2 hC')
          gcongr
      _ = _ := by ring

theorem conv {c c' : F → ℂ} (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') : (HasPolynomialGrowthCoeffs fun ξ => ∑ᶠ η, c η * c' (ξ - η)) ∧
    ∀ ξ, {η | c η * c' (ξ - η) ≠ 0}.Finite := by
  obtain ⟨N, A, C, hN, hC, h1, h2⟩ := gr_out h
  obtain ⟨N', A', C', hN', hC', h1', h2'⟩ := gr_out h'
  have hM := Nat.mul_pos hN hN'
  obtain ⟨C0, hC0, hc⟩ := count (F := F) hM
  have key : ∀ ξ η, c η * c' (ξ - η) ≠ 0 → (η = 0 ∨ Pos η) ∧ (ξ - η = 0 ∨ Pos (ξ - η)) ∧ η ∈ Lat N ∧
      ξ - η ∈ Lat N' ∧ T η ≤ T ξ ∧ T (ξ - η) ≤ T ξ := by
    intro ξ η hne
    obtain ⟨a1, a2⟩ := h1 η (left_ne_zero_of_mul hne)
    obtain ⟨b1, b2⟩ := h1' _ (right_ne_zero_of_mul hne)
    refine ⟨a1, b1, a2, b2, T_le (supp_nonneg a1) (supp_nonneg b1), T_le (supp_nonneg b1) ?_⟩
    simpa using supp_nonneg a1
  have hS : ∀ ξ, ∃ S : Finset F, (∀ η, c η * c' (ξ - η) ≠ 0 → η ∈ S) ∧
      (S.card : ℝ) ≤ C0 * (1 + T ξ) ^ Fintype.card (RingOfIntegersBasisIndex F) := by
    intro ξ
    obtain ⟨S, s1, s2⟩ := hc (T ξ) (T_nonneg ξ)
    refine ⟨S, fun η hne => ?_, s2⟩
    obtain ⟨-, -, a, -, t, -⟩ := key ξ η hne
    exact s1 η (lat_mul_right N' a) t
  refine ⟨gr_mk (N * N') (Fintype.card (RingOfIntegersBasisIndex F) + (A + A')) (C0 * (C * C')) hM (fun ξ hξ => ?_) fun ξ => ?_,
    fun ξ => ?_⟩
  · obtain ⟨η, hη⟩ : ∃ η, c η * c' (ξ - η) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hξ (by simp [hcon])
    obtain ⟨a1, b1, a2, b2, -, -⟩ := key ξ η hη
    have e : η + (ξ - η) = ξ := by ring
    exact ⟨e ▸ supp_add a1 b1, e ▸ lat_add (lat_mul_right N' a2) (lat_mul_left N b2)⟩
  · obtain ⟨S, s1, s2⟩ := hS ξ
    have hT : 0 ≤ T ξ := T_nonneg ξ
    rw [finsum_eq_sum_of_support_subset (s := S) _ (fun η hη => s1 η hη)]
    have hb : ∀ η ∈ S, ‖c η * c' (ξ - η)‖ ≤ C * C' * (1 + T ξ) ^ (A + A') := by
      intro η _
      by_cases hne : c η * c' (ξ - η) = 0
      · rw [hne, norm_zero]; positivity
      obtain ⟨-, -, -, -, t1, t2⟩ := key ξ η hne
      have hT1 := T_nonneg η
      have hT2 := T_nonneg (ξ - η)
      rw [norm_mul, pow_add]
      calc _ ≤ (C * (1 + T ξ) ^ A) * (C' * (1 + T ξ) ^ A') := by
            have e1 := (h2 η).trans (by gcongr : C * (1 + T η) ^ A ≤ C * (1 + T ξ) ^ A)
            have e2 := (h2' (ξ - η)).trans (by gcongr : C' * (1 + T (ξ - η)) ^ A' ≤ C' * (1 + T ξ) ^ A')
            gcongr
        _ = _ := by ring
    calc _ ≤ ∑ η ∈ S, ‖c η * c' (ξ - η)‖ := norm_sum_le _ _
      _ ≤ ∑ _η ∈ S, C * C' * (1 + T ξ) ^ (A + A') := Finset.sum_le_sum hb
      _ = S.card * (C * C' * (1 + T ξ) ^ (A + A')) := by simp
      _ ≤ (C0 * (1 + T ξ) ^ Fintype.card (RingOfIntegersBasisIndex F)) * (C * C' * (1 + T ξ) ^ (A + A')) := by gcongr
      _ = _ := by rw [pow_add]; ring
  · obtain ⟨S, s1, -⟩ := hS ξ
    exact S.finite_toSet.subset fun η hη => s1 η hη

def shE (G : Type) [AddCommGroup G] : G × G ≃ G × G where
  toFun q := (q.2, q.1 - q.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv := by rintro ⟨a, b⟩; simp
  right_inv := by rintro ⟨a, b⟩; simp

theorem tsum_conv {G : Type} [AddCommGroup G] (f g : G → ℂ) (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) : (∑' x, f x) * ∑' x, g x = ∑' ξ, ∑' η, f η * g (ξ - η) := by
  have hS : Summable fun p : G × G => f p.1 * g p.2 := summable_mul_of_summable_norm hf hg
  have hSe := (shE G).summable_iff.2 hS
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← (shE G).tsum_eq (fun p : G × G => f p.1 * g p.2)]
  exact hSe.tsum_prod

theorem ser_mul {c c' : F → ℂ} (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') {z : Pt F} (hz : Up z) :
    ser (fun ξ => ∑ᶠ η, c η * c' (ξ - η)) z = ser c z * ser c' z := by
  rw [ser, ser, ser, tsum_conv _ _ (summable_norm_fourier_term h hz) (summable_norm_fourier_term h' hz)]
  refine tsum_congr fun ξ => ?_
  have e1 : ∀ η, c η * ee η z * (c' (ξ - η) * ee (ξ - η) z) = c η * c' (ξ - η) * ee ξ z := by
    intro η
    have e2 : ee ξ z = ee η z * ee (ξ - η) z := by rw [← fourierExp_add]; congr 1; ring
    rw [e2]; ring
  simp only [e1]
  have hfin := (conv h h').2 ξ
  rw [tsum_eq_finsum (hfin.subset fun η hη => left_ne_zero_of_mul hη), finsum_mul]

end SolubleTowers.HilbertFourierSeries₂
end
end
section
open NumberField Filter MeasureTheory Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F]

abbrev μ1 : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance : IsProbabilityMeasure μ1 := ⟨by simp⟩

theorem int_char (m : ℤ) : ∫ t, Complex.exp (2 * Real.pi * Complex.I * (m * t : ℝ)) ∂μ1 = if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have hc : 2 * (Real.pi : ℂ) * Complex.I * m ≠ 0 := by
      simp [Real.pi_ne_zero, h]
    have h1 : ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * m * t) = 0 := by
      rw [integral_exp_mul_complex hc]
      have h2 : Complex.exp (2 * Real.pi * Complex.I * m * ((1 : ℝ) : ℂ)) = 1 := by
        have := Complex.exp_int_mul_two_pi_mul_I m
        rw [← this]; congr 1; push_cast; ring
      rw [h2]; simp
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    congr 1
    push_cast; ring

abbrev νν (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => μ1

theorem int_charPi {ι : Type} [Fintype ι] (m : ι → ℤ) :
    ∫ t, Complex.exp (2 * Real.pi * Complex.I * (∑ i, (m i : ℝ) * t i : ℝ)) ∂νν ι = if m = 0 then 1 else 0 := by
  have h1 : ∀ t : ι → ℝ, Complex.exp (2 * Real.pi * Complex.I * (∑ i, (m i : ℝ) * t i : ℝ)) =
      ∏ i, Complex.exp (2 * Real.pi * Complex.I * ((m i : ℝ) * t i : ℝ)) := by
    intro t
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod (fun i t => Complex.exp (2 * Real.pi * Complex.I * ((m i : ℝ) * t : ℝ)))]
  simp only [int_char]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi)

variable [IsTotallyReal F]

theorem exists_linearMap_trace_pairing_eq_int_pairing {M : ℕ} (hM : 0 < M) : ∃ X : (RingOfIntegersBasisIndex F → ℝ) →ₗ[ℝ] (RP F → ℝ), ∀ η ∈ Lat (F := F) M, ∃ m : RingOfIntegersBasisIndex F → ℤ,
    (η ≠ 0 → m ≠ 0) ∧ ∀ t, ∑ w, reE w η * X t w = ∑ i, (m i : ℝ) * t i := by
  let P : Matrix (RingOfIntegersBasisIndex F) (RP F) ℝ := Matrix.of fun i w => (β (F := F) i) w
  have hco : ∀ (x : RP F → ℝ) w, x w = ∑ i, β.repr x i * (β (F := F) i) w := by
    intro x w
    conv_lhs => rw [← β.sum_repr x]
    simp [Finset.sum_apply]
  have hinj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∀ i, ∑ w, (β (F := F) i) w * x w = 0 := fun i => congrFun hx i
    have h2 : ∑ w, x w * x w = 0 := by
      calc ∑ w, x w * x w = ∑ w, (∑ i, β.repr x i * (β (F := F) i) w) * x w :=
            Finset.sum_congr rfl fun w _ => by rw [← hco]
        _ = ∑ i, β.repr x i * ∑ w, (β (F := F) i) w * x w := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            simp only [mul_assoc]
        _ = 0 := by simp [h1]
    exact dotProduct_self_eq_zero.1 h2
  have hfr : Module.finrank ℝ (RP F → ℝ) = Module.finrank ℝ (RingOfIntegersBasisIndex F → ℝ) := by
    rw [Module.finrank_eq_card_basis (β (F := F)), Module.finrank_fintype_fun_eq_card]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective P.mulVecLin (LinearMap.range_eq_top.2 hsurj)
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨(M : ℝ) • g, fun η hη => ?_⟩
  obtain ⟨m, hm⟩ := repr_int hη
  refine ⟨m, fun hne h0 => hne (sv_injective ?_), fun t => ?_⟩
  · have h1 : β.repr (sv η) = 0 := by
      ext i
      have := hm i
      rw [h0] at this
      simpa [hMr] using this.symm
    have h2 := β.repr.map_eq_zero_iff.1 h1
    rw [h2]; funext w; simp [sv]
  · have hPg : ∀ i, ∑ w, (β (F := F) i) w * g t w = t i := fun i => congrFun (LinearMap.congr_fun hg t) i
    calc ∑ w, reE w η * ((M : ℝ) • g) t w
        = ∑ w, (∑ i, β.repr (sv η) i * (β (F := F) i) w) * ((M : ℝ) * g t w) :=
          Finset.sum_congr rfl fun w _ => by rw [← hco (sv η) w]; rfl
      _ = ∑ i, ((M : ℝ) * β.repr (sv η) i) * ∑ w, (β (F := F) i) w * g t w := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
          ring
      _ = _ := by simp only [hm, hPg]

instance instCountable_functoriality : Countable F := (integralBasis F).equivFun.injective.countable

theorem lat_sub {M : ℕ} {a b : F} (h : a ∈ Lat M) (h' : b ∈ Lat M) : a - b ∈ Lat M := by
  show IsIntegral ℤ ((M : F) * (a - b))
  rw [mul_sub]; exact IsIntegral.sub h h'

def pt (x y : RP F → ℝ) : Pt F := fun w => (x w : ℂ) + (y w : ℂ) * Complex.I

theorem ee_pt_eq_exp_mul_cexp (η : F) (x y : RP F → ℝ) :
    ee η (pt x y) = Real.exp (-(2 * Real.pi) * ∑ w, reE w η * y w) *
      Complex.exp (2 * Real.pi * Complex.I * (∑ w, reE w η * x w : ℝ)) := by
  have e : ∑ w, ((reE w η : ℝ) : ℂ) * pt x y w =
      ((∑ w, reE w η * x w : ℝ) : ℂ) + ((∑ w, reE w η * y w : ℝ) : ℂ) * Complex.I := by
    simp only [pt, mul_add, Finset.sum_add_distrib]
    push_cast
    simp only [Finset.sum_mul, mul_assoc]
  rw [ee, e, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * Real.pi * ∑ w, ((reE w η : ℝ) : ℂ) * (y w : ℂ)) * Complex.I_mul_I

theorem coef {c : F → ℂ} {y : RP F → ℝ} {B : ℝ} (h : HasPolynomialGrowthCoeffs c) (hy : ∀ w, 0 < y w)
    (hB : ∀ x : RP F → ℝ, ‖ser c fun w => x w + y w * Complex.I‖ ≤ B) (ξ : F) :
    ‖c ξ‖ ≤ B * Real.exp (2 * Real.pi * ∑ w, reE w ξ * y w) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  by_cases h0 : c ξ = 0
  · rw [h0, norm_zero]; positivity
  obtain ⟨N, A, C, hN, hC, h1, h2⟩ := gr_out h
  have hξ := (h1 ξ h0).2
  obtain ⟨X, hX⟩ := exists_linearMap_trace_pairing_eq_int_pairing (F := F) hN
  have hXc : Continuous X := X.continuous_of_finiteDimensional
  let E : F → ℝ := fun η => Real.exp (-(2 * Real.pi) * ∑ w, reE w η * y w)
  let pr : F → (RingOfIntegersBasisIndex F → ℝ) → ℝ := fun a t => ∑ w, reE w a * X t w
  have hpc : ∀ a, Continuous (pr a) := fun a =>
    continuous_finsetSum _ fun w _ => continuous_const.mul ((continuous_apply w).comp hXc)
  let G : F → (RingOfIntegersBasisIndex F → ℝ) → ℂ := fun η t =>
    (c η * (E η : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (pr (η - ξ) t : ℝ))
  have hnG : ∀ η t, ‖G η t‖ = ‖c η‖ * E η := by
    intro η t
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), E]
    have : ‖Complex.exp (2 * Real.pi * Complex.I * (pr (η - ξ) t : ℝ))‖ = 1 := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (pr (η - ξ) t : ℝ)) = ((2 * Real.pi * pr (η - ξ) t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this, mul_one]
  have hGc : ∀ η, Continuous (G η) := fun η => continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hpc _))))
  have hGi : ∀ η, Integrable (G η) (νν (RingOfIntegersBasisIndex F)) := fun η =>
    Integrable.of_bound (hGc η).aestronglyMeasurable (‖c η‖ * E η) (Eventually.of_forall fun t => (hnG η t).le)
  have hUp : Up (pt (0 : RP F → ℝ) y) := fun w => by simpa [pt] using hy w
  have hs : Summable fun η => ∫ t, ‖G η t‖ ∂νν (RingOfIntegersBasisIndex F) := by
    refine (summable_norm_fourier_term h hUp).congr fun η => ?_
    simp only [hnG, integral_const, probReal_univ, one_smul]
    rw [norm_mul, norm_fourierExp]
    simp [pt, E]
  have hsum := hasSum_integral_of_summable_integral_norm hGi hs
  have hval : ∀ η, ∫ t, G η t ∂νν (RingOfIntegersBasisIndex F) = if η = ξ then c ξ * (E ξ : ℂ) else 0 := by
    intro η
    simp only [G]
    rw [integral_const_mul]
    by_cases he : η = ξ
    · subst he
      simp [pr]
    rw [if_neg he]
    by_cases hc : c η = 0
    · rw [hc]; simp
    obtain ⟨m, hm1, hm2⟩ := hX (η - ξ) (lat_sub (h1 η hc).2 hξ)
    simp only [pr, hm2]
    rw [int_charPi, if_neg (hm1 (sub_ne_zero.2 he)), mul_zero]
  have hv2 : HasSum (fun η => ∫ t, G η t ∂νν (RingOfIntegersBasisIndex F)) (c ξ * (E ξ : ℂ)) := by
    simp only [hval]
    exact hasSum_ite_eq ξ _
  have heq := hv2.unique hsum
  have hle : ‖∫ t, ∑' η, G η t ∂νν (RingOfIntegersBasisIndex F)‖ ≤ B := by
    have hb : ∀ t, ‖∑' η, G η t‖ ≤ B := by
      intro t
      have e : ∑' η, G η t = ser c (pt (X t) y) *
          Complex.exp (((-(2 * Real.pi * pr ξ t) : ℝ) : ℂ) * Complex.I) := by
        rw [ser, ← tsum_mul_right]
        refine tsum_congr fun η => ?_
        have e1 : pr (η - ξ) t = pr η t - pr ξ t := by
          simp [pr, sub_mul, Finset.sum_sub_distrib]
        have e2 : Complex.exp (2 * Real.pi * Complex.I * (pr (η - ξ) t : ℝ)) =
            Complex.exp (2 * Real.pi * Complex.I * (pr η t : ℝ)) *
              Complex.exp (((-(2 * Real.pi * pr ξ t) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, e1]
          congr 1
          push_cast
          ring
        simp only [G]
        rw [e2, ee_pt_eq_exp_mul_cexp]
        simp only [E, pr]
        ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hB (X t)
    have := norm_integral_le_of_norm_le_const (μ := νν (RingOfIntegersBasisIndex F)) (C := B) (Eventually.of_forall hb)
    simpa using this
  rw [← heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hle
  calc ‖c ξ‖ = ‖c ξ‖ * E ξ * Real.exp (2 * Real.pi * ∑ w, reE w ξ * y w) := by
        simp only [E]
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ _ := by gcongr

end SolubleTowers.HilbertFourierSeries₂
end
end
section
open NumberField Filter MeasureTheory Finset Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F]

theorem continuous_fourierExp (ξ : F) : Continuous (ee ξ) := by unfold ee; fun_prop

theorem differentiable_fourierExp_update (ξ : F) (z : Pt F) (w : RP F) : Differentiable ℂ fun s => ee ξ (Function.update z w s) := by
  have hd : ∀ w', Differentiable ℂ fun s : ℂ => Function.update z w s w' := by
    intro w'
    by_cases h : w' = w
    · subst h; simp
    · simp only [Function.update_of_ne h]; exact differentiable_const _
  have h1 : Differentiable ℂ fun s => ∑ w', ((reE w' ξ : ℝ) : ℂ) * Function.update z w s w' :=
    Differentiable.fun_sum fun w' _ => (differentiable_const _).mul (hd w')
  exact ((differentiable_const _).mul h1).cexp

variable [IsTotallyReal F]

theorem cont_ser {c : F → ℂ} (h : HasPolynomialGrowthCoeffs c) : ContinuousOn (ser c) {z | Up z} := by
  intro z0 hz0
  obtain ⟨δ, hδ, hd⟩ := exists_delta hz0
  obtain ⟨g, hg, hb⟩ := dom h (half_pos hδ)
  let s : Set (Pt F) := ⋂ w, {z | δ / 2 < (z w).im}
  have hso : IsOpen s := isOpen_iInter_of_finite fun w =>
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply w))
  have hz : z0 ∈ s := Set.mem_iInter.2 fun w => by
    have := hd w
    show δ / 2 < (z0 w).im
    linarith
  have hc : ContinuousOn (ser c) s :=
    continuousOn_tsum (fun ξ => (continuous_const.mul (continuous_fourierExp ξ)).continuousOn) hg
      fun ξ z hzs => hb z (fun w => (Set.mem_iInter.1 hzs w).le) ξ
  exact (hc.continuousAt (hso.mem_nhds hz)).continuousWithinAt

theorem diff_ser {c : F → ℂ} (h : HasPolynomialGrowthCoeffs c) {z : Pt F} (w : RP F) (hz : Up z) :
    DifferentiableOn ℂ (fun s => ser c (Function.update z w s)) {s | 0 < s.im} := by
  intro s0 hs0
  obtain ⟨δ0, hδ0, hd⟩ := exists_delta hz
  have hs0' : 0 < s0.im := hs0
  let δ : ℝ := min δ0 s0.im / 2
  have hδ : 0 < δ := half_pos (lt_min hδ0 hs0')
  have h1 : δ < s0.im := by
    have := min_le_right δ0 s0.im
    simp only [δ]; linarith [lt_min hδ0 hs0']
  have h2 : ∀ w, δ ≤ (z w).im := fun w => by
    have := min_le_left δ0 s0.im
    have := hd w
    have := lt_min hδ0 hs0'
    simp only [δ]; linarith
  obtain ⟨g, hg, hb⟩ := dom h hδ
  have hU : IsOpen {s : ℂ | δ < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have hbd : ∀ s : ℂ, δ < s.im → ∀ w', δ ≤ (Function.update z w s w').im := by
    intro s hs w'
    by_cases e : w' = w
    · subst e; simpa using hs.le
    · simpa [Function.update_of_ne e] using h2 w'
  have hD : DifferentiableOn ℂ (fun s => ser c (Function.update z w s)) {s : ℂ | δ < s.im} :=
    Complex.differentiableOn_tsum_of_summable_norm hg
      (fun ξ => ((differentiable_const _).mul (differentiable_fourierExp_update ξ z w)).differentiableOn) hU
      fun ξ s hs => hb _ (hbd s hs) ξ
  exact ((hD s0 h1).differentiableAt (hU.mem_nhds h1)).differentiableWithinAt

theorem sqrt_le_one_add {t : ℝ} (ht : 0 ≤ t) : √t ≤ 1 + t := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

theorem termB {k : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hp : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k ≤ K * Real.exp (Real.pi * t)) {ξ : F} (hξ : Pos ξ) {y : RP F → ℝ}
    (hy : ∀ w, δ ≤ y w) :
    (∏ w, √|reE w ξ|) ^ k * (∏ w, √(y w)) ^ k * Real.exp (-(2 * Real.pi) * ∑ w, reE w ξ * y w) ≤
      K ^ Fintype.card (RP F) * Real.exp (-(Real.pi * δ) * T ξ) := by
  have hπ := Real.pi_pos
  have hw : ∀ w, (√|reE w ξ|) ^ k * (√(y w)) ^ k * Real.exp (-(2 * Real.pi) * (reE w ξ * y w)) ≤
      K * Real.exp (-(Real.pi * δ) * |reE w ξ|) := by
    intro w
    have a := hξ w
    have b : 0 < y w := hδ.trans_le (hy w)
    rw [abs_of_pos a, ← mul_pow, ← Real.sqrt_mul a.le]
    set t := reE w ξ * y w with ht
    have ht0 : 0 ≤ t := by positivity
    have h1 : (√t) ^ k ≤ K * Real.exp (Real.pi * t) :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_le_one_add ht0) k).trans (hp t ht0)
    have h2 : δ * reE w ξ ≤ t := by rw [ht]; nlinarith [hy w]
    calc _ ≤ K * Real.exp (Real.pi * t) * Real.exp (-(2 * Real.pi) * t) := by gcongr
      _ = K * Real.exp (-(Real.pi * t)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
        nlinarith
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun w _ => by positivity) (fun w _ => hw w)
  have e1 : ∏ w, (√|reE w ξ|) ^ k * (√(y w)) ^ k * Real.exp (-(2 * Real.pi) * (reE w ξ * y w)) =
      (∏ w, √|reE w ξ|) ^ k * (∏ w, √(y w)) ^ k * Real.exp (-(2 * Real.pi) * ∑ w, reE w ξ * y w) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, Finset.mul_sum,
      Real.exp_sum]
  have e2 : ∏ w, K * Real.exp (-(Real.pi * δ) * |reE w ξ|) =
      K ^ Fintype.card (RP F) * Real.exp (-(Real.pi * δ) * T ξ) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ, T, Finset.mul_sum]
  rwa [e1, e2] at hprod

theorem core {k N : ℕ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hp : ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k ≤ K * Real.exp (Real.pi * t)) {g' : F → ℝ} (hg' : Summable g')
    (h0 : ∀ ξ, 0 ≤ g' ξ) {z : Pt F} (hz : ∀ w, δ ≤ (z w).im) {c : F → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ ξ, (c ξ ≠ 0 → Pos ξ ∧ IsIntegral ℤ ((N : F) * ξ)) ∧ ‖c ξ‖ ≤ B * (∏ w, √|reE w ξ|) ^ k)
    (hg : ∀ ξ, c ξ ≠ 0 → K ^ Fintype.card (RP F) * Real.exp (-(Real.pi * δ) * T ξ) ≤ g' ξ) :
    ‖ser c z‖ * (∏ w, √(z w).im) ^ k ≤ B * ∑' ξ, g' ξ := by
  set P := (∏ w, √(z w).im) ^ k with hPd
  have hP : 0 < P := pow_pos (Finset.prod_pos fun w _ => Real.sqrt_pos.2 (hδ.trans_le (hz w))) k
  have ht : ∀ ξ, ‖c ξ * ee ξ z‖ * P ≤ B * g' ξ := by
    intro ξ
    by_cases hne : c ξ = 0
    · simpa [hne] using mul_nonneg hB (h0 ξ)
    obtain ⟨a, -⟩ := (hc ξ).1 hne
    rw [norm_mul, norm_fourierExp]
    calc _ ≤ (B * (∏ w, √|reE w ξ|) ^ k) * Real.exp (-(2 * Real.pi) * ∑ w, reE w ξ * (z w).im) * P := by
          gcongr; exact (hc ξ).2
      _ = B * ((∏ w, √|reE w ξ|) ^ k * P * Real.exp (-(2 * Real.pi) * ∑ w, reE w ξ * (z w).im)) := by ring
      _ ≤ B * (K ^ Fintype.card (RP F) * Real.exp (-(Real.pi * δ) * T ξ)) := by
          exact mul_le_mul_of_nonneg_left (termB hδ hK hp a (y := fun w => (z w).im) hz) hB
      _ ≤ _ := by gcongr; exact hg ξ hne
  have hsum : Summable fun ξ => ‖c ξ * ee ξ z‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => (le_div_iff₀ hP).2 (ht ξ))
      ((hg'.mul_left B).div_const P)
  calc ‖ser c z‖ * P ≤ (∑' ξ, ‖c ξ * ee ξ z‖) * P := by
        gcongr; exact norm_tsum_le_tsum_norm hsum
    _ = ∑' ξ, ‖c ξ * ee ξ z‖ * P := tsum_mul_right.symm
    _ ≤ ∑' ξ, B * g' ξ := (hsum.mul_right P).tsum_le_tsum ht (hg'.mul_left B)
    _ = _ := tsum_mul_left

theorem bound7 (N k : ℕ) (δ ε : ℝ) (hN : 0 < N) (hδ : 0 < δ) (hε : 0 < ε) : ∃ (X : Finset F) (C : ℝ),
    ∀ z : Pt F, (∀ w, δ ≤ (z w).im) → ∀ (c : F → ℂ) (B : ℝ), 0 ≤ B →
    (∀ ξ, (c ξ ≠ 0 → Pos ξ ∧ IsIntegral ℤ ((N : F) * ξ)) ∧ ‖c ξ‖ ≤ B * (∏ w, √|reE w ξ|) ^ k) →
    ‖ser c z‖ * (∏ w, √(z w).im) ^ k ≤ C * B ∧
      ((∀ ξ ∈ X, c ξ = 0) → ‖ser c z‖ * (∏ w, √(z w).im) ^ k ≤ ε * B) := by
  have hπ := Real.pi_pos
  obtain ⟨K, hK, hp⟩ := polyExp k (c := Real.pi) hπ
  let g : F → ℝ := fun ξ => K ^ Fintype.card (RP F) *
    (Lat N : Set F).indicator (fun ξ => Real.exp (-(Real.pi * δ) * T ξ)) ξ
  have hs : Summable g := (sumLat (F := F) hN (a := Real.pi * δ) (by positivity)).mul_left _
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ =>
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
  obtain ⟨X, hX⟩ := ((tendsto_order.1 hs.hasSum).1 (∑' ξ, g ξ - ε) (by linarith)).exists
  let g1 : F → ℝ := fun ξ => if ξ ∈ X then g ξ else 0
  let g2 : F → ℝ := fun ξ => if ξ ∈ X then 0 else g ξ
  have hs1 : HasSum g1 (∑ ξ ∈ X, g ξ) := by
    have : HasSum g1 (∑ ξ ∈ X, g1 ξ) := hasSum_sum_of_ne_finset_zero fun ξ hξ => if_neg hξ
    rwa [Finset.sum_congr rfl fun ξ hξ => if_pos hξ] at this
  have e2 : g2 = fun ξ => g ξ - g1 ξ := by
    funext ξ
    by_cases h : ξ ∈ X <;> simp [g1, g2, h]
  have hs2 : HasSum g2 (∑' ξ, g ξ - ∑ ξ ∈ X, g ξ) := e2 ▸ hs.hasSum.sub hs1
  refine ⟨X, ∑' ξ, g ξ, fun z hz c B hB hc => ?_⟩
  have hin : ∀ ξ, c ξ ≠ 0 → K ^ Fintype.card (RP F) * Real.exp (-(Real.pi * δ) * T ξ) = g ξ := by
    intro ξ hne
    have hl : ξ ∈ (Lat N : Set F) := ((hc ξ).1 hne).2
    simp only [g, Set.indicator_of_mem hl]
  refine ⟨?_, fun hv => ?_⟩
  · rw [mul_comm _ B]
    exact core hδ hK hp hs hg0 hz hB hc fun ξ hne => (hin ξ hne).le
  · have h2 := core hδ hK hp hs2.summable (fun ξ => by
      simp only [g2]; split_ifs; exacts [le_rfl, hg0 ξ]) hz hB hc (fun ξ hne => by
        have hnX : ξ ∉ X := fun h => hne (hv ξ h)
        simp only [g2, if_neg hnX]
        exact (hin ξ hne).le)
    rw [hs2.tsum_eq] at h2
    refine h2.trans ?_
    rw [mul_comm ε B]
    gcongr
    linarith

end SolubleTowers.HilbertFourierSeries₂
end
end
section
open NumberField Filter MeasureTheory Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries₂
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem ser_comb {c c' : F → ℂ} (t : ℂ) (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') {z : Pt F} (hz : Up z) :
    ser (c + t • c') z = ser c z + t * ser c' z := by
  have h1 := (summable_norm_fourier_term h hz).of_norm
  have h2 := ((summable_norm_fourier_term h' hz).of_norm).mul_left t
  rw [ser, ser, ser, ← tsum_mul_left, ← h1.tsum_add h2]
  refine tsum_congr fun ξ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem uniq {c c' : F → ℂ} (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') (he : ∀ z, Up z → ser c z = ser c' z) : c = c' := by
  have hd := gr_add (-1) h h'
  funext ξ
  have h1 := coef hd (y := fun _ => 1) (B := 0) (fun _ => one_pos) (fun x => by
    have hz : Up (fun w => (x w : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) := fun w => by simp
    rw [ser_comb _ h h' hz, he _ hz]
    simp) ξ
  have h2 : (c + (-1 : ℂ) • c') ξ = 0 := by
    rw [zero_mul] at h1
    exact norm_le_zero_iff.1 h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  linear_combination h2

end SolubleTowers.HilbertFourierSeries₂

theorem SolubleTowers.H.fourierSeriesBasicProperties_holds : SolubleTowers.H.FourierSeriesBasicProperties := by
  intro F _ _ _
  exact ⟨fun c z h hz => SolubleTowers.HilbertFourierSeries₂.summable_norm_fourier_term h hz, fun c c' h h' he => SolubleTowers.HilbertFourierSeries₂.uniq h h' he,
    fun c y B h hy hB ξ => SolubleTowers.HilbertFourierSeries₂.coef h hy hB ξ,
    fun c c' h h' => ⟨(SolubleTowers.HilbertFourierSeries₂.conv h h').1, (SolubleTowers.HilbertFourierSeries₂.conv h h').2, fun z hz => SolubleTowers.HilbertFourierSeries₂.ser_mul h h' hz⟩,
    fun c c' t h h' => SolubleTowers.HilbertFourierSeries₂.gr_add t h h',
    fun c h => ⟨SolubleTowers.HilbertFourierSeries₂.cont_ser h, fun z w hz => SolubleTowers.HilbertFourierSeries₂.diff_ser h w hz⟩,
    fun N k δ ε hN hδ hε => SolubleTowers.HilbertFourierSeries₂.bound7 N k δ ε hN hδ hε⟩

end
end
section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.H.IwasawaDecomposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
def OpenSubgroupSquareProperty (F : Type) [Field F] [NumberField F] : Prop := ∃ U : Subgroup (FiniteAdeles₄ F)ˣ, IsOpen (U : Set (FiniteAdeles₄ F)ˣ) ∧
  (∀ u ∈ U, ∀ v, ‖ev v u.val‖ = 1) ∧
  ∀ (ξ : Fˣ) (z : (FiniteAdeles₄ F)ˣ), FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ * z ^ 2 ∈ U → IsSquare ξ
theorem sq_fld (K : Fld) [NumberField K] : OpenSubgroupSquareProperty K := by
  obtain ⟨T, -, hT⟩ := B.exists_pow_eq_of_local_pow (chebotarev ClassFieldsTheory.chebotarev_holds₂) K ∅ Nat.prime_two
  let e : ∀ t : HeightOneSpectrum (𝓞 K), (FiniteAdeles₄ K)ˣ →* (t.adicCompletion K)ˣ := fun t => Units.map (ev t).toMonoidHom
  have ec : ∀ t, Continuous (e t) := fun t => Continuous.units_map _ (ev_cont t)
  let U : Subgroup (FiniteAdeles₄ K)ˣ := IntegralFiniteAdeleUnits K ⊓ ⨅ t, ⨅ _ : t ∈ T, (powMonoidHom 2).range.comap (e t)
  have mU : ∀ a, a ∈ U ↔ a ∈ IntegralFiniteAdeleUnits K ∧ ∀ t ∈ T, ∃ y, y ^ 2 = e t a := fun a => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  refine ⟨U, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun u hu => mem_integralFiniteAdeleUnits_iff.1 ((mU u).1 hu).1, fun ξ z h => ?_⟩
  · have : ∀ᶠ a : (FiniteAdeles₄ K)ˣ in 𝓝 1, ∀ v ∈ T, ∃ y, e v a = y ^ 2 := (eventually_all_finset _).2 fun v _ =>
      (ec v).continuousAt.eventually (by rw [map_one]; exact pow_nhds v two_ne_zero)
    filter_upwards [this, isOpen_integralFiniteAdeleUnits.mem_nhds (one_mem _)] with a h ha
    exact (mU a).2 ⟨ha, fun t ht => (h t ht).imp fun _ => Eq.symm⟩
  obtain ⟨h1, h2⟩ := (mU _).1 h
  have el : ∀ v, CharactersWithLocalConditions.loc v ξ = e v (FiniteAdeleRing.unitEmbedding (𝓞 K) K ξ) := fun v => Units.ext rfl
  obtain ⟨w, hw⟩ := hT ξ (fun v _ => by
    have n := mem_integralFiniteAdeleUnits_iff.1 h1 v
    have : Valued.v ((e v (FiniteAdeleRing.unitEmbedding (𝓞 K) K ξ * z ^ 2) : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 :=
      le_antisymm (Valued.toNormedField.norm_le_one_iff.1 n.le) (Valued.toNormedField.one_le_norm_iff.1 n.ge)
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val] at this
    rw [ord_eq, dvd_neg, el, eq_inv_of_mul_eq_one_left this, log_inv, dvd_neg, log_pow]
    exact Dvd.intro _ rfl) fun t ht => by
    obtain ⟨y, hy⟩ := h2 t ht
    exact ⟨y / e t z, by rw [div_pow, hy, map_mul, map_pow, el, mul_div_cancel_right]⟩
  exact ⟨w, by rw [hw, sq]⟩
theorem sq_tr {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] (σ : F ≃+* L) (h : OpenSubgroupSquareProperty L) : OpenSubgroupSquareProperty F := by
  obtain ⟨U, h1, h2, h3⟩ := h
  let f : (FiniteAdeles₄ F)ˣ →* (FiniteAdeles₄ L)ˣ := Units.map (afH σ).toMonoidHom
  refine ⟨U.comap f, h1.preimage (Continuous.units_map _ continuous_finiteAdeleTransport), fun u hu v => ?_, fun ξ z h => ?_⟩
  · obtain ⟨w, rfl⟩ := (plE σ).surjective v
    exact (norm_completionTransportEquiv w _).symm.trans (h2 _ hu w)
  · have := h3 (Units.map σ.toMonoidHom ξ) (f z) (by
      have e : FiniteAdeleRing.unitEmbedding (𝓞 L) L (Units.map σ.toMonoidHom ξ) =
        f (FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ) := Units.ext (finiteAdeleTransport_algebraMap _).symm
      rw [e, ← map_pow, ← map_mul]; exact h)
    have := this.map (Units.map σ.symm.toMonoidHom)
    rwa [show Units.map σ.symm.toMonoidHom (Units.map σ.toMonoidHom ξ) = ξ from Units.ext (σ.symm_apply_apply _)] at this
theorem sq_all (K : Type) [Field K] [NumberField K] : OpenSubgroupSquareProperty K := by
  let φ : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let e := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional ℚ φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : NumberField φ.fieldRange := ⟨⟩
  exact sq_tr e.toRingEquiv (sq_fld φ.fieldRange)
end SolubleTowers.H.IwasawaDecomposition
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Set
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.H.IwasawaDecomposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG aT pF eR)
def hh (g : GL (Fin 2) ℝ) : ℝ := g.val.det / (g.val 1 0 ^ 2 + g.val 1 1 ^ 2)
theorem row_pos (g : GL (Fin 2) ℝ) : 0 < g.val 1 0 ^ 2 + g.val 1 1 ^ 2 := by
  by_contra h
  have a : g.val 1 0 = 0 := by nlinarith [sq_nonneg (g.val 1 0), sq_nonneg (g.val 1 1)]
  have b : g.val 1 1 = 0 := by nlinarith [sq_nonneg (g.val 1 0), sq_nonneg (g.val 1 1)]
  exact g.det_ne_zero (by rw [det_fin_two, a, b]; simp)
theorem hh_cont : Continuous hh := Units.continuous_val.matrix_det.div
  (((SymplecticTransfer.gl_entry_cont 1 0).pow 2).add ((SymplecticTransfer.gl_entry_cont 1 1).pow 2)) fun g => (row_pos g).ne'
theorem hh_ne_zero₂ (g : GL (Fin 2) ℝ) : hh g ≠ 0 := div_ne_zero g.det_ne_zero (row_pos g).ne'
theorem upperTriangularOfPoint_val {s : ℂ} (h : 0 < s.im) : (mz s).val = !![s.im, s.re; 0, 1] := by
  rw [mz, dif_pos h.ne']; simp [nn, dd]
theorem im_moebius₂ (g : GL (Fin 2) ℝ) {s : ℂ} (h : 0 < s.im) : (moebiusAction₃ g s).im = hh (g * mz s) := by
  have p := row_pos (g * mz s)
  rw [hh]
  simp only [Units.val_mul, det_mul, upperTriangularOfPoint_val h, mul_apply, Fin.sum_univ_two, det_fin_two] at p ⊢
  simp at p ⊢
  rw [moebiusAction₃, Complex.div_im, Complex.normSq_apply]
  simp
  rw [← sub_div]
  congr 1 <;> ring
theorem height_upperTriangular_mul (b g : GL (Fin 2) ℝ) (h : b.val 1 0 = 0) : hh (b * g) = b.val 0 0 / b.val 1 1 * hh g := by
  have p := (row_pos g).ne'
  have d := b.det_ne_zero
  rw [det_fin_two, h] at d
  have : b.val 1 1 ≠ 0 := fun z => by simp [z] at d
  rw [hh, hh, Units.val_mul, det_mul, det_fin_two b.val]
  simp only [mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add, mul_zero, sub_zero, mul_pow, ← mul_add]
  field_simp
variable {F : Type} [Field F] [NumberField F]
def sg (x : Fˣ) (w : RP F) : Prop := 0 < reE w (x : F)
def rp (s : RP F → Prop) : Fˣ := Function.invFun sg s
theorem rp_pos (x : Fˣ) : Pos ((rp (sg x) * x : Fˣ) : F) := fun w => by
  have e : sg (rp (sg x)) w ↔ sg x w := iff_of_eq (congrFun (Function.invFun_eq ⟨x, rfl⟩) w)
  have a : reE w (rp (sg x) : F) ≠ 0 := (_root_.map_ne_zero _).2 (Units.ne_zero _)
  have b : reE w (x : F) ≠ 0 := (_root_.map_ne_zero _).2 (Units.ne_zero _)
  rw [Units.val_mul, map_mul]
  by_cases c : sg x w
  · exact mul_pos (e.2 c) c
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 (mt e.1 c)) a) (lt_of_le_of_ne (not_lt.1 c) b)
theorem e1 (γ : GL (Fin 2) F) : pF (R := ArchimedeanCompletionProduct F) (B := FiniteAdeles₄ F) (GeneralLinearGroup.map (φK F) γ) = ι γ :=
  Units.ext (Matrix.ext fun _ _ => rfl)
theorem e2 (x : GA F (Fin 2)) : pF (R := ArchimedeanCompletionProduct F) (B := FiniteAdeles₄ F) (jG x) = x.2 := congrArg Prod.snd (LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self x)
theorem e3 (γ : GL (Fin 2) F) (w) : GeneralLinearGroup.map (eR w) (GeneralLinearGroup.map (φK F) γ) = re2 γ w :=
  Units.ext (Matrix.ext fun _ _ => rfl)
theorem e4 (x : GA F (Fin 2)) (w) : GeneralLinearGroup.map (eR w) (jG x) = x.1.1 w :=
  congrArg (fun y => y.1.1 w) (LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self x)
theorem e5 (w : RP F) (t : Fin 2 → ℝ) (i j) : (GeneralLinearGroup.map (eR w) (aT t)).val i j = if i = j then Real.exp (t i) else 0 := by
  show eR w (diagonal _ i j) = _
  rw [diagonal_apply]; split_ifs
  · rfl
  · exact map_zero _
theorem exists_siegel_set_adelic : ∃ (Om S : Set (GL (Fin 2) (AdeleRingProduct F))) (c : ℝ), IsCompact Om ∧ IsCompact S ∧ (∀ u ∈ Om, LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) ∧
    ∀ g, ∃ γ : GL (Fin 2) F, ∃ u ∈ Om, ∃ t : Fin 2 → ℝ, ∃ y ∈ S, -c ≤ t 0 - t 1 ∧
      GeneralLinearGroup.map (φK F) γ * g = u * aT t * y := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := F) (ι := Fin 2)
  let P : LocalHarmonicAnalysis.FlathNumberField.KD (LocalHarmonicAnalysis.FlathNumberField.adK χ) (Fin 2) := ⟨LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F _, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  obtain ⟨Om, E, c, hOm, hE, hUT, hsg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel P
  refine ⟨Om, _, c, hOm, (hE.image LocalHarmonicAnalysis.Red.continuous_dU).mul P.cpt, hUT, fun g => ?_⟩
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, e⟩ := hsg g
  exact ⟨γ, u, hu, t, _, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, ht 0 1 ⟨zero_lt_one, fun c a b => by omega⟩, e⟩
theorem hh_mul_of_UT {u : GL (Fin 2) ℝ} (U : LocalHarmonicAnalysis.Red.IsUpperUnitriangularGL u) (g) : hh (u * g) = hh g := by
  rw [height_upperTriangular_mul _ _ ((U 1 0 (by simp)).trans (by simp)), U 0 0 le_rfl, U 1 1 le_rfl]; simp
theorem exists_siegel_set_height : ∃ (Cf : Set (FiniteAdelicGL2₂ F)) (Cr : Set (GL (Fin 2) ℝ)) (c : ℝ), IsCompact Cf ∧ IsCompact Cr ∧
    ∀ x : GA F (Fin 2), ∃ γ : GL (Fin 2) F, ι γ * x.2 ∈ Cf ∧ ∃ τ, -c ≤ τ ∧ ∀ w, ∃ y ∈ Cr,
      hh (re2 γ w * x.1.1 w) = Real.exp τ * hh y := by
  obtain ⟨Om, S, c, hOm, hS, hUT, hsg⟩ := exists_siegel_set_adelic (F := F)
  refine ⟨pF (R := ArchimedeanCompletionProduct F) (B := FiniteAdeles₄ F) '' Om * pF (R := ArchimedeanCompletionProduct F) (B := FiniteAdeles₄ F) '' S, ⋃ w, GeneralLinearGroup.map (eR w) '' S, c,
    (hOm.image (SymplecticTransfer.glMap_cont continuous_snd)).mul (hS.image (SymplecticTransfer.glMap_cont continuous_snd)),
    isCompact_iUnion fun w => hS.image (SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)), fun x => ?_⟩
  obtain ⟨γ, u, hu, t, y, hy, ht, e⟩ := hsg (jG x)
  refine ⟨γ, ?_, _, ht, fun w => ⟨_, mem_iUnion.2 ⟨w, y, hy, rfl⟩, ?_⟩⟩
  · have := congrArg (pF (R := ArchimedeanCompletionProduct F) (B := FiniteAdeles₄ F)) e
    rw [map_mul, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.aT_F, mul_one, e1, e2] at this
    rw [this]
    exact mul_mem_mul ⟨u, hu, rfl⟩ ⟨y, hy, rfl⟩
  · have := congrArg (GeneralLinearGroup.map (eR w)) e
    rw [map_mul, map_mul, map_mul, mul_assoc, e3, e4] at this
    rw [this, hh_mul_of_UT ((hUT u hu).map (eR w)), height_upperTriangular_mul _ _ ((e5 w t 1 0).trans (by simp)), e5, e5, Real.exp_sub, if_pos rfl, if_pos rfl]
theorem realEmbeddingGL2_mul (a b : GL (Fin 2) F) (w) : re2 (a * b) w = re2 a w * re2 b w := map_mul _ _ _
theorem det_realEmbeddingGL2 (a : GL (Fin 2) F) (w) : (re2 a w).val.det = reE w a.val.det := (RingHom.map_det _ _).symm
theorem hh_re2_dd_mul (x : Fˣ) (w) (g) : hh (re2 (dd x 1) w * g) = reE w (x : F) * hh g := by
  rw [height_upperTriangular_mul _ _ (by simp [re2, dd])]; simp [re2, dd]
theorem cover {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J : Type} [Finite J] (d : J → G)
    {C : Set G} (h : IsCompact C) (K : Subgroup G) (hK : IsOpen (K : Set G)) :
    ∃ T : Finset G, ∀ j, ∀ x ∈ C, ∃ t ∈ T, t⁻¹ * (d j * x) ∈ K := by
  have hC : IsCompact (⋃ s, (fun x => d s * x) '' C) := isCompact_iUnion fun s => h.image (continuous_const_mul _)
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun t : G => {x | t⁻¹ * x ∈ K})
    (fun t => hK.preimage (continuous_const_mul _)) fun x _ => mem_iUnion.2 ⟨x, by simp⟩
  refine ⟨T, fun j x hx => ?_⟩
  obtain ⟨t, a, b⟩ := mem_iUnion₂.1 (hT (mem_iUnion.2 ⟨j, x, hx, rfl⟩))
  exact ⟨t, a, b⟩
theorem low {J : Type} [Finite J] (a : J → ℝ) (ha : ∀ j, a j ≠ 0) {C : Set (GL (Fin 2) ℝ)} (h : IsCompact C) :
    ∃ δ, 0 < δ ∧ ∀ j, ∀ y ∈ C, δ ≤ |a j| * |hh y| := by
  have hC : IsCompact (⋃ j, (fun x => |a j| * |hh x|) '' C) :=
    isCompact_iUnion fun s => h.image ((continuous_const_mul _).comp hh_cont.abs)
  obtain ⟨δ, δ0, hδ⟩ := hC.exists_forall_le' continuousOn_id (a := 0) (by
    simp only [mem_iUnion]
    rintro _ ⟨s, b, -, rfl⟩
    exact mul_pos (abs_pos.2 (ha s)) (abs_pos.2 (hh_ne_zero₂ b)))
  exact ⟨δ, δ0, fun j y hy => hδ _ (mem_iUnion.2 ⟨j, y, hy, rfl⟩)⟩
theorem totallyPositive_det_diagonal_mul (γ : GL (Fin 2) F) : Pos (dd (rp (sg (GeneralLinearGroup.det γ))) 1 * γ).val.det := by
  have pos := rp_pos (GeneralLinearGroup.det γ)
  rw [Units.val_mul, det_mul]
  simpa [dd] using pos
theorem im_abs {γ : GL (Fin 2) F} (h : Pos γ.val.det) {z : Pt F} (hz : Up z) (w) :
    (act (re2 γ) z w).im = |hh (re2 γ w * mz (z w))| := by
  have p : 0 < hh (re2 γ w * mz (z w)) := div_pos (by
    rw [Units.val_mul, det_mul, upperTriangularOfPoint_val (hz w), det_realEmbeddingGL2]
    exact mul_pos (h w) (by simpa using hz w)) (row_pos _)
  rw [abs_of_pos p, act, im_moebius₂ _ (hz w)]
theorem exists_reduction_im_lower_bound (K : Subgroup (FiniteAdelicGL2₂ F)) (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) : ∃ (T : Finset (FiniteAdelicGL2₂ F)) (δ : ℝ), 0 < δ ∧
    ∀ (g : FiniteAdelicGL2₂ F) (z : Pt F), Up z → ∃ (γ : GL (Fin 2) F) (t : FiniteAdelicGL2₂ F), Pos γ.val.det ∧ t ∈ T ∧
      t⁻¹ * (ι γ * g) ∈ K ∧ ∀ w, δ ≤ (act (re2 γ) z w).im := by
  obtain ⟨Cf, Cr, c, h1, h2, H⟩ := exists_siegel_set_height (F := F)
  obtain ⟨T, hT⟩ := cover (fun s : RP F → Prop => ι (dd (rp s) 1)) h1 K hK
  obtain ⟨δ, δ0, hδ⟩ := low (fun p : (RP F → Prop) × RP F => reE p.2 ((rp p.1 : Fˣ) : F))
    (fun p => (_root_.map_ne_zero _).2 (Units.ne_zero _)) h2
  refine ⟨T, Real.exp (-c) * δ, mul_pos (Real.exp_pos _) δ0, fun g z hz => ?_⟩
  obtain ⟨γ, m, τ, ht, e⟩ := H ((fun w => mz (z w), 1), g)
  dsimp only at m e
  have pos := totallyPositive_det_diagonal_mul γ
  generalize sg (GeneralLinearGroup.det γ) = s at pos
  obtain ⟨t0, h0, h1⟩ := hT s _ m
  rw [← mul_assoc (ι _), ← map_mul] at h1
  refine ⟨_, t0, pos, h0, h1, fun w => ?_⟩
  obtain ⟨y, hy, e⟩ := e w
  rw [im_abs pos hz, realEmbeddingGL2_mul, mul_assoc, hh_re2_dd_mul, e, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm]
  exact mul_le_mul (Real.exp_le_exp.2 ht) (hδ (s, w) y hy) δ0.le (Real.exp_pos _).le
end SolubleTowers.H.IwasawaDecomposition
end
end
section
open Matrix Complex
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
namespace MatrixExponentialEntries
abbrev MM := Fin 2 → Fin 2 → ℝ
def pp (x : MM) : ℂ := x 0 0 * I + x 0 1
def qq (x : MM) : ℂ := x 1 0 * I + x 1 1
def dt (x : MM) : ℝ := x 0 0 * x 1 1 - x 0 1 * x 1 0
def detPolarization (x y : MM) : ℝ := y 0 0 * x 1 1 + x 0 0 * y 1 1 - (y 0 1 * x 1 0 + x 0 1 * y 1 0)
def WeightLiftToGroup (f : ℂ → ℂ) (k : ℕ) (x : MM) : ℂ := f (pp x / qq x) * (((√(dt x) : ℝ) : ℂ) / qq x) ^ k
theorem auxValue_ne_zero_of_det_pos {x : MM} (h : 0 < dt x) : qq x ≠ 0 := by
  intro e
  have h1 : x 1 0 = 0 := by simpa [qq] using congrArg Complex.im e
  have h2 : x 1 1 = 0 := by simpa [qq] using congrArg Complex.re e
  simp [dt, h1, h2] at h
theorem im_pos {x : MM} (h : 0 < dt x) : 0 < (pp x / qq x).im := by
  have e : (pp x / qq x).im = dt x / Complex.normSq (qq x) := by
    rw [Complex.div_im]; simp [pp, qq, dt]; ring
  rw [e]; exact div_pos h (Complex.normSq_pos.2 (auxValue_ne_zero_of_det_pos h))
theorem ps_smooth {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.im}) (k : ℕ) : ContDiffOn ℝ ∞ (WeightLiftToGroup f k) {x | 0 < dt x} := by
  have hc : ∀ a b : Fin 2, ContDiff ℝ ∞ fun x : MM => ((x a b : ℝ) : ℂ) := fun a b =>
    Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have hp : ContDiff ℝ ∞ pp := ((hc 0 0).mul contDiff_const).add (hc 0 1)
  have hq : ContDiff ℝ ∞ qq := ((hc 1 0).mul contDiff_const).add (hc 1 1)
  have hd : ContDiff ℝ ∞ dt := by unfold dt; fun_prop
  have ho : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have hF : ContDiffOn ℝ ∞ f {s | 0 < s.im} := (hf.contDiffOn ho).restrict_scalars ℝ
  have hm : ContDiffOn ℝ ∞ (fun x => pp x / qq x) {x | 0 < dt x} := by
    simp only [div_eq_mul_inv]; exact hp.contDiffOn.mul (hq.contDiffOn.inv fun x h => auxValue_ne_zero_of_det_pos h)
  have h1 := hF.comp hm fun x h => im_pos h
  have hs : ContDiffOn ℝ ∞ (fun x => √(dt x)) {x | 0 < dt x} := hd.contDiffOn.sqrt fun x h => ne_of_gt h
  have hs' : ContDiffOn ℝ ∞ (fun x => ((√(dt x) : ℝ) : ℂ)) {x | 0 < dt x} := Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  have h2 : ContDiffOn ℝ ∞ (fun x => ((√(dt x) : ℝ) : ℂ) / qq x) {x | 0 < dt x} := by
    simp only [div_eq_mul_inv]; exact hs'.mul (hq.contDiffOn.inv fun x h => auxValue_ne_zero_of_det_pos h)
  exact h1.mul (h2.pow k)
theorem ps_der {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.im}) (k : ℕ) (x : MM) (h0 : 0 < dt x) :
    ∃ α β r : ℂ, qq x * r = 1 ∧ β = k * WeightLiftToGroup f k x ∧ ∀ (y : ℝ → MM) (y' : MM), y 0 = x →
      (∀ a b, HasDerivAt (fun t => y t a b) (y' a b) 0) → HasDerivAt (fun t => WeightLiftToGroup f k (y t))
        (α * (qq x * pp y' - pp x * qq y') + β * ((detPolarization x y' : ℂ) / (2 * dt x) - qq y' * r)) 0 := by
  have q0 := auxValue_ne_zero_of_det_pos h0
  set s : ℝ := √(dt x) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 h0
  have ss : s * s = dt x := Real.mul_self_sqrt h0.le
  have sc : (s : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
  set J : ℂ := (s : ℂ) / qq x with hJd
  have J0 : J ≠ 0 := div_ne_zero sc q0
  refine ⟨deriv f (pp x / qq x) / qq x ^ 2 * J ^ k, k * WeightLiftToGroup f k x, (qq x)⁻¹, mul_inv_cancel₀ q0, rfl, fun y y' e hy => ?_⟩
  subst e
  have hp : HasDerivAt (fun t => pp (y t)) (pp y') 0 := ((hy 0 0).ofReal_comp.mul_const I).add (hy 0 1).ofReal_comp
  have hq : HasDerivAt (fun t => qq (y t)) (qq y') 0 := ((hy 1 0).ofReal_comp.mul_const I).add (hy 1 1).ofReal_comp
  have hd : HasDerivAt (fun t => dt (y t)) (detPolarization (y 0) y') 0 := ((hy 0 0).mul (hy 1 1)).sub ((hy 0 1).mul (hy 1 0))
  have hsc := (hd.sqrt (ne_of_gt h0)).ofReal_comp
  have hJ := hsc.div hq q0
  have hJk : HasDerivAt (fun t => (((√(dt (y t)) : ℝ) : ℂ) / qq (y t)) ^ k)
      (k * J ^ (k - 1) * ((((detPolarization (y 0) y' / (2 * s) : ℝ) : ℂ) * qq (y 0) - s * qq y') / qq (y 0) ^ 2)) 0 := hJ.pow k
  have hm := hp.div hq q0
  have ho : {s : ℂ | 0 < s.im} ∈ nhds (pp (y 0) / qq (y 0)) := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (im_pos h0)
  have hfm : HasDerivAt (fun t => f (pp (y t) / qq (y t)))
      (((pp y' * qq (y 0) - pp (y 0) * qq y') / qq (y 0) ^ 2) * deriv f (pp (y 0) / qq (y 0))) 0 :=
    ((hf.differentiableAt ho).hasDerivAt).scomp (0 : ℝ) hm
  refine (hfm.mul hJk).congr_deriv ?_
  have hk : (k : ℂ) * J ^ (k - 1) = k * J ^ k / J := by
    cases k with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, pow_succ]; field_simp
  have ss' : (s : ℂ) * s = dt (y 0) := by exact_mod_cast ss
  show _ * J ^ k + f (pp (y 0) / qq (y 0)) * _ = _ / _ * J ^ k * _ + k * (f (pp (y 0) / qq (y 0)) * J ^ k) * _
  rw [hk, ← ss']
  generalize J ^ k = W
  generalize f (pp (y 0) / qq (y 0)) = A
  generalize deriv f (pp (y 0) / qq (y 0)) = B
  rw [hJd]
  push_cast
  field_simp
end MatrixExponentialEntries
end SolubleTowers.H
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.H.QuadraticGaussSums
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (S : Matrix J J ℤ)

theorem tr_eq [IsTotallyReal F] (a : F) : ((Algebra.trace ℚ F a : ℚ) : ℂ) = ∑ w : RP F, (reE w a : ℂ) := by
  have hb : Function.Bijective fun w : RP F => (w.1.embedding : F →+* ℂ) := by
    constructor
    · intro w w' h
      refine Subtype.ext ?_
      have := congrArg InfinitePlace.mk h
      simpa using this
    · intro φ
      have hw : (InfinitePlace.mk φ).IsReal := IsTotallyReal.isReal _
      exact ⟨⟨_, hw⟩, InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hw)⟩
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := a)
  rw [← (RingHom.equivRatAlgHom F ℂ).sum_comp, ← (Equiv.ofBijective _ hb).sum_comp] at h
  have r (w : RP F) : ((reE w a : ℝ) : ℂ) = w.1.embedding a := InfinitePlace.embedding_of_isReal_apply w.2 a
  simp only [r]
  simpa using h
theorem e1_add (x y : F) : e1 (x + y) = e1 x * e1 y := by
  simp [e1, ee, ← Complex.exp_add, Finset.sum_add_distrib, mul_add]
theorem e1_zero : e1 (0 : F) = 1 := by simp [e1, ee]
theorem e1_conj (x : F) : (starRingEnd ℂ) (e1 x) = e1 (-x) := by
  simp [e1, ee, ← Complex.exp_conj, map_ofNat]
theorem e1_iff [IsTotallyReal F] (x : F) : e1 x = 1 ↔ ∃ m : ℤ, Algebra.trace ℚ F x = m := by
  have : e1 x = exp (2 * Real.pi * I * (Algebra.trace ℚ F x : ℚ)) := by simp [e1, ee, tr_eq]
  rw [this, Complex.exp_eq_one_iff]
  refine exists_congr fun m => ?_
  rw [mul_comm (m : ℂ), mul_right_inj' (by simp [Real.pi_ne_zero])]
  norm_cast
theorem e1_int [IsTotallyReal F] {x : F} (h : IsIntegral ℤ x) : e1 x = 1 := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) h)
  exact (e1_iff x).2 ⟨m, by simpa using hm.symm⟩
theorem e1_congr [IsTotallyReal F] {x y : F} (h : IsIntegral ℤ (x - y)) : e1 x = e1 y := by
  rw [show x = y + (x - y) by ring, e1_add, e1_int h, mul_one]
theorem isI {x y : F} (h : IsIntegral ℤ y) (e : x = y) : IsIntegral ℤ x := e ▸ h
theorem ee_affine_eq_e1_mul (ξ α β : F) (z : Pt F) :
    ee ξ (fun w => (reE w α : ℂ) ^ 2 * z w + reE w β) = e1 (β * ξ) * ee (α ^ 2 * ξ) z := by
  simp only [e1, ee, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [map_mul, map_pow]; push_cast; ring
theorem gramQuadraticForm_smul (c : F) (x : J → F) : GramQuadraticForm S (c • x) = c ^ 2 * GramQuadraticForm S x := by
  simp only [GramQuadraticForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
theorem gramQuadraticForm_add (x y : J → F) : GramQuadraticForm S (x + y) = GramQuadraticForm S x + GramQuadraticForm S y + BB S x y := by simp only [BB]; ring
theorem gramBilinearForm_eq_dotProduct (x y : J → F) :
    BB S x y = x ⬝ᵥ (S.map (Int.cast : ℤ → F)) *ᵥ y + y ⬝ᵥ (S.map (Int.cast : ℤ → F)) *ᵥ x := by
  simp only [BB, GramQuadraticForm, mulVec_add, dotProduct_add, add_dotProduct]; ring
theorem gramBilinearForm_comm (x y : J → F) : BB S x y = BB S y x := by simp only [gramBilinearForm_eq_dotProduct]; ring
theorem BB_add_left₂ (x x' y : J → F) : BB S (x + x') y = BB S x y + BB S x' y := by
  simp only [gramBilinearForm_eq_dotProduct, mulVec_add, dotProduct_add, add_dotProduct]; ring
theorem BB_smul_left (c : F) (x y : J → F) : BB S (c • x) y = c * BB S x y := by
  simp only [gramBilinearForm_eq_dotProduct, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
theorem BB_smul_right (c : F) (x y : J → F) : BB S x (c • y) = c * BB S x y := by
  rw [gramBilinearForm_comm, BB_smul_left, gramBilinearForm_comm]
theorem BB_self_eq_two_mul_QQ (x : J → F) : BB S x x = 2 * GramQuadraticForm S x := by rw [gramBilinearForm_eq_dotProduct, GramQuadraticForm]; ring
def IsIntegralVector₈ (x : J → F) : Prop := ∀ j, IsIntegral ℤ (x j)
variable {S}
theorem IsIntegralVector₈.add {x y : J → F} (h : IsIntegralVector₈ x) (h' : IsIntegralVector₈ y) : IsIntegralVector₈ (x + y) := fun j => (h j).add (h' j)
theorem IsIntegralVector₈.sub {x y : J → F} (h : IsIntegralVector₈ x) (h' : IsIntegralVector₈ y) : IsIntegralVector₈ (x - y) := fun j => (h j).sub (h' j)
theorem IsIntegralVector₈.smul {x : J → F} {c : F} (h : IsIntegralVector₈ x) (hc : IsIntegral ℤ c) : IsIntegralVector₈ (c • x) := fun j => hc.mul (h j)
theorem IsIntegralVector₈.Q {x : J → F} (h : IsIntegralVector₈ x) : IsIntegral ℤ (GramQuadraticForm S x) := by
  simp only [GramQuadraticForm, dotProduct, mulVec, map_apply]
  exact .sum _ fun i _ => (h i).mul (.sum _ fun j _ => (isIntegral_algebraMap (R := ℤ) (x := S i j)).mul (h j))
theorem IsIntegralVector₈.B {x y : J → F} (h : IsIntegralVector₈ x) (h' : IsIntegralVector₈ y) : IsIntegral ℤ (BB S x y) := ((h.add h').Q.sub h.Q).sub h'.Q
theorem isIntegral_int_natCast (n : ℕ) : IsIntegral ℤ (n : F) := by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ))
theorem VI_coe_ringOfIntegers (u : J → 𝓞 F) : IsIntegralVector₈ fun j => (u j : F) := fun j => (u j).isIntegral_coe
theorem IsIntegralVector₈.ex {x : J → F} (h : IsIntegralVector₈ x) : ∃ u : J → 𝓞 F, x = fun j => (u j : F) := ⟨fun j => ⟨x j, h j⟩, rfl⟩
def Per (N : ℕ) (φ : (J → F) → ℂ) : Prop := ∀ x u, IsIntegralVector₈ u → φ (x + (N : F) • u) = φ x
theorem hasSchwartzLevel_iff {N : ℕ} {φ : (J → F) → ℂ} : HasSchwartzLevel N φ ↔ 0 < N ∧ (∀ x, φ x ≠ 0 → IsIntegralVector₈ ((N : F) • x)) ∧ Per N φ := by
  refine and_congr_right fun _ => and_congr Iff.rfl ⟨fun h x u hu => ?_, fun h x u => h x _ (VI_coe_ringOfIntegers u)⟩
  obtain ⟨u, rfl⟩ := hu.ex
  exact h x u
theorem ex_den (x : F) : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : F) * x) := by
  have hx : IsAlgebraic ℤ x := IsFractionRing.isAlgebraic_iff ℤ ℚ _ |>.mpr (.of_finite ℚ x)
  obtain ⟨m, r, hm, hmr⟩ := hx.exists_nsmul_eq (𝓞 F)
  exact ⟨m, Nat.pos_of_ne_zero hm, by rw [← nsmul_eq_mul, hmr]; exact r.isIntegral_coe⟩
variable (S)
def tw (α β : F) (φ : (J → F) → ℂ) (x : J → F) : ℂ := φ (α⁻¹ • x) * e1 (β * GramQuadraticForm S (α⁻¹ • x))
variable [IsTotallyReal F]
theorem hasLevel_twist {α : F} (β : F) (hα : α ≠ 0) {φ : (J → F) → ℂ} (h : HasSomeSchwartzLevel φ) : HasSomeSchwartzLevel (tw S α β φ) := by
  obtain ⟨N, h⟩ := h
  obtain ⟨h0, h1, h2⟩ := hasSchwartzLevel_iff.1 h
  obtain ⟨m1, p1, i1⟩ := ex_den α
  obtain ⟨m2, p2, i2⟩ := ex_den α⁻¹
  obtain ⟨m3, p3, i3⟩ := ex_den β
  refine ⟨N * (m1 * m2 * m3), hasSchwartzLevel_iff.2 ⟨by positivity, fun x hx => ?_, fun x u hu => ?_⟩⟩
  · convert (h1 _ (left_ne_zero_of_mul hx)).smul ((i1.mul (isIntegral_int_natCast m2)).mul (isIntegral_int_natCast m3)) using 1
    rw [smul_smul, smul_smul]; congr 1; push_cast; field_simp
  · have hv : IsIntegralVector₈ (((m2 : F) * α⁻¹ * m1) • u) := hu.smul (i2.mul (isIntegral_int_natCast m1))
    have e : α⁻¹ • (x + ((N * (m1 * m2 * m3) : ℕ) : F) • u) = α⁻¹ • x + (N : F) • (m3 : F) • ((m2 : F) * α⁻¹ * m1) • u := by
      simp only [smul_add, smul_smul]; congr 2; push_cast; ring
    unfold tw
    rw [e, h2 _ _ (hv.smul (isIntegral_int_natCast m3))]
    generalize ((m2 : F) * α⁻¹ * m1) • u = v at hv
    by_cases hx : φ (α⁻¹ • x) = 0
    · simp [hx]
    congr 1
    refine e1_congr ?_
    refine isI (i3.mul ((((isIntegral_int_natCast N).mul (isIntegral_int_natCast N)).mul (isIntegral_int_natCast m3)).mul (hv.Q (S := S)) |>.add ((h1 _ hx).B (S := S) hv))) ?_
    rw [gramQuadraticForm_add, gramQuadraticForm_smul _ (N : F), gramQuadraticForm_smul _ (m3 : F), BB_smul_right, BB_smul_right, BB_smul_left _ (N : F)]; ring
def P1 : Prop := ∀ φ : (J → F) → ℂ, HasSomeSchwartzLevel φ → ∀ z, Up z → HasSum (fun x => φ x * ee (GramQuadraticForm S x) z) (ser (cf S φ) z)
theorem up_aff {α : F} (β : F) (hα : α ≠ 0) {z : Pt F} (hz : Up z) : Up fun w => (reE w α : ℂ) ^ 2 * z w + reE w β := fun w => by
  have : 0 < reE w α ^ 2 := by have := (map_ne_zero (reE w)).2 hα; positivity
  simpa [← ofReal_pow] using mul_pos this (hz w)
theorem aff (hP : P1 (F := F) S) {α : F} (β : F) (hα : α ≠ 0) {φ : (J → F) → ℂ} (h : HasSomeSchwartzLevel φ) {z : Pt F} (hz : Up z) :
    ser (cf S φ) (fun w => (reE w α : ℂ) ^ 2 * z w + reE w β) = ser (cf S (tw S α β φ)) z := by
  refine (hP _ h _ (up_aff β hα hz)).unique ?_
  have := (MulAction.toPerm (Units.mk0 α hα)).hasSum_iff.2 (hP _ (hasLevel_twist S β hα h) _ hz)
  convert this using 2 with x
  simp [tw, ee_affine_eq_e1_mul, gramQuadraticForm_smul, smul_smul, hα, mul_assoc]
def P2 (w : ℕ) (κ : ℝ) : Prop := ∀ (N : ℕ) (φ : (J → F) → ℂ), HasSchwartzLevel N φ → HasSomeSchwartzLevel (FT S N φ) ∧
    ∀ z, Up z → ser (cf S φ) (fun w' => -(z w')⁻¹) =
      κ / (N : ℂ) ^ (Module.finrank ℚ F * Fintype.card J) * (∏ w', z w' / I) ^ w * ser (cf S (FT S N φ)) z
theorem entries_det_eq_one {γ : GL (Fin 2) F} (h : γ.val.det = 1) : γ.val 0 0 * γ.val 1 1 - γ.val 0 1 * γ.val 1 0 = 1 := by
  rw [← det_fin_two, h]
theorem automorphyFactor_eq_of_det_one {γ : GL (Fin 2) F} (h : γ.val.det = 1) (w : RP F) (s : ℂ) :
    jj (re2 γ w) s = reE w (γ.val 1 0) * s + reE w (γ.val 1 1) := by
  have : (re2 γ w).val.det = 1 := by
    rw [det_fin_two]; simpa [re2] using congrArg (reE w) (entries_det_eq_one h)
  rw [jj, this]; simp [re2]
theorem moebius_realEmbedding_eq (γ : GL (Fin 2) F) (w : RP F) (s : ℂ) :
    moebiusAction₃ (re2 γ w) s = (reE w (γ.val 0 0) * s + reE w (γ.val 0 1)) / (reE w (γ.val 1 0) * s + reE w (γ.val 1 1)) := by
  simp [moebiusAction₃, re2]
theorem complex_entries_det_eq_one {γ : GL (Fin 2) F} (h : γ.val.det = 1) (w : RP F) :
    (reE w (γ.val 0 0) : ℂ) * reE w (γ.val 1 1) - reE w (γ.val 0 1) * reE w (γ.val 1 0) = 1 := by
  have := congrArg (reE w) (entries_det_eq_one h)
  simp only [map_sub, map_mul, map_one] at this
  exact_mod_cast this
theorem den_ne {γ : GL (Fin 2) F} (h : γ.val.det = 1) (w : RP F) {s : ℂ} (hs : 0 < s.im) :
    (reE w (γ.val 1 0) : ℂ) * s + reE w (γ.val 1 1) ≠ 0 := fun e => by
  have h1 : reE w (γ.val 1 0) = 0 := by simpa [hs.ne'] using congrArg Complex.im e
  have h2 := complex_entries_det_eq_one h w
  rw [h1] at e h2
  simp only [ofReal_zero, zero_mul, zero_add] at e
  simp [e] at h2
theorem fwd0 (hP : P1 (F := F) S) {γ : GL (Fin 2) F} (h : γ.val.det = 1) (hc : γ.val 1 0 = 0) {φ : (J → F) → ℂ} (hφ : HasSomeSchwartzLevel φ)
    {z : Pt F} (hz : Up z) : Up (act (re2 γ) z) ∧
    ser (cf S φ) (act (re2 γ) z) = ser (cf S (tw S (γ.val 0 0) (γ.val 0 0 * γ.val 0 1) φ)) z := by
  have ha : γ.val 0 0 ≠ 0 := fun e => by simpa [e, hc] using entries_det_eq_one h
  have : act (re2 γ) z = fun w => (reE w (γ.val 0 0) : ℂ) ^ 2 * z w + reE w (γ.val 0 0 * γ.val 0 1) := by
    funext w
    have := complex_entries_det_eq_one h w
    have h2 := den_ne h w (hz w)
    simp only [act, moebius_realEmbedding_eq, hc, map_zero, ofReal_zero, zero_mul, zero_add, map_mul, ofReal_mul, mul_zero, sub_zero] at *
    rw [div_eq_iff h2]
    linear_combination (-(reE w (γ.val 0 0) * z w + reE w (γ.val 0 1))) * this
  rw [this]
  exact ⟨up_aff _ ha hz, aff S hP _ ha hφ hz⟩
theorem fwd1 (hP : P1 (F := F) S) {w : ℕ} {κ : ℝ} (hQ : P2 (F := F) S w κ) {γ : GL (Fin 2) F} (h : γ.val.det = 1)
    (hc : γ.val 1 0 ≠ 0) {φ : (J → F) → ℂ} (hφ : HasSomeSchwartzLevel φ) {N : ℕ} (hN : HasSchwartzLevel N (tw S 1 (γ.val 0 0 / γ.val 1 0) φ))
    {z : Pt F} (hz : Up z) : Up (act (re2 γ) z) ∧ ser (cf S φ) (act (re2 γ) z) =
      κ / (N : ℂ) ^ (Module.finrank ℚ F * Fintype.card J) * (∏ w' : RP F, (reE w' (γ.val 1 0) : ℂ) / I) ^ w * jk w (re2 γ) z *
      ser (cf S (tw S (γ.val 1 0) (γ.val 1 0 * γ.val 1 1) (FT S N (tw S 1 (γ.val 0 0 / γ.val 1 0) φ)))) z := by
  have u1 := up_aff (γ.val 1 0 * γ.val 1 1) hc hz
  have u2 : Up fun w => -((reE w (γ.val 1 0) : ℂ) ^ 2 * z w + reE w (γ.val 1 0 * γ.val 1 1))⁻¹ := fun w => by
    have := u1 w
    have h0 : (reE w (γ.val 1 0) : ℂ) ^ 2 * z w + reE w (γ.val 1 0 * γ.val 1 1) ≠ 0 := fun e => by
      simp only [e] at this; simp at this
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos this (normSq_pos.2 h0)
  have : act (re2 γ) z = fun w => (reE w 1 : ℂ) ^ 2 * -((reE w (γ.val 1 0) : ℂ) ^ 2 * z w + reE w (γ.val 1 0 * γ.val 1 1))⁻¹ +
      reE w (γ.val 0 0 / γ.val 1 0) := by
    funext w
    have := complex_entries_det_eq_one h w
    have h2 := den_ne h w (hz w)
    have h3 : (reE w (γ.val 1 0) : ℂ) ≠ 0 := by exact_mod_cast (map_ne_zero (reE w)).2 hc
    simp only [act, moebius_realEmbedding_eq, map_mul, ofReal_mul, map_div₀, ofReal_div, map_one, ofReal_one]
    generalize (reE w (γ.val 1 0) : ℂ) = c at *
    generalize (reE w (γ.val 1 1) : ℂ) = d at *
    rw [show c ^ 2 * z w + c * d = c * (c * z w + d) by ring]
    generalize hq : c * z w + d = q at h2
    field_simp
    linear_combination (-1 : ℂ) * this + reE w (γ.val 0 0) * hq
  refine ⟨this ▸ up_aff _ one_ne_zero u2, ?_⟩
  rw [this, aff S hP _ one_ne_zero hφ u2, (hQ N _ hN).2 _ u1, aff S hP _ hc (hQ N _ hN).1 hz, mul_assoc _ _ (jk _ _ _), jk,
    ← mul_pow, ← Finset.prod_mul_distrib]
  congr 3
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [automorphyFactor_eq_of_det_one h, map_mul]; push_cast; ring
theorem hasLevel_const_mul (C : ℂ) {φ : (J → F) → ℂ} (h : HasSomeSchwartzLevel φ) : HasSomeSchwartzLevel fun x => C * φ x := by
  obtain ⟨N, h0, h1, h2⟩ := h
  exact ⟨N, h0, fun x hx => h1 x (right_ne_zero_of_mul hx), fun x u => by simp only [h2]⟩
theorem ser_smul (hP : P1 (F := F) S) (C : ℂ) {φ : (J → F) → ℂ} (h : HasSomeSchwartzLevel φ) {z : Pt F} (hz : Up z) :
    ser (cf S fun x => C * φ x) z = C * ser (cf S φ) z :=
  (hP _ (hasLevel_const_mul C h) z hz).unique (by simpa [mul_assoc] using (hP _ h z hz).mul_left C)
theorem fwd (hP : P1 (F := F) S) {w : ℕ} {κ : ℝ} (hQ : P2 (F := F) S w κ) {γ : GL (Fin 2) F} (h : γ.val.det = 1)
    {φ : (J → F) → ℂ} (hφ : HasSomeSchwartzLevel φ) : ∃ ψ, HasSomeSchwartzLevel ψ ∧ ∀ z, Up z → Up (act (re2 γ) z) ∧
      ser (cf S φ) (act (re2 γ) z) = jk w (re2 γ) z * ser (cf S ψ) z := by
  by_cases hc : γ.val 1 0 = 0
  · have ha : γ.val 0 0 ≠ 0 := fun e => by simpa [e, hc] using entries_det_eq_one h
    have l := hasLevel_twist S (γ.val 0 0 * γ.val 0 1) ha hφ
    refine ⟨_, hasLevel_const_mul ((∏ w : RP F, (reE w (γ.val 0 0) : ℂ)) ^ w) l, fun z hz => ⟨(fwd0 S hP h hc hφ hz).1, ?_⟩⟩
    rw [(fwd0 S hP h hc hφ hz).2, ser_smul S hP _ l hz, ← mul_assoc, jk, ← mul_pow, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one, one_pow, one_mul]
    intro w _
    simpa [automorphyFactor_eq_of_det_one h, hc, mul_comm] using complex_entries_det_eq_one h w
  · obtain ⟨N, hN⟩ := hasLevel_twist S (γ.val 0 0 / γ.val 1 0) one_ne_zero hφ
    have l := hasLevel_twist S (γ.val 1 0 * γ.val 1 1) hc (hQ N _ hN).1
    refine ⟨_, hasLevel_const_mul (κ / (N : ℂ) ^ (Module.finrank ℚ F * Fintype.card J) * (∏ w' : RP F, (reE w' (γ.val 1 0) : ℂ) / I) ^ w) l,
      fun z hz => ⟨(fwd1 S hP hQ h hc hφ hN hz).1, ?_⟩⟩
    rw [(fwd1 S hP hQ h hc hφ hN hz).2, ser_smul S hP _ l hz]; ring
theorem thetaSeriesSL2Stable_of_hypothesis (hP : ThP) : ThetaSeriesSL2Stable := by
  intro F _ _ _ J _ S w φ hS hJ hφ γ h
  obtain ⟨p1, κ, -, -, p2⟩ := hP F J S w hS hJ
  have p1' : P1 (F := F) S := fun φ h => (p1 φ h).2
  have h' : (γ⁻¹).val.det = 1 := by rw [coe_units_inv, det_nonsing_inv, h]; simp
  obtain ⟨ψ, l, hψ⟩ := fwd S p1' p2 h' hφ
  obtain ⟨ψ', -, hu⟩ := fwd S p1' p2 h hφ
  refine ⟨ψ, l, fun z hz => ?_⟩
  have hi : (γ⁻¹).val = !![γ.val 1 1, -γ.val 0 1; -γ.val 1 0, γ.val 0 0] := by
    rw [coe_units_inv, Matrix.inv_def, h, adjugate_fin_two]; simp
  have k1 (w' : RP F) : jj (re2 γ w') (z w') * jj (re2 γ⁻¹ w') (act (re2 γ) z w') = 1 := by
    have := complex_entries_det_eq_one h w'
    have h2 := den_ne h w' (hz w')
    simp only [automorphyFactor_eq_of_det_one h, automorphyFactor_eq_of_det_one h', act, moebius_realEmbedding_eq, hi]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_neg, ofReal_neg]
    field_simp
    linear_combination this
  have k2 : act (re2 γ⁻¹) (act (re2 γ) z) = z := by
    funext w'
    have := complex_entries_det_eq_one h w'
    have h2 := den_ne h w' (hz w')
    have h3 := den_ne h' w' ((hu z hz).1 w')
    change moebiusAction₃ _ _ = _
    rw [moebius_realEmbedding_eq, div_eq_iff h3]
    simp only [act, moebius_realEmbedding_eq, hi]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_neg, ofReal_neg]
    linear_combination div_mul_cancel₀ ((reE w' (γ.val 0 0) : ℂ) * z w' + reE w' (γ.val 0 1)) h2
  have := (hψ _ (hu z hz).1).2
  rw [k2] at this
  rw [this, ← mul_assoc, jk, jk, ← mul_pow, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun w' _ => k1 w', one_pow, one_mul]
end SolubleTowers.H.QuadraticGaussSums
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.H.QuadraticGaussSums
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J] (S : Matrix J J ℤ)
variable {S}
abbrev IntegersModSquare₃ (F : Type) [Field F] [NumberField F] (N : ℕ) : Type := 𝓞 F ⧸ Ideal.span {(N : 𝓞 F) ^ 2}
def lf (N : ℕ) (x : J → IntegersModSquare₃ F N) : J → F := fun j => ((x j).out : F) / N
def io (N : ℕ) : (J → 𝓞 F) →+ (J → F) where
  toFun y := fun j => (y j : F) / N
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp [add_div]
def pr (N : ℕ) : (J → 𝓞 F) →+ (J → IntegersModSquare₃ F N) where
  toFun y := fun j => Ideal.Quotient.mk _ (y j)
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp
def sm (N : ℕ) (φ : (J → F) → ℂ) : ℂ := ∑ᶠ x : J → IntegersModSquare₃ F N, φ (lf N x)
theorem finite_residueRing {N : ℕ} (h : 0 < N) : Finite (IntegersModSquare₃ F N) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [h.ne'])
theorem residueMap_out (N : ℕ) (x : J → IntegersModSquare₃ F N) : pr N (fun j => (x j).out) = x := funext fun j => Ideal.Quotient.mk_out _
theorem residueMap_surjective₂ (N : ℕ) : Function.Surjective (pr N : (J → 𝓞 F) →+ _) := fun x => ⟨_, residueMap_out N x⟩
theorem VI_natCast_smul_io {N : ℕ} (h : 0 < N) (y : J → 𝓞 F) : IsIntegralVector₈ ((N : F) • io N y) := fun j => by
  have : (N : F) ≠ 0 := by exact_mod_cast h.ne'
  exact isI (y j).isIntegral_coe (by simp [io]; field_simp)
theorem VI_natCast_smul_lf {N : ℕ} (h : 0 < N) (x : J → IntegersModSquare₃ F N) : IsIntegralVector₈ ((N : F) • lf N x) := VI_natCast_smul_io h _
theorem exists_scaledInclusion_eq {N : ℕ} (h : 0 < N) {u : J → F} (hu : IsIntegralVector₈ ((N : F) • u)) : ∃ y, io N y = u := by
  have : (N : F) ≠ 0 := by exact_mod_cast h.ne'
  exact ⟨fun j => ⟨_, hu j⟩, funext fun j => by simp [io]; field_simp⟩
theorem residueMap_eq_zero_iff₆ {N : ℕ} (h : 0 < N) (y : J → 𝓞 F) : pr N y = 0 ↔ ∃ u, IsIntegralVector₈ u ∧ io N y = (N : F) • u := by
  have : (N : F) ≠ 0 := by exact_mod_cast h.ne'
  have e : pr N y = 0 ↔ ∀ j, ∃ a, a * (N : 𝓞 F) ^ 2 = y j := by
    simp only [funext_iff, pr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton']
  rw [e]
  constructor
  · intro h
    choose a ha using h
    refine ⟨_, VI_coe_ringOfIntegers a, funext fun j => ?_⟩
    simp [io, ← ha j]; field_simp
  · rintro ⟨u, hu, e⟩ j
    refine ⟨⟨_, hu j⟩, RingOfIntegers.ext ?_⟩
    have e1 : (y j : F) / N = N * u j := congrFun e j
    have e2 : u j * (N : F) ^ 2 = y j := by rw [(div_eq_iff this).1 e1]; ring
    rw [← e2]; exact (map_mul (algebraMap (𝓞 F) F) _ _).trans (by rw [map_pow, map_natCast]; rfl)
theorem Per.periodic_lift_residueMap {N : ℕ} (h : 0 < N) {φ : (J → F) → ℂ} (hφ : Per N φ) (y : J → 𝓞 F) : φ (lf N (pr N y)) = φ (io N y) := by
  obtain ⟨u, hu, e⟩ := (residueMap_eq_zero_iff₆ h ((fun j => (pr N y j).out) - y)).1 (by rw [map_sub, residueMap_out, sub_self])
  rw [← hφ (io N y) u hu, ← e, map_sub, add_sub_cancel]; rfl
theorem Per.shift {N : ℕ} (h : 0 < N) {φ : (J → F) → ℂ} (hφ : Per N φ) {u : J → F} (hu : IsIntegralVector₈ ((N : F) • u)) :
    sm N (fun v => φ (v + u)) = sm N φ := by
  obtain ⟨y, rfl⟩ := exists_scaledInclusion_eq h hu
  rw [sm, sm, ← finsum_comp_equiv (Equiv.addRight (pr N y)) (f := fun x => φ (lf N x))]
  refine finsum_congr fun x => ?_
  conv_rhs => rw [Equiv.coe_addRight]; dsimp only; rw [← residueMap_out N x, ← map_add, hφ.periodic_lift_residueMap h, map_add]
  rfl
theorem residueSum_const_mul {N : ℕ} (h : 0 < N) (C : ℂ) (φ : (J → F) → ℂ) : sm N (fun v => C * φ v) = C * sm N φ := by
  have := finite_residueRing (F := F) h
  rw [sm, sm, mul_finsum' _ _ (Set.toFinite _)]
theorem Per.van {N : ℕ} (h : 0 < N) {φ : (J → F) → ℂ} (hφ : Per N φ) {u : J → F} (hu : IsIntegralVector₈ ((N : F) • u)) {C : ℂ} (hC : C ≠ 1)
    (e : ∀ v, φ (v + u) = C * φ v) : sm N φ = 0 := by
  have := hφ.shift h hu
  simp only [e, residueSum_const_mul h] at this
  exact (mul_left_eq_self₀.1 this).resolve_left hC
def ch (R : AddSubgroup (J → F)) (x : J → F) : ℂ := if x ∈ R then 1 else 0
theorem count {N : ℕ} (h : 0 < N) (R : AddSubgroup (J → F)) (hR : ∀ u, IsIntegralVector₈ u → (N : F) • u ∈ R) :
    sm N (ch R) = ((pr N).ker.relIndex (R.comap (io N)) : ℕ) := by
  have := finite_residueRing (F := F) h
  have := Fintype.ofFinite (J → IntegersModSquare₃ F N)
  have hp : Per N (ch R) := fun x u hu => by simp only [ch, R.add_mem_cancel_right (hR u hu)]
  rw [AddSubgroup.relIndex_ker, sm, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine if_congr ⟨fun hx => ⟨_, hx, residueMap_out N x⟩, ?_⟩ rfl rfl
  rintro ⟨y, hy, rfl⟩
  have := hp.periodic_lift_residueMap h y
  have hy' : io N y ∈ R := hy
  simp only [ch, hy', if_true] at this
  by_contra hn
  simp [hn] at this
theorem idx_pi (𝔞 : Ideal (𝓞 F)) (R : AddSubgroup (J → 𝓞 F)) (h : ∀ y, y ∈ R ↔ ∀ j, y j ∈ 𝔞) :
    R.index = Ideal.absNorm 𝔞 ^ Fintype.card J := by
  have : R = AddSubgroup.pi Set.univ fun _ => 𝔞.toAddSubgroup := by
    ext y; simp [h, AddSubgroup.mem_pi]
  rw [this, AddSubgroup.index_pi, Finset.prod_const, Ideal.absNorm_eq_index, Finset.card_univ]
theorem count1 {N : ℕ} (h : 0 < N) (R : AddSubgroup (J → F)) (hR : ∀ u, IsIntegralVector₈ u → (N : F) • u ∈ R) (𝔞 : Ideal (𝓞 F))
    (h𝔞 : ∀ y, io N y ∈ R ↔ ∀ j, y j ∈ 𝔞) :
    sm N (ch R) * (Ideal.absNorm 𝔞 : ℂ) ^ Fintype.card J = ((N : ℂ) ^ (Module.finrank ℚ F * Fintype.card J)) ^ 2 := by
  have hle : (pr N).ker ≤ R.comap (io N) := fun y hy => by
    obtain ⟨u, hu, e⟩ := (residueMap_eq_zero_iff₆ h y).1 hy
    exact AddSubgroup.mem_comap.2 (e ▸ hR u hu)
  have := AddSubgroup.relIndex_mul_index hle
  have e : Ideal.absNorm (Ideal.span {(N : 𝓞 F) ^ 2}) = (N ^ Module.finrank ℚ F) ^ 2 := by
    rw [← Ideal.span_singleton_pow, map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  rw [idx_pi 𝔞 (R.comap _) h𝔞, idx_pi (Ideal.span {(N : 𝓞 F) ^ 2}) (pr N).ker fun y => by
    simp [funext_iff, pr, Ideal.Quotient.eq_zero_iff_mem], e] at this
  rw [count h R hR]
  norm_cast
  rw [this]; ring
theorem count2 {N : ℕ} (h : 0 < N) (R : AddSubgroup (J → F)) (hR : ∀ u, IsIntegralVector₈ u → (N : F) • u ∈ R) (hR' : ∀ u ∈ R, IsIntegralVector₈ ((N : F) • u))
    (M : AddSubgroup (J → F)) (hM : ∀ x, x ∈ M ↔ ∃ u, IsIntegralVector₈ u ∧ x = (N : F) • u) : sm N (ch R) = (M.relIndex R : ℕ) := by
  rw [count h R hR, show (pr N).ker = M.comap (io N) from by ext y; simp [hM, residueMap_eq_zero_iff₆ h], AddSubgroup.relIndex_comap,
    AddSubgroup.map_comap_eq_self fun x hx => exists_scaledInclusion_eq h (hR' x hx)]
theorem four {A : Type} [AddCommGroup A] [Fintype A] (f : A → ℂ) (a b c d : ℤ) (hn : ∀ x : A, (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1) • x = 0)
    (h : ∀ x y z t : A, f (a • x - b • y - c • z - d • t) * f (b • x + a • y - d • z + c • t) * f (c • x + d • y + a • z - b • t) *
      f (d • x - c • y + b • z + a • t) = (starRingEnd ℂ) (f x * f y * f z * f t)) :
    (starRingEnd ℂ) ((∑ x, f x) ^ 4) = (∑ x, f x) ^ 4 := by
  let M : A × A × A × A → A × A × A × A := fun p => (a • p.1 - b • p.2.1 - c • p.2.2.1 - d • p.2.2.2,
    b • p.1 + a • p.2.1 - d • p.2.2.1 + c • p.2.2.2, c • p.1 + d • p.2.1 + a • p.2.2.1 - b • p.2.2.2,
    d • p.1 - c • p.2.1 + b • p.2.2.1 + a • p.2.2.2)
  have hi : Function.Injective M := by
    rintro ⟨x, y, z, t⟩ ⟨x', y', z', t'⟩ e
    simp only [M, Prod.mk.injEq] at e ⊢
    obtain ⟨e1, e2, e3, e4⟩ := e
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (norm := module) hn x - hn x' - a • e1 - b • e2 - c • e3 - d • e4
    · linear_combination (norm := module) hn y - hn y' + b • e1 - a • e2 - d • e3 + c • e4
    · linear_combination (norm := module) hn z - hn z' + c • e1 + d • e2 - a • e3 - b • e4
    · linear_combination (norm := module) hn t - hn t' + d • e1 - c • e2 + b • e3 - a • e4
  have e : (∑ x, f x) ^ 4 = ∑ p : A × A × A × A, f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2 := by
    simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [e, map_sum, ← (Equiv.ofBijective M (Finite.injective_iff_bijective.1 hi)).sum_comp
    (fun p => f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2)]
  exact Finset.sum_congr rfl fun p _ => (h _ _ _ _).symm
variable [IsTotallyReal F]
theorem mem_integralVectorLattice (x : J → F) : x ∈ IntegralVectorLattice F J ↔ IsIntegralVector₈ x := by
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure h⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h
  | zero => exact fun _ => isIntegral_zero
  | add x y _ _ h h' => exact h.add h'
  | neg x _ h => exact fun j => (h j).neg
theorem mem_dualIntegralVectorLattice (y : J → F) : y ∈ DualIntegralVectorLattice F S ↔ ∀ u, IsIntegralVector₈ u → e1 (BB S u y) = 1 := by
  refine ⟨fun h => ?_, fun h => AddSubgroup.subset_closure fun u => h _ (VI_coe_ringOfIntegers u)⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => intro u hu; obtain ⟨u, rfl⟩ := hu.ex; exact h u
  | zero => intro u _; simp [gramBilinearForm_eq_dotProduct, e1_zero]
  | add x y _ _ h h' => intro u hu; rw [gramBilinearForm_comm, BB_add_left₂, e1_add, gramBilinearForm_comm, h u hu, gramBilinearForm_comm, h' u hu, one_mul]
  | neg x _ h =>
    intro u hu
    rw [← neg_one_smul F x, BB_smul_right, neg_one_mul, ← e1_conj, h u hu, map_one]
theorem dd1 {y : F} (h : ∀ δ : F, (∀ o, IsIntegral ℤ o → e1 (δ * o) = 1) → e1 (δ * y) = 1) : IsIntegral ℤ y := by
  have hk (i) : ∃ m : ℤ, (integralBasis F).repr y i = m := by
    have key (x : F) : Algebra.trace ℚ F ((integralBasis F).traceDual i * x) = (integralBasis F).repr x i := by
      conv_lhs => rw [← (integralBasis F).sum_repr x]
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Module.Basis.trace_traceDual_mul]
      simp
    rw [← key, ← e1_iff]
    refine h _ fun o ho => (e1_iff _).2 ⟨(RingOfIntegers.basis F).repr ⟨o, ho⟩ i, ?_⟩
    rw [key]
    exact integralBasis_repr_apply F ⟨o, ho⟩ i
  choose m hm using hk
  rw [← (integralBasis F).sum_repr y]
  refine .sum _ fun i _ => ?_
  rw [hm, Int.cast_smul_eq_zsmul, integralBasis_apply]
  exact (RingOfIntegers.isIntegral_coe _).zsmul _
theorem integral_of_mem_double_dual (hS : IsPosDefIntMatrix S) {x : J → F} (h : ∀ u ∈ DualIntegralVectorLattice F S, e1 (BB S u x) = 1) : IsIntegralVector₈ x := fun j => by
  have hd : ((S + Sᵀ).map (Int.cast : ℤ → F)).det ≠ 0 := by
    have := (hS.add hS.transpose).det_pos
    rw [← transpose_map, ← Matrix.map_add _ Int.cast_add, ← Int.cast_det] at this
    rw [← Int.cast_det]
    exact_mod_cast this.ne'
  refine dd1 fun δ hδ => ?_
  have key (y : J → F) : BB S (Pi.single j δ ᵥ* ((S + Sᵀ).map (Int.cast : ℤ → F))⁻¹) y = δ * y j := by
    have (u : J → F) : BB S u y = (u ᵥ* (S + Sᵀ).map (Int.cast : ℤ → F)) ⬝ᵥ y := by
      rw [gramBilinearForm_eq_dotProduct, Matrix.map_add _ Int.cast_add, transpose_map, vecMul_add, vecMul_transpose, add_dotProduct, dotProduct_mulVec,
        dotProduct_comm y]
    rw [this, vecMul_vecMul, nonsing_inv_mul _ (Ne.isUnit hd), vecMul_one, single_dotProduct]
  rw [← key]
  exact h _ ((mem_dualIntegralVectorLattice _).2 fun u hu => by rw [gramBilinearForm_comm, key, hδ _ (hu j)])
end SolubleTowers.H.QuadraticGaussSums
end
end
section
open NumberField Matrix AutomorphicRepresentationsGL
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
open H
section real
variable {s : ℂ}
theorem det_ne (g : GL (Fin 2) ℝ) : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
theorem den_ne (g : GL (Fin 2) ℝ) (hs : 0 < s.im) : (g.val 1 0 : ℂ) * s + g.val 1 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  have hc : g.val 1 0 = 0 := by
    rcases him with h | h
    · exact h
    · exact absurd h hs.ne'
  have hd : g.val 1 1 = 0 := by simpa [hc] using hre
  exact det_ne g (by rw [det_fin_two, hc, hd]; ring)
theorem moebius_im₂ (g : GL (Fin 2) ℝ) (hs : 0 < s.im) : (moebiusAction₃ g s).im = g.val.det * s.im / Complex.normSq ((g.val 1 0 : ℂ) * s + g.val 1 1) := by
  have h := Complex.normSq_pos.2 (den_ne g hs)
  unfold moebiusAction₃
  rw [Complex.div_im, det_fin_two]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp
  ring
theorem moebius_im_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (hs : 0 < s.im) : 0 < (moebiusAction₃ g s).im := by
  rw [moebius_im₂ g hs]
  exact div_pos (mul_pos hg hs) (Complex.normSq_pos.2 (den_ne g hs))
theorem den_mul (g h : GL (Fin 2) ℝ) (hh : 0 < h.val.det) (hs : 0 < s.im) :
    ((g * h).val 1 0 : ℂ) * s + (g * h).val 1 1 = ((g.val 1 0 : ℂ) * moebiusAction₃ h s + g.val 1 1) * ((h.val 1 0 : ℂ) * s + h.val 1 1) := by
  have hD := den_ne h hs
  unfold moebiusAction₃
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  field_simp
  ring
theorem moebius_mul₃ (g h : GL (Fin 2) ℝ) (hh : 0 < h.val.det) (hs : 0 < s.im) : moebiusAction₃ (g * h) s = moebiusAction₃ g (moebiusAction₃ h s) := by
  have hD := den_ne h hs
  have hD2 := den_ne g (moebius_im_pos h hh hs)
  have e := den_mul g h hh hs
  have : moebiusAction₃ (g * h) s = ((g * h).val 0 0 * s + (g * h).val 0 1) / (((g.val 1 0 : ℂ) * moebiusAction₃ h s + g.val 1 1) * ((h.val 1 0 : ℂ) * s + h.val 1 1)) := by
    rw [← e]; rfl
  have e2 : ((g * h).val 0 0 : ℂ) * s + (g * h).val 0 1 = ((g.val 0 0 : ℂ) * moebiusAction₃ h s + g.val 0 1) * ((h.val 1 0 : ℂ) * s + h.val 1 1) := by
    unfold moebiusAction₃
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  rw [this, e2, mul_div_mul_right _ _ hD]
  rfl
theorem automorphyFactor_mul (g h : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (hh : 0 < h.val.det) (hs : 0 < s.im) : jj (g * h) s = jj g (moebiusAction₃ h s) * jj h s := by
  unfold jj
  rw [den_mul g h hh hs]
  have : √((g * h).val.det) = √g.val.det * √h.val.det := by
    rw [Units.val_mul, det_mul, Real.sqrt_mul hg.le]
  rw [this]
  push_cast
  rw [div_mul_div_comm]
theorem automorphyFactor_ne_zero (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (hs : 0 < s.im) : jj g s ≠ 0 := by
  unfold jj
  exact div_ne_zero (den_ne g hs) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hg).ne')
theorem moebius_one₂ : moebiusAction₃ 1 s = s := by simp [moebiusAction₃]
theorem jj_one_eq_one : jj 1 s = 1 := by simp [jj]
end real
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def HasTotallyPositiveDet₂ (γ : GL (Fin 2) F) : Prop := Pos γ.val.det
theorem realEmbeddingGL2_map_mul (γ δ : GL (Fin 2) F) (w) : re2 (γ * δ) w = re2 γ w * re2 δ w := map_mul _ _ _
theorem realEmbeddingGL2_one (w : RP F) : re2 (1 : GL (Fin 2) F) w = 1 := map_one _
theorem realEmbeddingGL2_det (γ : GL (Fin 2) F) (w) : (re2 γ w).val.det = reE w γ.val.det := ((reE w).map_det γ.val).symm
theorem HasTotallyPositiveDet₂.mul {γ δ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) (h' : HasTotallyPositiveDet₂ δ) : HasTotallyPositiveDet₂ (γ * δ) := fun w => by
  rw [Units.val_mul, det_mul, map_mul]; exact mul_pos (h w) (h' w)
theorem HasTotallyPositiveDet₂.one : HasTotallyPositiveDet₂ (1 : GL (Fin 2) F) := fun w => by simp
theorem HasTotallyPositiveDet₂.inv {γ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) : HasTotallyPositiveDet₂ γ⁻¹ := fun w => by
  have : reE w (γ⁻¹).val.det * reE w γ.val.det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel]; simp
  exact (mul_pos_iff_of_pos_right (h w)).1 (by rw [this]; exact one_pos)
theorem HasTotallyPositiveDet₂.det {γ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) (w : RP F) : 0 < (re2 γ w).val.det := by rw [realEmbeddingGL2_det]; exact h w
theorem up_act {γ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) {z : Pt F} (hz : Up z) : Up (act (re2 γ) z) := fun w => moebius_im_pos _ (h.det w) (hz w)
theorem act_mul {γ δ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ δ) {z : Pt F} (hz : Up z) : act (re2 (γ * δ)) z = act (re2 γ) (act (re2 δ) z) :=
  funext fun w => by simp only [act, realEmbeddingGL2_map_mul]; exact moebius_mul₃ _ _ (h.det w) (hz w)
theorem act_one (z : Pt F) : act (re2 (1 : GL (Fin 2) F)) z = z := funext fun w => by simp only [act, realEmbeddingGL2_one]; exact moebius_one₂
theorem jk_re2_one_eq_one (k) (z : Pt F) : jk k (re2 (1 : GL (Fin 2) F)) z = 1 := by simp [jk, realEmbeddingGL2_one, jj_one_eq_one]
theorem weightAutomorphyFactor_mul (k) {γ δ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) (h' : HasTotallyPositiveDet₂ δ) {z : Pt F} (hz : Up z) :
    jk k (re2 (γ * δ)) z = jk k (re2 γ) (act (re2 δ) z) * jk k (re2 δ) z := by
  simp only [jk, ← mul_pow, ← Finset.prod_mul_distrib, realEmbeddingGL2_map_mul]
  congr 1
  exact Finset.prod_congr rfl fun w _ => automorphyFactor_mul _ _ (h.det w) (h'.det w) (hz w)
theorem weightAutomorphyFactor_ne_zero (k) {γ : GL (Fin 2) F} (h : HasTotallyPositiveDet₂ γ) {z : Pt F} (hz : Up z) : jk k (re2 γ) z ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ => automorphyFactor_ne_zero _ (h.det w) (hz w))
def R (k : ℕ) (γ : GL (Fin 2) F) (f f' : Pt F → ℂ) : Prop := ∀ z, Up z → f (act (re2 γ) z) = jk k (re2 γ) z * f' z
theorem R.refl (k) (f : Pt F → ℂ) : R k 1 f f := fun z _ => by rw [act_one, jk_re2_one_eq_one, one_mul]
theorem R.eq {k} {f f' : Pt F → ℂ} (h : R k 1 f f') {z} (hz : Up z) : f z = f' z := by
  have := h z hz
  rwa [act_one, jk_re2_one_eq_one, one_mul] at this
theorem R.mul {k} {γ δ : GL (Fin 2) F} {f f' f'' : Pt F → ℂ} (hγ : HasTotallyPositiveDet₂ γ) (hδ : HasTotallyPositiveDet₂ δ) (h : R k γ f f') (h' : R k δ f' f'') : R k (γ * δ) f f'' := fun z hz => by
  rw [act_mul hδ hz, h _ (up_act hδ hz), h' z hz, weightAutomorphyFactor_mul k hγ hδ hz, mul_assoc]
theorem R.inv {k} {γ : GL (Fin 2) F} {f f' : Pt F → ℂ} (hγ : HasTotallyPositiveDet₂ γ) (h : R k γ f f') : R k γ⁻¹ f' f := fun z hz => by
  have h1 := up_act hγ.inv hz
  have e1 : act (re2 γ) (act (re2 γ⁻¹) z) = z := by rw [← act_mul hγ.inv hz, mul_inv_cancel, act_one]
  have h2 := h _ h1
  rw [e1] at h2
  have h3 := weightAutomorphyFactor_mul k hγ hγ.inv hz
  rw [mul_inv_cancel, jk_re2_one_eq_one] at h3
  rw [h2, ← mul_assoc, mul_comm (jk k (re2 γ⁻¹) z), ← h3, one_mul]
end SolubleTowers.AdelicCoefficientSystems
end
end
section
open Matrix Polynomial
noncomputable section
namespace SolubleTowers.AdelicCoefficientSystems
theorem root_ne {p : ℕ} (hp : p.Prime) : ¬ cyclotomic p ℤ ∣ (X - 1 : ℤ[X]) := by
  intro h
  have z := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have h2 := Polynomial.map_dvd (Int.castRingHom ℂ) h
  rw [Polynomial.map_cyclotomic] at h2
  have h3 := eval_dvd (x := Complex.exp (2 * Real.pi * Complex.I / p)) h2
  rw [IsRoot.def.1 (z.isRoot_cyclotomic hp.pos), zero_dvd_iff] at h3
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, eval_sub, eval_X, eval_one] at h3
  exact z.ne_one hp.one_lt (sub_eq_zero.1 h3)
theorem exA (p : ℕ) (hp : p.Prime) : ∃ A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ, A ^ p = 1 ∧ (A - 1).det ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hm : (cyclotomic p ℤ).Monic := cyclotomic.monic p ℤ
  have hpr : Prime (cyclotomic p ℤ) := (cyclotomic.irreducible hp.pos).prime
  have : IsDomain (AdjoinRoot (cyclotomic p ℤ)) := AdjoinRoot.isDomain_of_prime hpr
  have hd : (AdjoinRoot.powerBasis' hm).dim = p - 1 := by
    simp [natDegree_cyclotomic, Nat.totient_prime hp]
  let B : Module.Basis (Fin (p - 1)) ℤ (AdjoinRoot (cyclotomic p ℤ)) := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have : Module.Free ℤ (AdjoinRoot (cyclotomic p ℤ)) := Module.Free.of_basis B
  have : Module.Finite ℤ (AdjoinRoot (cyclotomic p ℤ)) := Module.Finite.of_basis B
  have hx : (AdjoinRoot.root (cyclotomic p ℤ)) ^ p = 1 := by
    have := congrArg (AdjoinRoot.mk (cyclotomic p ℤ)) (cyclotomic_prime_mul_X_sub_one ℤ p)
    simp only [map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at this
    exact (sub_eq_zero.1 this.symm)
  refine ⟨Algebra.leftMulMatrix B (AdjoinRoot.root _), ?_, ?_⟩
  · rw [← map_pow, hx, map_one]
  · have e : Algebra.leftMulMatrix B (AdjoinRoot.root _) - 1 = Algebra.leftMulMatrix B (AdjoinRoot.root (cyclotomic p ℤ) - 1) := by
      rw [map_sub, map_one]
    rw [e, ← Algebra.norm_eq_matrix_det, Ne, Algebra.norm_eq_zero_iff]
    intro h
    have : AdjoinRoot.mk (cyclotomic p ℤ) (X - 1) = 0 := by simpa using h
    exact root_ne hp (AdjoinRoot.mk_eq_zero.1 this)
theorem exists_posDef_isometry_order_prime (p : ℕ) (hp : p.Prime) : ∃ A S : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ, H.IsPosDefIntMatrix S ∧ Aᵀ * S * A = S ∧ A ^ p = 1 ∧ (A - 1).det ≠ 0 := by
  obtain ⟨A, h1, h2⟩ := exA p hp
  refine ⟨A, ∑ i ∈ Finset.range p, (A ^ i)ᵀ * A ^ i, ?_, ?_, h1, h2⟩
  · obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have e : (∑ i ∈ Finset.range p, (A ^ i)ᵀ * A ^ i).map (Int.cast : ℤ → ℝ) =
        1 + ∑ i ∈ Finset.range n, ((A.map (Int.cast : ℤ → ℝ)) ^ (i + 1))ᴴ * (A.map (Int.cast : ℤ → ℝ)) ^ (i + 1) := by
      have hc : ∀ M : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ, M.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix M := fun _ => rfl
      simp only [hc, hn, Finset.sum_range_succ', map_sum, map_add, map_mul, map_pow, pow_zero, transpose_one, mul_one, map_one, conjTranspose_eq_transpose_of_trivial]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RingHom.mapMatrix_apply]
      rw [transpose_pow, transpose_pow]
      congr 1
      · show (Int.castRingHom ℝ).mapMatrix (Aᵀ ^ (i + 1)) = _
        rw [map_pow]; rfl
    rw [H.IsPosDefIntMatrix, e]
    exact PosDef.one.add_posSemidef (posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self _)
  · rw [Finset.mul_sum, Finset.sum_mul]
    have : ∀ i, Aᵀ * ((A ^ i)ᵀ * A ^ i) * A = (A ^ (i + 1))ᵀ * A ^ (i + 1) := fun i => by
      rw [pow_succ A i, transpose_mul]; simp only [Matrix.mul_assoc]
    simp only [this]
    have e1 := Finset.sum_range_succ (fun i => (A ^ i)ᵀ * A ^ i) p
    have e2 := Finset.sum_range_succ' (fun i => (A ^ i)ᵀ * A ^ i) p
    rw [e1] at e2
    simp only [h1, pow_zero] at e2
    exact (add_right_cancel e2).symm
end SolubleTowers.AdelicCoefficientSystems
end
end
