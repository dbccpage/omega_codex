import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.Defs
import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {n m : ℕ} (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ)
structure SimpleSupercuspidalTypeProps (J : Subgroup (GL (Fin m) (v.adicCompletion k))) (χ : GL (Fin m) (v.adicCompletion k) → ℂ)
    (g : GL (Fin m) (v.adicCompletion k)) : Prop where
  mem : ∀ x, x ∈ J ↔ ∃ u, InJ v δ u x
  val : ∀ u x, InJ v δ u x → χ x = chi v δ ϖ u x
  mul : ∀ x ∈ J, ‖χ x‖ = 1 ∧ ‖x.val.det‖ = 1 ∧ ∀ y ∈ J, χ (x * y) = χ x * χ y
  top : IsCompact (J : Set (GL (Fin m) (v.adicCompletion k))) ∧ IsOpen {x | x ∈ J ∧ χ x = 1}
  neg : -1 ∈ J ∧ χ (-1) = 1
  uni : ∀ y ∈ J, Uni y → χ y = psi (ev v (sup 0 y))
  uniformiserRootSpec : (∀ x, IsUniformiserRootMatrix v δ ϖ x ↔ x = g) ∧ g ^ m = blockScalarDiagonal m ϖ ∧ ‖g.val.det‖ = (q v)⁻¹
  nor : ∀ x ∈ J, g * x * g⁻¹ ∈ J ∧ χ (g * x * g⁻¹) = χ x
  cusp : ∀ h i, 0 < i → i < m → ∃ x : Blk m i → v.adicCompletion k, h⁻¹ * RamanujanSelberg.uni x * h ∈ J ∧ χ (h⁻¹ * RamanujanSelberg.uni x * h) ≠ 1
def Eqv (D : G k m → ℂ) : Prop := ∀ u x g, InJ v δ u x → D (g * finitePlaceEmbedding v x) = chi v δ ϖ u x * D g
variable {v}
def IsUnipotentEquivariant₃ (c : k) (A : G k m → ℂ) : Prop := ∀ y g, Uni y → A (y * g) = psi (algebraMap k _ c * sup 0 y) * A g
def Fam (T : Finset (Pl k)) (c : k) (W : G k n → ℂ) : Prop := (∀ g h, glInfiniteComponent g = glInfiniteComponent h → (∀ v ∉ T, gv v g = gv v h) → W g = W h) ∧
  ∀ y g, Uni y → (∀ v ∈ T, gv v y = 1) → W (y * g) = psi (algebraMap k _ c * sup 0 y) * W g
def Lvs (δ ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ) : Prop := ∀ v, HasAddCharConductorMaximalIdeal v (δ v) ∧ Unif v (ϖ v)
def IntegrableOnDetBands [AdeleTopologyProperties k] (D : G k m → ℂ) : Prop := ∀ a b : ℝ, IntegrableOn D {g | lnd g ∈ Set.Icc a b} (qm k m m)
end

structure St_base : Prop where
  adl : AdelesLocallyCompact
  bas : St_bas
  box : St_box
  cmp : St_cmp
  sa : St_sa
  ln : AllIdeleLogNormProperties
  psi : St_psi
  dif : St_dif
  avg : St_avg
  cusp : St_cusp
  z1 : St_z1
  chr : St_char
  mat : St_mat
  qm : ReductionTheoryDef4
  trans : St_trans
  om : ReductionTheoryDef3
  iw : St_iw
  unimodular₂ : ReductionTheoryDef5
  right : St_right
  uni : St_uni
  maj : ReductionTheoryDef2
  cont : St_cont
  co1 : MirabolicExpansion.St_co1
  co2 : MirabolicExpansion.St_co2
  cos : St_cos
  uniformiserAndDetCompatibility₂ : TwistsAndConjugates.UniformiserAndDetCompatibility
  q2 : NumberFieldPlaces.St_q2
def ExistsLocalLevelsAndUniformisers : Prop := ∀ (k : Type) [Field k] [NumberField k], ∃ δ ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ, Lvs δ ϖ
def St_ty1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) (δ : (v.adicCompletion k)ˣ), InJ v δ 1 (1 : GL (Fin m) _) ∧ InJ v δ (-1) (-1 : GL (Fin m) (v.adicCompletion k)) ∧
  ∀ u (x : GL (Fin m) _), InJ v δ u x → ‖x.val.det‖ = 1 ∧ InJ v δ u⁻¹ x⁻¹ ∧ ∀ u' y, InJ v δ u' y → InJ v δ (u * u') (x * y)
def St_ty2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ), 2 ≤ m → HasAddCharConductorMaximalIdeal v δ → Unif v ϖ →
  ∀ u (x : GL (Fin m) _), InJ v δ u x → (∀ u', InJ v δ u' x → chi v δ ϖ u' x = chi v δ ϖ u x) ∧
    ∀ u' y, InJ v δ u' y → chi v δ ϖ (u * u') (x * y) = chi v δ ϖ u x * chi v δ ϖ u' y
def SimpleTypeSubgroupCompact : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ), 2 ≤ m → HasAddCharConductorMaximalIdeal v δ → Unif v ϖ →
  IsCompact {x : GL (Fin m) _ | ∃ u, InJ v δ u x} ∧ {x : GL (Fin m) _ | InJ v δ 1 x ∧ chi v δ ϖ 1 x = 1} ∈ 𝓝 1
def SimpleTypeNormalisingElement : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ), 2 ≤ m → Unif v ϖ → ∃ g : GL (Fin m) _, IsUniformiserRootMatrix v δ ϖ g ∧
  g ^ m = blockScalarDiagonal m ϖ ∧ ‖g.val.det‖ = (q v)⁻¹ ∧ ∀ u x, InJ v δ u x → InJ v δ u (g * x * g⁻¹) ∧ chi v δ ϖ u (g * x * g⁻¹) = chi v δ ϖ u x
def UltrametricEchelonForm : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (m : ℕ) (w : Fin m → ℝ) (V : Submodule K (Fin m → K)),
  (∀ a, 0 < w a) → (∀ a b (s t : K), s ≠ 0 → ‖s‖ * w a = ‖t‖ * w b → a = b) → ∃ I : Finset (Fin m), I.card = Module.finrank K V ∧
    (∀ a ∈ I, ∃ x ∈ V, x a = 1 ∧ ∀ b ≠ a, ‖x b‖ * w b < w a) ∧
    ∀ b ∉ I, ∃ y : Fin m → K, (∀ x ∈ V, y ⬝ᵥ x = 0) ∧ y b = 1 ∧ ∀ a ≠ b, ‖y a‖ * w b < w a
def SimpleTypeUnipotentRadicalConj : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ), HasAddCharConductorMaximalIdeal v δ → Unif v ϖ → ∀ (h : GL (Fin m) _) i, 0 < i → i < m →
  ∃ x : Blk m i → v.adicCompletion k, InJ v δ 1 (h⁻¹ * uni x * h) ∧ chi v δ ϖ 1 (h⁻¹ * uni x * h) ≠ 1
def SimpleSupercuspidalTypeExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (v : Pl k) (δ ϖ : (v.adicCompletion k)ˣ), 2 ≤ m → HasAddCharConductorMaximalIdeal v δ → Unif v ϖ →
  ∃ J χ g, SimpleSupercuspidalTypeProps (m := m) v δ ϖ J χ g
def InverseTransposeLongWeylRules : Prop := ∀ (R : Type) [CommRing R] (n : ℕ), (∀ g h : GL (Fin n) R, transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h ∧ transposeInverse₃ (transposeInverse₃ g) = g ∧
    GeneralLinearGroup.det (transposeInverse₃ g) = (GeneralLinearGroup.det g)⁻¹) ∧ transposeInverse₃ (wl n : GL (Fin n) R) = wl n ∧ (wl n : GL (Fin n) R) * wl n = 1 ∧
  (∀ y : GL (Fin n) R, Uni y → Uni (wl n * transposeInverse₃ y * wl n) ∧ sup 0 (wl n * transposeInverse₃ y * wl n) = -sup 0 y) ∧
  (∀ m (h : m ≤ n) (g : GL (Fin m) R), transposeInverse₃ (up h g) = up h (transposeInverse₃ g)) ∧ ∀ (R' : Type) [CommRing R'] (f : R →+* R'),
    GeneralLinearGroup.map f (wl n) = wl n ∧ ∀ g : GL (Fin n) R, GeneralLinearGroup.map f (transposeInverse₃ g) = transposeInverse₃ (GeneralLinearGroup.map f g)
def WhittakerWeightDual : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (c : k) (a : G k m → ℂ), IsWhittakerTypeWeight T c a → IsWhittakerTypeWeight T (-c) (du a) ∧
  ∀ (C : ℂ) (y : G k m), IsTrivialOffPlaces T y → IsWhittakerTypeWeight T c fun h : G k m => C * a (h * y)
def St_fam : Prop := ∀ (k : Type) [Field k] [NumberField k] (T : Finset (Pl k)) (c : k), (∀ n (W : G k n → ℂ), Fam T c W → Fam T (-c) (du W)) ∧
  ∀ m (W : G k (m + 1) → ℂ) a, Fam T c W → IsWhittakerTypeWeight T c a → IsUnipotentEquivariant₃ c (rs W a)
def SimpleTypeAutomorphicCuspidal : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (v : Pl k) δ ϖ (D : G k m → ℂ), HasAddCharConductorMaximalIdeal v δ → Unif v ϖ → Continuous D → IsInvariantRationalUnipotentFromRow m D → Eqv v δ ϖ D → IsCuspidalFunction₂ D
def St_pure : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) h φ hφ (v : Pl k) (ι : Type) (s : Finset ι) (c : ι → ℂ) (x : ι → GL (Fin m) (v.adicCompletion k)),
  Pure ⟨m, h, φ, hφ⟩ → IsOpen {y | ∀ g, φ (g * finitePlaceEmbedding v y) = φ g} ∧ ∀ ψ : G k m → ℂ, (∀ g, ψ g = ∑ i ∈ s, c i * φ (g * finitePlaceEmbedding v (x i))) →
    ψ ≠ 0 → ∃ hψ, Pure ⟨m, h, ψ, hψ⟩

end GeneralLinearForms.ConverseTheoremPreliminaries
