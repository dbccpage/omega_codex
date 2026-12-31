import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}
def Loc.Root {F : CuspEigenformOfRank k m} {v : Pl k} (L : Loc F v) (φ : G k (m + 1) → ℂ) (w z : ℂ) : Prop :=
  R v (blockScalarDiagonal (m + 1) (-1)) φ = (w * L.C / ‖L.C‖) • φ ∧ R v (blockScalarDiagonal (m + 1) L.δ) φ = z • φ
def St_sum : Prop := All fun {_ _ _ _ m _ v} L => ∀ φ w z (B : Finset (KO v (m + 1))), L.New φ → L.Root φ w z →
  (∀ κ : KO v (m + 1), ∃! b, b ∈ B ∧ ∀ i, ‖κ.1.val i (Fin.last m) - b.1.val i (Fin.last m)‖ ≤ ‖L.ϖ.val ^ L.a.toNat‖) →
  w • ∑ b ∈ B, psi (ev v (-L.δ.val * b.1.val (Fin.last m) (Fin.last m) / L.ϖ.val ^ L.a.toNat)) • R v (b.1 * L.g₀ L.a.toNat) φ = (√(q v) : ℂ) ^ (L.a.toNat * (m + 1)) • φ
def St_chain : Prop := All fun {_ _ _ _ m _ v} L => ∀ φ w z y, L.New φ → L.Root φ w z → gv v y = 1 →
  co 1 0 φ (y * finitePlaceEmbedding v (dg (fun i => L.δ ^ (m - i.val)) * ConverseTheoremPreliminaries.wl (m + 1) * blockScalarDiagonal m (L.ϖ ^ L.a))) = (z * w) ^ m * co 1 0 φ (y * finitePlaceEmbedding v (dg fun i => L.δ ^ (m - i.val)))
def St_fricke : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (F : CuspEigenformOfRank k m) (L : ∀ v, Loc F v) (D N : (Ad k)ˣ) (w z : Pl k → ℂ), IsDif D → pinf N.val = 1 →
  (∀ v, od (pv v N.val) = (L v).a ∧ (L v).New F.φ ∧ (L v).Root F.φ (w v) (z v)) → ∃ F' : CuspEigenformOfRank k m, (∀ g, F'.φ g = F.φ (transposeInverse₃ g * blockScalarDiagonal m N)) ∧
  (∀ v (L' : Loc F' v), L'.a = (L v).a ∧ L'.New F'.φ) ∧ (∀ᶠ v in cofinite, w v = 1 ∧ Sat v F'.φ ((L v).β.map (·⁻¹))) ∧
  ∀ g, co (-1) 0 F'.φ (jE g * dg fun i => D ^ (m - i.val)) = (∏ᶠ v, w v) ^ m * co 1 0 F.φ (jE (ConverseTheoremPreliminaries.wl (m + 1) * transposeInverse₃ g) * dg fun i => D ^ (m - i.val))

end GeneralLinearForms.Newforms
