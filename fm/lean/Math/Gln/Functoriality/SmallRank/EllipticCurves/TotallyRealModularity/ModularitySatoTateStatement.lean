import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace TotallyRealEllipticStatement
open GT

variable {F : Type} [Field F] [NumberField F]

section curve
variable (E : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F))

def nm : ℕ := Ideal.absNorm v.asIdeal

def minModel : WeierstrassCurve (v.adicCompletion F) :=
  (E.baseChange (v.adicCompletion F)).minimal (v.adicCompletionIntegers F)

instance : (minModel E v).IsMinimal (v.adicCompletionIntegers F) := by
  unfold minModel; infer_instance

def Good : Prop := (minModel E v).HasGoodReduction (v.adicCompletionIntegers F)

def count : ℕ := Nat.card ((minModel E v).reduction (v.adicCompletionIntegers F)).toAffine.Point

def a : ℤ := (nm v : ℤ) + 1 - (count E v : ℤ)
end curve

def jAf : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) →* G F := emb
  { toFun := fun x => ((0, x) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
    map_zero' := rfl
    map_add' := fun _ _ => Prod.ext (add_zero _).symm rfl
    map_mul' := fun _ _ => Prod.ext (mul_zero _).symm rfl }

def HolWeightTwoAt (φ : G F → ℂ) (w : InfinitePlace F) (hw : w.IsReal) : Prop :=
  let j : GL (Fin 2) ℝ →* G F := jInf w (ringEquivRealOfIsReal hw)
  SmoothAt j φ ∧
  (∀ (θ : ℝ) g, φ (g * j (ex !![0, 1; -1, 0] θ)) = exp (2 * θ * I) * φ g) ∧
  ∀ g, lie j !![1, 0; 0, -1] φ g - I * lie j !![0, 1; 1, 0] φ g = 0

structure IsHilbertWeightTwo (φ : G F → ℂ) : Prop where
  cusp : IsCusp φ
  centre : ∀ (z : (Ad F)ˣ) g, φ (diag z z * g) = φ g
  level : IsOpen {k : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) | ∀ g, φ (g * jAf k) = φ g}
  weight : ∀ (w : InfinitePlace F) (hw : w.IsReal), HolWeightTwoAt φ w hw

def UnramifiedAt (φ : G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
    φ (g * jFin v (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g

def HeckeEigen (φ : G F → ℂ) (v : HeightOneSpectrum (𝓞 F)) (c : ℂ) : Prop :=
  ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
    ∀ g, heckeT v ϖ φ g = c * φ g

variable (E : WeierstrassCurve F)

def Modular : Prop := ∃ φ : G F → ℂ, IsHilbertWeightTwo φ ∧
  ∀ v, Good E v → UnramifiedAt φ v ∧ HeckeEigen φ v (a E v)

def eulerFactor (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  (1 - (a E v : ℂ) * (nm v : ℂ) ^ (-s) + (nm v : ℂ) ^ (1 - 2 * s))⁻¹

def Entire : Prop := ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ v, ¬ Good E v → v ∈ S) →
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
    HasProd (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} => eulerFactor E v.1 s) (L s)

def HasCM : Prop := ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K),
  Module.finrank F K = 2 ∧
  {v : HeightOneSpectrum (𝓞 F) |
    (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime ∧ a E v ≠ 0}.Finite

def SatoTate : Prop := ∀ α β : ℝ, -2 ≤ α → α ≤ β → β ≤ 2 →
  Tendsto (fun X : ℕ =>
      (({v : HeightOneSpectrum (𝓞 F) | nm v ≤ X ∧ Good E v ∧
          (a E v : ℝ) / √(nm v : ℝ) ∈ Set.Icc α β}.ncard : ℝ) /
        ({v : HeightOneSpectrum (𝓞 F) | nm v ≤ X}.ncard : ℝ)))
    atTop (𝓝 (∫ x in α..β, √(4 - x ^ 2) / (2 * Real.pi)))

def Main : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
  (E : WeierstrassCurve F) [E.IsElliptic],
  Modular E ∧ Entire E ∧ (¬ HasCM E → SatoTate E)

end TotallyRealEllipticStatement
