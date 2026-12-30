import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.SlowlyGrowingDepths

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr Indep finsetBoxSum)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (hd)
open PeriodBoundJetGap (Fld)
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}

def sf {b : Base} {V : Type} [Fintype V] (K : ℕ → Type) [∀ j, Field (K j)] (ι : ExponentialSizeIndexSets b) (a : MonomialBoxLevel b V) (u : Option V) (i : ℕ → ℕ) : Mat K (amb ι a) (amb ι a) :=
  fun j y z => if y.1 = z.1 ∧ ∀ u', (y.2 u' : ℕ) = z.2 u' + if u' = u then i j else 0 then 1 else 0
def ModularOfShiftInvariantTiling : Prop := ∀ {A : Arith} {b : Base} {F : Fld} (g : ModuleSystemFoundation A b F) {V : Type} [Fintype V] {ι : ExponentialSizeIndexSets b} (a a' : MonomialBoxLevel b V) (y : g.toGlobalLocalConeSystem.S.X (amb ι a)),
  Tendsto b.H₀ b.U atTop → (∀ p, Tendsto p b.U atTop → Times p a a' →
    (∀ u i, (∀ j, i j ≤ a.s j u) → g.toGlobalLocalConeSystem.S.op (sf _ ι a' u i) (up _ a a' y) = up _ a a' y) → IsModularAtLevel _ a y) ∧ (Fit a a' → IsModularAtLevel _ a y → IsModularAtLevel _ a' (up _ a a' y))
abbrev JointlyUniformMod {σ : Type} [Fintype σ] {m : ℕ} [NeZero m] (E : σ → NameSampleSpace → ZMod m) : Prop := JetTheory.Unif fun ω α => E α ω
namespace Cx
variable (c : Cx A T x) {σ : Type} [Fintype σ]
abbrev TaylorIndex (σ : Type) := σ × (Option c.V → Fin (2 * k))
abbrev BoundedCoefficientIndex (σ : Type) (K : ℕ) := σ × (Option c.V → Fin (K + 1))
abbrev Nam (σ : Type) := ℕ → NameSampleSpace → σ → c.ContextPolynomials
def nu (j : ℕ) : ℕ := c.sc 3 j * c.D₁ j
def a₂ : MonomialBoxLevel c.b c.V := c.lv (c.sc 2) (c.sc 2) (c.sc 2)
variable {c}
def integerTaylorCoefficient (G : NameSampleSpace → σ → c.ContextPolynomials) (s : Option c.V → ℤ) (y : c.TaylorIndex σ) (ω : NameSampleSpace) : ℤ := MvPolynomial.eval s (hd (mon y.2) (G ω y.1))
def zetaOfName (v : Win c.F) (d : σ → ℕ) (G : c.Nam σ) (j : ℕ) (s : Option c.V → ℤ) := zq v j (fun y : c.TaylorIndex σ => d y.1 - ∑ u, (y.2 u : ℕ)) (integerTaylorCoefficient (G j) s)
def BoundedDegreeNearlyUniform (v : Win c.F) (G : c.Nam σ) : Prop := ∃ K : ℕ → ℕ, ∀ᶠ j in c.UU, 2 * k ≤ K j ∧ K j ≤ c.κ j ^ c.E ∧ Loc (G j) ∧ (∀ ω p u, (G j ω p).degreeOf u ≤ K j) ∧
  ∃ E : c.BoundedCoefficientIndex σ (K j) → NameSampleSpace → ZMod (pw v (2 * k) j), JointlyUniformMod E ∧ pr (fun ω => ∃ y, E y ω ≠ (G j ω y.1).coeff (mon y.2)) ≤ (c.lg j)⁻¹ ^ 4
def NameSizeCondition (β : ℕ → ℕ) (h : ℕ → ℝ) : Prop := ∀ᶠ j in c.UU, c.Q j ^ (8 * k + 4) ≤ β j ∧ Real.log (β j) ≤ h j
def Lw (G : c.Nam σ) : Prop := ∀ y, ∃ β, c.NameSizeCondition β (fun j => c.κ j ^ (2 * c.E + 1)) ∧ ∀ᶠ j in c.UU, ∀ s : Option c.V → ℤ, (∀ u, |s u| ≤ c.Q j) → U.Adm (c.lg j) (β j) (integerTaylorCoefficient (G j) s y)
def evG (K : ℕ → Type) [∀ j, CommRing (K j)] (a : MonomialBoxLevel c.b c.V) : Mat K (c.O a) (c.O a) := fun j s e => ∏ u, ((s.2 u : ℕ) : K j) ^ (e.2 u : ℕ)
def IsG (d : σ → ℕ) (G : c.Nam σ) (a : MonomialBoxLevel c.b c.V) (y : c.K.S.X (c.O a)) : Prop := ∀ᶠ v in c.most,
  (c.pl v).S.op (evG _ a) (c.red v y) = (c.pl v).S.par (ι := c.O a) fun j s => zetaOfName v d G j fun u => (s.2 u : ℕ)
abbrev sd' (C j : ℕ) (y : c.BoundedCoefficientIndex σ (c.κ j ^ C)) : ℕ := side (c.Q j) (c.κ j) (card (Option c.V)) C (∑ u, y.2 u)
def nam (C : ℕ) (e : ∀ j, c.BoundedCoefficientIndex σ (c.κ j ^ C) → ℕ) : c.Nam σ := fun j ω p => ∑ α, .monomial (mon α) (iv (coord (sd' C j (p, α)) (e j (p, α))) ω)
variable (c)
def AtomsOnWindow (T : ℕ → ℝ) (H : ℕ → ℕ) (h : ℕ → ℝ) : Prop := ∀ r ≤ 2 * k, ∀ β, c.NameSizeCondition β h →
  ∃ y : U.AtomData c.g.toGlobalLocalConeSystem (c.hb H) c.lg β, U.Shows c.g.toGlobalLocalConeSystem c.𝒮 c.most c.lg (c.a₀ ·) T r β y.y
def Ats : Prop := c.AtomsOnWindow (c.sc 4 ·) (c.sc 1) (fun j => c.κ j ^ (2 * c.E + 1)) ∧ ∃ T, c.AtomsOnWindow T (fun j => c.D j / c.D₁ j) (c.lg · ^ 2) ∧
  (∀ᶠ j in c.UU, c.sc 4 j ≤ T j ∧ 2 * T j ≤ c.Q j) ∧ Tendsto (fun j => U.om (c.a₀ j) (T j) / c.lg j) c.UU (𝓝 1)
def Nms : Prop := ∀ (σ : Type) [Fintype σ] (C : ℕ) e (R : c.Nam σ), 0 < C → C ≤ c.E → (∀ᶠ j in c.UU, Function.Injective (e j) ∧
  Indep (fun ω y => coord (sd' C j y) (e j y) ω) (R j) ∧ ∀ ω p u, (R j ω p).degreeOf u ≤ c.κ j ^ C) → (∀ v, c.IsContextWindow v → BoundedDegreeNearlyUniform v (nam C e + R)) ∧
    ((∀ᶠ j in c.UU, ∀ ω p α, |(R j ω p).coeff α| ≤ c.Q j ^ c.κ j ^ C) → Lw (nam C e + R))
def CvG : Prop := ∀ v (σ : Type) [Fintype σ] (d : σ → ℕ) (G : c.Nam σ), c.IsContextWindow v → (∀ p, d p ≤ 2 * k) → BoundedDegreeNearlyUniform v G → (∀ (ι : ExponentialSizeIndexSets c.b) (s : ∀ j, ι.ι j → _), Tight _ (ι := ι) fun j y => zetaOfName v d G j (s j y)) ∧
  ∀ ι κ (r : U.IndexedModules (c.pl v).K (fun _ => Option c.V) (c.D₁ ^ 2) ι) (r' : U.IndexedModules _ _ _ κ) θ, IsQuasiIsomorphism₂ θ → U.TwI r r' θ c.nu →
    (c.pl v).S.op θ ((c.pl v).S.par fun j y => zetaOfName v d G j (r.w j y)) = (c.pl v).S.par fun j y => zetaOfName v d G j (r'.w j y)
def Hul : Prop := ∀ (σ : Type) [Fintype σ] (d : σ → ℕ) (G : c.Nam σ), (∀ p, d p ≤ 2 * k) → (∀ v, c.IsContextWindow v → BoundedDegreeNearlyUniform v G) → Lw G →
  ∃ y ∈ c.HeightIndexedElementSet (c.sc 1) (c.O c.a₂), IsModularAtLevel _ _ y ∧ IsG d G _ y ∧ ∀ a, Fit c.a₂ a → (∀ᶠ j in c.UU, ∀ u, a.s j u ≤ c.Q j) →
    up _ _ a y ∈ c.HeightIndexedElementSet (c.sc 1) _ ∧ IsModularAtLevel _ _ (up _ _ a y) ∧ IsG d G a (up _ _ a y)
def Cel : Prop := ∀ d ≤ 2 * k, ∀ (μ : ℕ → ℕ) (Z : ∀ j, NameSampleSpace → c.Zn j),
  (∀ᶠ j in c.UU, JetTheory.Unif (Z j) ∧ c.Q j ^ (2 * k + 2) ≤ μ j ∧ μ j * c.Q j ^ (2 * k + 1) ≤ l ^ c.ν j) → ∃ y ∈ c.HeightIndexedElementSet (fun j => c.D j / c.D₁ j) (one c.b),
    ∀ᶠ v in c.most, c.red v y = (c.pl v).pt _ fun j ω => (c.qi v d j * Z j ω).val / μ j
def Pos : Prop := ∀ d : Fin n → ℕ, (∀ p, d p ≤ 2 * k) → ∀ y : c.TruncationAuxType, IsModularAtLevel _ _ y →
  (∀ g : ℕ → Ren, (∀ j, (∀ e, c.Z j e ∘ (g j).1 = c.Z j e) ∧ ∀ h, Commute (c.π j h) (g j)) → c.K.S.ren g y = y) → 0 ≤ ip y (c.hD d)
end Cx
def HullPointsAuxiliaryStatement : Prop := All fun c => c.Pos
def AtomsStatement : Prop := All fun c => c.Ats
def VariableNamesStatement : Prop := All fun c => c.Nms
def HullCellStatement : Prop := All fun c => c.CvG
def HullStatement : Prop := All fun c => c.Ats → c.CvG → c.Hul
def CellsStatement : Prop := All fun c => c.Ats → c.Cel

end JetModuleSystems.S
