import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne tn)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv)
open GeneralLinearForms.Arcs (HasRoots Growth FinOrder IsStd FarRight eulerTw)

abbrev Cls : Type 1 := ∀ (E : Type) [Field E] [NumberField E], Sys E → Prop
def Unr : Prop := ∀ (k : Type) [Field k] [NumberField k], Main.Unramified k
def Prods : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)), ProductsExactOff S
def ExFin : Prop := Irs ∧ ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K ∧ ∀ f : Form ℚ, Eigen f → ∃ Y : RealIsobaricSum K, Y.rank = f.n ∧ Y.Unitary ∧
  ∀ (w : Pl K) a, Sat (w.under (𝓞 ℚ)) f.φ a → Y.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 ℚ)))
def HoldsInEveryModel (X : Cls → Prop) : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  X fun _ _ _ => LanglandsGroupTheory.Represents Θ

section
variable {k : Type} [Field k] [NumberField k]
def HasRank₃ (n : ℕ) (α : Sys k) : Prop := ∀ᶠ v in cofinite, (α v).card = n
def Irr (α : Sys k) : Prop := HasMeanInnerProduct (tr α) (tr α) 1
def dt (α : Sys k) : Sys k := ch fun v => (α v).prod
def Inside (α c : Sys k) : Prop := ∀ᶠ v in cofinite, HasResidueDegreeOne ℚ v → α v ⊆ c v
def Nearly (ε : ℝ) (α c : Sys k) : Prop := ∃ (ψ : Pl k → ℝ) (m : ℂ), Bd (fun v => (ψ v : ℂ)) ∧ (∀ v, 0 ≤ ψ v) ∧ HasDirichletMean₂ (fun v => (ψ v : ℂ)) m ∧ m.re ≤ ε ∧
  ∀ᶠ v in cofinite, α v ≠ c v → 1 ≤ ψ v
def HasPositiveUpperDirichletMean (φ : Pl k → ℂ) : Prop := ∃ δ > (0 : ℝ), ∃ᶠ σ : ℝ in 𝓝[>] 1, δ * Real.log (σ - 1)⁻¹ ≤ (∑' v, φ v * (q v ^ (-σ) : ℝ)).re
structure Law (R : Sys k → Prop) {ι : Type} (α : ι → Sys k) (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G) (Fr : Pl k → G) : Prop where
  par : ∀ i, ∃ (d : ℕ) (ρ : URep G d), ∀ᶠ v in cofinite, eig ρ (Fr v) = α i v
  mean : ∀ F : C(G, ℂ), (∀ g h, F (h * g * h⁻¹) = F g) → HasDirichletMean₂ (fun v => F (Fr v)) (∫ g, F g ∂μ)
  rep : ∀ (d : ℕ) (ρ : URep G d), R fun v => eig ρ (Fr v)
def Laws (R : Sys k → Prop) : Prop := ∀ (ι : Type) [Finite ι] (α : ι → Sys k), (∀ i, R (α i)) →
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
    (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : IsProbabilityMeasure μ) (Fr : Pl k → G), Law R α G μ Fr
structure ParameterCharacterTheory₂ (R : Sys k → Prop) : Prop where
  tm : ∀ α, R α → Tm α
  tn : ∀ α β, R α → R β → R (tn α β)
  cj : ∀ α, R α → R (cj α)
  dt : ∀ α, R α → R (dt α)
  ip : ∀ α β, R α → R β → ∃ m : ℕ, HasMeanInnerProduct (tr α) (tr β) m
  eq : ∀ α β, R α → R β → Close (tr α) (tr β) → α =ᶠ[cofinite] β
  split : ∀ α, R α → ∃ (r : ℕ) (ρ : Fin r → Sys k), (∀ t, R (ρ t) ∧ Irr (ρ t)) ∧ α =ᶠ[cofinite] ∑ t, ρ t
end

def AllLaws (R : Cls) : Prop := ∀ (K : Type) [Field K] [NumberField K], Laws (R K)
def AllAlg (R : Cls) : Prop := ∀ (K : Type) [Field K] [NumberField K], ParameterCharacterTheory₂ (R K)
def St_law : Prop := HoldsInEveryModel AllLaws
def St_alg : Prop := ∀ (K : Type) [Field K] [NumberField K] (R : Sys K → Prop), (∀ α β, R α → α =ᶠ[cofinite] β → R β) → Laws R → ParameterCharacterTheory₂ R
def Chars (R : Cls) : Prop := (∀ f : Form ℚ, f.n = 1 → Eigen f → R ℚ (FunctorialLifts₂.sat f)) ∧
  ∀ e : Pl ℚ → ℂ, R ℚ (ch e) → IsWeaklyAutomorphic (ch e) ∧ ∃ (t : ℝ) (m : ℕ), 0 < m ∧ ∀ᶠ v in cofinite, (e v * qs v (t * I)) ^ m = 1
def St_chars : Prop := Unr → HoldsInEveryModel Chars
def St_dir : Prop := ∃ M : (Pl ℚ → ℂ) → ℂ, MeanOverPlacesRules M ∧ ∀ φ, Bd φ → 0 < (M φ).re → HasPositiveUpperDirichletMean φ
def PositiveUpperDirichletMeanCongr : Prop := ∀ φ ψ : Pl ℚ → ℂ, Bd φ → φ =ᶠ[cofinite] ψ → HasPositiveUpperDirichletMean φ → HasPositiveUpperDirichletMean ψ
def WeaklyAutomorphicIsPotential : Prop := ∀ γ : Sys ℚ, IsWeaklyAutomorphic γ → Descent.IsPotentiallyAutomorphic γ
def St_places : Prop := ∃ u₀ u₁ w : Pl ℚ, u₀ ≠ u₁ ∧ u₀ ≠ w ∧ u₁ ≠ w ∧ Inert GaussianRationalField w

def Both (R : Cls) : Prop := ∀ S (f : Form GaussianRationalField) c, 3 ≤ f.n → Par f S c → ∃ α, R GaussianRationalField α ∧ Irr α ∧ Inside α (c + cj c)
def St_both : Prop := St_empty → St_law → St_alg → (∀ n, RamanujanBound.Statement.Ramanujan n) → AdelicTransferComparison.Transfers → HoldsInEveryModel Both
def CountablyManyIrreducibleParameters (R : Cls) : Prop := ∃ 𝒞 : Set (Sys GaussianRationalField), 𝒞.Countable ∧ ∀ α, R GaussianRationalField α → Irr α → ∃ σ ∈ 𝒞, ∃ y : ℝ, α =ᶠ[cofinite] tw σ fun v => qs v (y * I)
def St_count : Prop := HoldsInEveryModel CountablyManyIrreducibleParameters
def EichlerShimuraRelation₂ (R : Cls) : Prop := ∀ S (f : Form GaussianRationalField) c, 3 ≤ f.n → Par f S c → ∃ α, R GaussianRationalField α ∧ Irr α ∧ Inside α c
def EichlerShimuraStatement₂ : Prop := Unr → ∀ R, Pre R → AllAlg R → Both R → CountablyManyIrreducibleParameters R → EichlerShimuraRelation₂ R

def St_fam : Prop := Unr → Prods → Good → ∀ n ≥ 2, ∀ (N h' : ℕ), ∃ h, ∀ (E : Type) [Field E] [NumberField E] S (c α : Sys E) (d m : ℕ), IsUnimodularCuspidalOff S c → HasRank₃ n c →
  (∃ v ∉ S, Gen h (c v)) → Tm α → HasRank₃ d α → 0 < d → HasMeanInnerProduct (tr α) (tr α) m → m ≤ N → IsWeaklyAutomorphic (dt α) → Inside α c → ∃ᶠ v in cofinite, Gen h' (c v) ∧ (α v).toFinset = (c v).toFinset
def Dim (R : Cls) : Prop := ∀ n ≥ 2, ∀ (N : ℕ), ∀ ε > (0 : ℝ), ∃ h, ∀ (E : Type) [Field E] [NumberField E] S (c α : Sys E) (d m : ℕ), IsUnimodularCuspidalOff S c → HasRank₃ n c →
  (∃ v ∉ S, Gen h (c v)) → R E α → HasRank₃ d α → 0 < d → HasMeanInnerProduct (tr α) (tr α) m → m ≤ N → IsWeaklyAutomorphic (dt α) → Inside α c → ∃ ρ, R E ρ ∧ HasRank₃ n ρ ∧ Nearly ε ρ c
def St_dim : Prop := St_fam → CompactGroupFewEigenvalues → St_simple → Unr → Prods → Good → ∀ R, AllLaws R → AllAlg R → Dim R
def Down (R : Cls) : Prop := ∀ (n N : ℕ), ∃ ε > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (c : Sys ℚ) (ρ : Sys E) (M : (Pl ℚ → ℂ) → ℂ), Module.finrank ℚ E ≤ N →
  Tm c → HasRank₃ n c → Irr (res E c) → R E ρ → HasRank₃ n ρ → Nearly ε ρ (res E c) → MeanOverPlacesRules M →
  ∃ (θ : Sys ℚ) (m : ℕ), R ℚ θ ∧ Irr θ ∧ HasRank₃ (m * n) θ ∧ HasMeanInnerProduct (tr (res E θ)) (tr (res E θ)) (m ^ 2 : ℕ) ∧ ε ≤ (M fun v => tr θ v * conj (tr c v)).re
def St_down : Prop := ∀ R, Pre R → AllAlg R → Down R
def Seed (R : Cls) (n : ℕ) : Prop := ∃ h, ∀ w S (c : Sys ℚ), Inert GaussianRationalField w → w ∉ S → IsUnimodularCuspidalOff S c → HasRank₃ n c → Gen h (c w) →
  ∃ γ, R ℚ γ ∧ Irr γ ∧ HasRank₃ n γ ∧ HasPositiveUpperDirichletMean fun v => tr γ v * conj (tr c v)
structure ParameterClassHypotheses (R : Cls) : Prop where
  unr : Unr
  prods : Prods
  ex : ExFin
  pre : Pre R
  alg : AllAlg R
  chars : Chars R
  es : EichlerShimuraRelation₂ R
  dim : Dim R
  down : Down R
  dir : St_dir
def St_high : Prop := ∀ R, ParameterClassHypotheses R → ∀ n ≥ 3, Seed R n
structure Cubic : Type 1 where
  (K E : Type)
  [fK : Field K]
  [nK : NumberField K]
  [fE : Field E]
  [nE : NumberField E]
  [aK : Algebra K E]
  [aI : Algebra GaussianRationalField E]
  gal : IsGalois ℚ E
  three : Module.finrank ℚ K = 3
  le : Module.finrank ℚ E ≤ 12
attribute [instance] Cubic.fK Cubic.nK Cubic.fE Cubic.nE Cubic.aK Cubic.aI
def Fields : Prop := ∃ X : ℕ → Cubic, Orth (fun j => tr (inductionToRat (SatakeSystemBackground.one : Sys (X j).E)) - tr (inductionToRat (SatakeSystemBackground.one : Sys GaussianRationalField))) ∧
  Orth fun j v => tr (res GaussianRationalField (inductionToRat (SatakeSystemBackground.one : Sys (X j).K))) v ^ 2 - 2
def St_fields : Prop := Unr → ExFin → Fields
def St_two : Prop := Fields → ∀ R, ParameterClassHypotheses R → Seed R 2

def Sharp (a : ℕ → Pl ℚ → ℂ) (n k : ℕ) (C : ℝ) (β : Sys ℚ) : Prop := ∃ Λ L, FinOrder Λ ∧ IsStd β L ∧ (FarRight fun s => Λ s = ∏ i ∈ Finset.range n, eulerTw (a i) β s) ∧
  ∀ s : ℂ, s.re = 1 / 2 - k → ∃ s' : ℂ, s'.re = s.re ∧ |s'.im - s.im| ≤ 1 ∧ ‖Λ s‖ ≤ C * ‖L s'‖ ^ n
def Hyp (a : ℕ → Pl ℚ → ℂ) (n : ℕ) (T : Form ℚ → Prop) : Prop := ∀ᶠ k in atTop, ∃ C, ∀ (f : Form ℚ) β, Eigen f → T f → HasRoots f β →
  Sharp a n k C β ∧ Sharp (fun i v => conj (a i v)) n k C β
def Off (S : Finset (Pl ℚ)) (a : ℕ → Pl ℚ → ℂ) : Prop := ∀ i v, ‖a i v‖ = if v ∈ S then 0 else 1
def systemOfFunctions (n : ℕ) (a : ℕ → Pl ℚ → ℂ) : Sys ℚ := fun v => (Multiset.range n).map (a · v)
def Twists (R : Cls) : Prop := ∀ n ≥ 1, ∀ (γ : Sys ℚ) S₀, R ℚ γ → HasRank₃ n γ → ∃ S ⊇ S₀, ∃ a, Off S a ∧ systemOfFunctions n a =ᶠ[cofinite] γ ∧
  ∀ m, n < m ∨ (m < n ∧ Irr γ) → Hyp a n fun f => f.n = m ∧ R ℚ (FunctorialLifts₂.sat f)
def St_twists : Prop := Unr → B.One → HoldsInEveryModel fun R => Chars R → AllAlg R → Twists R

def Special (h : ℕ) (u w : Pl ℚ) (f : Form ℚ) : Prop := (∃ δ ϖ, HasAddCharConductorMaximalIdeal u δ ∧ Unif u ϖ ∧ Eqv u δ ϖ f.φ) ∧ ∃ b, Sat w f.φ b ∧ Gen h b
def Rigid : Prop := Main.Unramified ℚ → ∀ r ≥ 1, ∀ (h : ℕ) (v₀ v₁ v₂ : Pl ℚ) (π : Form ℚ), v₀ ≠ v₁ → v₀ ≠ v₂ → v₂ ≠ v₁ → π.n = r + 1 → Eigen π → Special 0 v₂ v₁ π →
  ∃ S₀, ∀ S ⊇ S₀, ∀ a, Off S a → Hyp a (r + 1) (fun f => f.n = r ∧ (2 ≤ r → Special h v₀ v₁ f)) →
    HasPositiveUpperDirichletMean (fun v => tr (systemOfFunctions (r + 1) a) v * conj (tr (FunctorialLifts₂.sat π) v)) → systemOfFunctions (r + 1) a =ᶠ[cofinite] FunctorialLifts₂.sat π
def Conv : Prop := Main.Unramified ℚ → ∀ n ≥ 1, ∃ m > n, ∀ (h : ℕ) (u w : Pl ℚ), u ≠ w → ∃ S₀, ∀ S ⊇ S₀, ∀ a, Off S a →
  (∀ θ > (1 : ℝ), ∀ᶠ k in atTop, ∃ C, ∀ (f : Form ℚ) β, f.n = m → Eigen f → Special h u w f → HasRoots f β → Growth (fun i v => conj (a i v)) n θ k C β) →
  IsWeaklyAutomorphic (systemOfFunctions n a)

end UnramifiedPlaces.PotentialAutomorphy
