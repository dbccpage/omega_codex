import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean Corresponds fixed)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

variable (K : Type) [Field K] [NumberField K]

structure St_sums : Prop where
  add : ∀ (a b : Pl K → ℂ) T T', PrimeSum a T → PrimeSum b T' → PrimeSum (a + b) (T + T')
  congr : ∀ (a b : Pl K → ℂ) T, PrimeSum a T → a =ᶠ[cofinite] b → PrimeSum b T
  twist : ∀ (a : Pl K → ℂ) (m : ℕ) u, HasSharpMean a m → PrimeSum (fun v => a v * expImaginary u (lg v)) (Multiset.replicate m u)
  unique : ∀ (a : Pl K → ℂ) T T', PrimeSum a T → PrimeSum a T' → T = T'

structure Flowing (Γ : Type) [Group Γ] [TopologicalSpace Γ] where
  pos : C(Γ, ℝ)
  z : C(ℝ, Γ)
  Fr : Pl K → Γ
  pos_mul : ∀ w w', pos (w * w') = pos w + pos w'
  z_add : ∀ y y', z (y + y') = z y * z y'
  pos_z : ∀ y, pos (z y) = y
  comm : ∀ y w, Commute (z y) w
  pos_Fr : ∀ v, pos (Fr v) = lg v
  sharp : ∀ d (ρ : Rep Γ d), (∀ y, ρ (z y) = 1) → HasSharpMean (fun v => (ρ (Fr v)).1.trace) (fixed fun w => (ρ w).1)

def Counts {Γ : Type} [Group Γ] [TopologicalSpace Γ] {d : ℕ} (pos : Γ → ℝ) (ρ : Rep Γ d) (T : Multiset ℝ) : Prop := ∀ u,
  SteinbergRankThree.Full.Input.Mean (fun w => (ρ w).1.trace * expImaginary (-u) (pos w)) (T.count u) ∧ T.count u = Set.finrank ℂ {x : Fin d → ℂ | ∀ w, (ρ w).1 *ᵥ x = expImaginary u (pos w) • x}

def OneParameterFrequencies : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] d (ρ : Rep Γ d) (z : ℝ → Γ), Continuous z → (∀ y y', z (y + y') = z y * z y') → (∀ y w, Commute (z y) w) →
  0 < d → Automorphic.Curve.Schur (ModelCorollaries.Statement.mat ρ) → ∃ τ, ∀ y, (ρ (z y)).1 = expImaginary τ y • 1

def St_main : Prop := ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] (F : Flowing K Γ) d (ρ : Rep Γ d), ∃ T, PrimeSum (fun v => (ρ (F.Fr v)).1.trace) T ∧ Counts F.pos ρ T

def St_order : Prop := ∀ (f g : ℂ → ℂ) (s : ℂ), s.re = 1 → MeromorphicAt f s → MeromorphicAt g s → (∀ z : ℂ, 1 < z.re → f z = g z) → meromorphicOrderAt f s = meromorphicOrderAt g s

def St_whole : Prop := AdelicTransferComparison.Transfers → ∀ (γ : Sys K) T, IsWeaklyAutomorphic γ → Partial γ T → Complete γ T

variable {K} {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K)

def St_flow : Prop := ∃ F : Flowing K Λ.group, (∀ w, F.pos w = Z.pos w) ∧ (∀ y, (F.z y).1 = Z.real y) ∧ ∀ᶠ v in cofinite, Λ.IsFrob v (F.Fr v)
def St_part : Prop := ∀ d (ρ : Rep Λ.group d) (γ : Sys K), Corresponds Λ ρ γ → ∃ T, Partial γ T ∧ Counts (fun w : Λ.group => Z.pos w) ρ T

structure PoleHypotheses : Prop where
  sums : St_sums K
  oneParameterFrequencies₂ : OneParameterFrequencies
  main : St_main K
  flow : St_flow Λ
  part : St_part Λ
  rep : ∀ γ : Sys K, LanglandsGroupTheory.Represents Θ γ → ∃ (d : ℕ) (ρ : Rep Λ.group d), Corresponds Λ ρ γ

def HasIrreducibleParameter (a : Sys K) : Prop := ∃ (d : ℕ) (ρ : Rep Λ.group d), ST.Irr ρ ∧ Corresponds Λ ρ a
variable (Θ) in
def IsRepresentedWithPartialPoles (γ : Sys K) (T : Multiset ℝ) : Prop := LanglandsGroupTheory.Represents Θ γ ∧ Partial γ T

variable (K Θ) in
def St_lifts : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (t : J → ℝ) (G : Subgroup (ST.UnitaryGroupProduct₂ n)), (∀ i, LanglandsGroupTheory.Represents Θ (α i)) → ST.LawIn n (fun i => ST.tw (α i) (t i)) G →
    ∃ z : ℝ → ST.UnitaryGroupProduct₂ n, (∀ y i, (z y i).1 = expImaginary (t i) y • 1) ∧ ∀ (m : ℕ) (r : Rep (ST.UnitaryGroupProduct₂ n) m) (U : Pl K → ST.UnitaryGroupProduct₂ n), (∀ᶠ v in cofinite, ∀ i, (U v i).1.charpoly.roots = α i v) →
      ∃ T, IsRepresentedWithPartialPoles Θ (fun v => (r (U v)).1.charpoly.roots) T ∧ (∀ u, T.count u = weight r G z u) ∧
        (t = 0 ∨ ModelCorollaries.Statement.IsIrreducible (fun g => (r g).1) → ∃ u, (t = 0 → u = 0) ∧ T = Multiset.replicate (fixed fun g : G => (r g).1) u)
def St_pairs : Prop := ∀ a b, HasIrreducibleParameter Λ a → HasIrreducibleParameter Λ b → ∃ T, IsRepresentedWithPartialPoles Θ (fun v => ten (a v) (b v)) T ∧ OnePole a b T
def St_squares : Prop := ∀ a (ψ : Pl K → ℂ), HasIrreducibleParameter Λ a → LanglandsGroupTheory.Represents Θ (fun v : Pl K => {ψ v}) → ∃ T T', IsRepresentedWithPartialPoles Θ (SatakeSystemBackground.tw (fun v => LanglandsGroupTheory.Statement.symmetric 2 (a v)) ψ) T ∧
    IsRepresentedWithPartialPoles Θ (SatakeSystemBackground.tw (fun v => LanglandsGroupTheory.Statement.exterior 2 (a v)) ψ) T' ∧ OnePole a (SatakeSystemBackground.tw a ψ) (T + T')
def St_adjoint : Prop := ∀ a, HasIrreducibleParameter Λ a → IsRepresentedWithPartialPoles Θ (fun v => (ten (a v) (SatakeSystemBackground.cj a v)).erase 1) 0

def PoleHypothesesForAll₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z)
  (Λ : LanglandsGroupTheory.Labels N K), LanglandsGroupTheory.IsAbsolute N → PoleHypotheses Λ
def St_gal : Prop := PoleHypothesesForAll₂ → (∀ (K : Type) [Field K] [NumberField K], St_whole K) → AdelicTransferComparison.Transfers → Galois

end GeneralLinearForms.Link.LFunctionPoles₂
