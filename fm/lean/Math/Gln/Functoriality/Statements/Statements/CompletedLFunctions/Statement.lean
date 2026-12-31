import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
noncomputable section
namespace CompletedLFunctionResults
open RamanujanSelberg hiding HasInfinitesimalCharacter
open AutomorphicRepresentation
open LocalCorrespondence (lf)
open ArchimedeanLanglandsParameter (realQuasiCharacter complexQuasiCharacter)
open TransferCuspidality (two sym tensorSatake bc automorphicInductionSatake IsDihedral₂ IsTetrahedral IsOctahedral IsQuasiIcosahedral IsCuspidalConstituent)
section arch
variable {Γ : Subgroup (Quaternion ℝ)ˣ} {V : Type} [AddCommGroup V] [Module ℂ V] (a : Representation ℂ Γ V)
def wt (l : ℤ) (u : ℂ) : Submodule ℂ V := ⨅ (x : Γ) (z : ℂ) (_ : x.1.val = z), Module.End.eigenspace (a x) (complexQuasiCharacter l u z)
def sg (c : ℂ) : Submodule ℂ V := ⨅ (x : Γ) (_ : x.1.val = ⟨0, 0, 1, 0⟩), Module.End.eigenspace (a x) c
def overIrr (real : Prop) (f : ℕ → ℂ → ℂ) (g h : ℤ → ℂ → ℂ) : ℂ :=
  if real then (∏ᶠ p : Fin 2 × ℂ, f p.1 p.2 ^ Module.finrank ℂ ↥(wt a 0 p.2 ⊓ sg a ((-1) ^ p.1.val))) *
    ∏ᶠ (p : ℤ × ℂ) (_ : 0 < p.1), g p.1 p.2 ^ Module.finrank ℂ (wt a p.1 p.2)
  else ∏ᶠ p : ℤ × ℂ, h p.1 p.2 ^ Module.finrank ℂ (wt a p.1 p.2)
def ArchLocalLFactorInv (real : Prop) (s : ℂ) : ℂ := overIrr a real (fun e u => (Gammaℝ (s + u + e))⁻¹)
  (fun l u => (Gammaℂ (s + u + l / 2))⁻¹) fun l u => (Gammaℂ (s + u + |l| / 2))⁻¹
def archimedeanEpsilon (real : Prop) (c s : ℂ) : ℂ := overIrr a real (fun e u => I ^ e * realQuasiCharacter e (u + s - 1 / 2) c.re)
  (fun l u => I ^ (l + 1) * realQuasiCharacter (l.toNat + 1) (2 * (u + s - 1 / 2)) c.re) fun l u => I ^ |l| * complexQuasiCharacter l (u + s - 1 / 2) c
end arch
variable {F : Type} [Field F] [NumberField F] {n n' : ℕ}
variable (F) in
structure Aux where
  c : Fˣ
  ψ : ∀ v : Pl F, AddChar (lf v).K Circle
  cont : ∀ v, Continuous (ψ v)
  unr : ∀ᶠ v in cofinite, ∀ x, ‖x‖ ≤ 1 → ψ v x = 1
  triv : ∀ x : F, (∏ᶠ v, ψ v (algebraMap F _ x)) * Circle.exp (2 * Real.pi * (Algebra.trace ℚ F (c * x) : ℚ)) = 1
  Φ : ∀ v : Pl F, (lf v).W
  frob : ∀ v, LocalCorrespondence.LF.deg (Φ v) = -1
  t : InfinitePlace F → F →+* ℂ
  pl : ∀ w, InfinitePlace.mk (t w) = w
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (A : Aux F)
def InverseLocalLFactor₂ (χ : Fam F n) : Pl F ⊕ InfinitePlace F → ℂ → ℂ
  | .inl v => (χ.fin v).WeilDeligneLFactorInv (A.Φ v)
  | .inr w => ArchLocalLFactorInv (χ.inf (A.t w)) w.IsReal
def epsAt (χ : Fam F n) : Pl F ⊕ InfinitePlace F → ℂ → ℂ
  | .inl v => (χ.fin v).eps ε (A.Φ v) (A.ψ v)
  | .inr w => archimedeanEpsilon (χ.inf (A.t w)) w.IsReal (A.t w A.c)
def HasCompletedEulerProduct (χ : Fam F n) (s x : ℂ) : Prop := HasProd (fun v => (InverseLocalLFactor₂ A χ v s)⁻¹) x
def InfiniteLFactorInv (χ : Fam F n) (s : ℂ) : ℂ := ∏ w, InverseLocalLFactor₂ A χ (.inr w) s
def globalEpsilon (χ : Fam F n) (s : ℂ) : ℂ := ∏ᶠ v, epsAt ε A χ v s
def IsDualParameterFamily (χ χ' : Fam F n) : Prop :=
  (∀ v, (χ.fin v).IsDual (χ'.fin v)) ∧ ∀ τ, Nonempty ((χ'.inf τ).Equiv (χ.inf τ).dual)
def Growth (E : ℂ → ℂ) (N : ℝ → ℝ → ℕ) : Prop :=
  ∀ x y : ℝ, ∃ C : ℝ, ∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖E s‖ ≤ C * (1 + |s.im|) ^ N x y
def pol (p : Multiset ℂ) (s : ℂ) : ℂ := (p.map (s - ·)).prod
def CompletedFunctionalEquation₃ (χ χ' : Fam F n) (p : Multiset ℂ) : Prop := ∃ E E' : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ E' ∧
  Growth E 0 ∧ Growth E' 0 ∧
  (∀ s : ℂ, 1 < s.re → ∃ x x', HasCompletedEulerProduct A χ s x ∧ HasCompletedEulerProduct A χ' s x' ∧ E s = pol p s * x ∧ E' s = pol p (1 - s) * x') ∧
  (∀ᶠ v in cofinite, epsAt ε A χ v = 1) ∧ (∀ s, E s = globalEpsilon ε A χ s * E' (1 - s)) ∧ ∀ s : ℂ, s.re ≤ 0 ∨ 1 ≤ s.re → E s ≠ 0
def edge (T : Multiset ℝ) : Multiset ℂ := T.bind fun t => {t * I, 1 + t * I}
def Nice (χ : Fam F n) (T : Multiset ℝ) : Prop := ∀ A χ', IsDualParameterFamily χ χ' → CompletedFunctionalEquation₃ ε A χ χ' (edge T)
def Weak (χ : Fam F n) (T : Multiset ℝ) : Prop := ∀ A χ', IsDualParameterFamily χ χ' →
  (∃ r : Multiset ℂ, (∀ z ∈ r, 0 < z.re ∧ z.re < 1 ∧ InfiniteLFactorInv A χ z = 0 ∧ InfiniteLFactorInv A χ' (1 - z) = 0) ∧
    CompletedFunctionalEquation₃ ε A χ χ' (edge T + r)) ∧
  ∃ (f : ℂ → ℂ) (N : _), Differentiable ℂ f ∧ Growth f N ∧ ∀ s : ℂ, 1 < s.re →
    ∃ x, HasProd (fun v => (InverseLocalLFactor₂ A χ (.inl v) s)⁻¹) x ∧ f s = pol (T.map fun t : ℝ => 1 + t * I) s * x
def Small (χ : Fam F n) : Prop := ∀ τ l u, wt (χ.inf τ) l u ≠ ⊥ → |u.re| < 1 / 2
def Good (χ : Fam F n) (T : Multiset ℝ) : Prop := Weak ε χ T ∧ (Small χ → Nice ε χ T)
def contra (t : ℝ) (a : Pl F → Multiset ℂ) (v : Pl F) : Multiset ℂ := (a v).map fun z => (q v : ℂ) ^ (t * I) / z
def Contra (π : Rep F n) (π' : Rep F n') (t : ℝ) : Prop := ∃ a, π.HasSatakeFamily a ∧ π'.HasSatakeFamily (contra t a)
def IsAbs (π : Rep F n) (t : ℝ) : Prop := π.HasSatakeFamily (contra t fun _ => {1})
section clauses
variable (F)
def Pair : Prop := ∀ n n' (π : Rep F n) (π' : Rep F n') φ φ' χ, π.Cuspidal → π'.Cuspidal → π.Unitary → π'.Unitary →
  π.Rec rec φ → π'.Rec rec φ' → φ.IsTensorFamily φ' χ →
  ((∀ t, ¬ Contra π π' t) → Good ε χ 0) ∧ (∀ t, Contra π π' t → Good ε χ {t}) ∧
  ((∀ τ, HasExponentRealPart (φ.inf τ) 0 ∨ HasExponentRealPart (φ'.inf τ) 0) ∨ π.Tempered ∨ π'.Tempered ∨ n = 1 ∨ n' = 1 → Small χ)
def IsobaricSumLFunctions : Prop := ∀ n r (m : Fin r → ℕ) (σ : ∀ i, Rep F (m i)) (ψ : Fam F n), 0 < r → ψ.IsIsobaricSum rec σ 0 →
  (∃ T : Multiset ℝ, Nice ε ψ T ∧ ∀ t, T.count t = {i | IsAbs (σ i) t}.ncard) ∧
  ∀ n' r' (m' : Fin r' → ℕ) (σ' : ∀ i, Rep F (m' i)) (ψ' : Fam F n') χ, 0 < r' → ψ'.IsIsobaricSum rec σ' 0 → ψ.IsTensorFamily ψ' χ →
    ∃ T : Multiset ℝ, Good ε χ T ∧ ∀ t, T.count t = {p : Fin r × Fin r' | Contra (σ p.1) (σ' p.2) t}.ncard
variable (K : Type) [Field K] [NumberField K] [Algebra F K]
def Below {n n' : ℕ} (χ : Fam F n) (χ' : Fam K n') : Prop := ∀ (A : Aux F) (B : Aux K) s,
  (∀ v, InverseLocalLFactor₂ A χ (.inl v) s = ∏ᶠ (w : Pl K) (_ : w.under (𝓞 F) = v), InverseLocalLFactor₂ B χ' (.inl w) s) ∧
  ∀ v, InverseLocalLFactor₂ A χ (.inr v) s = ∏ w with w.comap (algebraMap F K) = v, InverseLocalLFactor₂ B χ' (.inr w) s
def Formalism (P : Prop) : Prop := ∀ n (π : Rep K n) φ (ψ : Fam F (n * Module.finrank F K)), π.Cuspidal → π.Unitary →
  π.Rec rec φ → φ.Ind ψ → Below F K ψ φ ∧ (P → ∀ A B, globalEpsilon ε A ψ = globalEpsilon ε B φ) ∧
  ∀ n' (π' : Rep F n') φ' (ψ' : Fam K n') χ χ', π'.Cuspidal → π'.Unitary → π'.Rec rec φ' → φ'.Res ψ' → ψ.IsTensorFamily φ' χ → φ.IsTensorFamily ψ' χ' →
    Below F K χ χ' ∧ (P → ∀ A B, globalEpsilon ε A χ = globalEpsilon ε B χ')
variable {F K}
def SmallRankOrTempered (π : Rep F n) : Prop := n ≤ 6 ∨ π.RepTemperedAlmostEverywhere
def Twists (ψ : Fam F n) (b : Pl F → Multiset ℂ) (P : Prop) : Prop :=
  (∃ T, Nice ε ψ T ∧ ∀ t, t ∈ T ↔ IsCuspidalConstituent (contra t fun _ => {1}) b) ∧
  ∀ n' (π' : Rep F n') a' φ' χ, π'.IsUnitaryCuspidalWithSatake a' → π'.Rec rec φ' → ψ.IsTensorFamily φ' χ →
    ∃ T, Good ε χ T ∧ (P ∨ SmallRankOrTempered π' → Nice ε χ T) ∧ ∀ t, t ∈ T ↔ IsCuspidalConstituent (contra t a') b
variable (F K)
def SymmetricPowerLFunctions : Prop := ∀ (π : Rep F 2) α β k φ ψ, π.IsUnitaryCuspidalWithSatake (two α β) → π.Rec rec φ → φ.Sym k ψ → Twists ε rec ψ (sym α β k) True ∧
  (0 < k → (IsDihedral₂ α β → k < 2) → (IsTetrahedral α β → k < 4) → (IsOctahedral α β → k < 6) → (IsQuasiIcosahedral α β → k < 12) → Nice ε ψ 0)
def TripleProductLFunctions : Prop := ∀ n n' (π : Rep F n) (π' : Rep F n') a a' φ φ' ψ, π.IsUnitaryCuspidalWithSatake a → π'.IsUnitaryCuspidalWithSatake a' → π.Rec rec φ → π'.Rec rec φ' →
  SmallRankOrTempered π ∨ SmallRankOrTempered π' → φ.IsTensorFamily φ' ψ → Twists ε rec ψ (tensorSatake a a') (SmallRankOrTempered π ∧ SmallRankOrTempered π')
def BaseChangeLFunctions : Prop := ∀ n (π : Rep F n) a φ (ψ : Fam K n), π.IsUnitaryCuspidalWithSatake a → π.Rec rec φ → φ.Res ψ →
  Twists ε rec ψ (bc K a) (SmallRankOrTempered π)
def InductionLFunctions : Prop := ∀ n (π : Rep K n) b φ (ψ : Fam F (n * Module.finrank F K)), π.IsUnitaryCuspidalWithSatake b → π.Rec rec φ → φ.Ind ψ →
  Twists ε rec ψ (automorphicInductionSatake F b) (SmallRankOrTempered π)
def ArtinConjectureAdmissibleKernel : Prop := ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) φ, Continuous ρ → ρ ≠ 1 →
  (∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val.mulVec y ∈ W) → W = ⊥ ∨ W = ⊤) → AdmKernel F N ρ →
  φ.Gal ρ → Nice ε φ 0
end clauses
def H1 : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Pair F ε rec ∧ IsobaricSumLFunctions F ε rec ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], Formalism F ε rec K False
def H2 : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F →
  SymmetricPowerLFunctions F ε rec ∧ TripleProductLFunctions F ε rec ∧ ArtinConjectureAdmissibleKernel F ε ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K →
    BaseChangeLFunctions F ε rec K ∧ InductionLFunctions F ε rec K ∧ Formalism F ε rec K True
def CompletedLDataExist : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ c, ∃ A : Aux F, A.c = c) ∧
  (∀ n (χ : Fam F n), ∃ χ', IsDualParameterFamily χ χ') ∧ ∀ n n' (φ : Fam F n) (φ' : Fam F n'), ∃ χ, φ.IsTensorFamily φ' χ
def Coord : Prop := ∀ (F : Type) [Field F] (τ : F →+* ℂ) n (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) b l u c s,
  ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u → (ArchLocalLFactorInv a False s = ∏ i, (Gammaℂ (s + u i + |l i| / 2))⁻¹ ∧
    archimedeanEpsilon a False c s = ∏ i, I ^ |l i| * complexQuasiCharacter (l i) (u i + s - 1 / 2) c) ∧
  ∀ (e : Fin n → ℕ) (j : ArchimedeanLanglandsParameter.W τ), j.1.val = ⟨0, 0, 1, 0⟩ → (∀ i, l i = 0 → a j (b i) = (-1 : ℂ) ^ e i • b i) →
    ArchLocalLFactorInv a True s = (∏ i with l i = 0, (Gammaℝ (s + u i + (e i % 2 : ℕ)))⁻¹) * ∏ i with 0 < l i, (Gammaℂ (s + u i + l i / 2))⁻¹ ∧
    archimedeanEpsilon a True c s = (∏ i with l i = 0, I ^ (e i % 2) * realQuasiCharacter (e i % 2) (u i + s - 1 / 2) c.re) *
      ∏ i with 0 < l i, I ^ (l i + 1) * realQuasiCharacter ((l i).toNat + 1) (2 * (u i + s - 1 / 2)) c.re
def Main : Prop := H1 ∧ H2 ∧ CompletedLDataExist ∧ Coord
end CompletedLFunctionResults
