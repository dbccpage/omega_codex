import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.FieldTowers
open DworkFamily.St

section base
variable (k : Fld) [NumberField k] [IsCMField k]
def BaseField : Prop := ∀ P : RamanujanSelberg.Pl k, ∃ x y : 𝓞 k, (y : k) = IsCMField.complexConj k x ∧ y - x ∉ P.asIdeal
def isConjugatePlace₂ (w w' : RamanujanSelberg.Pl k) : Prop := UnitaryTraceFormula.IsConjugatePlace w w'
def IsSplitPlace (w : RamanujanSelberg.Pl k) : Prop := ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w' ≠ w
end base

variable {k : Fld} [NumberField k] [IsCMField k]

def Polarised (N : ℕ) (f : RamanujanSelberg.Form k) : Prop := f.n = N ∧ Odd N ∧ ArtinGalois.Aut.Polarised f

def HasWeight (l : (k →+* ℂ) → Multiset ℤ) (f : RamanujanSelberg.Form k) : Prop :=
  ∀ τ : k →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ ((l τ).map fun m : ℤ => (m : ℂ))

def GapGe (l : (k →+* ℂ) → Multiset ℤ) (g : ℕ) : Prop :=
  ∀ τ, ∀ a ∈ l τ, ∀ b ∈ l τ, a ≠ b → (g : ℤ) ≤ |a - b|

def InSpan {n : ℕ} (φ φ' : RamanujanSelberg.G k n → ℂ) : Prop :=
  ∃ (s : Finset (RamanujanSelberg.G k n)) (c : RamanujanSelberg.G k n → ℂ), φ' = fun g => ∑ h ∈ s, c h * φ (g * h)

abbrev Res (w : RamanujanSelberg.Pl k) : Type := IsLocalRing.ResidueField (w.adicCompletionIntegers k)

def Elliptic (e : ℕ) (w : RamanujanSelberg.Pl k) (f : RamanujanSelberg.Form k) : Prop :=
  2 ≤ e ∧ ∃ (ϖ : (w.adicCompletion k)ˣ) (ψ₀ : AddChar (Res w) ℂ) (β : Matrix (Fin f.n) (Fin f.n) (Res w))
    (φ' : RamanujanSelberg.G k f.n → ℂ), RamanujanSelberg.Unif w ϖ ∧ ψ₀ ≠ 1 ∧ Irreducible β.charpoly ∧ InSpan f.φ φ' ∧ φ' ≠ 0 ∧
    ∀ (x : Matrix (Fin f.n) (Fin f.n) (w.adicCompletionIntegers k)) (g : GL (Fin f.n) (w.adicCompletion k)),
      g.val = 1 + ϖ.val ^ (e - 1) • x.map (fun y => (y : w.adicCompletion k)) →
      ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = ψ₀ (Matrix.trace (β * x.map (IsLocalRing.residue _))) * φ' h

def CondLe (e₀ : ℕ) (w : RamanujanSelberg.Pl k) (f : RamanujanSelberg.Form k) : Prop :=
  ∃ (ϖ : (w.adicCompletion k)ˣ) (φ' : RamanujanSelberg.G k f.n → ℂ), RamanujanSelberg.Unif w ϖ ∧ InSpan f.φ φ' ∧ φ' ≠ 0 ∧
    ∀ g : GL (Fin f.n) (w.adicCompletion k), g ∈ RamanujanSelberg.KO w f.n →
      (∀ i j : Fin f.n, i.val + 1 = f.n →
        Valued.v (g.val i j - if j = i then 1 else 0) ≤ Valued.v (ϖ.val ^ e₀)) →
      ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h

variable (k) in
structure Tower where
  N : ℕ
  odd : Odd N
  l : (k →+* ℂ) → Multiset ℤ
  card : ∀ τ, (l τ).card = N
  nodup : ∀ τ, (l τ).Nodup
  conj : ∀ τ, l ((starRingEnd ℂ).comp τ) = (l τ).map Neg.neg
  Sd : Finset (RamanujanSelberg.Pl k)
  Sf : Finset (RamanujanSelberg.Pl k)
  e₀ : ℕ
  ne : Sd.Nonempty
  disj : Disjoint Sd Sf
  splitD : ∀ w ∈ Sd, IsSplitPlace k w ∧ ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w' ∈ Sd
  splitF : ∀ w ∈ Sf, IsSplitPlace k w ∧ ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w' ∈ Sf

namespace Tower
variable (Tw : Tower k)
def S : Finset (RamanujanSelberg.Pl k) := Tw.Sd ∪ Tw.Sf
def Gap : ℕ := sSup {g : ℕ | GapGe Tw.l g}
abbrev Dat : Type := {w : RamanujanSelberg.Pl k // w ∉ Tw.S} → Multiset ℂ
def Member (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) : Prop :=
  Polarised Tw.N f ∧ HasWeight Tw.l f ∧ (∀ w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, RamanujanSelberg.Sat w.1 f.φ (t w)) ∧
    (∀ w ∈ Tw.Sd, Elliptic e w f) ∧ ∀ w ∈ Tw.Sf, CondLe Tw.e₀ w f ∧ ArtinGalois.Aut.NoMon w f.φ
def Floor (e : ℕ) : Set Tw.Dat := {t | ∃ f, Tw.Member e t f}
def T (e : ℕ) : ℝ := ∏ w ∈ Tw.Sd, RamanujanSelberg.q w ^ e
def X (e : ℕ) : ℝ := Tw.T e ^ Tw.N
end Tower

end ArtinGalois.FieldTowers
namespace ArtinGalois
@[instance_reducible] def alg {E F : DworkFamily.St.Fld} (h : E ≤ F) : Algebra E F :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra
end ArtinGalois
namespace ArtinGalois.FieldTowers
open DworkFamily.St

def WeakBCDat {k K : Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) {S : Finset (RamanujanSelberg.Pl k)}
    (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) : Prop :=
  letI := ArtinGalois.alg hkK
  ∃ B : RamanujanSelberg.RealIsobaricSum K, ∀ᶠ w in cofinite, ∀ v : {w : RamanujanSelberg.Pl k // w ∉ S}, w.under (𝓞 k) = v.1 →
    B.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k))

def ALayer (k' L M : Fld) : Prop :=
  k' ≤ M ∧ M ≤ L ∧ ∃ m, Subgroup.lowerCentralSeries (DworkFamily.St.Gal M) m ≤ DworkFamily.St.Gal L

structure Setting (k k' L K : Fld) : Prop where
  le1 : k ≤ k'
  le2 : k' ≤ K
  le3 : K ≤ L
  fin : FiniteDimensional ℚ L
  gal1 : letI := ArtinGalois.alg le1; IsGalois k k'
  ab : letI := ArtinGalois.alg le1; ∀ a b : k' ≃ₐ[k] k', a * b = b * a
  gal2 : letI := ArtinGalois.alg (le2.trans le3); IsGalois k' L
  galoisOverBase : letI := ArtinGalois.alg (le1.trans (le2.trans le3)); IsGalois k L

def H (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] (hK : k ≤ K) : Prop :=
  ∀ N₀ : ℕ, ∃ N ≥ N₀, Odd N ∧ ∀ g₀ : ℕ, ∃ Tw : Tower k, Tw.N = N ∧ g₀ ≤ Tw.Gap ∧
    ∃ δ > (0 : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ e : ℕ, x ≤ e ∧ (e : ℝ) ≤ 2 * x ∧
      δ * (Tw.Floor e).ncard ≤ {t ∈ Tw.Floor e | WeakBCDat hK t ∧
        ∀ (M : Fld) [NumberField M] (hM : k ≤ M), ALayer k' L M → WeakBCDat hM t}.ncard

def SplitsCompletely (p : ℕ) (k' : Fld) [NumberField k'] : Prop :=
  ∀ P : RamanujanSelberg.Pl k', (p : 𝓞 k') ∈ P.asIdeal → P.asIdeal.ramificationIdx ℤ = 1 ∧ P.asIdeal.inertiaDeg ℤ = 1

def WeakInductionTheorem : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] (hS : Setting k k' L K),
  BaseField k → H k k' L K (hS.le1.trans hS.le2) →
    ∀ f : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph f.φ → letI := ArtinGalois.alg (hS.le1.trans hS.le2); ∃ B : RamanujanSelberg.RealIsobaricSum k, ArtinGalois.Aut.WeakInd f B

def InducibilityHypothesis (L₀ K₀ : Fld) : Prop := ∀ P : Finset ℕ, ∃ (k k' : Fld) (_ : NumberField k) (_ : IsCMField k)
  (_ : NumberField k') (_ : NumberField ↥(K₀ ⊔ k')) (hS : Setting k k' (L₀ ⊔ k') (K₀ ⊔ k')),
  BaseField k ∧ IsGalois ℚ k' ∧ (∀ a b : k' ≃ₐ[ℚ] k', a * b = b * a) ∧
  (∀ p ∈ P, p.Prime → SplitsCompletely p k') ∧ H k k' (L₀ ⊔ k') (K₀ ⊔ k') (hS.le1.trans hS.le2)

def InducibleOfHypothesis : Prop := ∀ (L₀ K₀ : Fld) [NumberField K₀], FiniteDimensional ℚ L₀ → Normal ℚ L₀ → K₀ ≤ L₀ →
  InducibilityHypothesis L₀ K₀ → ArtinGalois.Aut.Inducible K₀
end ArtinGalois.FieldTowers
