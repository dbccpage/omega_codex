import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain Matrix Filter IntermediateField RamanujanSelberg
open scoped Classical Pointwise
noncomputable section
namespace SolubleTowers
def IsTower (F K : Type) [Field F] [Field K] [Algebra F K] : Prop :=
  Relation.ReflTransGen (fun E E' : IntermediateField F K => ∃ h : E ≤ E',
    IsGalois E (extendScalars h) ∧ (Module.finrank E (extendScalars h)).Prime) ⊥ ⊤
def Admissible (K : Type) [Field K] : Prop := ∃ (F : Subfield K) (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
  IsTotallyReal F ∧ IsGalois F L ∧ Group.IsSolvable Gal(L/F)
section
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
def IsAlmostEverywhereUnramifiedForm (f : Form K) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a
def IsWeakBaseChange (f : Form K) (g : Form K') : Prop := ∀ᶠ w : Pl K' in cofinite, ∃ a, Sat (w.under (𝓞 K)) f.φ a ∧
  Sat w g.φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 K)))
def IsWeakAutomorphicInduction₂ (g : Form K') (f : Form K) : Prop := ∃ b : Pl K' → Multiset ℂ, (∀ᶠ w in cofinite, Sat w g.φ (b w)) ∧ ∀ᶠ v : Pl K in cofinite,
  Sat v f.φ (∑ᶠ w ∈ {w : Pl K' | w.under (𝓞 K) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K))))
variable (K) in
def Invariant (g : Form K') : Prop := ∀ σ : Gal(K'/K), ∀ᶠ w : Pl K' in cofinite, ∀ w' : Pl K', w'.asIdeal = σ • w.asIdeal →
  ∀ a, Sat w g.φ a → Sat w' g.φ a
variable (K K') in
def Criteria : Prop := (∀ f : Form K, IsAlmostEverywhereUnramifiedForm f → Xor (∃ g : Form K', IsWeakBaseChange f g) (∃ g : Form K', IsWeakAutomorphicInduction₂ g f)) ∧
  ∀ g : Form K', IsAlmostEverywhereUnramifiedForm g → (Invariant K g ↔ ∃ f : Form K, IsWeakBaseChange f g) ∧ (¬ Invariant K g ↔ ∃ f : Form K, IsWeakAutomorphicInduction₂ g f)
variable (K K') in
def Fibres : Prop := ∀ (f f' : Form K) (g : Form K'), IsWeakBaseChange f g → IsWeakBaseChange f' g → ∃ χ : Form K, χ.n = 1 ∧
  (∀ᶠ w : Pl K' in cofinite, ∃ c, Sat (w.under (𝓞 K)) χ.φ {c} ∧ c ^ w.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
  ∀ᶠ v in cofinite, ∃ a c, Sat v f.φ a ∧ Sat v χ.φ {c} ∧ Sat v f'.φ (a.map (c * ·))
end
def BaseChange : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'], Admissible K →
  (IsTower K K' → C1 K K' ∧ BaseChangeExists K K') ∧ (IsGalois K K' → (Module.finrank K K').Prime → Criteria K K' ∧ Fibres K K')
section
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def Tensor : Prop := ∀ f f' : Form K, ∃ S : RealIsobaricSum K, S.rank = f.n * f'.n ∧
  (∀ w a a', (∀ x : Pl K, x.under (𝓞 F) = w.under (𝓞 F) →
      x.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ (∃ b, Sat x f.φ b) ∧ ∃ b, Sat x f'.φ b) →
    Sat w f.φ a → Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·))) ∧
  (f.IsTemperedAtAlmostAllPlaces ∨ f'.IsTemperedAtAlmostAllPlaces → S.Unitary ∧
    (∀ w a a', Sat w f.φ a → Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·))) ∧
    ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (l.bind fun z => l'.map (z + ·)))
variable {K} in
def Automorphic {N : ℕ} (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) : Prop := ∃ f : Form K, f.n = N ∧
  (∀ (v : Pl K) (P : Ideal (𝓞 (AlgebraicClosure K))) σ, P.IsPrime → P.under (𝓞 K) = v.asIdeal →
    (∀ s, (∀ x, s • x - x ∈ P) → ρ s = 1) → (∀ x, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) →
    Sat v f.φ (ρ σ).val.charpoly.roots) ∧
  ∀ τ, HasInfinitesimalCharacter τ f.φ (Multiset.replicate N 0)
def ArtinIf (H : ∀ N, (Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ) → Prop) : Prop :=
  ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin N) ℂ), Continuous ρ → (ArtinSatoTate.rep ρ).IsIrreducible → H N ρ →
    Automorphic ρ ∧ (ρ ≠ 1 → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ArtinSatoTate.IsArtinLFunction ρ Λ)
end
def Towers : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K],
  IsTower F K → Tensor F K ∧ SymmetricPowerLifts K ∧ ArtinIf K fun _ ρ => Group.IsSolvable ρ.range
def Radical : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ArtinIf F fun _ ρ => Group.IsSolvable
  ((Subgroup.normalClosure {c | ∃ φ : AlgebraicClosure F →+* ℂ, ComplexEmbedding.IsConj φ c}).map ρ)
end SolubleTowers
