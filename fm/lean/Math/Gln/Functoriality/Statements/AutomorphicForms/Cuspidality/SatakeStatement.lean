import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.Statement
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
section
variable {F : Type} [Field F] [NumberField F]
abbrev Fam (F : Type) [Field F] [NumberField F] := Pl F → Multiset ℂ
def Par (f : Form F) (b : Fam F) : Prop := ∀ᶠ v in cofinite, Sat v f.φ (b v)
def IsCuspidalFamily (b : Fam F) : Prop := ∃ f : Form F, Par f b
def Aut (b : Fam F) : Prop := ∃ S : RealIsobaricSum F, S.Unitary ∧ ∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (b v)
def Iso (b b' : Fam F) : Prop := ∀ᶠ v in cofinite, b v = b' v
def IsCuspidalConstituent (d b : Fam F) : Prop := IsCuspidalFamily d ∧ ∃ r, Aut r ∧ Iso b (d + r)
def NoCommonConstituent (b b' : Fam F) : Prop := ¬ ∃ d, IsCuspidalConstituent d b ∧ IsCuspidalConstituent d b'
def IsUnitaryHeckeCharacter₂ (c : Pl F → ℂ) : Prop := IsCuspidalFamily fun v => {c v}
def IsNontrivialHeckeCharacter (c : Pl F → ℂ) : Prop := IsUnitaryHeckeCharacter₂ c ∧ ¬ ∀ᶠ v in cofinite, c v = 1
def tw (c : Pl F → ℂ) (b : Fam F) : Fam F := fun v => (b v).map (c v * ·)
def tensorSatake (b b' : Fam F) : Fam F := fun v => pairs (· * ·) (b v) (b' v)
def hom (b b' : Fam F) : Fam F := fun v => pairs (· / ·) (b v) (b' v)
def ad (b : Fam F) : Fam F := fun v => (hom b b v).erase 1
def SelfTw (b : Fam F) : Prop := ∃ c, IsNontrivialHeckeCharacter c ∧ Iso (tw c b) b
def IsPartialLFunctionOfSatakeFamily (b : Fam F) (S : Finset (Pl F)) (L : ℂ → ℂ) : Prop := Meromorphic L ∧ ∃ x, Euler (fun v => inverseEulerFactor (b v)) S x L
def Pole (b : Fam F) (m : ℕ) : Prop := ∀ᶠ S : Finset (Pl F) in atTop, ∃ L, IsPartialLFunctionOfSatakeFamily b S L ∧
  meromorphicOrderAt L 1 = (-(m : ℤ) : ℤ) ∧ ∀ s : ℝ, 1 < s → 0 ≤ meromorphicOrderAt L s
end
def All (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F], P F
def Adm (P : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → P F

def JacquetShalikaPoleOrder : Prop := All fun F _ _ => ∀ (P Q : RealIsobaricSum F) (S : Finset (Pl F)) (a b : Fam F), P.Unitary → Q.Unitary →
  (∀ v ∉ S, P.HasIsobaricSatakeParameters v (a v) ∧ Q.HasIsobaricSatakeParameters v (b v)) → ∃ L, Meromorphic L ∧ Euler (fun v => inverseEulerFactor (hom a b v)) S 1 L ∧
    meromorphicOrderAt L 1 = (-(({p : Fin P.r × Fin Q.r | ∃ c, Par (P.f p.1) c ∧ Par (Q.f p.2) c}.ncard : ℕ) : ℤ) : ℤ)
def JacquetShalikaCuspidalityCriterion : Prop := All fun F _ _ => ∀ (P : RealIsobaricSum F) (a : Fam F), (∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v)) →
  (P.Unitary ∨ ∀ᶠ v in cofinite, (a v).map star = (a v).map (·⁻¹)) →
  (IsCuspidalFamily a ↔ P.r = 1) ∧ (IsCuspidalFamily a ↔ Pole (hom a a) 1) ∧ (P.r = 1 → P.Unitary)

section
variable {F : Type} [Field F] [NumberField F] (α β : Pl F → ℂ)
def sym (k : ℕ) : Fam F := fun v => (Multiset.range (k + 1)).map fun j => α v ^ (k - j) * β v ^ j
def two : Fam F := fun v => {α v, β v}
def IsDihedral₂ : Prop := SelfTw (two α β)
def IsTetrahedral : Prop := ¬ IsDihedral₂ α β ∧ SelfTw (ad (two α β))
def IsOctahedral : Prop := ¬ IsDihedral₂ α β ∧ ¬ IsTetrahedral α β ∧ SelfTw (sym α β 3)
def IsQuasiIcosahedral : Prop := ¬ IsDihedral₂ α β ∧ ¬ IsTetrahedral α β ∧ ¬ IsOctahedral α β ∧
  ∃ b, IsCuspidalFamily b ∧ (∀ v, (b v).card = 2) ∧ Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β)))
def HasChr (j : ℕ) : Prop := ∃ c : Pl F → ℂ, IsCuspidalConstituent (fun v => {c v}) (sym α β j)
def HasCuspidalSymmetricPower (f : Form F) (k : ℕ) : Prop := ∃ g : Form F, g.n = k + 1 ∧
  (∀ v x y, Sat v f.φ {x, y} → Sat v g.φ ((Multiset.range (k + 1)).map fun j => x ^ (k - j) * y ^ j)) ∧
  ∀ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} → HasInfinitesimalCharacter τ g.φ ((Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t)
end
def GL2 (P : ∀ (F : Type) [Field F] [NumberField F], Form F → (Pl F → ℂ) → (Pl F → ℂ) → Prop) : Prop :=
  Adm fun F _ _ => ∀ (f : Form F) (α β : Pl F → ℂ), Par f (two α β) → P F f α β
def SymCrit : Prop := GL2 fun _ _ _ f α β => (∀ k, (HasCuspidalSymmetricPower f k ↔ IsCuspidalFamily (sym α β k)) ∧
    (IsCuspidalFamily (sym α β k) ↔ (IsDihedral₂ α β → k < 2) ∧ (IsTetrahedral α β → k < 3) ∧ (IsOctahedral α β → k < 4) ∧ (IsQuasiIcosahedral α β → k < 6)) ∧
    (IsCuspidalFamily (sym α β k) ↔ ∀ j, 0 < j → j ≤ k → Pole (tw ((α * β)⁻¹ ^ j) (sym α β (2 * j))) 0)) ∧
  ((∀ k, IsCuspidalFamily (sym α β k)) ↔ IsCuspidalFamily (sym α β 6)) ∧ ((∀ k, IsCuspidalFamily (sym α β k)) ↔ ∀ j, 0 < j → j ≤ 12 → ¬ HasChr α β j) ∧
  ((∀ k, IsCuspidalFamily (sym α β k)) ↔ ¬ Dihedral f ∧ ¬ Bounded f) ∧
  (¬ IsDihedral₂ α β → (∃ τ s t, HasInfinitesimalCharacter τ f.φ {s, t} ∧ s ≠ t) → ∀ k, HasCuspidalSymmetricPower f k)
def SymChr : Prop := GL2 fun _ _ _ _ α β => (IsDihedral₂ α β → IsLeast {j | 0 < j ∧ HasChr α β j} 2) ∧
  (IsTetrahedral α β → IsLeast {j | 0 < j ∧ HasChr α β j} 4) ∧ (IsOctahedral α β → IsLeast {j | 0 < j ∧ HasChr α β j} 6) ∧
  (IsQuasiIcosahedral α β → IsLeast {j | 0 < j ∧ HasChr α β j} 12)
def SymDec : Prop := GL2 fun _ _ _ _ α β =>
  (IsTetrahedral α β → ∃ μ, IsNontrivialHeckeCharacter μ ∧ (∀ᶠ v in cofinite, μ v ^ 3 = 1) ∧ Iso (tw μ (ad (two α β))) (ad (two α β)) ∧
    Iso (sym α β 3) (tw (α * β * μ) (two α β) + tw (α * β * μ ^ 2) (two α β)) ∧
    Iso (sym α β 4) (tw (α * β) (sym α β 2) + fun v => {(α v * β v) ^ 2 * μ v, (α v * β v) ^ 2 * μ v ^ 2})) ∧
  (IsOctahedral α β → ∃ η σ, IsNontrivialHeckeCharacter η ∧ (∀ᶠ v in cofinite, η v ^ 2 = 1) ∧ Iso (tw η (sym α β 3)) (sym α β 3) ∧ IsCuspidalFamily σ ∧ Iso (tw η σ) σ ∧
    Iso (sym α β 4) (tw (α * β * η) (sym α β 2) + σ)) ∧
  (IsQuasiIcosahedral α β → ∃ b, IsCuspidalFamily b ∧ (∀ v, (b v).card = 2 ∧ (b v).prod = α v * β v) ∧ IsCuspidalFamily (ad b) ∧ IsCuspidalFamily (tensorSatake b (two α β)) ∧
    Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β))) ∧
    Iso (sym α β 6) (tw ((α * β) ^ 2) (tensorSatake b (two α β)) + tw ((α * β) ^ 3) (ad b)))
def DihedralIffInduced : Prop := GL2 fun F _ _ f α β => IsDihedral₂ α β ↔ ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (μ : Form K),
  Module.finrank F K = 2 ∧ μ.n = 1 ∧ SolubleTowers.IsWeakAutomorphicInduction₂ μ f

def SelfInd : Prop := Adm fun F _ _ => ∀ (f : Form F) a, Par f a → (SelfTw a ↔ ∃ (K : Type) (_ : Field K) (_ : NumberField K)
  (_ : Algebra F K) (g : Form K), IsGalois F K ∧ (Module.finrank F K).Prime ∧ SolubleTowers.IsWeakAutomorphicInduction₂ g f)

def HasCuspidalTensorProduct {F : Type} [Field F] [NumberField F] (f f' : Form F) : Prop := ∃ g : Form F, g.n = f.n * f'.n ∧
  (∀ v a a', Sat v f.φ a → Sat v f'.φ a' → Sat v g.φ (a.bind fun z => a'.map (z * ·))) ∧
  ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → HasInfinitesimalCharacter τ g.φ (l.bind fun z => l'.map (z + ·))
def Pairs (P : ∀ (F : Type) [Field F] [NumberField F], Form F → Form F → Fam F → Fam F → Prop) (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ f f' a a', Par f a → Par f' a' → P F f f' a a'
def TemperedTensorCuspCriterion : Prop := Adm (Pairs fun _ _ _ f f' a a' => f'.IsTemperedAtAlmostAllPlaces ∨ f'.n ≤ 6 → (HasCuspidalTensorProduct f f' ↔ IsCuspidalFamily (tensorSatake a a')) ∧
  (IsCuspidalFamily (tensorSatake a a') ↔ Pole (hom (tensorSatake a a') (tensorSatake a a')) 1) ∧ Aut (ad a') ∧
  (IsCuspidalFamily (tensorSatake a a') ↔ ∀ d, IsCuspidalConstituent d (ad a') → ¬ IsCuspidalConstituent a (tensorSatake a d)) ∧
  (f.IsTemperedAtAlmostAllPlaces ∨ f.n ≤ 6 → (IsCuspidalFamily (tensorSatake a a') ↔ NoCommonConstituent (ad a) (ad a'))))
def GeneralTensorCuspCriterion : Prop := Adm (Pairs fun _ _ _ f f' a a' => (HasCuspidalTensorProduct f f' ↔ IsCuspidalFamily (tensorSatake a a')) ∧
  (IsCuspidalFamily (tensorSatake a a') ↔ Pole (hom (tensorSatake a a') (tensorSatake a a')) 1))
def RamakrishnanWangTensorCuspCriterion : Prop := Adm (Pairs fun _ _ _ f f' a a' => f.n = 2 → ¬ SelfTw a →
  (f'.n = 2 → (IsCuspidalFamily (tensorSatake a a') ↔ ¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a)) ∧ (Iso (ad a) (ad a') ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a))) ∧
  (f'.n = 3 → (IsCuspidalFamily (tensorSatake a a') ↔ ¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c (ad a)))))

section
variable {F : Type} [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K]
def bc (a : Fam F) : Fam K := fun w => (a (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))
variable {K} (F) in
def automorphicInductionSatake (b : Fam K) : Fam F := fun v =>
  ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))
variable {K} in
def IsGaloisConjugate (σ : Gal(K/F)) (b b' : Fam K) : Prop := ∀ᶠ w : Pl K in cofinite, ∀ w' : Pl K, w'.asIdeal = σ • w.asIdeal → b w' = b' w
def HasCuspidalBaseChange (f : Form F) : Prop := ∃ g : Form K, g.n = f.n ∧
  (∀ (w : Pl K) a, Sat (w.under (𝓞 F)) f.φ a → Sat w g.φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
  ∀ (τ : K →+* ℂ) l, HasInfinitesimalCharacter (τ.comp (algebraMap F K)) f.φ l → HasInfinitesimalCharacter τ g.φ l
variable {K} (F) in
def HasCuspidalInduction (g : Form K) : Prop := ∃ f : Form F, f.n = g.n * Module.finrank F K ∧
  (∀ (v : Pl F) (b : Fam K), (∀ w : Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ Sat w g.φ (b w)) →
    Sat v f.φ (automorphicInductionSatake F b v)) ∧
  ∀ (τ : F →+* ℂ) (l : (K →+* ℂ) → Multiset ℂ), (∀ τ', τ'.comp (algebraMap F K) = τ → HasInfinitesimalCharacter τ' g.φ (l τ')) →
    HasInfinitesimalCharacter τ f.φ (∑ τ' with τ'.comp (algebraMap F K) = τ, l τ')
variable (F)
def Good : Prop := SolubleTowers.Admissible F ∧ SolubleTowers.Admissible K
def zeta : Fam F := automorphicInductionSatake F fun _ : Pl K => {1}
end
def Ext (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], P F K
def TransferCuspidalityCriteria : Prop := Ext fun F K _ _ _ _ _ =>
  (∀ a : Fam F, IsCuspidalFamily a → Aut (bc K a) → (IsCuspidalFamily (bc K a) ↔ Pole (tensorSatake (hom a a) (zeta F K)) 1) ∧
    (IsAbelianGalois F K → (IsCuspidalFamily (bc K a) ↔ ¬ ∃ c, IsNontrivialHeckeCharacter c ∧ Iso (bc K fun v => {c v}) (fun _ => {1}) ∧ Iso (tw c a) a))) ∧
  ∀ b : Fam K, IsCuspidalFamily b → Aut (automorphicInductionSatake F b) → (IsCuspidalFamily (automorphicInductionSatake F b) ↔ Pole (hom (automorphicInductionSatake F b) (automorphicInductionSatake F b)) 1) ∧
    (IsGalois F K → (IsCuspidalFamily (automorphicInductionSatake F b) ↔ ∀ σ : Gal(K/F), σ ≠ 1 → ¬ IsGaloisConjugate σ b b))
def BaseChangeInductionCriteria : Prop := Ext fun F K _ _ _ _ _ => Good F K → Aut (zeta F K) ∧
  (∀ (f : Form F) a, Par f a → Aut (bc K a) ∧ (HasCuspidalBaseChange K f ↔ IsCuspidalFamily (bc K a)) ∧
    (IsCuspidalFamily (bc K a) ↔ ∀ d, IsCuspidalConstituent d (zeta F K) → ¬ Iso d (fun _ => {1}) → ¬ IsCuspidalConstituent a (tensorSatake a d)) ∧
    (f.IsTemperedAtAlmostAllPlaces ∨ f.n ≤ 6 → (IsCuspidalFamily (bc K a) ↔ NoCommonConstituent (ad a) (zeta F K))) ∧
    (f.n = 2 → ¬ Dihedral f → ¬ Bounded f → IsCuspidalFamily (bc K a))) ∧
  ∀ (g : Form K) b, Par g b → Aut (automorphicInductionSatake F b) ∧ (HasCuspidalInduction F g ↔ IsCuspidalFamily (automorphicInductionSatake F b))
def DihedralTensorCuspCriterion : Prop := Ext fun F K _ _ _ _ _ => SolubleTowers.Admissible F → Module.finrank F K = 2 → ∀ σ : Gal(K/F), σ ≠ 1 →
  ∀ (a : Fam F) (μ : Pl K → ℂ), IsCuspidalFamily a → IsUnitaryHeckeCharacter₂ μ →
    (IsCuspidalFamily (tensorSatake a (automorphicInductionSatake F fun w => {μ w})) ↔ IsCuspidalFamily (bc K a) ∧ ¬ IsGaloisConjugate σ (tw μ (bc K a)) (tw μ (bc K a)))
def Mackey : Prop := Ext fun F K _ _ _ _ _ => ∀ b : Fam K, IsCuspidalFamily b → Aut (automorphicInductionSatake F b) →
  (∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M), i.fieldRange ⊔ j.fieldRange = ⊤ →
    Aut (@bc K _ _ M _ _ i.toRingHom.toAlgebra b)) →
  (IsCuspidalFamily (automorphicInductionSatake F b) ↔ ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M), i ≠ j → i.fieldRange ⊔ j.fieldRange = ⊤ →
    NoCommonConstituent (@bc K _ _ M _ _ i.toRingHom.toAlgebra b) (@bc K _ _ M _ _ j.toRingHom.toAlgebra b))
def GalIrr : Prop := All fun F _ _ => ∀ (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (b : Fam F), Continuous ρ → Aut b →
  (∀ᶠ v : Pl F in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, b v = (ρ Φ.σ).val.charpoly.roots) →
  (IsCuspidalFamily b ↔ (ArtinSatoTate.rep ρ).IsIrreducible)
def OfGal {F : Type} [Field F] [NumberField F] {N : ℕ} (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (b : Fam F) : Prop :=
  Continuous ρ ∧ ∀ᶠ v : Pl F in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, b v = (ρ Φ.σ).val.charpoly.roots
def FinArtin : Prop := GL2 fun F _ _ _ α β => IsTetrahedral α β ∨ IsOctahedral α β → (∃ N, 0 < N ∧ ∀ᶠ v in cofinite, (α v * β v) ^ N = 1) →
  ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) ∧ Group.IsSolvable ρ.range
def BaseChangePrimeRankCriterion : Prop := Ext fun F L _ _ _ _ _ => IsGalois F L → IsTotallyReal L ∨ IsCMField L →
  ∀ (f : Form F) a, Par f a → f.n.Prime → (¬ IsCuspidalFamily (bc L a) ↔ ∃ (K : IntermediateField F L) (μ : Form K) (e : ℕ)
    (θ : Gal(AlgebraicClosure L/K) →* GL (Fin e) ℂ) (χ : Gal(AlgebraicClosure L/L) →* ℂˣ),
    μ.n = 1 ∧ NonSolubleDescent.Over χ θ ∧ NonSolubleDescent.IsLift μ θ f)
def JacquetShalikaClassification : Prop := All fun F _ _ => (∀ (P Q : RealIsobaricSum F) (a : Fam F), (∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v) ∧ Q.HasIsobaricSatakeParameters v (a v)) →
    ∃ e : Fin P.r ≃ Fin Q.r, ∀ i, P.x i = Q.x (e i) ∧ ∃ c, Par (P.f i) c ∧ Par (Q.f (e i)) c) ∧
  ∀ (P : RealIsobaricSum F) (a : Fam F), (∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v)) → (IsCuspidalFamily a ↔ P.r = 1 ∧ P.Unitary)
def AdTwist : Prop := Adm (Pairs fun _ _ _ f f' a a' => f.n = 2 → f'.n = 2 → (Iso (ad a) (ad a') ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a' (tw c a)))
def IcoPair : Prop := GL2 fun F _ _ _ α β => IsQuasiIcosahedral α β → ∃ α' β' : Pl F → ℂ, IsCuspidalFamily (two α' β') ∧ IsQuasiIcosahedral α' β' ∧ α' * β' = α * β ∧
  Iso (sym α' β' 3) (sym α β 3) ∧ (¬ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso (two α' β') (tw c (two α β))) ∧
  Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad (two α' β')) (two α β)))
def MackeyAdm : Prop := Ext fun F K _ _ _ _ _ => Good F K → ∀ b : Fam K, IsCuspidalFamily b →
  (IsCuspidalFamily (automorphicInductionSatake F b) ↔ ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M), i ≠ j → i.fieldRange ⊔ j.fieldRange = ⊤ →
    NoCommonConstituent (@bc K _ _ M _ _ i.toRingHom.toAlgebra b) (@bc K _ _ M _ _ j.toRingHom.toAlgebra b))
def projCard {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) : ℕ :=
  Nat.card ((QuotientGroup.mk' (Subgroup.center (GL (Fin 2) ℂ))).comp ρ).range
def GalType : Prop := GL2 fun F _ _ _ α β => ∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) →
  (IsDihedral₂ α β ↔ ∃ H : Subgroup ρ.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
  (¬ IsDihedral₂ α β → (IsTetrahedral α β ↔ projCard ρ = 12) ∧ (IsOctahedral α β ↔ projCard ρ = 24) ∧ (IsQuasiIcosahedral α β ↔ projCard ρ = 60)) ∧
  (IsDihedral₂ α β ∨ IsTetrahedral α β ∨ IsOctahedral α β ∨ IsQuasiIcosahedral α β)
def Main : Prop := JacquetShalikaPoleOrder ∧ JacquetShalikaCuspidalityCriterion ∧ SymCrit ∧ SymChr ∧ SymDec ∧ DihedralIffInduced ∧ SelfInd ∧ TemperedTensorCuspCriterion ∧ GeneralTensorCuspCriterion ∧ RamakrishnanWangTensorCuspCriterion ∧ TransferCuspidalityCriteria ∧ BaseChangeInductionCriteria ∧ DihedralTensorCuspCriterion
def Extra : Prop := JacquetShalikaClassification ∧ AdTwist ∧ IcoPair ∧ Mackey ∧ MackeyAdm ∧ BaseChangePrimeRankCriterion ∧ GalIrr ∧ GalType ∧ FinArtin
end TransferCuspidality
