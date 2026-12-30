import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc
abbrev RealSymplecticParameterMap : Type 1 := ∀ n : ℕ, URep (Sp n ℝ) → Multiset (RI × ℝ)
def LanglandsDiscreteSeriesPackets (LR : RealSymplecticParameterMap) : Prop :=
  ∀ n (E : URep (Sp n ℝ)) lam, Reg lam → (LR n E = discreteSeriesSumParameter lam ↔ IsDiscreteSeries E lam)
def Form' {K : TotallyRealSubfield} (n : ℕ) (S : Multiset (UC K.K)) : Prop := S.Nodup ∧ (S.map (·.1.1)).sum = 2 * n + 1 ∧
  (∀ π ∈ S, π.dual = π ∧ SymPole π) ∧
  ∃ ω : UC K.K → Hecke K.K, (∀ π ∈ S, π.1.2.IsCC (ω π)) ∧ (S.map fun π => (ω π).χ).prod = 1
def IsFunctorialLift₂ (LR : RealSymplecticParameterMap) {K : TotallyRealSubfield} {S0 : Finset (TotallyRealFieldFinitePlace K)} {n : ℕ} (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n)
    (σ : Submodule ℂ (SymplecticTransfer.GA K.K S0 n → ℂ)) (S : Multiset (UC K.K)) : Prop :=
  (∀ w E, Contains m σ E (realPlaceEmbeddingSp w) → parI S (.inr w) = LR n E) ∧
  ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, ∀ 𝒲 t, IsWhittakerComponent ψ m σ v 𝒲 → (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) → SubFn (unramifiedPrincipalSeries v t) 𝒲 →
    Unr (parI S (.inl v)) ∧ sat (parI S (.inl v)) = Finset.univ.val.map (soEig t)
def SymplecticGlobalLiftExistence (LR : RealSymplecticParameterMap) : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ, 0 < n →
  SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → ∃ S, Form' n S ∧ IsFunctorialLift₂ LR ψ m σ S
def SymplecticAutomorphicDescent (LR : RealSymplecticParameterMap) : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) S, 0 < n →
  Form' n S → ∃ σ, SymplecticTransfer.IsCusp m σ ∧ SymplecticTransfer.Generic ψ m σ ∧ IsFunctorialLift₂ LR ψ m σ S
def SymplecticLiftLocalGlobal (LL : LocalLanglandsFunction) (LR : RealSymplecticParameterMap) : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ S,
  0 < n → SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → Form' n S → IsFunctorialLift₂ LR ψ m σ S →
  ∀ v 𝒲, IsWhittakerComponent ψ m σ v 𝒲 → parI S (.inl v) = LL K v n (locPsi ψ v) 𝒲
def SymplecticLocalLiftUnramified (LL : LocalLanglandsFunction) : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ v 𝒲 t, 0 < n →
  SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → IsWhittakerComponent ψ m σ v 𝒲 → OddUnram v (locPsi ψ v) →
  (∃ W ∈ 𝒲, IsNormalizedSphericalSp W) → SubFn (unramifiedPrincipalSeries v t) 𝒲 → Unr (LL K v n (locPsi ψ v) 𝒲) ∧
    sat (LL K v n (locPsi ψ v) 𝒲) = Finset.univ.val.map (soEig t)
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction.Loc
section gen
variable {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X]
def EmbedsInFunctionSpace (P : Set (H → X)) (ρ : Rp H) : Prop := ∃ T : ρ.Y →ₗ[ℂ] (H → X), Function.Injective T ∧
  (∀ y, T y ∈ P) ∧ ∀ g y, T (ρ.π g y) = rt g (T y)
def IsIsoToFunctionSpace (P : Set (H → X)) (ρ : Rp H) : Prop := ∃ T : ρ.Y →ₗ[ℂ] (H → X), Function.Injective T ∧
  Set.range T = P ∧ ∀ g y, T (ρ.π g y) = rt g (T y)
end gen
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def HasWhittakerModel (ψ : AddChar (Fv F v) Circle) (ρ : Rp (Sp n (Fv F v))) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : Prop :=
  IsWhittakerModel₂ ψ 𝒲 ∧ IsIsoToFunctionSpace (X := ℂ) 𝒲 ρ
def positiveWeightValues (lam : Fin n → ℤ) : Finset ℤ := (Finset.univ.image lam).filter (0 < ·)
def rhoL (lam : Fin n → ℤ) (c : ℤ) : ℝ := ((Finset.univ.filter fun a => lam a < c).card : ℝ) +
  (((Finset.univ.filter fun a => lam a = c).card : ℝ) + 1) / 2
structure SymplecticLeviDatum (v : Pl F) (n : ℕ) where
  lam : Fin n → ℤ
  anti : Antitone lam
  pos : ∀ a, 0 ≤ lam a
  n0 : ℕ
  e : Fin n0 ↪o Fin n
  he : ∀ a, lam a = 0 ↔ a ∈ Set.range e
  δ : ∀ c, Rp (GLv (Blk lam c) v)
  σ : Rp (Sp n0 (Fv F v))
  gδ : ∀ c ∈ positiveWeightValues lam, (δ c).Good
  gσ : σ.Good
namespace SymplecticLeviDatum
variable (D : SymplecticLeviDatum v n)
abbrev Y : Type := (⨂[ℂ] c : positiveWeightValues D.lam, (D.δ c).Y) ⊗[ℂ] D.σ.Y
def act (a : ∀ c, GLv (Blk D.lam c) v) (h : Sp D.n0 (Fv F v)) : Module.End ℂ D.Y :=
  TensorProduct.map (PiTensorProduct.map fun c : positiveWeightValues D.lam => (D.δ c).π (a c)) (D.σ.π h)
def Comp (p : Sp n (Fv F v)) (a : ∀ c, GLv (Blk D.lam c) v) (h : Sp D.n0 (Fv F v)) : Prop :=
  (∀ c ∈ positiveWeightValues D.lam, ∀ i j : Blk D.lam c, p.val (.inl i.1) (.inl j.1) = (a c).val i j) ∧
  ∀ x y, p.val (Sum.map D.e D.e x) (Sum.map D.e D.e y) = h.val x y
def IsLeviTensorProduct (Y : Rp (leviSp v D.lam)) : Prop := ∃ E : Y.Y ≃ₗ[ℂ] D.Y,
  ∀ (l : leviSp v D.lam) a h, D.Comp l.1 a h → ∀ y, E (Y.π l y) = D.act a h (E y)
def Ind (r : ℤ → ℝ) : Set (Sp n (Fv F v) → D.Y) := {f | FSmooth f ∧ ∀ p ∈ parabolicSp v D.lam, ∀ a h g,
  D.Comp p a h → f (p * g) =
    ((∏ c ∈ positiveWeightValues D.lam, ‖(a c).val.det‖ ^ (r c + rhoL D.lam c) : ℝ) : ℂ) • D.act a h (f g)}
end SymplecticLeviDatum
abbrev sqL {lam : Fin n → ℤ} (τ : LeviSquareIntegrable v lam) : Rp (leviSp v lam) := ⟨τ.V, τ.π⟩
def IsSymplecticDiscreteSeries (σ : Rp (Sp n (Fv F v))) : Prop := ∃ (τ : LeviSquareIntegrable v (0 : Fin n → ℤ)) (e : σ.Y ≃ₗ[ℂ] τ.V),
  ∀ (g : leviSp v (0 : Fin n → ℤ)) y, e (σ.π g.1 y) = τ.π g (e y)
def SymplecticLeviDatum.SqG (D : SymplecticLeviDatum v n) : Prop := ∀ c ∈ positiveWeightValues D.lam, ∃ d : SqInt v (Blk D.lam c), IsIsomorphicRep (D.δ c) (AutomorphicComparison.squareIntegrableRep d)
def IsTemperedLeviRep {lam : Fin n → ℤ} (Y : Rp (leviSp v lam)) : Prop := Y.Good ∧ ∃ ip : Y.Y →ₗ⋆[ℂ] Y.Y →ₗ[ℂ] ℂ,
  (∀ x, x ≠ 0 → 0 < (ip x x).re) ∧ (∀ x y, ip y x = starRingEnd ℂ (ip x y)) ∧
  (∀ g x y, ip (Y.π g x) (Y.π g y) = ip x y) ∧ ∀ p : ℝ, 2 < p → ∀ x y,
    ∫⁻ g in {g : leviSp v lam | ∀ c, blkAb v lam c g.1 = 1}, ‖ip x (Y.π g y)‖ₑ ^ p
      ∂normalizedHaar _ {g : leviSp v lam | g.1 ∈ Kv n v} < ⊤
def SymplecticTwistedInduction {lam : Fin n → ℤ} (Y : Rp (leviSp v lam)) (r : ℤ → ℝ) : Set (Sp n (Fv F v) → Y.Y) :=
  {f | FSmooth f ∧ ∀ (l : leviSp v lam), ∀ u ∈ localUnipotentRadicalSp v lam, ∀ g, f (l.1 * u * g) =
    ((∏ c ∈ positiveWeightValues lam, blkAb v lam c l.1 ^ (r c + rhoL lam c) : ℝ) : ℂ) • Y.π l (f g)}
def LeviUnitaryInduction (lam : Fin n → ℤ) {lam' : Fin n → ℤ} (γ : ℤ → ℤ) (Y : Rp (leviSp v lam')) :
    Set (leviSp v lam → Y.Y) := {f | FSmooth f ∧ ∀ (l u g : leviSp v lam) (h : l.1 ∈ leviSp v lam'),
    u.1 ∈ localUnipotentRadicalSp v lam' → f (l * u * g) = ((∏ c ∈ positiveWeightValues lam', blkAb v lam' c l.1 ^
      (rhoL lam' c - if 0 < γ c then rhoL lam (γ c) else 0) : ℝ) : ℂ) • Y.π ⟨l.1, h⟩ (f g)}
def IsGenericStandardModuleIso (ψ : AddChar (Fv F v) Circle) (ρ : Rp (Sp n (Fv F v))) (D : SymplecticLeviDatum v n) (Y : Rp (leviSp v D.lam))
    (r : ℤ → ℝ) (𝒲₀ : Submodule ℂ (Sp D.n0 (Fv F v) → ℂ)) : Prop := D.IsLeviTensorProduct Y ∧ IsTemperedLeviRep Y ∧ HasWhittakerModel ψ D.σ 𝒲₀ ∧
  (∀ c ∈ positiveWeightValues D.lam, 0 < r c) ∧ StrictMonoOn r (positiveWeightValues D.lam) ∧ IsIsoToFunctionSpace (SymplecticTwistedInduction Y r) ρ
end loc
def WaldspurgerTemperedEmbedding : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (lam : Fin n → ℤ)
  (Y : Rp (leviSp v lam)), Antitone lam → (∀ a, 0 ≤ lam a) → IsTemperedLeviRep Y →
  ∃ (D : SymplecticLeviDatum v n) (γ : ℤ → ℤ) (ω : LeviSquareIntegrable v D.lam), Monotone γ ∧ γ 0 = 0 ∧ (∀ a, lam a = γ (D.lam a)) ∧
    D.IsLeviTensorProduct (sqL ω) ∧ D.SqG ∧ IsSymplecticDiscreteSeries D.σ ∧ EmbedsInFunctionSpace (LeviUnitaryInduction lam γ (sqL ω)) Y
def RodierHeredity : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (ψ : AddChar _ Circle)
  (D : SymplecticLeviDatum v n) r ρ 𝒲,
  Continuous ψ → ψ ≠ 1 → HasWhittakerModel ψ ρ 𝒲 → EmbedsInFunctionSpace (D.Ind r) ρ → ∃ 𝒲₀, HasWhittakerModel ψ D.σ 𝒲₀
def GenericEqFullInducedSymplectic : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (ψ : AddChar _ Circle)
  (ρ : Rp (Sp n (Fv F v))) 𝒲,
  Continuous ψ → ψ ≠ 1 → HasWhittakerModel ψ ρ 𝒲 → ∃ D Y r 𝒲₀, IsGenericStandardModuleIso ψ ρ D Y r 𝒲₀
section par
variable (x : WeilDeligneTheory.Pt)
def liftParameterList {n : ℕ} (D : SymplecticLeviDatum x.v n) (r : ℤ → ℝ) (φ₀ : WeilDeligneTheory.Par x) : List (WeilDeligneTheory.Par x) :=
  let l := ((positiveWeightValues D.lam).sort (· ≥ ·)).map fun c => shift (r c) (rec' x _ (D.δ c))
  l ++ φ₀ :: (l.map dualP).reverse
def FullInd (N : ℕ) (l : List (WeilDeligneTheory.Par x)) (φ : WeilDeligneTheory.Par x) : Prop :=
  ∃ (β : Blocks N) (π : ∀ i, Rp (GLv (β.B i) x.v)) (ρ : Rp (GLv (Fin N) x.v)), (∀ i, (π i).Good) ∧
    (List.ofFn fun i => rec' x _ (π i)) = l ∧ ρ.Good ∧ IsIsoToFunctionSpace (SetLike.coe (AutomorphicComparison.ParabolicInducedSpace β π 0)) ρ ∧ rec' x _ ρ = φ
def GenCon (ψ : AddChar x.K Circle) (N : ℕ) (l : List (WeilDeligneTheory.Par x)) (φ : WeilDeligneTheory.Par x) : Prop :=
  ∃ (β : Blocks N) (π : ∀ i, Rp (GLv (β.B i) x.v)) (ρ : Rp (GLv (Fin N) x.v)), (∀ i, (π i).Good) ∧
    (List.ofFn fun i => rec' x _ (π i)) = l ∧ ρ.Good ∧ AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β π 0) ρ ∧ AutomorphicRepresentationsGL.Generic ρ ψ ∧
    rec' x _ ρ = φ
def IsSubrepOfSegmentInduction {n : ℕ} (ψ : AddChar x.K Circle) (ρ : Rp (Sp n x.K)) (D : SymplecticLeviDatum x.v n) (τ : LeviSquareIntegrable x.v D.lam) (r : ℤ → ℝ)
    (𝒲₀ : Submodule ℂ (Sp D.n0 x.K → ℂ)) : Prop := D.IsLeviTensorProduct (sqL τ) ∧ D.SqG ∧ SymplecticBlockSupercuspidal τ ∧ HasWhittakerModel ψ D.σ 𝒲₀ ∧
  EmbedsInFunctionSpace (NormalizedParabolicInduction x.v τ r) ρ ∧ ∃ (k : ℤ) (s : ℤ → WeilDeligneTheory.BoundedIrreducibleWeilCharacter x.k x.P), Set.InjOn s {c | c ∈ positiveWeightValues D.lam ∧ c ≤ k} ∧
    ∀ c ∈ positiveWeightValues D.lam, dualP (l := WeilDeligneTheory.locOf x) {((s c, 0), 0)} = {((s c, 0), 0)} ∧ ∃ a b : ℕ,
      if k < c then 0 < b ∧ b < a ∧ a % 2 = b % 2 ∧
        shift (r c) (rec' x _ (D.δ c)) = {((s c, (a + b) / 2 - 1), ((a : ℝ) - b) / 4)}
      else 2 ≤ a ∧ shift (r c) (rec' x _ (D.δ c)) = {((s c, a / 2 - 1), ((a + a % 2 : ℕ) : ℝ) / 4)}
end par
open SymmetricPowerDeduction
def SymplecticLocalLiftDiscreteSeries (LL : LocalLanglandsFunction) : Prop := ∀ (K : TotallyRealSubfield) S0 (ψ : GlobalAddCharacter K.K S0) v n ρ 𝒲,
  HasWhittakerModel (locPsi ψ v) ρ 𝒲 → IsSymplecticDiscreteSeries ρ → ∃ D τ r 𝒲₀, IsSubrepOfSegmentInduction (WeilDeligneTheory.pt K v) (n := n) (locPsi ψ v) ρ D τ r 𝒲₀ ∧
  GenCon (WeilDeligneTheory.pt K v) (locPsi ψ v) (2 * n + 1) (liftParameterList _ D r (LL K v _ (locPsi ψ v) 𝒲₀)) (LL K v n (locPsi ψ v) 𝒲) ∧
    IsTemperedParameter₂ (LL K v n (locPsi ψ v) 𝒲)
def SymplecticLocalLiftTempered (LL : LocalLanglandsFunction) : Prop := ∀ (K : TotallyRealSubfield) S0 (ψ : GlobalAddCharacter K.K S0) v n ρ 𝒲 (D : SymplecticLeviDatum v n) 𝒲₀,
  HasWhittakerModel (locPsi ψ v) ρ 𝒲 → D.SqG → IsSymplecticDiscreteSeries D.σ → HasWhittakerModel (locPsi ψ v) D.σ 𝒲₀ → EmbedsInFunctionSpace (D.Ind 0) ρ →
  FullInd (WeilDeligneTheory.pt K v) (2 * n + 1) (liftParameterList _ D 0 (LL K v _ (locPsi ψ v) 𝒲₀)) (LL K v n (locPsi ψ v) 𝒲)
def SymplecticLocalLiftGenericComponent (LL : LocalLanglandsFunction) : Prop := ∀ (K : TotallyRealSubfield) S0 n (ψ : GlobalAddCharacter K.K S0) (m : SymplecticMeasureData K.K S0 n) σ v ρ 𝒲 D Y r 𝒲₀,
  0 < n → SymplecticTransfer.IsCusp m σ → SymplecticTransfer.Generic ψ m σ → IsWhittakerComponent ψ m σ v 𝒲 → HasWhittakerModel (locPsi ψ v) ρ 𝒲 →
  IsGenericStandardModuleIso (locPsi ψ v) ρ D Y r 𝒲₀ →
  FullInd (WeilDeligneTheory.pt K v) (2 * n + 1) (liftParameterList _ D r (LL K v _ (locPsi ψ v) 𝒲₀)) (LL K v n (locPsi ψ v) 𝒲)
def SymplecticFunctorialityClauses : Prop := ∃ LR LL, LanglandsDiscreteSeriesPackets LR ∧ SymplecticGlobalLiftExistence LR ∧ SymplecticAutomorphicDescent LR ∧ SymplecticLiftLocalGlobal LL LR ∧ SymplecticLocalLiftUnramified LL ∧ SymplecticLocalLiftDiscreteSeries LL ∧
  SymplecticLocalLiftTempered LL ∧ SymplecticLocalLiftGenericComponent LL
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp)
section gen
variable {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X]
def IsQuotientOfFunctionSpace (P : Set (H → X)) (ρ : Rp H) : Prop := ∃ T : (H → X) →ₗ[ℂ] ρ.Y, T '' P = Set.univ ∧
  ∀ g, ∀ f ∈ P, T (rt g f) = ρ.π g (T f)
def IsIrreducibleFunctionSpace (P : Set (H → X)) : Prop := ∀ A : Submodule ℂ (H → X), (A : Set _) ⊆ P → IsRightInvariantSpace A → A = ⊥ ∨ (A : Set _) = P
end gen
def IsGenericOnLevi {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} (ψ : AddChar (Fv F v) Circle) {lam : Fin n → ℤ}
    (Y : Rp (leviSp v lam)) : Prop := ∃ l : Y.Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ u : leviSp v lam, u.1 ∈ unipotentRadicalSp (wtB n) (Fv F v) →
  ∀ y, l (Y.π u y) = (ψ (genericCharacterArg 2⁻¹ u.1) : ℂ)⁻¹ * l y
def StandardModuleConjectureSp : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (ψ : AddChar _ Circle)
  (lam : Fin n → ℤ) (Y : Rp (leviSp v lam)) (r : ℤ → ℝ) (ρ : Rp (Sp n (Fv F v))) 𝒲,
  Continuous ψ → ψ ≠ 1 → Antitone lam → (∀ a, 0 ≤ lam a) → IsTemperedLeviRep Y → IsGenericOnLevi ψ Y → (∀ c ∈ positiveWeightValues lam, 0 < r c) →
  StrictMonoOn r (positiveWeightValues lam) → IsQuotientOfFunctionSpace (SymplecticTwistedInduction Y r) ρ → HasWhittakerModel ψ ρ 𝒲 → IsIrreducibleFunctionSpace (SymplecticTwistedInduction Y r)
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField MeasureTheory
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp)
def IsLanglandsQuotient₃ {H X : Type} [Group H] [TopologicalSpace H] [AddCommGroup X] [Module ℂ X] (P : Set (H → X)) (ρ : Rp H) : Prop :=
  ρ.Good ∧ ∃ T : (H → X) →ₗ[ℂ] ρ.Y, T '' P = Set.univ ∧ (∀ g, ∀ f ∈ P, T (rt g f) = ρ.π g (T f)) ∧
    ∀ A : Submodule ℂ (H → X), (A : Set _) ⊆ P → IsRightInvariantSpace A → (A : Set _) ≠ P → ∀ f ∈ A, T f = 0
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def borelCocharacter (n : ℕ) : Fin n → ℤ := fun i => (n : ℤ) - i
def dP (lam : Fin n → ℤ) (p : Sp n (Fv F v)) : ℝ := ∏ c ∈ positiveWeightValues lam, blkAb v lam c p ^ rhoL lam c
def IsSphericalModulusVector (lam : Fin n → ℤ) (e : leviSp v lam → ℝ) : Prop :=
  (∀ b g : leviSp v lam, b.1 ∈ parabolicSp v (borelCocharacter n) → e (b * g) = dP (borelCocharacter n) b.1 / dP lam b.1 * e g) ∧
  ∀ k : leviSp v lam, k.1 ∈ Kv n v → e k = 1
def XiL {lam : Fin n → ℤ} (e : leviSp v lam → ℝ) (g : leviSp v lam) : ℝ :=
  ∫ k : (Kv n v).subgroupOf (leviSp v lam), e (k.1 * g) ∂normalizedHaar _ Set.univ
def symplecticLogNorm (g : Sp n (Fv F v)) : ℝ :=
  1 + Real.log (max 1 (⨆ p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n), ‖g.val p.1 p.2‖))
def IsIrreducibleTempered {lam : Fin n → ℤ} (Y : Rp (leviSp v lam)) : Prop := Y.Good ∧ Admis Y.π ∧ ∃ e, IsSphericalModulusVector lam e ∧
  ∀ (l : Y.Y →ₗ[ℂ] ℂ) (J : Subgroup (leviSp v lam)), IsOpen (J : Set (leviSp v lam)) → (∀ j ∈ J, ∀ y, l (Y.π j y) = l y) →
    ∀ y, ∃ (c : ℝ) (r : ℕ), ∀ g, ‖l (Y.π g y)‖ ≤ c * XiL e g * symplecticLogNorm g.1 ^ r
def IsNondegenerateUnipotentCharacter (χ : Sp n (Fv F v) → Circle) : Prop := ContinuousOn χ (unipotentRadicalSp (wtB n) (Fv F v)) ∧
  (∀ a ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ b ∈ unipotentRadicalSp (wtB n) (Fv F v), χ (a * b) = χ a * χ b) ∧
  ∀ a b, wtB n b < wtB n a → (∀ c, wtB n c ≤ wtB n b ∨ wtB n a ≤ wtB n c) → ∃ u ∈ unipotentRadicalSp (wtB n) (Fv F v),
    (∀ c d, c ≠ d → u.val c d ≠ 0 → (c, d) = (a, b) ∨ (c, d) = (b.swap, a.swap)) ∧ χ u ≠ 1
def Compat (χ : Sp n (Fv F v) → Circle) : Prop := ∀ lam : Fin n → ℤ, Antitone lam → (∀ a, 0 ≤ lam a) →
  ∃ w : Sp n (Fv F v), (∀ t, t ∈ leviSp v (borelCocharacter n) ↔ w * t * w⁻¹ ∈ leviSp v (borelCocharacter n)) ∧
    (∀ u ∈ localUnipotentRadicalSp v lam, w * u * w⁻¹ ∈ localUnipotentRadicalSp v (-borelCocharacter n)) ∧
    ∀ u ∈ unipotentRadicalSp (wtB n) (Fv F v), u ∈ leviSp v lam → w * u * w⁻¹ ∈ unipotentRadicalSp (wtB n) (Fv F v) ∧ χ (w * u * w⁻¹) = χ u
def IsGenericForCharacter (χ : Sp n (Fv F v) → Circle) {H : Type} [Group H] (i : H →* Sp n (Fv F v)) (Y : Rp H) : Prop :=
  ∃ l : Y.Y →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ u, i u ∈ unipotentRadicalSp (wtB n) (Fv F v) → ∀ y, l (Y.π u y) = (χ (i u) : ℂ) * l y
end loc
def StandardModuleIrreducibleOfGeneric : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (χ : Sp n (Fv F v) → Circle)
  (lam : Fin n → ℤ) (τ : Rp (leviSp v lam)) (r : ℤ → ℝ) (J : Rp (Sp n (Fv F v))),
  IsNondegenerateUnipotentCharacter χ → Compat χ → Antitone lam → (∀ a, 0 ≤ lam a) → IsIrreducibleTempered τ → IsGenericForCharacter χ (leviSp v lam).subtype τ →
  (∀ c ∈ positiveWeightValues lam, 0 < r c) → StrictMonoOn r (positiveWeightValues lam) → IsLanglandsQuotient₃ (SymplecticTwistedInduction τ r) J → IsGenericForCharacter χ (MonoidHom.id _) J →
  IsIrreducibleFunctionSpace (SymplecticTwistedInduction τ r)
end AutomorphicRepresentationsGL.Sp
end
end
