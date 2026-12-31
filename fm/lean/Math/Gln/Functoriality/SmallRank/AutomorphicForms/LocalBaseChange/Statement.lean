import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.BadulescuRenardStatement
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.RankinSelbergHolomorphy
section
open NumberField Matrix Filter Topology
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory BadulescuRenardClassification
namespace ShintaniLocalBaseChange
section chr
variable {H : Type} [Group H] [TopologicalSpace H]
def HasFiniteRankTrace {Y : Type} [AddCommGroup Y] [Module ℂ Y] (A : Y →ₗ[ℂ] Y) (c : ℂ) : Prop :=
  FiniteDimensional ℂ A.range ∧ LinearMap.trace ℂ A.range (A.rangeRestrict ∘ₗ A.range.subtype) = c
def IsFixedVectorProjector (ρ : Rp H) (K : Subgroup H) (e : ρ.Y →ₗ[ℂ] ρ.Y) : Prop := (∀ k ∈ K, ∀ y, ρ.π k (e y) = e y ∧
  e (ρ.π k y) = e y) ∧ ∀ y, (∀ k ∈ K, ρ.π k y = y) → e y = y
def ChV (ρ : Rp H) (I : ρ.Y →ₗ[ℂ] ρ.Y) (g : H) (c : ℂ) : Prop := ∃ U ∈ 𝓝 (1 : H), ∀ K : Subgroup H,
  IsCompact (K : Set H) → IsOpen (K : Set H) → (K : Set H) ⊆ U → ∀ e, IsFixedVectorProjector ρ K e → HasFiniteRankTrace (ρ.π g ∘ₗ e ∘ₗ I) c
end chr
section loc
variable (x y : Pt) (f : x.K →+* y.K) (τ : y.K ≃+* y.K) {n : ℕ}
def Cyc : Prop := x.IsLocalExtension y ∧ x.IsExt y f ∧ ∀ b, τ b = b ↔ b ∈ f.range
variable {y}
def act (τ : y.K ≃+* y.K) : GLv (Fin n) y.v →* GLv (Fin n) y.v := GeneralLinearGroup.map τ.toRingHom
def BaseChangeNorm (g : GLv (Fin n) y.v) : GLv (Fin n) y.v := ((List.range (orderOf τ)).map fun i => act (τ ^ i) g).prod
def IsGaloisIntertwiner (R : Rp (GLv (Fin n) y.v)) (I : R.Y →ₗ[ℂ] R.Y) : Prop := ∀ g z, I (R.π g z) = R.π (act τ g) (I z)
def Can (R : Rp (GLv (Fin n) y.v)) (I : R.Y →ₗ[ℂ] R.Y) : Prop := IsGaloisIntertwiner τ R I ∧
  ∃ (ψ : AddChar x.K Circle) (θ : AddChar y.K Circle), GoodPsi x ψ ∧ (∀ b, θ b = ψ (x.tr y b)) ∧
    ∃ Λ ≠ 0, WhF R θ Λ ∧ Λ ∘ₗ I = Λ
def Lift (ρ : Rp (GLv (Fin n) x.v)) (R : Rp (GLv (Fin n) y.v)) : Prop :=
  (∃ I : R.Y ≃ₗ[ℂ] R.Y, IsGaloisIntertwiner τ R I) ∧ ∀ I, Can x τ R I → ∀ (g : GLv (Fin n) y.v) (γ : GLv (Fin n) x.v),
    γ.val.charpoly.Separable → _root_.IsConj (GeneralLinearGroup.map f γ) (BaseChangeNorm τ g) →
    ∃ c, ChV R I g c ∧ ChV ρ LinearMap.id γ c
end loc
section arch
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def IsGKModuleIso (P Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop :=
  ∃ T, IsGKModuleMap (MonoidHom.id _) P Q T ∧ Set.BijOn T P Q
def liftedInducingCharacter (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (e : Fin β.r → Bool) (a : Fin n) : ℂ → ℂ :=
  match φ (β.blk a) with
  | (.inl c, x) => chC 0 (x + c.2 * Complex.I)
  | (.inr c, x) => chC (if (∃ b, a < b ∧ β.blk b = β.blk a) ↔ e (β.blk a) = true then ((c.1 : ℕ) : ℤ)
      else -((c.1 : ℕ) : ℤ)) (x + c.2 * Complex.I)
def IsArchimedeanBaseChangeLift (M : Submodule ℂ (GL (Fin n) ℝ → ℂ)) (X : Submodule ℂ (GL (Fin n) ℂ → ℂ)) : Prop :=
  ∃ (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (e : Fin β.r → Bool),
    (∀ i, Fintype.card (β.B i) = (φ i).1.dim) ∧ (∀ i j, i < j → (φ i).1.dim = 1 → (φ j).1.dim = 1) ∧
    IsGKModuleIso M (realStandardModule β φ 0) ∧ IsGKModuleIso X (Submodule.span ℂ (principalSeriesKFinite (liftedInducingCharacter β φ e)))
def Comp {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (V : Submodule ℂ (H → ℂ))
    (M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop := IsIrreducibleAdmissibleLieKModule M ∧ Maps j M V
end arch
structure IC (K : Type) [Field K] [NumberField K] (n : ℕ) where
  β : SymplecticTransfer.Blocks n
  m : Fin β.r → ℕ
  o : ∀ i, Fin (m i) ≃o β.B i
  c : ∀ i, Cusp K (Fin (m i))
  un : ∀ i, (c i).Unitary
namespace IC
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (Q : IC K n)
def loc (v : AdelicSymplecticBasics.Pl K) : Rp (GLv (Fin n) v) :=
  parabolicProduct Q.β fun i => reidx (Q.o i).symm.toEquiv ((Q.c i).loc v)
def IsRealPlaceComponent (w : RP K) (X : Submodule ℂ (GL (Fin n) ℝ → ℂ)) : Prop :=
  ∃ M : ∀ i, Submodule ℂ (GL (Fin (Q.m i)) ℝ → ℂ), (∀ i, Comp (jR w) (Q.c i).1 (M i)) ∧
    X = ind Q.β (fun i => ⟨Q.m i, M i⟩) Q.o
def IsComplexPlaceComponent (w : CP K) (X : Submodule ℂ (GL (Fin n) ℂ → ℂ)) : Prop :=
  ∃ M : ∀ i, Submodule ℂ (GL (Fin (Q.m i)) ℂ → ℂ), (∀ i, Comp (jC w) (Q.c i).1 (M i)) ∧
    X = ind Q.β (fun i => ⟨Q.m i, M i⟩) Q.o
end IC
variable {k k' : Fld} [NumberField k] [NumberField k'] {n : ℕ}
def Weak (π : Cusp k (Fin n)) (Q : IC k' n) : Prop := ∃ B : Finset ℕ, ∀ P hP, Off B P →
  ∃ t t' : Fin n → ℂ, HeckeM (π.loc (ptk k P hP).v) t ∧ HeckeM (Q.loc (ptk k' P hP).v) t' ∧
    (ms t).map (· ^ relativeResidueDegree₂ k k' P) = ms t'
def Strong (h : k ≤ k') (σ : k' ≃+* k') (π : Cusp k (Fin n)) (Q : IC k' n) : Prop :=
  (∀ P hP f τ, Cyc (ptk k P hP) (ptk k' P hP) f τ →
    ((∀ a : k', τ (AdelicSymplecticBasics.toV (ptk k' P hP).v a) = AdelicSymplecticBasics.toV (ptk k' P hP).v (σ a)) ∨ τ = 1) →
    Lift (ptk k P hP) f τ (π.loc (ptk k P hP).v) (Q.loc (ptk k' P hP).v)) ∧
  (∀ (v : RP k) (w : RP k') M X, w.1.comap (incl h) = v.1 → Comp (jR v) π.1 M → Q.IsRealPlaceComponent w X → IsGKModuleIso M X) ∧
  (∀ (v : RP k) (w : CP k') M X, w.1.comap (incl h) = v.1 → Comp (jR v) π.1 M → Q.IsComplexPlaceComponent w X → IsArchimedeanBaseChangeLift M X) ∧
  ∀ (v : CP k) (w : CP k') (t : ℂ →+* ℂ) M X, t = RingHom.id ℂ ∨ t = starRingEnd ℂ →
    (∀ a, t (coE v a) = coE w (incl h a)) → Comp (jC v) π.1 M → Q.IsComplexPlaceComponent w X →
    IsGKModuleIso M (X.map (LinearMap.funLeft ℂ ℂ (GeneralLinearGroup.map t)))
end ShintaniLocalBaseChange
open ShintaniLocalBaseChange
def WeakLiftIsStrongLift : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η (C : CycExt k k' d s σ η),
  d.Prime → ∀ (n : ℕ) (π : Cusp k (Fin n)) (Q : IC k' n), 0 < n → π.Unitary → Weak π Q → Strong C.le σ π Q
def ShintaniLocalBaseChange.IsUnitaryIrreducibleGeneric (x : Pt) {n : ℕ} (ρ : Rp (GLv (Fin n) x.v)) : Prop :=
  ρ.Good ∧ LocalHarmonicAnalysis.Ms.Un ρ.π ∧ ∃ ψ, GoodPsi x ψ ∧ Generic ρ ψ
def HenniartLocalShintaniBaseChange : Prop := ∀ (x y : Pt) f τ, Cyc x y f τ → ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → IsUnitaryIrreducibleGeneric x ρ →
  ∃ R : Rp (GLv (Fin n) y.v), IsUnitaryIrreducibleGeneric y R ∧ Lift x f τ ρ R ∧ (∀ R', IsUnitaryIrreducibleGeneric y R' → Lift x f τ ρ R' → IsIsomorphicRep R' R) ∧
    rec' y _ R = resP x y 1 (rec' x _ ρ)
def ArthurClozelArchimedeanLifting : Prop := ∀ (n : ℕ) (M : Submodule ℂ (GL (Fin n) ℝ → ℂ)) (X : Submodule ℂ (GL (Fin n) ℂ → ℂ)) φ φ',
  IsIrreducibleAdmissibleLieKModule M → IsIrreducibleAdmissibleLieKModule X → IsArchimedeanBaseChangeLift M X → HasRealParameter (MonoidHom.id _) M φ → HasComplexParameter (MonoidHom.id _) X φ' → φ' = restrictRealParameterToComplex φ
def U4 (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (d : Fin β.r → Md 𝕜)
  (o : ∀ i, Fin (d i).1 ≃o β.B i) (D : ∀ i, SD 𝕜 (d i).1) (E : SD 𝕜 n) L, β.r = 2 →
  (∀ i, IsIrreducibleAdmissibleLieKModule (d i).2 ∧ Maps (MonoidHom.id _) (D i).lam (d i).2) →
  (∃ e : Fin E.β.r ≃ Σ i, Fin (D i).β.r, ∀ j, Eqv (E.d j) ((D (e j).1).d (e j).2)) →
  IsIrreducibleAdmissibleLieKModule L → Maps (MonoidHom.id _) E.lam L → ∃ Q ≤ ind β d o, IsGK Q ∧ Maps (MonoidHom.id _) Q L
end AutomorphicRepresentationsGL
end
end
section
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL
def BoundTowardsRamanujanArchimedean : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  (∀ w φ, HasRealParameter (jR w) π.1 φ → ∀ a ∈ φ, |a.2| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)) ∧
  ∀ w φ, HasComplexParameter (jC w) π.1 φ → ∀ a ∈ φ, |a.2.re| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)
namespace ArchimedeanBaseChange
def InducingCharacterParityCount (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (z : ℂ) : ℕ := (φ.map fun a => match a.1 with
  | .inl c => if ∃ m : ℤ, a.2 + c.2 * Complex.I + (c.1.toNat : ℕ) = z + 2 * m then 1 else 0
  | .inr c => if ∃ m : ℤ, a.2 + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2 = z + m then 1 else 0).sum
def InducedComponentParityCounts : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (n : ℕ) (π : Cusp K (Fin n))
  (Q : ShintaniLocalBaseChange.IC K' n) v w M X, 0 < n → π.Unitary → ShintaniLocalBaseChange.Comp (jR v) π.1 M → Q.IsRealPlaceComponent w X → ShintaniLocalBaseChange.IsGKModuleIso M X →
    ∀ z, InducingCharacterParityCount (π.parR v) z = InducingCharacterParityCount (∑ i, (Q.c i).parR w) z
end ArchimedeanBaseChange
end AutomorphicRepresentationsGL
end
end
section
noncomputable section
namespace AutomorphicRepresentationsGL
open BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def ShintaniLocalBaseChange.IsUnitaryGKModule (M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop := ∃ B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ, LocalHarmonicAnalysis.GelfandKazhdan.IsPositiveSemidefiniteForm B ∧
  (∀ f, B f f = 0 → f = 0) ∧ ∀ f g f' g' : M,
    (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), f'.1 = SymplecticTransfer.rt k f.1 → g'.1 = SymplecticTransfer.rt k g.1 → B f' g' = B f g) ∧
    ∀ X, f'.1 = lieDerivativeAlong (MonoidHom.id _) X f.1 → g'.1 = lieDerivativeAlong (MonoidHom.id _) X g.1 → B f' g + B f g' = 0
def U0 (𝕜 : Type) [RCLike 𝕜] : Prop := ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (d : Fin β.r → Md 𝕜)
  (o : ∀ i, Fin (d i).1 ≃o β.B i), β.r = 2 → (∀ i, IsIrreducibleAdmissibleLieKModule (d i).2 ∧ ShintaniLocalBaseChange.IsUnitaryGKModule (d i).2) →
  IsIrreducibleAdmissibleLieKModule (ind β d o) ∧ ShintaniLocalBaseChange.IsUnitaryGKModule (ind β d o)
end AutomorphicRepresentationsGL
end
end
