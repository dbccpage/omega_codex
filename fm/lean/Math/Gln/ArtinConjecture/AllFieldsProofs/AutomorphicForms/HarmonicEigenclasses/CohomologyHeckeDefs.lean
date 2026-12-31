import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ThetaMeasures
structure NumberFieldWithRank where
  K : DworkFamily.St.Fld
  [nf : NumberField K]
  N : ℕ
attribute [instance] NumberFieldWithRank.nf
end ThetaMeasures
namespace ThetaMeasures.ZCoh
section coh
variable (L : ThetaMeasures.NumberFieldWithRank)
abbrev FiniteAdelicGL₁₀ : Type := GL (Fin L.N) (FiniteAdeleRing (𝓞 L.K) L.K)
def iK : GL (Fin L.N) L.K →* FiniteAdelicGL₁₀ L := Matrix.GeneralLinearGroup.map (algebraMap L.K (FiniteAdeleRing (𝓞 L.K) L.K))
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def LevelInvariantFunctions (U : Subgroup (FiniteAdelicGL₁₀ L)) : Submodule R (FiniteAdelicGL₁₀ L → M) where
  carrier := {f | ∀ u ∈ U, ∀ g, f (g * u) = f g}
  add_mem' {f f'} hf hf' u hu g := by simp only [Pi.add_apply, hf u hu g, hf' u hu g]
  zero_mem' u _ g := rfl
  smul_mem' r f hf u hu g := by simp only [Pi.smul_apply, hf u hu g]
def LevelInvariantFunctionsRep (U : Subgroup (FiniteAdelicGL₁₀ L)) (σ : Representation R (GL (Fin L.N) L.K) M) :
    Representation R (GL (Fin L.N) L.K) (LevelInvariantFunctions L (R := R) (M := M) U) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => σ γ (f.1 ((iK L γ)⁻¹ * g)), fun u hu g => by
        show σ γ (f.1 _) = σ γ (f.1 _)
        rw [← mul_assoc]; exact congrArg _ (f.2 u hu _)⟩
      map_add' := fun f f' => Subtype.ext (funext fun g => map_add _ _ _)
      map_smul' := fun r f => Subtype.ext (funext fun g => map_smul _ _ _) }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp)
  map_mul' γ γ' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp [mul_assoc])
abbrev HcV (U : Subgroup (FiniteAdelicGL₁₀ L)) (σ : Representation R (GL (Fin L.N) L.K) M) (i : ℕ) : ModuleCat R :=
  groupCohomology (Rep.of (LevelInvariantFunctionsRep L U σ)) i
end coh

section hecke
variable (L : ThetaMeasures.NumberFieldWithRank) {M : Type} [AddCommGroup M] [Module ℂ M]
def InducedCohomologyEndomorphism (U : Subgroup (FiniteAdelicGL₁₀ L)) (σ : Representation ℂ (GL (Fin L.N) L.K) M)
    (φ : Rep.of (LevelInvariantFunctionsRep L U σ) ⟶ Rep.of (LevelInvariantFunctionsRep L U σ)) (i : ℕ) : HcV L U σ i →ₗ[ℂ] HcV L U σ i :=
  ((groupCohomology.functor ℂ (GL (Fin L.N) L.K) i).map φ).hom
def comp (g : FiniteAdelicGL₁₀ L) (w : RamanujanSelberg.Pl L.K) : Matrix (Fin L.N) (Fin L.N) (w.adicCompletion L.K) := fun a b => (g.val a b) w
def IsDoubleCosetHeckeOperator₂ (U : Subgroup (FiniteAdelicGL₁₀ L)) (σ : Representation ℂ (GL (Fin L.N) L.K) M) (t : FiniteAdelicGL₁₀ L)
    (φ : Rep.of (LevelInvariantFunctionsRep L U σ) ⟶ Rep.of (LevelInvariantFunctionsRep L U σ)) : Prop :=
  ∀ (f : LevelInvariantFunctions L (R := ℂ) (M := M) U) (g : FiniteAdelicGL₁₀ L), ((φ.hom f : LevelInvariantFunctions L (R := ℂ) (M := M) U) : FiniteAdelicGL₁₀ L → M) g =
    ∑ᶠ h ∈ MulAction.orbit U (t : FiniteAdelicGL₁₀ L ⧸ U), (f : FiniteAdelicGL₁₀ L → M) (g * Quotient.out h)
def IsLoc (w : RamanujanSelberg.Pl L.K) (j : ℕ) (ϖ : (w.adicCompletion L.K)ˣ) (t : FiniteAdelicGL₁₀ L) : Prop :=
  ∀ (a b : Fin L.N) (w' : RamanujanSelberg.Pl L.K), comp L t w' a b =
    if a = b then (if h : w' = w ∧ a.val < j then h.1 ▸ (ϖ : w.adicCompletion L.K) else 1) else 0
def IsProd (U : Subgroup (FiniteAdelicGL₁₀ L)) (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))) : Prop :=
  (∀ g : FiniteAdelicGL₁₀ L, g ∈ U ↔ ∀ w, ∃ h ∈ Uw w, h.val = comp L g w) ∧ ∀ᶠ w in cofinite, Uw w = RamanujanSelberg.KO w L.N
def ev (w : RamanujanSelberg.Pl L.K) (j : ℕ) (a : Multiset ℂ) : ℂ := (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (L.N - j)) * a.esymm j
def GeneralisedHeckeEigenspace (U : Subgroup (FiniteAdelicGL₁₀ L)) (σ : Representation ℂ (GL (Fin L.N) L.K) M) (S : Set (RamanujanSelberg.Pl L.K))
    (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (i : ℕ) : Submodule ℂ (HcV L U σ i) :=
  ⨅ (w : RamanujanSelberg.Pl L.K) (_ : w ∉ S) (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ) (_ : RamanujanSelberg.Unif w ϖ) (t : FiniteAdelicGL₁₀ L) (_ : IsLoc L w j ϖ t) (φ : Rep.of (LevelInvariantFunctionsRep L U σ) ⟶ Rep.of (LevelInvariantFunctionsRep L U σ))
      (_ : IsDoubleCosetHeckeOperator₂ L U σ t φ), ⨆ k : ℕ, LinearMap.ker ((InducedCohomologyEndomorphism L U σ φ i - ev L w j (A w) • 1) ^ k)
def DimFix (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))) (φ : RamanujanSelberg.G L.K L.N → ℂ) (d : ℕ) : Prop :=
  ∃ σ : ∀ w : RamanujanSelberg.Pl L.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N, (∀ w, ArtinGalois.Aut.Loc w φ (σ w)) ∧
    d = ∏ᶠ w : RamanujanSelberg.Pl L.K, Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σ w) (Uw w))
def β : ℕ := Fintype.card (InfinitePlace L.K) * (L.N * (L.N - 1) / 2)
def Lev (U : Subgroup (FiniteAdelicGL₁₀ L)) (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K)))
    (S : Set (RamanujanSelberg.Pl L.K)) : Prop :=
  IsProd L U Uw ∧ S.Finite ∧ (∀ w ∉ S, Uw w = RamanujanSelberg.KO w L.N) ∧
    (∀ w, IsOpen (Uw w : Set (GL (Fin L.N) (w.adicCompletion L.K))) ∧ IsCompact (Uw w : Set (GL (Fin L.N) (w.adicCompletion L.K)))) ∧
    ∃ w, ∀ k ∈ Uw w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1
def HkS (U : Subgroup (FiniteAdelicGL₁₀ L)) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin L.N) L.K) V)
    (S : Set (RamanujanSelberg.Pl L.K)) (i : ℕ) (T : HcV L U σ i →ₗ[ℂ] HcV L U σ i) : Prop :=
  ∃ (t : FiniteAdelicGL₁₀ L) (φ : Rep.of (LevelInvariantFunctionsRep L U σ) ⟶ Rep.of (LevelInvariantFunctionsRep L U σ)), (∀ w ∉ S, comp L t w = 1) ∧ IsDoubleCosetHeckeOperator₂ L U σ t φ ∧
    T = InducedCohomologyEndomorphism L U σ φ i
def IsoSys (Sb : RamanujanSelberg.RealIsobaricSum L.K) (S : Set (RamanujanSelberg.Pl L.K)) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) : Prop :=
  Sb.rank = L.N ∧ (∀ j, ArtinGalois.Aut.Sph (Sb.f j).φ) ∧ ∀ w ∉ S, Sb.HasIsobaricSatakeParameters w (A w)
end hecke
end ThetaMeasures.ZCoh
