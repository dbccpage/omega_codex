import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.ZCoh
structure NumberFieldOddRank where
  K : DworkFamily.St.Fld
  [nf : NumberField K]
  N : ℕ
  odd : Odd N
attribute [instance] NumberFieldOddRank.nf
def NumberFieldOddRank.ofDatum {B : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum B) : NumberFieldOddRank := ⟨D.K, D.N, ⟨B.b, B.hp⟩⟩

section coh
variable (L : NumberFieldOddRank)
abbrev FiniteAdelicGL₁₂ : Type := GL (Fin L.N) (FiniteAdeleRing (𝓞 L.K) L.K)
def iK : GL (Fin L.N) L.K →* FiniteAdelicGL₁₂ L := Matrix.GeneralLinearGroup.map (algebraMap L.K (FiniteAdeleRing (𝓞 L.K) L.K))
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def LevelFunctions₂ (U : Subgroup (FiniteAdelicGL₁₂ L)) : Submodule R (FiniteAdelicGL₁₂ L → M) where
  carrier := {f | ∀ u ∈ U, ∀ g, f (g * u) = f g}
  add_mem' {f f'} hf hf' u hu g := by simp only [Pi.add_apply, hf u hu g, hf' u hu g]
  zero_mem' u _ g := rfl
  smul_mem' r f hf u hu g := by simp only [Pi.smul_apply, hf u hu g]
def LevelFunctionsRep (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ : Representation R (GL (Fin L.N) L.K) M) :
    Representation R (GL (Fin L.N) L.K) (LevelFunctions₂ L (R := R) (M := M) U) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => σ γ (f.1 ((iK L γ)⁻¹ * g)), fun u hu g => by
        show σ γ (f.1 _) = σ γ (f.1 _)
        rw [← mul_assoc]; exact congrArg _ (f.2 u hu _)⟩
      map_add' := fun f f' => Subtype.ext (funext fun g => map_add _ _ _)
      map_smul' := fun r f => Subtype.ext (funext fun g => map_smul _ _ _) }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp)
  map_mul' γ γ' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp [mul_assoc])
abbrev HcV (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ : Representation R (GL (Fin L.N) L.K) M) (i : ℕ) : ModuleCat R :=
  groupCohomology (Rep.of (LevelFunctionsRep L U σ)) i
end coh

section hecke
variable (L : NumberFieldOddRank) {M : Type} [AddCommGroup M] [Module ℂ M]
def CohomologyEndomorphism₃ (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ : Representation ℂ (GL (Fin L.N) L.K) M)
    (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)) (i : ℕ) : HcV L U σ i →ₗ[ℂ] HcV L U σ i :=
  ((groupCohomology.functor ℂ (GL (Fin L.N) L.K) i).map φ).hom
def comp (g : FiniteAdelicGL₁₂ L) (w : RamanujanSelberg.Pl L.K) : Matrix (Fin L.N) (Fin L.N) (w.adicCompletion L.K) := fun a b => (g.val a b) w
def IsHeckeOperator (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ : Representation ℂ (GL (Fin L.N) L.K) M) (t : FiniteAdelicGL₁₂ L)
    (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)) : Prop :=
  ∀ (f : LevelFunctions₂ L (R := ℂ) (M := M) U) (g : FiniteAdelicGL₁₂ L), ((φ.hom f : LevelFunctions₂ L (R := ℂ) (M := M) U) : FiniteAdelicGL₁₂ L → M) g =
    ∑ᶠ h ∈ MulAction.orbit U (t : FiniteAdelicGL₁₂ L ⧸ U), (f : FiniteAdelicGL₁₂ L → M) (g * Quotient.out h)
def IsLoc (w : RamanujanSelberg.Pl L.K) (j : ℕ) (ϖ : (w.adicCompletion L.K)ˣ) (t : FiniteAdelicGL₁₂ L) : Prop :=
  ∀ (a b : Fin L.N) (w' : RamanujanSelberg.Pl L.K), comp L t w' a b =
    if a = b then (if h : w' = w ∧ a.val < j then h.1 ▸ (ϖ : w.adicCompletion L.K) else 1) else 0
def IsProd (U : Subgroup (FiniteAdelicGL₁₂ L)) (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))) : Prop :=
  (∀ g : FiniteAdelicGL₁₂ L, g ∈ U ↔ ∀ w, ∃ h ∈ Uw w, h.val = comp L g w) ∧ ∀ᶠ w in cofinite, Uw w = RamanujanSelberg.KO w L.N
def ev (w : RamanujanSelberg.Pl L.K) (j : ℕ) (a : Multiset ℂ) : ℂ := (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (L.N - j)) * a.esymm j
def GeneralisedEigenspace (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ : Representation ℂ (GL (Fin L.N) L.K) M) (S : Set (RamanujanSelberg.Pl L.K))
    (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (i : ℕ) : Submodule ℂ (HcV L U σ i) :=
  ⨅ (w : RamanujanSelberg.Pl L.K) (_ : w ∉ S) (j : Fin (L.N + 1)) (ϖ : (w.adicCompletion L.K)ˣ) (_ : RamanujanSelberg.Unif w ϖ) (t : FiniteAdelicGL₁₂ L) (_ : IsLoc L w j ϖ t) (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ))
      (_ : IsHeckeOperator L U σ t φ), ⨆ k : ℕ, LinearMap.ker ((CohomologyEndomorphism₃ L U σ φ i - ev L w j (A w) • 1) ^ k)
def DimFix (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K))) (φ : RamanujanSelberg.G L.K L.N → ℂ) (d : ℕ) : Prop :=
  ∃ σ : ∀ w : RamanujanSelberg.Pl L.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N, (∀ w, ArtinGalois.Aut.Loc w φ (σ w)) ∧
    d = ∏ᶠ w : RamanujanSelberg.Pl L.K, Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (σ w) (Uw w))
def β : ℕ := Fintype.card (InfinitePlace L.K) * (L.N * (L.N - 1) / 2)
def Lev (U : Subgroup (FiniteAdelicGL₁₂ L)) (Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL (Fin L.N) (w.adicCompletion L.K)))
    (S : Set (RamanujanSelberg.Pl L.K)) : Prop :=
  IsProd L U Uw ∧ S.Finite ∧ (∀ w ∉ S, Uw w = RamanujanSelberg.KO w L.N) ∧
    (∀ w, IsOpen (Uw w : Set (GL (Fin L.N) (w.adicCompletion L.K))) ∧ IsCompact (Uw w : Set (GL (Fin L.N) (w.adicCompletion L.K)))) ∧
    ∃ w, ∀ k ∈ Uw w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1
def HkS (U : Subgroup (FiniteAdelicGL₁₂ L)) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin L.N) L.K) V)
    (S : Set (RamanujanSelberg.Pl L.K)) (i : ℕ) (T : HcV L U σ i →ₗ[ℂ] HcV L U σ i) : Prop :=
  ∃ (t : FiniteAdelicGL₁₂ L) (φ : Rep.of (LevelFunctionsRep L U σ) ⟶ Rep.of (LevelFunctionsRep L U σ)), (∀ w ∉ S, comp L t w = 1) ∧ IsHeckeOperator L U σ t φ ∧
    T = CohomologyEndomorphism₃ L U σ φ i
def IsoSys (Sb : RamanujanSelberg.RealIsobaricSum L.K) (S : Set (RamanujanSelberg.Pl L.K)) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) : Prop :=
  Sb.rank = L.N ∧ (∀ j, ArtinGalois.Aut.Sph (Sb.f j).φ) ∧ ∀ w ∉ S, Sb.HasIsobaricSatakeParameters w (A w)
end hecke

section stmts
variable (L : NumberFieldOddRank)
def EigensystemIsIsobaricOver : Prop := ∀ (wt : (L.K →+* ℂ) → Fin L.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin L.N) L.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (i : ℕ), Lev L U Uw S → (∀ w ∉ S, (A w).card = L.N) → GeneralisedEigenspace L U σ S A i ≠ ⊥ →
    ∃ Sb, IsoSys L Sb S A
def RegAlgConjugateExists : Prop := ∀ (f : RamanujanSelberg.Form L.K), f.n = L.N → ArtinGalois.Aut.Sph f.φ → UnitaryTraceFormula.RegAlg f →
  ∀ τ : ℂ ≃+* ℂ, ∃ f' : RamanujanSelberg.Form L.K, f'.n = L.N ∧ ArtinGalois.Aut.Sph f'.φ ∧ UnitaryTraceFormula.RegAlg f' ∧
    ∀ᶠ w in cofinite, ∀ a a', RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a' → ∀ j, τ (ev L w j a) = ev L w j a'
def UntwistedCohomologyOver : Prop :=
  ∀ (wt : (L.K →+* ℂ) → Fin L.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin L.N) L.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form L.K) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (hn : f.n = L.N), Lev L U Uw S → ArtinGalois.Aut.Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedEigenspace L U σ S A i ≠ ⊥) →
  (∀ i < β L, GeneralisedEigenspace L U σ S A i = ⊥) ∧ (∀ d, DimFix L Uw (hn ▸ f.φ) d → Module.finrank ℂ (GeneralisedEigenspace L U σ S A (β L)) = d) ∧
  ∀ W : Submodule ℂ (HcV L U σ (β L)), W ≤ GeneralisedEigenspace L U σ S A (β L) →
    (∀ T, HkS L U σ S (β L) T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = GeneralisedEigenspace L U σ S A (β L)
end stmts

def EigensystemIsIsobaricTotallyComplex : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], ArtinGalois.RCt.ParDAll → EigensystemIsIsobaricOver L
def RegAlgConjugateTotallyComplex : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], ArtinGalois.RCt.A2i → ArtinGalois.RCt.ParDAll → ArtinGalois.CuspidalCohomologyInputs.L1b → RegAlgConjugateExists L
def P2L : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], ArtinGalois.RCt.A2o → ArtinGalois.RCt.FrN → ArtinGalois.RCt.ParDAll → ArtinGalois.CuspidalCohomologyInputs.L1b → UntwistedCohomologyOver L

def DatumTotallyComplex : Prop := ∀ {B : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum B), IsTotallyComplex D.K
def EigensystemIsIsobaricIffDatum : Prop := ∀ {B : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum B), EigensystemIsIsobaricOver (NumberFieldOddRank.ofDatum D) ↔ ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D
def RegAlgConjugateIffDatum : Prop := ∀ {B : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum B), RegAlgConjugateExists (NumberFieldOddRank.ofDatum D) ↔ ArtinGalois.CuspidalCohomologyInputs.AutPermutesSatakeSystems D
def JoinP2 : Prop := ∀ {B : ArtinGalois.Fam.Base} (D : ArtinGalois.Fam.Datum B), UntwistedCohomologyOver (NumberFieldOddRank.ofDatum D) ↔ ArtinGalois.CuspidalCohomologyInputs.P2c D
section shift
variable (L : NumberFieldOddRank)
def RegAlgX (f : RamanujanSelberg.Form L.K) (x : ℝ) : Prop := ∀ τ : L.K →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l ∧ l.Nodup ∧
  ∀ z ∈ l, ∃ m : ℤ, z + (x : ℂ) = m + ((f.n : ℂ) - 1) / 2
def shift (w : RamanujanSelberg.Pl L.K) (x : ℝ) (a : Multiset ℂ) : Multiset ℂ := a.map (· * ((RamanujanSelberg.q w ^ (-x) : ℝ) : ℂ))
def TwistedCohomologyAllShifts : Prop :=
  ∀ (wt : (L.K →+* ℂ) → Fin L.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin L.N) L.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form L.K) (x : ℝ) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (hn : f.n = L.N), Lev L U Uw S → ArtinGalois.Aut.Sph f.φ →
  RegAlgX L f x → (∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w f.φ a ∧ A w = shift L w x a) → (∃ i, GeneralisedEigenspace L U σ S A i ≠ ⊥) →
  (∀ i < β L, GeneralisedEigenspace L U σ S A i = ⊥) ∧ (∀ d, DimFix L Uw (hn ▸ f.φ) d → Module.finrank ℂ (GeneralisedEigenspace L U σ S A (β L)) = d) ∧
  ∀ W : Submodule ℂ (HcV L U σ (β L)), W ≤ GeneralisedEigenspace L U σ S A (β L) →
    (∀ T, HkS L U σ S (β L) T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = GeneralisedEigenspace L U σ S A (β L)
def TwistedRegAlgConjugateExists : Prop := ∀ (f : RamanujanSelberg.Form L.K) (x : ℝ), f.n = L.N → ArtinGalois.Aut.Sph f.φ → RegAlgX L f x →
  ∀ τ : ℂ ≃+* ℂ, ∃ f' : RamanujanSelberg.Form L.K, f'.n = L.N ∧ ArtinGalois.Aut.Sph f'.φ ∧ RegAlgX L f' x ∧
    (∀ (s : L.K →+* ℂ) l, RamanujanSelberg.HasInfinitesimalCharacter s f.φ l → RamanujanSelberg.HasInfinitesimalCharacter ((τ : ℂ →+* ℂ).comp s) f'.φ l) ∧
    ∀ w a, RamanujanSelberg.Sat w f.φ a → ∃ a', RamanujanSelberg.Sat w f'.φ a' ∧ ∀ j, τ (ev L w j (shift L w x a)) = ev L w j (shift L w x a')
end shift
def P2X : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], ArtinGalois.RCt.A2o → ArtinGalois.RCt.FrN → ArtinGalois.RCt.ParDAll → ArtinGalois.CuspidalCohomologyInputs.L1b → TwistedCohomologyAllShifts L
def TwistedConjugateTotallyComplex : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], ArtinGalois.RCt.A2i → ArtinGalois.RCt.ParDAll → ArtinGalois.CuspidalCohomologyInputs.L1b → TwistedRegAlgConjugateExists L
def UntwistedCohomologyOfTwisted : Prop := ∀ L : NumberFieldOddRank, TwistedCohomologyAllShifts L → UntwistedCohomologyOver L
def RegAlgConjugateOfTwisted : Prop := ∀ L : NumberFieldOddRank, TwistedRegAlgConjugateExists L → RegAlgConjugateExists L
section twist
variable (L : NumberFieldOddRank)
def TwistedCohomologyOfIntegralShift : Prop := ∀ x : ℝ, (∃ m : ℤ, x = m) → TwistedCohomologyAllShifts L
def HalfChar : Prop := ∃ c : RamanujanSelberg.Form L.K, c.n = 1 ∧ ArtinGalois.Aut.Sph c.φ ∧ RegAlgX ⟨L.K, 1, odd_one⟩ c (1 / 2)
end twist
def IntegralShiftOfDetTwist : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], UntwistedCohomologyOver L → TwistedCohomologyOfIntegralShift L
def HalfShiftOfWeightOneChar : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], HalfChar L → TwistedCohomologyOfIntegralShift L → TwistedCohomologyAllShifts L
end ArtinGalois.ZCoh
