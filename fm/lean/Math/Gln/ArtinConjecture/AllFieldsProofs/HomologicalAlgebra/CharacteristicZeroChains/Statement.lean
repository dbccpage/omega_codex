import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open ArtinSoluble ArtinSoluble.L

def IsNullHomotopicAt {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [ArtinAllFields.Ch.DifferentialGrading M] (u : Module.End R M) (k : ℤ) : Prop :=
  ∃ h : Module.End R M, (∀ (n : ℤ), ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, h z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) (n + 1)) ∧
    ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) k, u z = ArtinAllFields.Ch.d (h z) + h (ArtinAllFields.Ch.d z)

structure DGBaseChange {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M M' : Type) [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] [ArtinAllFields.Ch.DifferentialGrading M] [ArtinAllFields.Ch.DifferentialGrading M'] where
  η : M →ₛₗ[φ] M'
  bc : Sh.IsBC η
  deg : ∀ (n : ℤ), ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, η z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M') n
  d : ∀ z, η (ArtinAllFields.Ch.d z) = ArtinAllFields.Ch.d (η z)

section defs
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K)

abbrev WildCompactIndSystem (R : Type) [CommRing R] (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)) (W : Rep.{0} R J) :=
  CompactIndSystem 𝔫.X D.N (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J W

def heckeR (S : D.K.Lev) (R : Type) [CommRing R] (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)) (W : Rep.{0} R J) (i : FixedTameHeckeIndex S) :
    Module.End R (WildCompactIndSystem 𝔫 R J W).Ch :=
  ArtinAllFields.Cx.hecke (Sh.FieldType₂.under 𝔫.fld i.1.1) i.2 (WildCompactIndSystem 𝔫 R J W)

abbrev wildLevelComplex (R : Type) [CommRing R] (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)) (W : Rep.{0} R J) : ArtinAllFields.OperatorCalculus.Cx R :=
  (Sh.tot (Sh.chains 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.idRel D.N R (ArtinAllFields.Cx.wild p 𝔫.K)) ⊥)).obj
    (Sh.one.obj ((Sh.compactInductionFunctor R (ArtinAllFields.Cx.wild p 𝔫.K) J).obj W))

def stageHecke (S : D.K.Lev) (R : Type) [CommRing R] (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)) (W : Rep.{0} R J)
    (i : FixedTameHeckeIndex S) : End (wildLevelComplex 𝔫 R J W) :=
  (Sh.totMap ((Sh.Oper.hecke 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.FieldType₂.under 𝔫.fld i.1.1) i.2).nat
    (Sh.idRel D.N R (ArtinAllFields.Cx.wild p 𝔫.K)) ⊥)).app (Sh.one.obj ((Sh.compactInductionFunctor R (ArtinAllFields.Cx.wild p 𝔫.K) J).obj W))
end defs

def toAlg (B A I : Type) [CommRing B] [CommRing A] [Algebra B A] : FreeAlgebra B I →ₐ[B] FreeAlgebra A I :=
  FreeAlgebra.lift B (FreeAlgebra.ι A)

def S2Valid : Prop := ∀ (p N : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : ArtinAllFields.Cx.Side p K)
  (R : Type) [CommRing R] (T : Set (ArtinAllFields.Cx.Pl K)) (J : Subgroup (ArtinAllFields.Cx.GA K N)), Sh.IsCompactOpenSubgroupAt T J →
  ∀ (W : Rep.{0} R J), (CompactIndSystem X N T J W).Valid

def ChainsFreeAndBaseChange : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev) (R R' : Type) [CommRing R]
  [CommRing R'] (φ : R →+* R') (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)), Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J →
  ∀ (W : Rep.{0} R J) (W' : Rep.{0} R' J) (w : Sh.Semi φ W W'), Sh.IsBC w.f → Module.Free R W → Module.Finite R W →
  Module.Free R (WildCompactIndSystem 𝔫 R J W).Ch ∧
  (∀ (i : FixedTameHeckeIndex S) (z : (WildCompactIndSystem 𝔫 R J W).Ch), heckeR 𝔫 S R J W i (ArtinAllFields.Ch.d z) = ArtinAllFields.Ch.d (heckeR 𝔫 S R J W i z)) ∧
  (∀ (i : FixedTameHeckeIndex S) (n : ℤ), ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := (WildCompactIndSystem 𝔫 R J W).Ch) n, heckeR 𝔫 S R J W i z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := (WildCompactIndSystem 𝔫 R J W).Ch) n) ∧
  ∃ e : DGBaseChange φ (WildCompactIndSystem 𝔫 R J W).Ch (WildCompactIndSystem 𝔫 R' J W').Ch,
    ∀ (i : FixedTameHeckeIndex S) (z : (WildCompactIndSystem 𝔫 R J W).Ch), e.η (heckeR 𝔫 S R J W i z) = heckeR 𝔫 S R' J W' i (e.η z)

def S2Kill : Prop := ∀ (B Ω : Type) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field Ω] (φ : B →+* Ω),
  Function.Injective φ → ∀ (q : B), q ≠ 0 → q ∈ IsLocalRing.maximalIdeal B →
  ∀ (I : Type) (θ : I → Ω) (M Mc : Type) [AddCommGroup M] [Module B M] [ArtinAllFields.Ch.DifferentialGrading M] [AddCommGroup Mc] [Module Ω Mc]
    [ArtinAllFields.Ch.DifferentialGrading Mc], ArtinAllFields.Ch.IsDifferentialGraded B M → ArtinAllFields.Ch.IsDifferentialGraded Ω Mc → Module.Free B M → ∀ (e : DGBaseChange φ M Mc)
    (a : I → Module.End B M) (ac : I → Module.End Ω Mc),
  (∀ i z, e.η (a i z) = ac i (e.η z)) → (∀ i z, a i (ArtinAllFields.Ch.d z) = ArtinAllFields.Ch.d (a i z)) →
  (∀ i (n : ℤ), ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, a i z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n) →
  ∀ k : ℤ, (∀ n ∈ ({k, k - 1} : Set ℤ), ∃ s : Finset M, (∀ z ∈ s, z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n ∧ ArtinAllFields.Ch.d z = 0) ∧
      ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, ArtinAllFields.Ch.d z = 0 → ∃ (c : M → B) (y : M), z = ∑ x ∈ s, c x • x + ArtinAllFields.Ch.d y) →
  (∃ Tc : FreeAlgebra Ω I, FreeAlgebra.lift Ω θ Tc ≠ 0 ∧ ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := Mc) k, ArtinAllFields.Ch.d z = 0 →
      ∃ y, FreeAlgebra.lift Ω ac Tc z = ArtinAllFields.Ch.d y) →
  letI := φ.toAlgebra
  ∃ (T : FreeAlgebra B I) (m : ℕ), FreeAlgebra.lift B θ T ≠ 0 ∧ IsNullHomotopicAt (FreeAlgebra.lift B a (q ^ m • T)) k

def S2NullBC : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (I : Type) (M M' : Type)
  [AddCommGroup M] [Module R M] [ArtinAllFields.Ch.DifferentialGrading M] [AddCommGroup M'] [Module R' M'] [ArtinAllFields.Ch.DifferentialGrading M'],
  ArtinAllFields.Ch.IsDifferentialGraded R M → ArtinAllFields.Ch.IsDifferentialGraded R' M' → ∀ (e : DGBaseChange (algebraMap R R') M M') (a : I → Module.End R M)
    (a' : I → Module.End R' M'), (∀ i z, e.η (a i z) = a' i (e.η z)) →
  (∀ i (n : ℤ), ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, a i z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n) →
  ∀ (u : FreeAlgebra R I) (k : ℤ), IsNullHomotopicAt (FreeAlgebra.lift R a u) k → IsNullHomotopicAt (FreeAlgebra.lift R' a' (toAlg R R' I u)) k

def S2Smooth : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (ι : PadicAlgCl p ≃+* ℂ) (E : PField p)
  (B : EveryFieldAutomorphy.Dom E) (b : B.Pt), Function.Bijective (algebraMap (IntegerSubring₂ E) B) →
  ∀ (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)), Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J →
  ∀ (W₀ : Rep.{0} B J), Module.Free B W₀ → Module.Finite B W₀ →
  ∀ (Wc : Rep.{0} ℂ J) (wc : Sh.Semi ((ι : PadicAlgCl p →+* ℂ).comp b.f) W₀ Wc), Sh.IsBC wc.f → AlgAt 𝔫 ι J Wc →
  ∀ (j : ℕ) (Wj : Rep.{0} (Sh.TruncatedStageRing B j) J) (w : Sh.Semi (algebraMap B (Sh.TruncatedStageRing B j)) W₀ Wj), Sh.IsBC w.f → Sh.IsSmoothRep Wj

def S2Stage : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev) (R : Type) [CommRing R]
  (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)), Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J →
  ∀ (W : Rep.{0} R J), Sh.IsSmoothRep W → Module.Finite R W → ∀ (u : FreeAlgebra R (FixedTameHeckeIndex S)) (k : ℤ),
  IsNullHomotopicAt (FreeAlgebra.lift R (heckeR 𝔫 S R J W) u) k → NullAt (FreeAlgebra.lift R (stageHecke 𝔫 S R J W) u) (-k)

def S2Patch : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev) (E : PField p)
  (B : EveryFieldAutomorphy.Dom E) (b : B.Pt) (xP : Sh.StageRingProduct (Sh.TruncatedStageRing B) →+* PadicAlgCl p), (∀ a, xP (Sh.red B fun _ => a) = b.f a) →
  ∀ (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)) (Ws : ∀ j, Rep.{0} (Sh.TruncatedStageRing B j) J) (T : FreeAlgebra B (FixedTameHeckeIndex S)) (m : ℕ) (k : ℤ),
  (∀ j, NullAt (FreeAlgebra.lift (Sh.TruncatedStageRing B j) (stageHecke 𝔫 S (Sh.TruncatedStageRing B j) J (Ws j))
      (toAlg B (Sh.TruncatedStageRing B j) (FixedTameHeckeIndex S) ((p : B) ^ m • T))) k) →
  letI := b.f.toAlgebra
  HomologicalComplex.homologyMap (FreeAlgebra.lift (PadicAlgCl p) (heckeW 𝔫 S xP (LatTw 𝔫 B J Ws))
    (toAlg B (PadicAlgCl p) (FixedTameHeckeIndex S) T)) k = 0

def FiniteArithW : Prop := ∀ (p N : ℕ) [Fact p.Prime] [NeZero N] (K : Type) [Field K] [NumberField K]
  (X : ArtinAllFields.Cx.Side p K) (R : Type) [CommRing R] [IsNoetherianRing R] (W : Type) [AddCommGroup W] [Module R W]
  (J : Subgroup (ArtinAllFields.Cx.GA K N)), IsOpen (J : Set (ArtinAllFields.Cx.GA K N)) → J ≤ ArtinAllFields.Cx.cong p K N →
  ∀ (𝒮 : Submodule R (ArtinAllFields.Cx.GA K N → W)), (∀ f ∈ 𝒮, ∀ g, (fun a => f (g * a)) ∈ 𝒮) →
  (∀ f ∈ 𝒮, (J : Set (ArtinAllFields.Cx.GA K N)).indicator f ∈ 𝒮) → (∀ f ∈ 𝒮, HasCompactSupport f) →
  (𝒮.map (LinearMap.funLeft R W (Subtype.val : J → ArtinAllFields.Cx.GA K N))).FG → ∀ (n : ℤ),
  ∃ L : Submodule R (X.sys 𝒮 ∅).Ch, L.FG ∧
    ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := (X.sys 𝒮 ∅).Ch) n, ArtinAllFields.Ch.d z = 0 → ∃ y, z - ArtinAllFields.Ch.d y ∈ L

def W3c : Prop := ∀ (p N : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : ArtinAllFields.Cx.Side p K) (R : Type)
  [CommRing R] [IsNoetherianRing R] (T : Set (ArtinAllFields.Cx.Pl K)), ArtinAllFields.Cx.IsLev p T → ∀ (J : Subgroup (ArtinAllFields.Cx.GA K N)),
  Sh.IsCompactOpenSubgroupAt T J → J ≤ ArtinAllFields.Cx.cong p K N → ∀ (W : Rep.{0} R J) [Module.Finite R W] (k : ℤ), ∃ s : Finset (CompactIndSystem X N T J W).Ch,
    (∀ z ∈ s, z ∈ ArtinAllFields.Ch.DifferentialGrading.X k ∧ ArtinAllFields.Ch.d z = 0) ∧ ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X k, ArtinAllFields.Ch.d z = 0 →
      ∃ (c : (CompactIndSystem X N T J W).Ch → R) (y : (CompactIndSystem X N T J W).Ch), z = ∑ i ∈ s, c i • i + ArtinAllFields.Ch.d y

def W3Arith : Prop := FiniteArithW → W3c

section shrink
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K)

def LatAbsentC (S : D.K.Lev) {E : PField p} (B : EveryFieldAutomorphy.Dom E) (b : B.Pt) (xP : Sh.StageRingProduct (Sh.TruncatedStageRing B) →+* PadicAlgCl p)
    (ι : PadicAlgCl p ≃+* ℂ) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) : Prop :=
  ∀ (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)), Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J → J ≤ ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N →
    ∀ (W₀ : Rep.{0} B J), Module.Free B W₀ → Module.Finite B W₀ →
    ∀ (Wc : Rep.{0} ℂ J) (wc : Sh.Semi ((ι : PadicAlgCl p →+* ℂ).comp b.f) W₀ Wc), Sh.IsBC wc.f → AlgAt 𝔫 ι J Wc →
    ∀ (Ws : ∀ j, Rep.{0} (Sh.TruncatedStageRing B j) J) (ws : ∀ j, Sh.Semi (algebraMap B (Sh.TruncatedStageRing B j)) W₀ (Ws j)),
    (∀ j, Sh.IsBC (ws j).f) → IsAbsentAtWildLevel 𝔫 S xP (LatTw 𝔫 B J Ws) ρ
end shrink

def S2Shrink : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev) (E : PField p)
  (B : EveryFieldAutomorphy.Dom E) (b : B.Pt) (xP : Sh.StageRingProduct (Sh.TruncatedStageRing B) →+* PadicAlgCl p) (ι : PadicAlgCl p ≃+* ℂ)
  (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)), (∀ a, xP (Sh.red B fun _ => a) = b.f a) →
  LatAbsentC 𝔫 S B b xP ι ρ → LatAbsent 𝔫 S B b xP ι ρ

def Step2J : Prop :=
  S2Valid → ChainsFreeAndBaseChange → S2Kill → S2NullBC → S2Smooth → S2Stage → S2Patch → S2Shrink → ArtinAllFieldsProofs.EfAuto.AlgebraicModule.Step2L

end ThetaMeasures.EfAuto.CharacteristicZeroChains
