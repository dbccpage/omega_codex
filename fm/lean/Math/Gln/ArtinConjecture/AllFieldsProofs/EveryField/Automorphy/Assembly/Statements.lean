import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportsClosed
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory
open ArtinSoluble ArtinSoluble.L

def Absent {A 𝕋 K : Type} [CommRing A] [Zero K] (C : ArtinAllFields.OperatorCalculus.Cx A) (act : 𝕋 → End C) (θ : 𝕋 → K) : Prop :=
  ∀ n : ℤ, ∃ T : 𝕋, θ T ≠ 0 ∧ HomologicalComplex.homologyMap (act T) n = 0

section core
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K}

abbrev FixedTameHeckeIndex (S : D.K.Lev) : Type := {P : QPlace // D.K.prime (Place.ofQ p P) ∉ S.primes} × ℕ

def θx (S : D.K.Lev) (x : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (i : FixedTameHeckeIndex S) : PadicAlgCl p :=
  (x (ArtinAllFields.Gal.frob (D.K.prime (Place.ofQ p i.1.1)))).charpolyRev.coeff i.2

section patched
variable (V : Block D 𝔫) {S : D.K.Lev} {δ : Chars D (PadicAlgCl p)}
  {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)} {η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p}

abbrev πΨ (𝒱' : Loc.Weight D.N) (L : V.Lift S δ ρ η) : ∀ (R : Type) [CommRing R], (L.B →+* R) → Sh.RepCochainComplex R (ArtinAllFields.Cx.GA 𝔫.K D.N) :=
  fun _ _ r => Sh.one.obj (V.ind (V.alg' 𝒱' fun u => r.comp (L.j u)))

def tower (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N) :=
  (𝔫.sharp L.y.st).obj ((𝔫.blkWild L.y.st V.blk).obj fun i => πΨ V 𝒱' L (Sh.TruncatedStageRing L.B i.1) (algebraMap _ _))

def patched (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N) : ArtinAllFields.OperatorCalculus.Cx (PadicAlgCl p) :=
  (𝔫.cx S (L.f.comp (Sh.lim L.B)) ⊥).obj (tower V L 𝒱')

def heckeP (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N) (i : FixedTameHeckeIndex S) : End (patched V L 𝒱') :=
  (𝔫.op (L.f.comp (Sh.lim L.B)) ⊥ (𝔫.hecke D.N S _ (D.K.prime (Place.ofQ p i.1.1)) i.2)).app (tower V L 𝒱')

def AbsentP (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N) : Prop :=
  Absent (patched V L 𝒱') (FreeAlgebra.lift (PadicAlgCl p) (heckeP V L 𝒱'))
    (FreeAlgebra.lift (PadicAlgCl p) (θx S ρ))

def IsConst (L : V.Lift S δ ρ η) : Prop := Function.Bijective (algebraMap (IntegerSubring₂ L.E) L.B) ∧
  ∀ (σ : Sh.FieldType₂ 𝔫.fld →ₐ[ℚ] PadicAlgCl p) (a : Sh.FieldType₂ 𝔫.fld), σ a ∈ L.E
end patched

section Y
abbrev compactIndRelations (p : ℕ) (K : Type) [Field K] [NumberField K] (N : ℕ) (T : Set (ArtinAllFields.Cx.Pl K)) (J : Subgroup (ArtinAllFields.Cx.GA K N))
    (R : Type) [One R] : Set (ArtinAllFields.Cx.GA K N × J × R) :=
  {b | ArtinAllFields.Cx.part T b.1 = b.2.1 ∧ ArtinAllFields.Cx.part Tᶜ b.1 ∈ ArtinAllFields.Cx.cong p K N ∧ b.2.2 = 1}

def compactIndMaximalTame (p : ℕ) (K : Type) [Field K] [NumberField K] (N : ℕ) (T : Set (ArtinAllFields.Cx.Pl K)) (J : Subgroup (ArtinAllFields.Cx.GA K N))
    {R : Type} [CommRing R] (W : Rep.{0} R J) : Submodule R (ArtinAllFields.Cx.GA K N → W) where
  carrier := {f | (∀ b ∈ compactIndRelations p K N T J R, ∀ g, b.2.2 • W.ρ b.2.1 (f (g * b.1)) = f g) ∧
    ∃ C : Set (ArtinAllFields.Cx.GA K N), IsCompact C ∧ ∀ g, (∀ b ∈ compactIndRelations p K N T J R, g * b.1 ∉ C) → f g = 0}
  add_mem' := by
    rintro f₁ f₂ ⟨h₁, C₁, hC₁, s₁⟩ ⟨h₂, C₂, hC₂, s₂⟩
    refine ⟨fun b hb g => ?_, C₁ ∪ C₂, hC₁.union hC₂, fun g hg => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, map_add, smul_add, h₁ b hb g, h₂ b hb g]
    · rw [Pi.add_apply, s₁ g (fun b hb h => hg b hb (Or.inl h)), s₂ g (fun b hb h => hg b hb (Or.inr h)), add_zero]
  zero_mem' := ⟨fun b _ g => by simp, ∅, isCompact_empty, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨h, C, hC, s⟩
    refine ⟨fun b hb g => ?_, C, hC, fun g hg => ?_⟩
    · rw [Pi.smul_apply, Pi.smul_apply, map_smul, smul_comm, h b hb g]
    · rw [Pi.smul_apply, s g hg, smul_zero]

abbrev CompactIndSystem {p : ℕ} {K : Type} [Field K] [NumberField K] (X : ArtinAllFields.Cx.Side p K) (N : ℕ) (T : Set (ArtinAllFields.Cx.Pl K))
    (J : Subgroup (ArtinAllFields.Cx.GA K N)) {R : Type} [CommRing R] (W : Rep.{0} R J) :=
  X.sys (compactIndMaximalTame p K N T J W) ∅

def IsAbsentFromDGModule {R M 𝕋 K : Type} [CommRing R] [AddCommGroup M] [Module R M] [ArtinAllFields.Ch.DifferentialGrading M] [Zero K]
    (act : 𝕋 → Module.End R M) (θ : 𝕋 → K) : Prop :=
  ∀ n : ℤ, ∃ T : 𝕋, θ T ≠ 0 ∧ ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X n, ArtinAllFields.Ch.d z = 0 → ∃ y, act T z = ArtinAllFields.Ch.d y

variable (𝔫)
abbrev UnderlyingNumberField : Type := Sh.FieldType₂ 𝔫.fld

def AlgAt (ι : PadicAlgCl p ≃+* ℂ) {N : ℕ} (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) N)) (W : Rep.{0} ℂ J) : Prop :=
  Module.Finite ℂ W ∧ ∃ (m d k : ℕ) (σ : Fin m → (ArtinSoluble.Z.K.Af (UnderlyingNumberField 𝔫) →+* PadicAlgCl p)) (b : Module.Basis (Fin d) ℂ W)
    (P : Fin d → Fin d → MvPolynomial (Fin m × Fin N × Fin N) ℂ), (∀ i, Continuous (σ i)) ∧
    ∀ (j : J) (a c : Fin d), b.repr (W.ρ j (b c)) a * (∏ i, ι (σ i (j : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) N).val.det)) ^ k =
      MvPolynomial.eval (fun z => ι (σ z.1 ((j : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) N).val z.2.1 z.2.2))) (P a c)

def heckeY {N : ℕ} (S : D.K.Lev) (T : Set (ArtinAllFields.Cx.Pl (UnderlyingNumberField 𝔫))) (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) N)) (W : Rep.{0} ℂ J)
    (i : FixedTameHeckeIndex S) : Module.End ℂ (CompactIndSystem 𝔫.X N T J W).Ch :=
  ArtinAllFields.Cx.hecke (Sh.FieldType₂.under 𝔫.fld i.1.1) i.2 (CompactIndSystem 𝔫.X N T J W)

def AbsentY (S : D.K.Lev) (ι : PadicAlgCl p ≃+* ℂ) (x : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) : Prop :=
  ∀ (T : Set (ArtinAllFields.Cx.Pl (UnderlyingNumberField 𝔫))) (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)) (W : Rep.{0} ℂ J),
    (∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers (UnderlyingNumberField 𝔫)) ∈ w.asIdeal)) → Sh.IsCompactOpenSubgroupAt T J → AlgAt 𝔫 ι J W →
    IsAbsentFromDGModule (FreeAlgebra.lift ℂ (heckeY 𝔫 S T J W)) (FreeAlgebra.lift ℂ fun i => ι (θx S x i))
end Y
end core

def chosenArithmeticFrobenius (E : DworkFamily.St.Fld) [NumberField E] (w : AdelicSymplecticBasics.Pl E) : DworkFamily.St.AbsGaloisRat :=
  Classical.epsilon fun g => ∃ P : Ideal DworkFamily.St.Zb, P.IsMaximal ∧ w.asIdeal = P.under (NumberField.RingOfIntegers E) ∧ DworkFamily.St.IsFrob E P g

def cGal {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ) (E : DworkFamily.St.Fld) [NumberField E] {m : ℕ} (r : DworkFamily.St.Rep p m) (w : AdelicSymplecticBasics.Pl E) (k : ℕ) : ℂ :=
  UnitaryTraceFormula.ev w m k ((((r (chosenArithmeticFrobenius E w)⁻¹).val.charpoly.roots).map ι).map fun a => a * ((SymplecticTransfer.qv w : ℂ) ^ (-(((m : ℂ) - 1) / 2))))

def AboveP (p : ℕ) (E : DworkFamily.St.Fld) [NumberField E] (Sj : Finset (AdelicSymplecticBasics.Pl E)) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, w ∉ Sj → (p : NumberField.RingOfIntegers E) ∉ w.asIdeal

def W3 : Prop := ∀ (p N : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : ArtinAllFields.Cx.Side p K) (R : Type) [CommRing R]
  [IsNoetherianRing R] (T : Set (ArtinAllFields.Cx.Pl K)), ArtinAllFields.Cx.IsLev p T → ∀ (J : Subgroup (ArtinAllFields.Cx.GA K N)), Sh.IsCompactOpenSubgroupAt T J → J ≤ ArtinAllFields.Cx.cong p K N →
  ∀ (W : Rep.{0} R J) [Module.Finite R W] (k : ℤ), ∃ s : Finset (CompactIndSystem X N T J W).Ch,
    (∀ z ∈ s, z ∈ ArtinAllFields.Ch.DifferentialGrading.X k ∧ ArtinAllFields.Ch.d z = 0) ∧ ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X k, ArtinAllFields.Ch.d z = 0 →
      ∃ (c : (CompactIndSystem X N T J W).Ch → R) (y : (CompactIndSystem X N T J W).Ch), z = ∑ i ∈ s, c i • i + ArtinAllFields.Ch.d y

def FrameLift : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev),
  S.IsDeep → ∀ (𝒱' : Loc.Weight D.N) (δ : Chars D (PadicAlgCl p)) (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)),
  IsLiftQ x → (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) →
  (∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if ArtinAllFields.Gal.up v.1.1 then D.h i else -D.h i) →
  V.Ψ S 𝒱' δ x 0 → ∃ L : V.Lift S δ x 0, IsConst V L ∧ L.HeckePolynomialsOccur (πΨ V 𝒱' L)

def OccurringLiftIsPresent : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev)
  (δ : Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p)
  (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N), L.HeckePolynomialsOccur (πΨ V 𝒱' L) → ¬ AbsentP V L 𝒱'

def Step12 : Prop := W3 → ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev),
  S.IsDeep → ∀ (𝒱' : Loc.Weight D.N) (δ : Chars D (PadicAlgCl p)) (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)),
  IsLiftQ x → (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) →
  (∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if ArtinAllFields.Gal.up v.1.1 then D.h i else -D.h i) →
  ∀ (L : V.Lift S δ x 0), IsConst V L → L.HeckePolynomialsOccur (πΨ V 𝒱' L) → ∀ ι : PadicAlgCl p ≃+* ℂ, (∀ a, D.B.ι (ι a) = a) →
  AbsentY 𝔫 S ι x → AbsentP V L 𝒱'

def Step34 : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev),
  S.IsDeep → ∀ (𝒱' : Loc.Weight D.N) (δ : Chars D (PadicAlgCl p)) (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)),
  IsLiftQ x → (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) →
  (∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if ArtinAllFields.Gal.up v.1.1 then D.h i else -D.h i) →
  V.Ψ S 𝒱' δ x 0 → ∀ (ι : PadicAlgCl p ≃+* ℂ) (K : DworkFamily.St.Fld) [NumberField K] [NumberField.IsTotallyComplex K] (r : DworkFamily.St.Rep p (2 * D.b + 1)),
  (∀ a, D.B.ι (ι a) = a) → D.K.K = LimitField.ofField p K → DworkFamily.St.IsRep K r → (∀ g : D.K.G, x g = r (toAbsoluteGalois p g)) →
  ∀ Sj : Finset (AdelicSymplecticBasics.Pl K), AboveP p K Sj → ¬ ArtinGalois.RCt.IsIsobaricSystem (2 * D.b + 1) 1 Sj (cGal ι K r) → AbsentY 𝔫 S ι x

def SettingFieldTotallyComplex : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (K : DworkFamily.St.Fld) [NumberField K],
  D.K.K = LimitField.ofField p K → NumberField.IsTotallyComplex K

def UnrOff : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (K : DworkFamily.St.Fld) [NumberField K] (n : ℕ)
  (x : D.K.G → ArtinAllFields.Gal.Mat n (PadicAlgCl p)) (r : DworkFamily.St.Rep p (n + 1)), D.K.K = LimitField.ofField p K → DworkFamily.St.IsRep K r →
  (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) → (∀ g : D.K.G, x g = r (toAbsoluteGalois p g)) →
  ∀ P : Ideal DworkFamily.St.Zb, P.IsMaximal → (p : DworkFamily.St.Zb) ∉ P → RegularReciprocity.St.UnrAt K P r

def Step5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (n : ℕ) (ι : PadicAlgCl p ≃+* ℂ) (K : DworkFamily.St.Fld) [NumberField K]
  [NumberField.IsTotallyComplex K] (r : DworkFamily.St.Rep p (n + 1)), (∀ a, D.B.ι (ι a) = a) → D.K.K = LimitField.ofField p K →
  DworkFamily.St.IsRep K r → (∀ P : Ideal DworkFamily.St.Zb, P.IsMaximal → (p : DworkFamily.St.Zb) ∉ P → RegularReciprocity.St.UnrAt K P r) →
  Pure ι K r → (∀ Sj : Finset (AdelicSymplecticBasics.Pl K), AboveP p K Sj → ArtinGalois.RCt.IsIsobaricSystem (n + 1) 1 Sj (cGal ι K r)) →
  Matched ι K r

end ArtinAllFieldsProofs.EfAuto
