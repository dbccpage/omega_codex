import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.CongruenceSubgroupCharacter
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.HighestWeightFunctions
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup

def IntegralHeckeEigensystems : Prop := ∀ (O : Type) [CommRing O] [Algebra O ℂ] [FaithfulSMul O ℂ] (X I : Type)
  (M : Submodule O (X → O)) (T : I → Module.End O M) (T' : I → Module.End ℂ (X → ℂ))
  (V : Submodule ℂ (X → ℂ)) (Sys : Set (I → ℂ)), FiniteDimensional ℂ V →
  (∀ i (f : M), T' i (algebraMap O ℂ ∘ f.1) = algebraMap O ℂ ∘ (T i f).1) →
  (∀ f ∈ M, algebraMap O ℂ ∘ f ∈ Submodule.span ℂ {v | v ∈ V ∧ ∃ t ∈ Sys, ∀ i, T' i v = t i • v}) →
  (∀ i i', T i * T i' = T i' * T i) ∧
  (∀ φ : Algebra.adjoin O (Set.range T) →ₐ[O] ℂ, ∃ t ∈ Sys,
    ∀ i, φ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = t i) ∧
  ∀ (v : X → ℂ) (t : I → ℂ), v ≠ 0 → v ∈ Submodule.span ℂ {u | ∃ f ∈ M, u = algebraMap O ℂ ∘ f} →
    (∀ i, T' i v = t i • v) → ∃ φ : Algebra.adjoin O (Set.range T) →ₐ[O] ℂ,
      ∀ i, φ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = t i

def ExistsHighestWeightRep : Prop := ∀ (n : ℕ) (a : Fin n → ℤ), Antitone a → ∃ d ξ, IsHighestWeightRep (d := d) a ξ

def PadicEmbeddingsAndAuxiliaryPrimes : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  (∀ (l : ℕ) [Fact l.Prime], ∃ (pl : (E →+* Ql l) → Pl E) (ext : ∀ τ, Ew E (pl τ) →+* Ql l),
    (∀ τ, Continuous (ext τ)) ∧ (∀ τ x, ext τ (algebraMap E _ x) = τ x) ∧
    (∀ τ x, Valued.v x ≤ 1 ↔ ‖ext τ x‖ ≤ 1) ∧ ∀ w : Pl E, (l : 𝓞 E) ∈ w.asIdeal ↔ ∃ τ, pl τ = w) ∧
  (∀ (l : ℕ) [Fact l.Prime], HasSplitImaginaryQuadratic E l → ∀ w : Pl E, (l : 𝓞 E) ∈ w.asIdeal → conjPlace E w ≠ w) ∧
  ∀ (d : ℕ) (δ : E) (N : ℕ), 0 < d → δ ^ 2 = -(d : E) → ∃ (l : ℕ) (_ : Fact l.Prime), N < l ∧ HasSplitImaginaryQuadratic E l

def TPl : Prop := ∀ (F E₀ : Fld) [NumberField ↥(F ⊔ E₀)] [IsCMField ↥(F ⊔ E₀)], TR F → ImaginaryQuadratic E₀ →
  (∀ P : Ideal Zb, P.IsMaximal → ∃ w : Pl ↥(F ⊔ E₀), P.under _ = w.asIdeal) ∧
  ∀ (P : Ideal Zb) (w : Pl ↥(F ⊔ E₀)), P.IsMaximal → P.under _ = w.asIdeal →
    (conjPlace _ w ≠ w ↔ SplitAt P F E₀) ∧ (Ine P ≤ Gal (F ⊔ E₀) → IsUnramifiedOverRat w) ∧
    (∀ N : ℕ, (N : Zb) ∈ P ↔ (N : 𝓞 ↥(F ⊔ E₀)) ∈ w.asIdeal) ∧
    (∀ (P' : Ideal Zb) (w' : Pl ↥(F ⊔ E₀)), P'.IsMaximal → P'.under _ = w'.asIdeal →
      (Same F P P' ↔ w' = w ∨ w' = conjPlace _ w)) ∧
    (∀ φ, IsFrob F P φ → φ ∈ Gal E₀ → Ine P ⊓ Gal F ≤ Gal E₀ →
      IsFrob (F ⊔ E₀) P φ ∧ SplitAt P F E₀) ∧
    (SplitAt P F E₀ → Ideal.absNorm w.asIdeal = GaloisComparison.qq F P) ∧
    ∀ q : ℕ, q.Prime → (q : Zb) ∈ P → CharactersWithLocalConditions.Dec P ≤ Gal (F ⊔ E₀) → Ideal.absNorm w.asIdeal = q

def IsFirstHeckeDiagonal {k : Type} [Field k] {n : ℕ} (ϖ : k) (g : GL (Fin n) k) : Prop :=
  g.val = Matrix.diagonal fun i => if i.val = 0 then ϖ else 1
def IsReps {H : Type} [Group H] (K : Subgroup H) (g : H) (J : Finset H) : Prop :=
  (∀ j ∈ J, ∃ u ∈ K, ∃ v ∈ K, j = u * g * v) ∧ ∀ u ∈ K, ∀ v ∈ K, ∃! j, j ∈ J ∧ j⁻¹ * (u * g * v) ∈ K

def FirstHeckeOperatorFrobeniusTrace : Prop := ∀ (x : Pt) (n : ℕ) (σ : Rp (AutomorphicComparison.GLv (Fin n) x.v)) (ϖ : x.K) g J, 0 < n → σ.Good →
  σ.Sph → x.Unif ϖ → IsFirstHeckeDiagonal ϖ g → IsReps (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) g J →
  ∀ y : σ.Y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), σ.π k y = y) →
    ∑ j ∈ J, σ.π j y = (SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.rec' x _ (σ.tw ((1 - (n : ℂ)) / 2)))).sum • y

def Spread {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) : Prop :=
  ∃ (p : Ew E w) (ψ : AddChar (Ew E w) ℂ) (β : Fin n → Ew E w), TensorProductLifting.W.Setup p ψ β ∧
    ∃ y ≠ 0, ∀ g, TensorProductLifting.W.Near ‖p‖ g → σ.π g y = TensorProductLifting.W.chi ψ β g • y
def ConstituentsNotUnramifiedTwists : Prop := (∀ (x : Pt) (n : ℕ) (σ : Rp (AutomorphicComparison.GLv (Fin n) x.v)), σ.Good → Spread σ →
    ((SymmetricPowerDeduction.Loc.sup (AutomorphicRepresentationsGL.rec' x _ σ)).map Prod.fst).Nodup) ∧
  ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (n l : ℕ) (p : Ew E w), l.Prime →
    (l : 𝓞 E) ∈ w.asIdeal → n ≤ Ideal.absNorm w.asIdeal → p ≠ 0 → ‖p‖ < 1 →
    ∃ (ψ : AddChar (Ew E w) ℂ) (β : Fin n → Ew E w), TensorProductLifting.W.Setup p ψ β ∧ ∀ y, ∃ N : ℕ, ψ y ^ l ^ N = 1

def HasInertialType (x : Pt) (n : ℕ) (φ : WeilDeligneTheory.Par x) (q : ℕ) (θ : G → ℂˣ) : Prop := (∀ a ∈ φ, a.1.2 = 0) ∧
  ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, WeilDeligneTheory.chP x φ g = ∑ j : Fin n, ((θ g ^ q ^ j.val : ℂˣ) : ℂ)

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
attribute [instance] LocDiv.fld LocDiv.fin
noncomputable def tameCharacterExtendedByZero {w : Pl E} (L : LocDiv n B w) (ϖ : (Ew E w)ˣ) {R : Type} [CommRing R] (η : L.κ →* R)
    (x : LocalAlgebraAt B w) : R :=
  if h : ∃ p : ℤ × L.O, L.red p.2 ≠ 0 ∧ x = ((ϖ ^ p.1 : (Ew E w)ˣ) : Ew E w) • (p.2 : LocalAlgebraAt B w)
    then η (L.red h.choose.2) else 0
noncomputable def inducedTameCharacterMatrix {w : Pl E} (L : LocDiv n B w) (ϖ : (Ew E w)ˣ) {R : Type} [CommRing R] (η : L.κ →* R)
    (g : (LocalAlgebraAt B w)ˣ) : Mat n R :=
  Matrix.of fun i j => tameCharacterExtendedByZero L ϖ η (((L.P ^ i.val)⁻¹ * g * L.P ^ j.val : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w)

def HeckeOperatorIndex₃ {C : AdConj E} {S : Finset (Pl E)} (F : Frame n B C S) : Type :=
  {p : Σ w : Pl E, Spl B n w × Ew E w // p.1 ∉ S ∧ conjPlace E p.1 ≠ p.1 ∧
    (F.O p.1 : Set (LocalAlgebraAt B p.1)) = ordOf B p.2.1 ∧ Valued.v p.2.2 = WithZero.exp (-1 : ℤ)}
structure Hk {C : AdConj E} {S : Finset (Pl E)} (F : Frame n B C S) where
  g : HeckeOperatorIndex₃ F → FiniteAdelicUnitaryGroup₄ B C
  J : HeckeOperatorIndex₃ F → Finset (FiniteAdelicUnitaryGroup₄ B C)
  mem : ∀ i, g i ∈ LocalUnitarySubgroup₂ B C i.1.1
  eq : ∀ i, IsFirstHeckeDiagonal i.1.2.2 (splitPlaceProjection C i.1.2.1 (g i))
  reps : ∀ i, IsReps (F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1) (g i) (J i)
  repsL : ∀ i, IsReps (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n)) (splitPlaceProjection C i.1.2.1 (g i)) ((J i).image (splitPlaceProjection C i.1.2.1))
  inj : ∀ i : HeckeOperatorIndex₃ F, Set.InjOn (splitPlaceProjection C i.1.2.1) (LocalUnitarySubgroup₂ B C i.1.1)
  KL : ∀ i : HeckeOperatorIndex₃ F, ∀ x ∈ LocalUnitarySubgroup₂ B C i.1.1, x ∈ F.K ↔ splitPlaceProjection C i.1.2.1 x ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n)
  inv : ∀ i, ∃ i', i'.1.1 = conjPlace E i.1.1 ∧ g i' = (g i)⁻¹
end

section
variable (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
def IsInducedByConjugation (C : AdConj E) (w : Pl E) (e : Ew E w ≃+* Ew E (conjPlace E w)) : Prop :=
  (∀ x, Valued.v (e x) = Valued.v x) ∧ ∀ x : Ad E, C.c x (conjPlace E w) = e (x w)
def TSplAt : Prop := ∀ (C : AdConj E) (w : Pl E), ∃ e, IsInducedByConjugation E C w e ∧ ∀ ψ : Spl B n w,
  ∃ ψ' : Spl B n (conjPlace E w), ∀ x, ψ' (pr B _ (dag B (adc C) x)) = ((ψ (pr B w x)).map e)ᵀ
def HeckeDataAndReducedNormAt : Prop := ∀ (C : AdConj E) (S : Finset (Pl E)) (F : Frame n B C S), 2 ≤ n → Datum B n C S →
  ReducedNormProperties n E B → FrameFacts F → TSplAt n E B → (∀ w ∈ S, Nonempty (LocDiv n B w)) →
  (∀ w, conjPlace E w = w → HypFacts n B C w) → Nonempty (Hk F) ∧
  (∀ y : Ad E, y * C.c y = 1 → (∃ g : FiniteAdelicUnitaryGroup₄ B C, reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y) ∧
    ((∀ w, Valued.v (y w) = 1) → ∃ g ∈ F.K, reducedNorm₂ n (Ad E) (g.1 : Ad E ⊗[E] B) = y)) ∧
  ∀ w ∉ S, conjPlace E w ≠ w → ¬ IsCompact {s : FiniteAdelicUnitaryGroup₄ B C | s ∈ LocalUnitarySubgroup₂ B C w ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1}
def TIndAt : Prop := ∀ (w : Pl E) (L : LocDiv n B w) (ϖ : (Ew E w)ˣ) (R : Type) [CommRing R] (η : L.κ →* R),
  n.Prime → ReducedNormProperties n E B → Valued.v (ϖ : Ew E w) = WithZero.exp (-1 : ℤ) →
  (∃ ρ : (LocalAlgebraAt B w)ˣ →* Mat n R, ∀ g, ρ g = inducedTameCharacterMatrix L ϖ η g) ∧ IsOpen {g | inducedTameCharacterMatrix L ϖ η g = 1} ∧
  (∀ (g : (LocalAlgebraAt B w)ˣ) (x : L.O), (g : LocalAlgebraAt B w) = x → L.red x ≠ 0 → inducedTameCharacterMatrix L ϖ η g =
    Matrix.diagonal fun j : Fin n => η (L.red x ^ Ideal.absNorm w.asIdeal ^ ((n - 1) * L.s * j.val))) ∧
  ∀ (K : Type) [Field K] (f : R →+* K) (ρ : (LocalAlgebraAt B w)ˣ →* Mat n K), (∀ g, ρ g = (inducedTameCharacterMatrix L ϖ η g).map f) →
    (∃ u ≠ 0, f (η (u ^ Ideal.absNorm w.asIdeal)) ≠ f (η u)) → WeilDeligneTheory.Irred ρ
end
def SplitPlaceProperties : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B],
  TSplAt n E B
def THk : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B],
  HeckeDataAndReducedNormAt n E B
def InducedRepresentationProperties : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B],
  TIndAt n E B

def JacquetLanglandsInertialType : Prop := ∀ (n : ℕ) (k : Fld) [NumberField k] [IsCMField k]
  (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B]
  (w : Pl k) P hP ho (L : LocDiv n B w) (ϖ : (Ew k w)ˣ) (t q : ℕ) (θ : G → ℂˣ), n.Prime → n ≠ 2 →
  Algebra.IsCentral k B → Module.finrank k B = n ^ 2 → ReducedNormProperties n k B →
  (∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) → Valued.v (ϖ : Ew k w) = WithZero.exp (-1 : ℤ) → t.Prime → q.Prime →
  (q : Zb) ∈ P → CharactersWithLocalConditions.Dec P ≤ Gal k → Ideal.absNorm w.asIdeal = q → orderOf (q : ZMod t) = n → Tame P t θ →
  ∃ η : L.κ →* ℂ, (∀ u ≠ 0, η u ^ t = 1) ∧ (∃ u ≠ 0, η (u ^ q) ≠ η u) ∧
    ∃ σ' : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ (fun g => (inducedTameCharacterMatrix L ϖ η g).trace) σ' ∧
      (∃ a s, AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ σ' = {((a, 0), s)}) ∧
      ∀ σ : Rp (AutomorphicComparison.GLv (Fin n) w), σ.Good → (IsUnramifiedTwist σ σ' ↔ HasInertialType (pt w P hP ho) n (AutomorphicRepresentationsGL.rec' (pt w P hP ho) _ σ) q θ)

def TSt : Prop := ∀ (n : ℕ) (k : Fld) [NumberField k] (w : Pl k) (D : Type) [Ring D]
  [Algebra (Ew k w) D] [FiniteDimensional (Ew k w) D], 0 < n → (∀ x : D, x ≠ 0 → IsUnit x) →
  Algebra.IsCentral (Ew k w) D → Module.finrank (Ew k w) D = n ^ 2 →
  ∃ σ' : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ (D := D) (fun _ => 1) σ' ∧
    ∀ σ : Rp (AutomorphicComparison.GLv (Fin n) w), σ.Good → (IsUnramifiedTwist σ σ' ↔ AutomorphicRepresentationsGL.IsSt σ)

def IsStar {E : Type} [Field E] [NumberField E] {w u : Pl E} {n : ℕ} (e : Ew E w ≃+* Ew E u)
    (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) (σ' : Rp (AutomorphicComparison.GLv (Fin n) u)) : Prop :=
  ∃ f : σ.Y ≃ₗ[ℂ] σ'.Y, ∀ g y,
    f (σ.π g y) = σ'.π (SymplecticTransfer.starGL (Matrix.GeneralLinearGroup.map e.toRingHom g)) (f y)
def JacquetLanglandsAtConjugatePlace : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E)) (F : Frame n B C S) (w : Pl E) e (θ : (LocalAlgebraAt B w)ˣ → ℂ)
  (θ' : (LocalAlgebraAt B (conjPlace E w))ˣ → ℂ), 0 < n → ReducedNormProperties n E B → FrameFacts F → conjPlace E w ≠ w → IsInducedByConjugation E C w e →
  (∀ g : FiniteAdelicUnitaryGroup₄ B C, θ' (prG C _ g) = θ (prG C w g)) →
  (∀ σ : Rp (AutomorphicComparison.GLv (Fin n) w), ∃ σ', IsStar e σ σ') ∧
  (∀ (σ : Rp (AutomorphicComparison.GLv (Fin n) w)) σ', IsStar e σ σ' → IsJacquetLanglandsTransfer₂ θ σ → IsJacquetLanglandsTransfer₂ θ' σ') ∧
  ∀ (σ σ₁ : Rp (AutomorphicComparison.GLv (Fin n) w)) σ' σ₁', IsStar e σ σ' → IsStar e σ₁ σ₁' → IsUnramifiedTwist σ σ₁ → IsUnramifiedTwist σ' σ₁'

end DefiniteUnitaryGroup
end
section

namespace DefiniteUnitaryGroup
structure DefiniteUnitaryStatements : Prop where
  reducedNorm₂ : ReducedNormStatement
  div : LocalDivisionAlgebraProperties
  hyp : HyperspecialSubgroupProperties
  frame : TFrame
  facts : TFacts
  fin : ClassSetAndStabilisersFinite
  eig : IntegralHeckeEigensystems
  hw : ExistsHighestWeightRep
  emb : PadicEmbeddingsAndAuxiliaryPrimes
  pl : TPl
  sat : FirstHeckeOperatorFrobeniusTrace
  w1 : ConstituentsNotUnramifiedTwists
  spl : SplitPlaceProperties
  hk : THk
  ind : InducedRepresentationProperties
  auxiliary_statement_holds₂ : JacquetLanglandsAtConjugatePlace

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions

namespace DefiniteUnitaryGroup

structure Cyc (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E))
    (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] (σ : L ≃ₐ[E] L) (cL : L ≃+* L) (a : E) :
    Prop where
  gal : IsGalois E L
  dim : Module.finrank E L = n
  gen : ∀ τ : L ≃ₐ[E] L, τ ∈ Subgroup.zpowers σ
  conj : ∀ (φ : L →+* ℂ) x, φ (cL x) = star (φ x)
  norm1 : a * star a = 1
  out : ∀ w ∉ S, ∃ y : Ew E w ⊗[E] L, Algebra.norm (Ew E w) y = algebraMap E _ a
  fld : ∀ w ∈ S, IsField (Ew E w ⊗[E] L)
  inn : ∀ w ∈ S, ∀ y : Ew E w ⊗[E] L, Algebra.norm (Ew E w) y ≠ algebraMap E _ a

def CyclicAlgebraWithInvolution : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E] (C : AdConj E)
  (S : Finset (Pl E)) (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] (σ : L ≃ₐ[E] L)
  (cL : L ≃+* L) (a : E), n.Prime → n ≠ 2 → S.Nonempty → (∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S) →
  (∀ w : Pl E, conjPlace E w = w → IsUnramifiedOverRat w) → Cyc n E S L σ cL a →
  ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra E B) (_ : StarRing B) (_ : StarModule E B), Datum B n C S

def CyclicExtensionChoice : Prop := ∀ (n : ℕ) (F E₀ : Fld) [NumberField ↥(F ⊔ E₀)] [IsCMField ↥(F ⊔ E₀)]
  (S : Finset (Pl ↥(F ⊔ E₀))), TR F → ImaginaryQuadratic E₀ → n.Prime → n ≠ 2 → S.Nonempty →
  (∀ w ∈ S, conjPlace _ w ≠ w ∧ conjPlace _ w ∈ S) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ↥(F ⊔ E₀) L) (_ : FiniteDimensional ↥(F ⊔ E₀) L)
    (σ : L ≃ₐ[↥(F ⊔ E₀)] L) (cL : L ≃+* L) (a : ↥(F ⊔ E₀)), Cyc n _ S L σ cL a

end DefiniteUnitaryGroup
end
section

open scoped Classical TensorProduct

namespace DefiniteUnitaryGroup

theorem flat_rel {O N Y A : Type} [CommRing O] [Algebra O ℂ] [FaithfulSMul O ℂ] [AddCommMonoid N]
    [Module O N] (j : N →ₗ[O] (Y → O)) (hj : Function.Injective j) (φ : N →ₗ[O] ℂ) (s : Finset A)
    (c : A → ℂ) (n : A → N) (h : ∀ y, ∑ a ∈ s, c a * algebraMap O ℂ (j (n a) y) = 0) :
    ∑ a ∈ s, c a * φ (n a) = 0 := by
  have inj := FaithfulSMul.algebraMap_injective O ℂ
  have : IsDomain O := inj.isDomain _
  let K := FractionRing O
  let _ : Algebra K ℂ := FractionRing.liftAlgebra O ℂ
  have : IsScalarTower O K ℂ := FractionRing.isScalarTower_liftAlgebra O ℂ
  let b := Module.Basis.ofVectorSpace K ℂ
  have key : ∀ β, ∑ a ∈ s, algebraMap K ℂ (b.repr (c a) β) * φ (n a) = 0 := fun β => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O) s
      fun a => b.repr (c a) β
    choose! o ho using hd
    have h1 : ∑ a ∈ s, o a • n a = 0 := by
      refine hj ?_
      ext y
      apply IsFractionRing.injective O K
      have := congrArg (fun z => (d : O) • b.repr z β) (h y)
      simp only [map_sum, Finsupp.finsetSum_apply, Finset.smul_sum, map_zero, Finsupp.zero_apply,
        smul_zero] at this
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_zero,
        Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [ho a ha, mul_comm (c a), IsScalarTower.algebraMap_apply O K ℂ, ← Algebra.smul_def, map_smul,
        Finsupp.smul_apply, smul_eq_mul, mul_comm _ (b.repr (c a) β), smul_mul_assoc]
    have h2 := congrArg φ h1
    have d0 : algebraMap O ℂ d ≠ 0 := fun e => nonZeroDivisors.ne_zero d.2 (inj (by simpa using e))
    refine mul_left_cancel₀ d0 ?_
    rw [Finset.mul_sum, mul_zero, ← map_zero φ, ← h1, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply O K ℂ (o a), ho a ha,
      Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_assoc]
  let T := s.biUnion fun a => (b.repr (c a)).support
  have e : ∀ a ∈ s, c a = ∑ β ∈ T, algebraMap K ℂ (b.repr (c a) β) * b β := fun a ha => by
    conv_lhs => rw [← b.linearCombination_repr (c a), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a => (b.repr (c a)).support) ha)
        _ (by simp)]
    simp [Algebra.smul_def, T]
  rw [Finset.sum_congr rfl fun a ha => by rw [e a ha, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun β _ => ?_
  have := congrArg (· * b β) (key β)
  simp only [Finset.sum_mul, zero_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem tEig : IntegralHeckeEigensystems := by
  intro O _ _ _ X I M T T' V Sys hV hT hM
  have inj := FaithfulSMul.algebraMap_injective O ℂ
  have sinj : ∀ f g : M, algebraMap O ℂ ∘ f.1 = algebraMap O ℂ ∘ g.1 → f = g := fun f g h =>
    Subtype.ext (funext fun x => inj (congrFun h x))
  set 𝕋 := Algebra.adjoin O (Set.range T)
  refine ⟨fun i i' => LinearMap.ext fun f => sinj _ _ ?_, fun φ => ?_, fun v t v0 hv ht => ?_⟩
  · have : ∀ u ∈ Submodule.span ℂ {v | v ∈ V ∧ ∃ t ∈ Sys, ∀ i, T' i v = t i • v},
        T' i (T' i' u) = T' i' (T' i u) := fun u hu => by
      induction hu using Submodule.span_induction with
      | mem v h => obtain ⟨-, t, -, h⟩ := h; simp [h, smul_comm (t i)]
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
    simp only [Module.End.mul_apply, ← hT, this _ (hM f f.2)]
  · by_contra! hc
    choose ix hix using hc
    set S := {v | v ∈ V ∧ ∃ t ∈ Sys, ∀ i, T' i v = t i • v}
    have fg : (Submodule.span ℂ S).FG := (Submodule.fg_iff_finiteDimensional _).2
      (Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.2 fun v h => h.1))
    obtain ⟨F, hF, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 fg
    have hF' : ∀ v ∈ F, ∃ t ∈ Sys, ∀ i, T' i v = t i • v := fun v h => (hF h).2
    choose! tv h1 h2 using hF'
    have ind : ∀ L : List (I × ℂ), ∃ (A : Type) (s : Finset A) (c : A → ℂ) (n : A → 𝕋),
        (∀ f : M, (L.map fun p => T' p.1 - p.2 • 1).prod (algebraMap O ℂ ∘ f.1) =
          ∑ a ∈ s, c a • (algebraMap O ℂ ∘ ((n a).1 f).1)) ∧
        (L.map fun p => φ ⟨T p.1, Algebra.subset_adjoin ⟨_, rfl⟩⟩ - p.2).prod =
          ∑ a ∈ s, c a * φ (n a) := fun L => by
      induction L with
      | nil => exact ⟨Unit, Finset.univ, fun _ => 1, fun _ => 1, fun f => by simp, by simp⟩
      | cons p L ih =>
        obtain ⟨A, s, c, n, e1, e2⟩ := ih
        refine ⟨A ⊕ A, s.disjSum s, Sum.elim c fun a => -(p.2 * c a),
          Sum.elim (fun a => ⟨T p.1, Algebra.subset_adjoin ⟨_, rfl⟩⟩ * n a) n, fun f => ?_, ?_⟩
        · rw [List.map_cons, List.prod_cons, Module.End.mul_apply, e1]
          simp [hT, Finset.smul_sum, smul_smul, sub_eq_add_neg, Finset.sum_add_distrib, mul_comm]
        · simp only [List.map_cons, List.prod_cons, e2, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
            map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
    obtain ⟨A, s, c, n, e1, e2⟩ := ind (F.attach.toList.map fun v : F =>
      (ix (tv v) (h1 v v.2), tv v (ix (tv v) (h1 v v.2))))
    have eig : ∀ v ∈ F, ∀ L : List (I × ℂ), (L.map fun p => T' p.1 - p.2 • 1).prod v =
        (L.map fun p => tv v p.1 - p.2).prod • v := fun v hv L => by
      induction L with
      | nil => simp
      | cons p L ih => simp [ih, h2 v hv, smul_smul, sub_smul, mul_comm, sub_mul]
    have z : ∀ u ∈ Submodule.span ℂ (F : Set (X → ℂ)), ((F.attach.toList.map fun v : F =>
        (ix (tv v) (h1 v v.2), tv v (ix (tv v) (h1 v v.2)))).map fun p => T' p.1 - p.2 • 1).prod u = 0 := fun u hu => by
      refine (Submodule.span_le (p := LinearMap.ker _)).2 (fun v hv => ?_) hu
      rw [SetLike.mem_coe, LinearMap.mem_ker, eig v hv, List.prod_eq_zero, zero_smul]
      simp only [List.map_map, List.mem_map, Finset.mem_toList]
      exact ⟨⟨v, hv⟩, Finset.mem_attach _ _, sub_self _⟩
    let j : 𝕋 →ₗ[O] (M × X → O) :=
      { toFun := fun n p => (n.1 p.1).1 p.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have := flat_rel (O := O) j (fun a b h => Subtype.ext (LinearMap.ext fun f => Subtype.ext
      (funext fun x => congrFun h (f, x)))) φ.toLinearMap s c n fun y => by
        have := congrFun ((e1 y.1).symm.trans (z _ (hs ▸ hM _ y.1.2))) y.2
        simpa [Finset.sum_apply, j] using this
    refine List.prod_ne_zero ?_ (e2.trans this)
    simp only [List.map_map, List.mem_map, Finset.mem_toList]
    rintro ⟨v, -, e⟩
    exact hix _ (h1 v v.2) (sub_eq_zero.1 e)
  · let R : Module.End O M → ℂ → Prop := fun n z => ∃ L : Module.End ℂ (X → ℂ),
      (∀ f : M, L (algebraMap O ℂ ∘ f.1) = algebraMap O ℂ ∘ (n f).1) ∧ L v = z • v
    have u : ∀ n z z', R n z → R n z' → z = z' := by
      rintro n z z' ⟨L, a, b⟩ ⟨L', a', b'⟩
      have : L v = L' v := LinearMap.eqOn_span (by rintro _ ⟨f, hf, rfl⟩; rw [a ⟨f, hf⟩, a' ⟨f, hf⟩]) hv
      exact smul_left_injective ℂ v0 (b.symm.trans (this.trans b'))
    have r1 : ∀ i, R (T i) (t i) := fun i => ⟨T' i, hT i, ht i⟩
    have r2 : ∀ o, R (algebraMap O _ o) (algebraMap O ℂ o) := fun o =>
      ⟨algebraMap O ℂ o • 1, fun f => by ext x; simp [Module.algebraMap_end_apply, Algebra.smul_def], rfl⟩
    have r3 : ∀ n n' z z', R n z → R n' z' → R (n + n') (z + z') := by
      rintro n n' z z' ⟨L, a, b⟩ ⟨L', a', b'⟩
      exact ⟨L + L', fun f => by ext x; simp [a, a'], by simp [b, b', add_smul]⟩
    have r4 : ∀ n n' z z', R n z → R n' z' → R (n * n') (z * z') := by
      rintro n n' z z' ⟨L, a, b⟩ ⟨L', a', b'⟩
      exact ⟨L * L', fun f => by simp [a, a'], by simp [b, b', smul_smul, mul_comm]⟩
    have ex : ∀ n : 𝕋, ∃ z, R n z := fun ⟨n, hn⟩ => by
      induction hn using Algebra.adjoin_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨_, r1 i⟩
      | algebraMap o => exact ⟨_, r2 o⟩
      | add _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, r3 _ _ _ _ a b⟩
      | mul _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, r4 _ _ _ _ a b⟩
    choose φ hφ using ex
    refine ⟨{ toFun := φ
              map_one' := u _ _ _ (hφ 1) (by simpa using r2 1)
              map_mul' := fun a b => u _ _ _ (hφ _) (r4 _ _ _ _ (hφ a) (hφ b))
              map_zero' := u _ _ _ (hφ 0) (by simpa using r2 0)
              map_add' := fun a b => u _ _ _ (hφ _) (r3 _ _ _ _ (hφ a) (hφ b))
              commutes' := fun o => u _ _ _ (hφ _) (r2 o) }, fun i => u _ _ _ (hφ _) (r1 i)⟩

end DefiniteUnitaryGroup
end
section

open scoped NumberField Classical
open IsDedekindDomain NumberField Matrix SymplecticTransfer

namespace DefiniteUnitaryGroup

def IsIndexedDoubleCosetReps {H ι : Type} [Group H] (K : Subgroup H) (g : H) (I : Finset ι) (b : ι → H) : Prop :=
  (∀ i ∈ I, ∃ u ∈ K, (b i)⁻¹ * (u * g) ∈ K) ∧ ∀ u ∈ K, ∃! i, i ∈ I ∧ (b i)⁻¹ * (u * g) ∈ K

section
variable {H ι ι' V : Type} [Group H] {K : Subgroup H} {g : H} [AddCommMonoid V]
theorem IsIndexedDoubleCosetReps.sum_indexedDoubleCosetReps_eq_sum_image {I : Finset ι} {b : ι → H} (h : IsIndexedDoubleCosetReps K g I b) (f : H → V)
    (hf : ∀ x, ∀ k ∈ K, f (x * k) = f x) :
    ∑ i ∈ I, f (b i) = ∑ c ∈ I.image fun i => (b i : H ⧸ K), f c.out := by
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K (b i)
    rw [e, hf _ _ k.2]
  · intro i hi j hj e
    obtain ⟨u, hu, h1⟩ := h.1 i hi
    refine (h.2 u hu).unique ⟨hi, h1⟩ ⟨hj, ?_⟩
    exact QuotientGroup.eq.1 (Eq.trans (Eq.symm e) (QuotientGroup.eq.2 h1))
theorem IsIndexedDoubleCosetReps.sub {I : Finset ι} {b : ι → H} (h : IsIndexedDoubleCosetReps K g I b) {I' : Finset ι'} {b' : ι' → H}
    (h' : IsIndexedDoubleCosetReps K g I' b') : (I.image fun i => (b i : H ⧸ K)) ⊆ I'.image fun i => (b' i : H ⧸ K) := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨u, hu, h1⟩ := h.1 i hi
  obtain ⟨j, ⟨hj, h2⟩, -⟩ := h'.2 u hu
  exact Finset.mem_image.2 ⟨j, hj, (QuotientGroup.eq.2 h2).trans (QuotientGroup.eq.2 h1).symm⟩
theorem IsIndexedDoubleCosetReps.sum {I : Finset ι} {b : ι → H} (h : IsIndexedDoubleCosetReps K g I b) {I' : Finset ι'} {b' : ι' → H}
    (h' : IsIndexedDoubleCosetReps K g I' b') (f : H → V) (hf : ∀ x, ∀ k ∈ K, f (x * k) = f x) :
    ∑ i ∈ I, f (b i) = ∑ i ∈ I', f (b' i) := by
  rw [h.sum_indexedDoubleCosetReps_eq_sum_image f hf, h'.sum_indexedDoubleCosetReps_eq_sum_image f hf, (h.sub h').antisymm (h'.sub h)]
theorem IsReps.isIndexedDoubleCosetReps_mul_left {J : Finset H} (h : IsReps K g J) {k : H} (hk : k ∈ K) :
    IsIndexedDoubleCosetReps K g J fun j => k * j := by
  refine ⟨fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := h.1 j hj
    refine ⟨k * u, mul_mem hk hu, ?_⟩
    convert inv_mem hv using 1; group
  · have := h.2 (k⁻¹ * u) (mul_mem (inv_mem hk) hu) 1 (one_mem _)
    simpa only [mul_one, _root_.mul_inv_rev, mul_assoc] using this
end

variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem sat_res (v : AdelicSymplecticBasics.Pl F) : ∃ R : Finset (AdelicSymplecticBasics.Fv F v), (R.card : ℝ) = qv v ∧ (∀ a ∈ R, ‖a‖ ≤ 1) ∧
    (∀ x, ‖x‖ ≤ 1 → ∃ a ∈ R, ‖a - x‖ ≤ (qv v)⁻¹) ∧ ∀ a ∈ R, ∀ b ∈ R, ‖a - b‖ ≤ (qv v)⁻¹ → a = b := by
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
  choose s hs using IsLocalRing.residue_surjective (R := v.adicCompletionIntegers F)
  have key : ∀ a b : v.adicCompletionIntegers F, ‖(a : AdelicSymplecticBasics.Fv F v) - b‖ ≤ (qv v)⁻¹ ↔
      IsLocalRing.residue _ a = IsLocalRing.residue _ b := fun a b => by
    rw [← norm_lt_one_iff, Valued.toNormedField.norm_lt_one_iff, ← sub_eq_zero, ← map_sub, AutomorphyLiftingStatement.nonunit_iff]
    rfl
  refine ⟨Finset.univ.image fun c => (s c : AdelicSymplecticBasics.Fv F v), ?_, ?_, fun x hx => ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b e => by rw [← hs a, ← hs b, Subtype.ext e]),
      Finset.card_univ, ← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res]; rfl
  · simp only [Finset.mem_image]
    rintro _ ⟨c, -, rfl⟩; exact (mem_int_iff _).1 (s c).2
  · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (key _ ⟨x, (mem_int_iff _).2 hx⟩).2 (hs _)⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨c, -, rfl⟩ _ ⟨d, -, rfl⟩ h
    rw [key, hs, hs] at h; rw [h]

theorem norm_vecMul_le_of_integral {w : Fin n → AdelicSymplecticBasics.Fv F v} {A : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv F v)} {e : ℝ} (he : 0 ≤ e)
    (hw : ∀ j, ‖w j‖ ≤ e) (hA : IsIntegralMatrix₃ v A) (k) : ‖(w ᵥ* A) k‖ ≤ e :=
  norm_sum_le_of_le_local _ _ he fun j _ => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hA j k)).trans (hw j)

theorem sat_det {k : Type} [Field k] (i : Fin n) (w : Fin n → k) : (updateRow 1 i w).det = w i := by
  rw [← cramer_transpose_apply, transpose_one, cramer_one]; rfl

theorem sat_crit {ϖ : AdelicSymplecticBasics.Fv F v} (hϖ : ‖ϖ‖ = (qv v)⁻¹) {g u M : GL (Fin n) (AdelicSymplecticBasics.Fv F v)}
    (hg : IsFirstHeckeDiagonal ϖ g) (hu : u ∈ IntegralGLSubgroup v (Fin n)) {o i : Fin n} (ho : o.val = 0) {r : Fin n → AdelicSymplecticBasics.Fv F v}
    (h1 : r i = 1) (hr : ∀ k, ‖r k‖ ≤ 1) (hM : M.val = updateRow 1 i (ϖ⁻¹ • r)) :
    M * (u * g) ∈ IntegralGLSubgroup v (Fin n) ↔ ∃ c, ‖c‖ ≤ 1 ∧ ∀ k, ‖r k - c * (u⁻¹).val o k‖ ≤ (qv v)⁻¹ := by
  have q0 := inv_pos.2 (residueCard_pos₃ v)
  have q1 : (qv v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_lt_residueCard₇ v).le
  have p0 : ϖ ≠ 0 := norm_pos_iff.1 (hϖ ▸ q0)
  obtain ⟨u1, u2⟩ := mem_integralGLSubgroup.1 hu
  have oo : ∀ j : Fin n, j.val = 0 ↔ j = o := fun j => by rw [Fin.ext_iff, ho]
  have e : ∀ a j, (M * (u * g)).val a j =
      (if a = i then ϖ⁻¹ * (r ᵥ* u.val) j else u.val a j) * if j = o then ϖ else 1 := fun a j => by
    rw [← mul_assoc, Units.val_mul, Units.val_mul, hg, mul_diagonal, hM, updateRow_mul, updateRow_apply,
      one_mul, smul_vecMul]
    simp only [oo, Pi.smul_apply, smul_eq_mul]
  have d : ‖(M * (u * g)).val.det‖ = 1 := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, norm_det_integralGLSubgroup hu, hg, hM, sat_det,
      det_diagonal]
    simp [oo, h1, p0]
  rw [mem_integralGL_iff_norm_det, and_iff_left d]
  have ru := norm_vecMul_le_of_integral zero_le_one hr u1
  refine Iff.trans (b := ∀ j ≠ o, ‖(r ᵥ* u.val) j‖ ≤ (qv v)⁻¹) ⟨fun h j hj => ?_, fun h a j => ?_⟩
    ⟨fun h => ⟨_, ru o, fun k => ?_⟩, fun ⟨c, _, h⟩ j hj => ?_⟩
  · have := h i j
    rwa [e, if_pos rfl, if_neg hj, mul_one, norm_mul, norm_inv, inv_mul_le_one₀ (hϖ ▸ q0), hϖ] at this
  · rw [e]
    split_ifs with h1 h2 h2
    · rw [mul_right_comm, inv_mul_cancel₀ p0, one_mul]; exact ru j
    · rw [mul_one, norm_mul, norm_inv, inv_mul_le_one₀ (hϖ ▸ q0), hϖ]; exact h j h2
    · rw [norm_mul]; exact mul_le_one₀ (u1 a j) (norm_nonneg _) (hϖ ▸ q1)
    · rw [mul_one]; exact u1 a j
  · convert norm_vecMul_le_of_integral (w := r ᵥ* u.val - Pi.single o ((r ᵥ* u.val) o)) q0.le (fun j => ?_) u2 k using 2
    · rw [sub_vecMul, vecMul_vecMul, Units.mul_inv, vecMul_one, single_vecMul]; rfl
    · by_cases hj : j = o
      · simp [hj, q0.le]
      · simpa [hj] using h j hj
  · convert norm_vecMul_le_of_integral q0.le h u1 j using 2
    change _ = ((r - c • (u⁻¹).val o) ᵥ* u.val) j
    have : ((u⁻¹).val o ᵥ* u.val) j = 0 :=
      (show _ = ((u⁻¹).val * u.val) o j from rfl).trans (by rw [Units.inv_mul, one_apply_ne hj.symm])
    rw [sub_vecMul, smul_vecMul, Pi.sub_apply, Pi.smul_apply, this, smul_zero, sub_zero]

theorem sat_unit {c s : AdelicSymplecticBasics.Fv F v} (hc : ‖c‖ ≤ 1) (hs : ‖s‖ ≤ 1) (h : ‖1 - c * s‖ ≤ (qv v)⁻¹) :
    ‖c‖ = 1 ∧ ‖s‖ = 1 := by
  rw [← norm_lt_one_iff] at h
  have : 1 ≤ ‖c‖ * ‖s‖ := not_lt.1 fun l => by
    have := norm_add_lt_of_lt_local h (norm_mul c s ▸ l)
    rw [sub_add_cancel, norm_one] at this; exact this.false
  constructor <;> nlinarith [norm_nonneg c, norm_nonneg s]

theorem sat_reps {ϖ : (AdelicSymplecticBasics.Fv F v)ˣ} (hϖ : ‖ϖ.val‖ = (qv v)⁻¹) {g : GL (Fin n) (AdelicSymplecticBasics.Fv F v)}
    (hg : IsFirstHeckeDiagonal ϖ.val g) (hn : 0 < n) : ∃ (I : Finset (Σ _ : Fin n, Fin n → AdelicSymplecticBasics.Fv F v))
      (M : _ → GL (Fin n) (AdelicSymplecticBasics.Fv F v)), IsIndexedDoubleCosetReps (IntegralGLSubgroup v (Fin n)) g I (fun p => (M p)⁻¹) ∧
      (∀ p ∈ I, (∀ a b, b < a → (M p).val a b = 0) ∧
        ∀ a, (M p).val a a = (Pi.mulSingle p.1 ϖ⁻¹ : Fin n → _) a) ∧
      ∀ f : Fin n → ℂ, ∑ p ∈ I, f p.1 =
        ∑ i, (qv v : ℂ) ^ (Finset.univ.filter fun a => i < a).card * f i := by
  obtain ⟨R, Rc, R1, R2, R3⟩ := sat_res v
  have q0 := inv_pos.2 (residueCard_pos₃ v)
  have ex : ∀ (c : AdelicSymplecticBasics.Fv F v) (p : Σ _ : Fin n, Fin n → AdelicSymplecticBasics.Fv F v),
      ∃ M : GL (Fin n) (AdelicSymplecticBasics.Fv F v), c ≠ 0 → p.2 p.1 = 1 → M.val = updateRow 1 p.1 (c • p.2) := fun c p => by
    by_cases h : c ≠ 0 ∧ p.2 p.1 = 1
    · exact ⟨GeneralLinearGroup.mkOfDetNeZero (updateRow 1 p.1 (c • p.2)) (by rw [sat_det]; simpa [h.2] using h.1), fun _ _ => rfl⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose M hM using ex
  let N : Fin n → Finset (Fin n → AdelicSymplecticBasics.Fv F v) := fun i =>
    Fintype.piFinset fun k => if i < k then R else {if k = i then 1 else 0}
  have hN : ∀ i r, r ∈ N i ↔ r i = 1 ∧ (∀ k < i, r k = 0) ∧ ∀ k, i < k → r k ∈ R := fun i r => by
    rw [Fintype.mem_piFinset]
    refine ⟨fun h => ⟨by simpa using h i, fun k hk => by simpa [hk.not_gt, hk.ne] using h k,
      fun k hk => by simpa [hk] using h k⟩, fun ⟨a, b, c⟩ k => ?_⟩
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h.not_gt, h.ne, b k h]
    · simp [a]
    · simp [h, c k h]
  have N1 : ∀ i, ∀ r ∈ N i, ∀ k, ‖r k‖ ≤ 1 := fun i r h k => by
    obtain ⟨a, b, c⟩ := (hN i r).1 h
    rcases lt_trichotomy k i with h | rfl | h
    · simp [b k h]
    · simp [a]
    · exact R1 _ (c k h)
  let o : Fin n := ⟨0, hn⟩
  have cr : ∀ u ∈ IntegralGLSubgroup v (Fin n), ∀ p : Σ _ : Fin n, Fin n → AdelicSymplecticBasics.Fv F v, p.2 ∈ N p.1 →
      ((M ϖ.val⁻¹ p)⁻¹⁻¹ * (u * g) ∈ IntegralGLSubgroup v (Fin n) ↔
        ∃ c, ‖c‖ ≤ 1 ∧ ∀ k, ‖p.2 k - c * (u⁻¹).val o k‖ ≤ (qv v)⁻¹) := fun u hu p hp => by
    rw [inv_inv]
    exact sat_crit hϖ hg hu rfl ((hN _ _).1 hp).1 (N1 _ _ hp) (hM _ p (by simp) ((hN _ _).1 hp).1)
  refine ⟨Finset.univ.sigma N, M ϖ.val⁻¹, ⟨fun p hp => ?_, fun u hu => ?_⟩, fun p hp => ?_, fun f => ?_⟩
  · replace hp := (Finset.mem_sigma.1 hp).2
    have e := hM 1 p one_ne_zero ((hN _ _).1 hp).1
    rw [one_smul] at e
    have hK : M 1 p ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun a b => by
      rw [e, updateRow_apply]; split_ifs; exacts [N1 _ _ hp b, IsIntegralMatrix₃.one a b], by
      rw [e, sat_det, ((hN _ _).1 hp).1, norm_one]⟩
    have hu := inv_mem (mul_mem (inv_mem (permGL_mem (Equiv.swap o p.1))) hK)
    refine ⟨_, hu, (cr _ hu p hp).2 ⟨1, by simp, fun k => ?_⟩⟩
    rw [inv_inv, permGL_inv_mul, e, Equiv.swap_apply_left, updateRow_self]
    simp [q0.le]
  · obtain ⟨u1, u2⟩ := mem_integralGLSubgroup.1 hu
    have ne : (Finset.univ.filter fun k => ¬ ‖(u⁻¹).val o k‖ ≤ (qv v)⁻¹).Nonempty := by
      by_contra h
      have := norm_vecMul_le_of_integral q0.le (w := (u⁻¹).val o) (fun k => by_contra fun c => h ⟨k, by simpa using c⟩) u1 o
      rw [show ((u⁻¹).val o ᵥ* u.val) o = ((u⁻¹).val * u.val) o o from rfl, Units.inv_mul, one_apply_eq,
        ← norm_lt_one_iff] at this
      simp at this
    have cr := cr u hu
    have s1 : ∀ k, ‖(u⁻¹).val o k‖ ≤ 1 := u2 o
    generalize (u⁻¹).val o = s at cr ne s1
    have lt : ∀ (p : Σ _ : Fin n, Fin n → AdelicSymplecticBasics.Fv F v) c, p.2 ∈ N p.1 → ‖c‖ ≤ 1 →
        (∀ k, ‖p.2 k - c * s k‖ ≤ (qv v)⁻¹) → ‖s p.1‖ = 1 ∧ ∀ k < p.1, ‖s k‖ < 1 := fun p c hp hc h => by
      have := h p.1
      rw [((hN _ _).1 hp).1] at this
      obtain ⟨a, b⟩ := sat_unit hc (s1 _) this
      refine ⟨b, fun k hk => ?_⟩
      have := h k
      rwa [((hN _ _).1 hp).2.1 k hk, zero_sub, norm_neg, norm_mul, a, one_mul, ← norm_lt_one_iff] at this
    refine existsUnique_of_exists_of_unique ?_ fun p p' ⟨h, h1⟩ ⟨h', h1'⟩ => ?_
    · obtain ⟨i, hi, mi⟩ := Finset.exists_min_image _ id ne
      have si : ‖s i‖ = 1 := (s1 i).antisymm (not_lt.1 fun l =>
        (Finset.mem_filter.1 hi).2 ((norm_lt_one_iff _).1 l))
      have s0 : s i ≠ 0 := norm_pos_iff.1 (si ▸ one_pos)
      have sc : ∀ k, ‖(s i)⁻¹ * s k‖ = ‖s k‖ := fun k => by rw [norm_mul, norm_inv, si, inv_one, one_mul]
      choose a ha ha' using fun k => R2 _ ((sc k).trans_le (s1 k))
      have m : (fun k => if i < k then a k else if k = i then 1 else 0) ∈ N i :=
        Fintype.mem_piFinset.2 fun k => by split_ifs <;> simp [ha]
      refine ⟨⟨i, _⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, m⟩, (cr ⟨i, _⟩ m).2
        ⟨(s i)⁻¹, by rw [norm_inv, si, inv_one], fun k => ?_⟩⟩
      change ‖(if i < k then a k else if k = i then 1 else 0) - _‖ ≤ _
      by_cases h : i < k
      · rw [if_pos h]; exact ha' k
      by_cases h' : k = i
      · simp [h', s0, q0.le]
      · rw [if_neg h, if_neg h', zero_sub, norm_neg, sc]
        by_contra c
        exact h (lt_of_le_of_ne (mi k (by simpa using c)) (Ne.symm h'))
    · replace h := (Finset.mem_sigma.1 h).2
      replace h' := (Finset.mem_sigma.1 h').2
      obtain ⟨c, hc, e⟩ := (cr p h).1 h1
      obtain ⟨c', hc', e'⟩ := (cr p' h').1 h1'
      obtain ⟨a, b⟩ := lt p c h hc e
      obtain ⟨a', b'⟩ := lt p' c' h' hc' e'
      obtain ⟨i, r⟩ := p
      obtain ⟨j, r'⟩ := p'
      obtain rfl : i = j := le_antisymm (not_lt.1 fun l => (b _ l).ne a') (not_lt.1 fun l => (b' _ l).ne a)
      rw [hN] at h h'
      dsimp only at *
      have cc : ‖c' - c‖ ≤ (qv v)⁻¹ := by
        have := norm_sub_le_of_le_local (e i) (e' i)
        rwa [h.1, h'.1, sub_sub_sub_cancel_left, ← sub_mul, norm_mul, a, mul_one] at this
      congr 1
      funext k
      rcases lt_trichotomy k i with l | rfl | l
      · rw [h.2.1 k l, h'.2.1 k l]
      · rw [h.1, h'.1]
      · refine R3 _ (h.2.2 k l) _ (h'.2.2 k l) ?_
        have := norm_sub_le_of_le_local (norm_sub_le_of_le_local (e k) (e' k)) ((norm_mul (c' - c) (s k)).trans_le
          ((mul_le_of_le_one_right (norm_nonneg _) (s1 k)).trans cc))
        convert this using 2; ring
  · replace hp := (hN _ _).1 (Finset.mem_sigma.1 hp).2
    rw [hM _ p (by simp) hp.1]
    refine ⟨fun a b h => ?_, fun a => ?_⟩ <;> rw [updateRow_apply] <;> split_ifs with e
    · simp [hp.2.1 b (e ▸ h)]
    · exact one_apply_ne h.ne'
    · simp [e, hp.1]
    · simp [e]
  · rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul, N, Fintype.card_piFinset, apply_ite Finset.card,
      Finset.card_singleton, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, ← Rc]
    simp

end DefiniteUnitaryGroup
end
section

open scoped Classical TensorProduct

namespace DefiniteUnitaryGroup

theorem exists_algHom_of_simultaneous_eigenvector (O : Type) [CommRing O] [Algebra O ℂ] [FaithfulSMul O ℂ] (X I M : Type) [AddCommGroup M]
    [Module O M] (J : M →ₗ[O] (X → O)) (hJ : Function.Injective J) (T : I → Module.End O M)
    (T' : I → Module.End ℂ (X → ℂ)) (V : Submodule ℂ (X → ℂ)) (Sys : Set (I → ℂ))
    (hV : FiniteDimensional ℂ V) (hT : ∀ i (f : M), T' i (algebraMap O ℂ ∘ J f) = algebraMap O ℂ ∘ J (T i f))
    (hM : ∀ f, algebraMap O ℂ ∘ J f ∈ Submodule.span ℂ {v | v ∈ V ∧ ∃ t ∈ Sys, ∀ i, T' i v = t i • v}) :
    (∀ i i', T i * T i' = T i' * T i) ∧
    (∀ φ : Algebra.adjoin O (Set.range T) →ₐ[O] ℂ, ∃ t ∈ Sys,
      ∀ i, φ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = t i) ∧
    ∀ (v : X → ℂ) (t : I → ℂ), v ≠ 0 → v ∈ Submodule.span ℂ {u | ∃ f, u = algebraMap O ℂ ∘ J f} →
      (∀ i, T' i v = t i • v) → ∃ φ : Algebra.adjoin O (Set.range T) →ₐ[O] ℂ,
        ∀ i, φ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = t i := by
  have inj := FaithfulSMul.algebraMap_injective O ℂ
  have sinj : ∀ f g : M, algebraMap O ℂ ∘ J f = algebraMap O ℂ ∘ J g → f = g := fun f g h =>
    hJ (funext fun x => inj (congrFun h x))
  set 𝕋 := Algebra.adjoin O (Set.range T)
  refine ⟨fun i i' => LinearMap.ext fun f => sinj _ _ ?_, fun φ => ?_, fun v t v0 hv ht => ?_⟩
  · have : ∀ u ∈ Submodule.span ℂ {v | v ∈ V ∧ ∃ t ∈ Sys, ∀ i, T' i v = t i • v},
        T' i (T' i' u) = T' i' (T' i u) := fun u hu => by
      induction hu using Submodule.span_induction with
      | mem v h => obtain ⟨-, t, -, h⟩ := h; simp [h, smul_comm (t i)]
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
    simp only [Module.End.mul_apply, ← hT, this _ (hM f)]
  · by_contra! hc
    choose ix hix using hc
    set S := {v | v ∈ V ∧ ∃ t ∈ Sys, ∀ i, T' i v = t i • v}
    have fg : (Submodule.span ℂ S).FG := (Submodule.fg_iff_finiteDimensional _).2
      (Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.2 fun v h => h.1))
    obtain ⟨F, hF, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 fg
    have hF' : ∀ v ∈ F, ∃ t ∈ Sys, ∀ i, T' i v = t i • v := fun v h => (hF h).2
    choose! tv h1 h2 using hF'
    have ind : ∀ L : List (I × ℂ), ∃ (A : Type) (s : Finset A) (c : A → ℂ) (n : A → 𝕋),
        (∀ f : M, (L.map fun p => T' p.1 - p.2 • 1).prod (algebraMap O ℂ ∘ J f) =
          ∑ a ∈ s, c a • (algebraMap O ℂ ∘ J ((n a).1 f))) ∧
        (L.map fun p => φ ⟨T p.1, Algebra.subset_adjoin ⟨_, rfl⟩⟩ - p.2).prod =
          ∑ a ∈ s, c a * φ (n a) := fun L => by
      induction L with
      | nil => exact ⟨Unit, Finset.univ, fun _ => 1, fun _ => 1, fun f => by simp, by simp⟩
      | cons p L ih =>
        obtain ⟨A, s, c, n, e1, e2⟩ := ih
        refine ⟨A ⊕ A, s.disjSum s, Sum.elim c fun a => -(p.2 * c a),
          Sum.elim (fun a => ⟨T p.1, Algebra.subset_adjoin ⟨_, rfl⟩⟩ * n a) n, fun f => ?_, ?_⟩
        · rw [List.map_cons, List.prod_cons, Module.End.mul_apply, e1]
          simp [hT, Finset.smul_sum, smul_smul, sub_eq_add_neg, Finset.sum_add_distrib, mul_comm]
        · simp only [List.map_cons, List.prod_cons, e2, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr,
            map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
    obtain ⟨A, s, c, n, e1, e2⟩ := ind (F.attach.toList.map fun v : F =>
      (ix (tv v) (h1 v v.2), tv v (ix (tv v) (h1 v v.2))))
    have eig : ∀ v ∈ F, ∀ L : List (I × ℂ), (L.map fun p => T' p.1 - p.2 • 1).prod v =
        (L.map fun p => tv v p.1 - p.2).prod • v := fun v hv L => by
      induction L with
      | nil => simp
      | cons p L ih => simp [ih, h2 v hv, smul_smul, sub_smul, mul_comm, sub_mul]
    have z : ∀ u ∈ Submodule.span ℂ (F : Set (X → ℂ)), ((F.attach.toList.map fun v : F =>
        (ix (tv v) (h1 v v.2), tv v (ix (tv v) (h1 v v.2)))).map fun p => T' p.1 - p.2 • 1).prod u = 0 := fun u hu => by
      refine (Submodule.span_le (p := LinearMap.ker _)).2 (fun v hv => ?_) hu
      rw [SetLike.mem_coe, LinearMap.mem_ker, eig v hv, List.prod_eq_zero, zero_smul]
      simp only [List.map_map, List.mem_map, Finset.mem_toList]
      exact ⟨⟨v, hv⟩, Finset.mem_attach _ _, sub_self _⟩
    let j : 𝕋 →ₗ[O] (M × X → O) :=
      { toFun := fun n p => J (n.1 p.1) p.2
        map_add' := fun _ _ => by ext; simp
        map_smul' := fun _ _ => by ext; simp }
    have := flat_rel (O := O) j (fun a b h => Subtype.ext (LinearMap.ext fun f => hJ
      (funext fun x => congrFun h (f, x)))) φ.toLinearMap s c n fun y => by
        have := congrFun ((e1 y.1).symm.trans (z _ (hs ▸ hM y.1))) y.2
        simpa [Finset.sum_apply, j] using this
    refine List.prod_ne_zero ?_ (e2.trans this)
    simp only [List.map_map, List.mem_map, Finset.mem_toList]
    rintro ⟨v, -, e⟩
    exact hix _ (h1 v v.2) (sub_eq_zero.1 e)
  · let R : Module.End O M → ℂ → Prop := fun n z => ∃ L : Module.End ℂ (X → ℂ),
      (∀ f : M, L (algebraMap O ℂ ∘ J f) = algebraMap O ℂ ∘ J (n f)) ∧ L v = z • v
    have u : ∀ n z z', R n z → R n z' → z = z' := by
      rintro n z z' ⟨L, a, b⟩ ⟨L', a', b'⟩
      have : L v = L' v := LinearMap.eqOn_span (by rintro _ ⟨f, rfl⟩; rw [a f, a' f]) hv
      exact smul_left_injective ℂ v0 (b.symm.trans (this.trans b'))
    have r1 : ∀ i, R (T i) (t i) := fun i => ⟨T' i, hT i, ht i⟩
    have r2 : ∀ o, R (algebraMap O _ o) (algebraMap O ℂ o) := fun o =>
      ⟨algebraMap O ℂ o • 1, fun f => by ext x; simp [Module.algebraMap_end_apply, Algebra.smul_def], rfl⟩
    have r3 : ∀ n n' z z', R n z → R n' z' → R (n + n') (z + z') := by
      rintro n n' z z' ⟨L, a, b⟩ ⟨L', a', b'⟩
      exact ⟨L + L', fun f => by ext x; simp [a, a'], by simp [b, b', add_smul]⟩
    have r4 : ∀ n n' z z', R n z → R n' z' → R (n * n') (z * z') := by
      rintro n n' z z' ⟨L, a, b⟩ ⟨L', a', b'⟩
      exact ⟨L * L', fun f => by simp [a, a'], by simp [b, b', smul_smul, mul_comm]⟩
    have ex : ∀ n : 𝕋, ∃ z, R n z := fun ⟨n, hn⟩ => by
      induction hn using Algebra.adjoin_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨_, r1 i⟩
      | algebraMap o => exact ⟨_, r2 o⟩
      | add _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, r3 _ _ _ _ a b⟩
      | mul _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, r4 _ _ _ _ a b⟩
    choose φ hφ using ex
    refine ⟨{ toFun := φ
              map_one' := u _ _ _ (hφ 1) (by simpa using r2 1)
              map_mul' := fun a b => u _ _ _ (hφ _) (r4 _ _ _ _ (hφ a) (hφ b))
              map_zero' := u _ _ _ (hφ 0) (by simpa using r2 0)
              map_add' := fun a b => u _ _ _ (hφ _) (r3 _ _ _ _ (hφ a) (hφ b))
              commutes' := fun o => u _ _ _ (hφ _) (r2 o) }, fun i => u _ _ _ (hφ _) (r1 i)⟩

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

namespace DefiniteUnitaryGroup
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} {F : Frame n B C S}

variable (B C) in
noncomputable def TrivialComponentsSubgroup (T : Set (Pl E)) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := ⨅ u ∈ T, (prG C u).ker
omit [FiniteDimensional E B] in
theorem mem_trivialComponentsSubgroup_iff {T : Set (Pl E)} {g : FiniteAdelicUnitaryGroup₄ B C} : g ∈ TrivialComponentsSubgroup B C T ↔ ∀ u ∈ T, prG C u g = 1 := by
  simp [TrivialComponentsSubgroup, Subgroup.mem_iInf]
omit [FiniteDimensional E B] in
theorem mem_Gv' {w : Pl E} {g : FiniteAdelicUnitaryGroup₄ B C} : g ∈ LocalUnitarySubgroup₂ B C w ↔ ∀ u, u ≠ w → u ≠ conjPlace E w → prG C u g = 1 := by
  simp [LocalUnitarySubgroup₂, Subgroup.mem_iInf]
omit [FiniteDimensional E B] in
theorem localUnitarySubgroup_conjPlace (w : Pl E) : LocalUnitarySubgroup₂ B C (conjPlace E w) = LocalUnitarySubgroup₂ B C w := by
  ext g; simp only [mem_Gv', cPl_cPl]; exact ⟨fun h u a b => h u b a, fun h u a b => h u b a⟩

theorem FrameFacts.ext_unitaryComponent (H : FrameFacts F) {a b : FiniteAdelicUnitaryGroup₄ B C} (h : ∀ w, prG C w a = prG C w b) : a = b :=
  Subtype.ext (Units.ext (H.ext _ _ fun w => congrArg Units.val (h w)))

theorem FrameFacts.comm (H : FrameFacts F) {a b : FiniteAdelicUnitaryGroup₄ B C}
    (h : ∀ w, prG C w a = 1 ∨ prG C w b = 1) : a * b = b * a :=
  H.ext_unitaryComponent fun w => by rcases h w with e | e <;> simp [e]

theorem FrameFacts.cm (H : FrameFacts F) (w : Pl E) : ∀ a ∈ LocalUnitarySubgroup₂ B C w, ∀ a' ∈ TrivialComponentsSubgroup B C {w, conjPlace E w},
    a * a' = a' * a := fun a ha a' ha' => H.comm fun u => by
  by_cases h : u ∈ ({w, conjPlace E w} : Set (Pl E))
  · exact .inr (mem_trivialComponentsSubgroup_iff.1 ha' u h)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact .inl (mem_Gv'.1 ha u h.1 h.2)

theorem FrameFacts.dec' (H : FrameFacts F) (w : Pl E) (g : FiniteAdelicUnitaryGroup₄ B C) : ∃ a ∈ LocalUnitarySubgroup₂ B C w,
    g * a⁻¹ ∈ TrivialComponentsSubgroup B C {w, conjPlace E w} ∧ (g ∈ F.K → a ∈ F.K) ∧ ∀ u, prG C u g = 1 → prG C u a = 1 := by
  obtain ⟨a, h1, h2⟩ := H.dec {w, conjPlace E w} (by rintro u (rfl | rfl) <;> simp [cPl_cPl]) g
  refine ⟨a, mem_Gv'.2 fun u a b => h2 u (by simp [a, b]), mem_trivialComponentsSubgroup_iff.2 fun u hu => by simp [h1 u hu],
    fun hg => (H.mem_K _).2 fun u => ?_, fun u hu => ?_⟩
  · by_cases h : u ∈ ({w, conjPlace E w} : Set (Pl E))
    · rw [h1 u h]; exact (H.mem_K _).1 hg u
    · rw [h2 u h]; exact one_mem _
  · by_cases h : u ∈ ({w, conjPlace E w} : Set (Pl E))
    · rw [h1 u h, hu]
    · exact h2 u h

theorem FrameFacts.exists_trivialComponents_mul_localUnitary (H : FrameFacts F) (w : Pl E) (g : FiniteAdelicUnitaryGroup₄ B C) : ∃ a ∈ LocalUnitarySubgroup₂ B C w,
    ∃ a' ∈ TrivialComponentsSubgroup B C {w, conjPlace E w}, g = a' * a :=
  let ⟨a, h, h', _⟩ := H.dec' w g; ⟨a, h, _, h', by simp⟩

theorem FrameFacts.closed_ker (H : FrameFacts F) (u : Pl E) :
    IsClosed ((prG (B := B) C u).ker : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  have : T2Space (LocalAlgebraAt B u) := by
    let e := (Module.finBasis (Ew E u) (LocalAlgebraAt B u)).equivFun
    have : IsModuleTopology (Ew E u) (LocalAlgebraAt B u) := ⟨rfl⟩
    exact T2Space.of_injective_continuous e.injective
      (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
  exact isClosed_singleton.preimage (H.projectionContinuous₂ u)

theorem FrameFacts.cptA (H : FrameFacts F) (T : Set (Pl E)) :
    IsCompact ((F.K ⊓ TrivialComponentsSubgroup B C T : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  refine H.K_cpt.inter_right ?_
  change IsClosed (TrivialComponentsSubgroup B C T : Set (FiniteAdelicUnitaryGroup₄ B C))
  simp only [TrivialComponentsSubgroup, Subgroup.coe_iInf]
  exact isClosed_iInter fun u => isClosed_iInter fun _ => H.closed_ker u
theorem FrameFacts.cptV (H : FrameFacts F) (w : Pl E) :
    IsCompact ((F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Set (FiniteAdelicUnitaryGroup₄ B C)) := H.cptA _

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ}
  {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)}

theorem mem_iso1 {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Γ V}
    {J : Subgroup Γ} {v : V} : v ∈ Iso' ρ J 1 ↔ ∀ k ∈ J, ρ k v = v := by
  simp [Iso']

theorem isOpen_setOf_one_hom_eq_one {J : Type} [Group J] [TopologicalSpace J] : IsOpen {k : J | (1 : J →* ℂˣ) k = 1} := by
  simp

theorem FrameFacts.glob (H : FrameFacts F) (hπ : Const (RationalPoints B C) τ π) (T₀ : Set (Pl E))
    (h : ∀ w ∉ T₀, HasNonzeroFixedVector τ π (F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) :
    HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C T₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  have := H.top
  have sm : ∀ f ∈ π, IsOpen {g | act τ g f = f} := fun f hf => isOpen_stabilizer_of_mem_SF (hπ.1 hf)
  have key : ∀ T : Finset (Pl E), HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C (T₀ ∪ T) : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) →
      HasNonzeroFixedVector τ π (F.K ⊓ TrivialComponentsSubgroup B C T₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := fun T => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert w T _ ih =>
      rintro ⟨x, hx, x0, hf⟩
      refine ih ?_
      by_cases hw : w ∈ T₀
      · refine ⟨x, hx, x0, fun u hu => hf u ⟨hu.1, mem_trivialComponentsSubgroup_iff.2 ?_⟩⟩
        rintro v (hv | hv)
        · exact mem_trivialComponentsSubgroup_iff.1 hu.2 v (.inl hv)
        · rcases Finset.mem_insert.1 hv with rfl | hv
          · exact mem_trivialComponentsSubgroup_iff.1 hu.2 _ (.inl hw)
          · exact mem_trivialComponentsSubgroup_iff.1 hu.2 _ (.inr hv)
      · obtain ⟨y, hy, y0, hy'⟩ := h w hw
        obtain ⟨z, hz, h1, h2, z0⟩ := combine hπ.irr sm _ _ (H.exists_trivialComponents_mul_localUnitary w) (H.cm w) _ inf_le_right
          (H.cptV w) 1 isOpen_setOf_one_hom_eq_one
          (Iso' (act τ) (F.K ⊓ TrivialComponentsSubgroup B C (T₀ ∪ T) ⊓ TrivialComponentsSubgroup B C {w, conjPlace E w}) 1)
          (fun a ha x hx => mem_iso1.2 fun k hk => by
            rw [← Module.End.mul_apply, ← map_mul, ← H.cm w a ha k hk.2, map_mul, Module.End.mul_apply,
              mem_iso1.1 hx k hk]) hx
          (mem_iso1.2 fun k hk => hf k ⟨hk.1.1, mem_trivialComponentsSubgroup_iff.2 (by
            rintro v (hv | hv)
            · exact mem_trivialComponentsSubgroup_iff.1 hk.1.2 v (.inl hv)
            · rcases Finset.mem_insert.1 hv with rfl | hv
              · exact mem_trivialComponentsSubgroup_iff.1 hk.2 _ (by simp)
              · exact mem_trivialComponentsSubgroup_iff.1 hk.1.2 _ (.inr hv))⟩) x0 hy (mem_iso1.2 hy') y0
        refine ⟨z, hz, z0, fun g hg => ?_⟩
        obtain ⟨a, ha, b1, b2, b3⟩ := H.dec' w g
        have : g = g * a⁻¹ * a := by simp
        rw [this, map_mul, Module.End.mul_apply, mem_iso1.1 h2 a ⟨b2 hg.1, ha⟩]
        refine mem_iso1.1 h1 _ ⟨⟨F.K.mul_mem hg.1 (F.K.inv_mem (b2 hg.1)), mem_trivialComponentsSubgroup_iff.2 fun u hu => ?_⟩, b1⟩
        have := mem_trivialComponentsSubgroup_iff.1 hg.2 u hu
        simp [this, b3 u this]
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 hπ.2.1
  obtain ⟨T, hT⟩ := H.nhd
    { carrier := {g | act τ g x = x}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp } (sm x hx)
  exact key T ⟨x, hx, x0, fun g hg => hT g hg.1 fun w hw => mem_trivialComponentsSubgroup_iff.1 hg.2 w (.inr hw)⟩

theorem FrameFacts.continuous_splitMatrixComponent (H : FrameFacts F) {w : Pl E} (ψ : Spl B n w) : Continuous (splitPlaceProjection C ψ) := by
  have : IsModuleTopology (Ew E w) (LocalAlgebraAt B w) := ⟨rfl⟩
  exact (Units.continuous_map (IsModuleTopology.continuous_of_linearMap ψ.toLinearMap)).comp (H.projectionContinuous₂ w)

theorem FrameFacts.tr (H : FrameFacts F) (hπ : Const (RationalPoints B C) τ π) {w : Pl E} {ψ : Spl B n w} {σ}
    (hσ : Comp τ π ψ σ) (J : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (hJ : J ≤ LocalUnitarySubgroup₂ B C w) (hc : IsCompact (J : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1}) {v} (hv : v ∈ π) (hvJ : v ∈ Iso' (act τ) J η) :
    ∃ φ : σ.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ), (∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, φ (σ.π (splitPlaceProjection C ψ g) y) = act τ g (φ y)) ∧
      v ∈ Submodule.span ℂ {u | ∃ a' ∈ TrivialComponentsSubgroup B C {w, conjPlace E w}, ∃ y,
        (∀ k : J, σ.π (splitPlaceProjection C ψ k) y = (η k : ℂ) • y) ∧ u = act τ a' (φ y)} := by
  have := H.top
  obtain ⟨g, φ, φ0, h1, h2⟩ := hσ
  exact ⟨φ, h2, transfer hπ.irr _ _ (H.exists_trivialComponents_mul_localUnitary w) (H.cm w) σ g.1 _ (H.continuous_splitMatrixComponent ψ) φ φ0 h1 h2 J hJ hc η hη
    hv hvJ⟩

theorem exists_mem_Gv_iw_eq (H : FrameFacts F) {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : Spl B n w) (k) :
    ∃ x ∈ LocalUnitarySubgroup₂ B C w, splitPlaceProjection C ψ x = k := by
  obtain ⟨j, -, h1, h2, -⟩ := H.iota _ hw
  let y : (LocalAlgebraAt B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom k
  exact ⟨j y, h1 ▸ ⟨y, rfl⟩, by ext : 1; simp [splitPlaceProjection, h2, y]⟩

theorem KL_surj (H : FrameFacts F) (Q : Hk F) (i : HeckeOperatorIndex₃ F) : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n),
    ∃ x ∈ F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1, splitPlaceProjection C i.1.2.1 x = k := fun k hk => by
  obtain ⟨x, m, e⟩ := exists_mem_Gv_iw_eq H i.2.2.1 i.1.2.1 k
  exact ⟨x, ⟨(Q.KL i _ m).2 (e ▸ hk), m⟩, e⟩

theorem sph_of (H : FrameFacts F) (Q : Hk F) (hπ : Const (RationalPoints B C) τ π) (i : HeckeOperatorIndex₃ F) {σ}
    (hσ : Comp τ π i.1.2.1 σ) (h : HasNonzeroFixedVector τ π (F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1 : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) : σ.Sph := by
  obtain ⟨v, hv, v0, h⟩ := h
  obtain ⟨φ, -, e⟩ := H.tr hπ hσ _ inf_le_right (H.cptV _) 1 isOpen_setOf_one_hom_eq_one hv (mem_iso1.2 h)
  obtain ⟨_, ⟨a, -, y, hy, rfl⟩, u0⟩ := ex_ne v0 e
  refine ⟨y, fun e => u0 (by simp [e]), fun k hk => ?_⟩
  obtain ⟨x, hx, rfl⟩ := KL_surj H Q i k hk
  simpa using hy ⟨x, hx⟩

theorem hasFixedVector_of_spherical_component (H : FrameFacts F) (Q : Hk F) (i : HeckeOperatorIndex₃ F) {σ} (hσ : Comp τ π i.1.2.1 σ) (h : σ.Sph) :
    HasNonzeroFixedVector τ π (F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1 : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  obtain ⟨g, φ, φ0, h1, h2⟩ := hσ
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨φ y, h1 y, fun e => ?_, fun k hk => by rw [← h2 k hk.2, hy _ ((Q.KL i k hk.2).1 hk.1)]⟩
  rcases g.2.2 (LinearMap.ker φ) (fun k x hx => by
    obtain ⟨a, ha, rfl⟩ := exists_mem_Gv_iw_eq H i.2.2.1 i.1.2.1 k
    rw [LinearMap.mem_ker, h2 a ha, LinearMap.mem_ker.1 hx, map_zero]) with e' | e'
  · exact y0 ((Submodule.eq_bot_iff _).1 e' y e)
  · exact φ0 (LinearMap.ker_eq_top.1 e')

theorem hecke_scalar (H : FrameFacts F) (Q : Hk F) (hπ : Const (RationalPoints B C) τ π) (i : HeckeOperatorIndex₃ F) {σ}
    (hσ : Comp τ π i.1.2.1 σ) (t : ℂ) (ht : ∀ y : σ.Y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n), σ.π k y = y) →
      ∑ j ∈ (Q.J i).image (splitPlaceProjection C i.1.2.1), σ.π j y = t • y) {v} (hv : v ∈ π)
    (h : ∀ k ∈ F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1, act τ k v = v) : ∑ j ∈ Q.J i, act τ j v = t • v := by
  obtain ⟨φ, h2, e⟩ := H.tr hπ hσ _ inf_le_right (H.cptV _) 1 isOpen_setOf_one_hom_eq_one hv (mem_iso1.2 h)
  have hJ : ∀ j ∈ Q.J i, j ∈ LocalUnitarySubgroup₂ B C i.1.1 := fun j hj => by
    obtain ⟨a, ha, b, hb, rfl⟩ := (Q.reps i).1 j hj
    exact mul_mem (mul_mem ha.2 (Q.mem i)) hb.2
  clear h hv
  induction e using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, y, hy, rfl⟩ := h
    have := ht y fun k hk => by
      obtain ⟨x, hx, rfl⟩ := KL_surj H Q i k hk
      simpa using hy ⟨x, hx⟩
    rw [Finset.sum_image fun a ha b hb => Q.inj i (hJ a ha) (hJ b hb)] at this
    rw [← map_smul, ← map_smul, ← this, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h2 j (hJ j hj), ← Module.End.mul_apply, ← map_mul, H.cm _ j (hJ j hj) a ha, map_mul,
      Module.End.mul_apply]
  | zero => simp
  | add a b _ _ ha hb => simp [Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha => simp only [map_smul, ← Finset.smul_sum, ha, smul_comm c]
end
end DefiniteUnitaryGroup
end
section

open scoped Matrix Classical
open WeilDeligneTheory (Mat)

namespace DefiniteUnitaryGroup
namespace HighestWeightExistence₂

theorem irr_quot {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (ρ : Representation ℂ Γ M) (v : M) (hv : v ≠ 0)
    (hs : ∀ W : Submodule ℂ M, (∀ g, ρ g v ∈ W) → W = ⊤) :
    ∃ (d : ℕ) (ξ : Γ →* Mat d ℂ) (φ : M →ₗ[ℂ] (Fin d → ℂ)), WeilDeligneTheory.Irred ξ ∧ φ v ≠ 0 ∧
      Function.Surjective φ ∧ ∀ g y, φ (ρ g y) = ξ g *ᵥ φ y := by
  obtain ⟨W, ⟨hW, hvW⟩, hmax⟩ := (wellFounded_gt (α := Submodule ℂ M)).has_min
    {W | (∀ g, W ≤ W.comap (ρ g)) ∧ v ∉ W} ⟨⊥, fun g => bot_le, by simpa using hv⟩
  let b := Module.finBasis ℂ (M ⧸ W)
  let φ : M →ₗ[ℂ] (Fin (Module.finrank ℂ (M ⧸ W)) → ℂ) := b.equivFun.toLinearMap ∘ₗ W.mkQ
  let ξ : Γ →* Mat (Module.finrank ℂ (M ⧸ W)) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.toMonoidHom.comp (ρ.quotient W hW)
  have hk : ∀ y, φ y = 0 ↔ y ∈ W := fun y => by simp [φ]
  have hsu : Function.Surjective φ := b.equivFun.surjective.comp W.mkQ_surjective
  have he : ∀ g y, φ (ρ g y) = ξ g *ᵥ φ y := fun g y =>
    (LinearMap.toMatrix_mulVec_repr b b (ρ.quotient W hW g) (W.mkQ y)).symm
  have hv0 : φ v ≠ 0 := fun h => hvW ((hk v).1 h)
  refine ⟨_, ξ, φ, ⟨?_, fun U hU => ?_⟩, hv0, hsu, he⟩
  · by_contra h
    apply hv0
    ext i
    exact absurd i.pos h
  · have hi : ∀ g, U.comap φ ≤ (U.comap φ).comap (ρ g) := fun g y hy => by
      simp only [Submodule.mem_comap, he] at hy ⊢
      exact hU g _ hy
    by_cases h : v ∈ U.comap φ
    · right
      have ht := hs (U.comap φ) fun g => hi g h
      refine eq_top_iff.2 fun u _ => ?_
      obtain ⟨y, rfl⟩ := hsu u
      exact (ht.ge Submodule.mem_top : y ∈ U.comap φ)
    · left
      have hle : W ≤ U.comap φ := fun y hy => by
        rw [Submodule.mem_comap, (hk y).2 hy]; exact U.zero_mem
      have heq : W = U.comap φ := by
        by_contra hne
        exact hmax _ ⟨hi, h⟩ (lt_of_le_of_ne hle hne)
      refine eq_bot_iff.2 fun u hu => ?_
      obtain ⟨y, rfl⟩ := hsu u
      exact (hk y).2 (heq.ge hu)

def rightTranslationRepresentation₂ (Γ : Type) [Group Γ] : Representation ℂ Γ (Γ → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun x => x * g
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [LinearMap.funLeft, mul_assoc]

theorem rightTranslation_apply₂ {Γ : Type} [Group Γ] (g : Γ) (f : Γ → ℂ) : rightTranslationRepresentation₂ Γ g f = fun x => f (x * g) := rfl

end HighestWeightExistence₂
open HighestWeightExistence₂

theorem tHW : ExistsHighestWeightRep := by
  intro n a ha
  obtain ⟨f, hf, h1, h2⟩ := hf_all a ha
  let V : Submodule ℂ (GL (Fin n) ℂ → ℂ) := Submodule.span ℂ (Set.range fun g => rightTranslationRepresentation₂ _ g f)
  have hV : ∀ g, V ≤ V.comap (rightTranslationRepresentation₂ _ g) := fun g => Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by simp⟩)
  obtain ⟨⟨U, hU, hU'⟩, hR, -⟩ := finiteDimensional_and_regular_of_mem_span (rightTranslate_mem_span_pureTensors hf)
  have : FiniteDimensional ℂ V :=
    Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact hU' h))
  have hVR : V ≤ (RegularFunctionsGL₂ n).toSubmodule := Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact hR h)
  have hfV : f ∈ V := Submodule.subset_span ⟨1, by simp⟩
  obtain ⟨d, ξ, φ, hirr, hv, hsu, he⟩ := irr_quot ((rightTranslationRepresentation₂ _).subrepresentation V hV) ⟨f, hfV⟩
    (fun h => by
      have : f = 0 := congrArg Subtype.val h
      simp [this] at h1)
    (fun W hW => by
      have : V ≤ W.map V.subtype := Submodule.span_le.2 (by
        rintro _ ⟨h, rfl⟩
        exact ⟨_, hW h, rfl⟩)
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨z, hz, e⟩ := this y.2
      rwa [← Subtype.ext e])
  refine ⟨d, ξ, ?_, hirr, φ ⟨f, hfV⟩, hv, fun b hb => ?_⟩
  · have hm : ∀ i j, ∃ N, IsRegularWithDetPower N fun g => ξ g i j := fun i j => by
      obtain ⟨y, hy⟩ := hsu (Pi.single j 1)
      obtain ⟨l, hl⟩ := LinearMap.exists_extend (LinearMap.proj i ∘ₗ φ)
      have h3 := (finiteDimensional_and_regular_of_mem_span (rightTranslate_mem_span_pureTensors (hVR y.2))).2.2 l
      refine exists_isRegularWithDetPower_of_mem ?_
      convert h3 using 2 with g
      have h4 := LinearMap.congr_fun hl ((rightTranslationRepresentation₂ _).subrepresentation V hV g y)
      simp only [LinearMap.comp_apply, he, hy, LinearMap.proj_apply] at h4
      simpa [rightTranslation_apply₂] using h4.symm
    choose N hN using hm
    have hN' : ∀ i j, IsRegularWithDetPower (∑ p : Fin d × Fin d, N p.1 p.2) fun g => ξ g i j := fun i j =>
      (hN i j).mono (Finset.single_le_sum (f := fun p : Fin d × Fin d => N p.1 p.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j)))
    choose P hP using hN'
    exact ⟨_, P, fun g i j => hP i j g⟩
  · rw [← he, ← map_smul]
    congr 1
    ext x
    exact h2 b hb x

end DefiniteUnitaryGroup
end
