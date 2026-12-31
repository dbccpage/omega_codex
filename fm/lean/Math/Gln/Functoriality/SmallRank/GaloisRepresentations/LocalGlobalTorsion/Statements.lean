import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystemTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
structure RC (F : Fld) [NumberField F] (A : Type) [CommRing A] where
  η : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Aˣ
  op : IsOpen (η.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)
  triv : ∀ a : Fˣ, η (AutomorphicRepresentationsGL.principalIdele₂ F a).2 = 1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F] [IsCMField F]
def RC.loc {A : Type} [CommRing A] (η : RC F A) (w : Pl F) (y : Fv w) : Aˣ :=
  if h : y = 0 then 1 else η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y h)).2
def RC.Unr {A : Type} [CommRing A] (η : RC F A) (w : Pl F) : Prop := ∀ y, Valued.v y = 1 → η.loc w y = 1
abbrev qw (w : Pl F) : ℕ := Ideal.absNorm w.asIdeal
structure PGL2HeckeData (F : Fld) [NumberField F] (E : Cf l) : Type 1 where
  S : Type
  T₀ : Type
  [crS : CommRing S]
  [crT : CommRing T₀]
  [alS : Algebra (OE E) S]
  [alT : Algebra (OE E) T₀]
  s : S →ₐ[OE E] T₀
  e : S →ₐ[OE E] OE E
  Y : Finset (Pl F)
  Yu : Finset (Pl F)
  B : Finset (Pl F)
  ϖ : ∀ w : Pl F, (Fv w)ˣ
  t : Pl F → T₀
  d : ∀ w : Pl F, Fin 2 → Fv w → S
  u : Pl F → OE E
attribute [instance] PGL2HeckeData.crS PGL2HeckeData.crT PGL2HeckeData.alS PGL2HeckeData.alT
structure PGL2HeckeData.Ok (D : PGL2HeckeData F E) : Prop where
  fd : FiniteDimensional ℚ_[l] E
  sub : D.Yu ⊆ D.Y ∧ D.Y ⊆ D.B ∧ UnitaryTraceFormula.ovP F l ⊆ D.B
  cj : (∀ w ∈ D.B, cP (E := F) w ∈ D.B) ∧ ∀ w ∈ D.Y, cP (E := F) w ∈ D.Y ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l
  q : ∀ w ∈ D.Y, qw w ≡ 1 [MOD l]
  unif : ∀ w, TameTaylorWilesSystems.Unif (D.ϖ w)
  tame : ∀ w i, TameTaylorWilesSystems.IsTameChar w (D.d w i)
  det : ∀ w y, Valued.v y = 1 → D.d w 0 y * D.d w 1 y = 1
  gen : Algebra.adjoin (OE E) (Set.range D.s ∪ D.t '' {w | w ∉ D.B ∧ cP (E := F) w ≠ w}) = ⊤
  un : ∀ w, IsUnit (D.u w)
  one : ∀ w i y, Valued.v y = 1 → rs E (D.e (D.d w i y)) = 1
def P4 {A : Type} [CommRing A] (ϖ : ∀ w : Pl F, (Fv w)ˣ) (a : Pl F → A) (η : ∀ w : Pl F, Fv w → Aˣ) (w : Pl F) : A[X] :=
  (X ^ 2 - C (η w (ϖ w) * a w) * X + C ((η w (ϖ w) ^ 2 : Aˣ) * (qw w : A))) *
  (X ^ 2 - C ((qw w : A) ^ 2 * ((η (cP (E := F) w) (ϖ (cP (E := F) w)))⁻¹ : Aˣ) * a (cP (E := F) w)) * X +
    C ((qw w : A) ^ 5 * ((η (cP (E := F) w) (ϖ (cP (E := F) w)))⁻¹ ^ 2 : Aˣ)))
def IsGenericQuadruple {κ : Type} [Field κ] (q : κ) (α : Fin 4 → κ) : Prop := q ^ 3 ≠ 1 ∧ q ^ 4 ≠ 1 ∧ (∀ i j, α i ≠ q * α j) ∧
  ∀ π : Equiv.Perm (Fin 4), α (π 0) * α (π 1) ≠ q ^ 2 * (α (π 2) * α (π 3)) ∧
    α (π 0) * α (π 1) ≠ q ^ 4 * (α (π 2) * α (π 3))
structure Pc (D : PGL2HeckeData F E) (E' : Cf l) : Type 1 where
  T : CompleteNoetherianLocalAlgebra E'
  ev : D.T₀ →+* T.R
  ψ : RC F T.R
structure Pc.Ok {D : PGL2HeckeData F E} {E' : Cf l} (c : Pc D E') (ρb : Rep 2 (kl l)) (w₀ : Pl F) (X : Finset (Pl F)) : Prop where
  fin : Finite c.T.R
  alg : ∀ (o : OE E) (o' : OE E'), (o : Ql l) = o' → c.ev (algebraMap _ _ o) = algebraMap _ _ o'
  res : ∀ w ∉ D.B, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → Rsd c.T (c.ev (D.t w)) (ρb φ⁻¹).val.trace
  dia : ∀ z, Rsd c.T (c.ev (D.s z)) (rs E (D.e z))
  val : ∀ a, ∃ o : OE E', (c.ψ.η a : c.T.R) = algebraMap _ _ o
  unr : ∀ w ∉ X, w ∉ UnitaryTraceFormula.ovP F l → c.ψ.Unr w
  ell : ∀ w ∈ UnitaryTraceFormula.ovP F l, w ≠ w₀ → w ≠ cP (E := F) w₀ → ∃ k ≤ 2, ∀ n : ℕ, ¬ l ∣ n →
    (c.ψ.loc w (n : Fv w) : c.T.R) * (n : c.T.R) ^ k = 1
variable {D : PGL2HeckeData F E} {E' : Cf l}
def Pc.eta (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) (y : Fv w) : c.T.Rˣ :=
  c.ψ.loc w y * Units.map (algebraMap (OE E') c.T.R).toMonoidHom (θ.loc w y)
def Pc.P4 (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) : c.T.R[X] := LocalGlobalTorsion.P4 D.ϖ (fun w => c.ev (D.t w)) (c.eta θ) w
structure Adm (c : Pc D E') (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)) : Prop where
  ord : ∃ n : ℕ, ¬ l ∣ n ∧ ∀ a, θ.η a ^ n = 1
  tame : ∀ w y, Valued.v (y - 1) < 1 → θ.loc w y = 1
  unr : ∀ w ∉ R, θ.Unr w
  cj : ∀ w ∈ R, cP (E := F) w ∈ R ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l ∧ w ∉ X
  gen : ∀ B : Finset ℕ, ∃ q : ℕ, q.Prime ∧ q ∉ B ∧ (∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Dec P ≤ Gal F) ∧
    ∀ w ∈ UnitaryTraceFormula.ovP F q, w ∉ D.B ∪ X ∪ R ∧ ∃ α : Fin 4 → kl l, IsGenericQuadruple (q : kl l) α ∧
      ∀ i, Rsd c.T ((c.P4 θ w).coeff i) ((∏ j, (Polynomial.X - C (α j))).coeff i)
  auxiliaryCondition₂ : ∀ (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (Z : Finset (Pl F)), IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) → ∃ w ∉ D.B ∪ X ∪ R ∪ Z,
    cP (E := F) w ≠ w ∧ (∃ a : Fˣ, ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (D.ϖ w)).2 ∈ U) ∧ qw w ≡ 1 [MOD l] ∧
    ∃ H : (kl l)[X], (∀ i, Rsd c.T ((c.P4 θ w).coeff i) (H.coeff i)) ∧ H.eval 1 ≠ 0
abbrev Gd (D : PGL2HeckeData F E) (Z : Finset (Pl F)) : Type := {w : Pl F // w ∉ D.B ∪ Z ∧ cP (E := F) w ≠ w}
def iwahoriCharacterGL4 (D : PGL2HeckeData F E) (θ : RC F (OE E')) (σ : D.S →+* Ol l) (w : Pl F) (κ : Fv w → Fv (cP (E := F) w)) :
    Fin 4 → Fv w → Ql l :=
  ![fun y => ((θ.loc w y : OE E') : Ql l) * σ (D.d w 0 y), fun y => ((θ.loc w y : OE E') : Ql l) * σ (D.d w 1 y),
    fun y => (((θ.loc _ (κ y) : OE E') : Ql l) * σ (D.d _ 1 (κ y)))⁻¹,
    fun y => (((θ.loc _ (κ y) : OE E') : Ql l) * σ (D.d _ 0 (κ y)))⁻¹]
def Near (T : CompleteNoetherianLocalAlgebra E') (x : Ql l) (a : T.R) : Prop := ∃ x₀ : Ol l, (x₀ : Ql l) = x ∧ Rsd T a (residue _ x₀)
def AtY (ι : Ql l ≃+* ℂ) (c : Pc D E') (θ : RC F (OE E')) (σ : D.S →+* Ol l) (Pi : Cusp F (Fin 4)) (w : Pl F) : Prop :=
  ∃ (κ : Fv w ≃+* Fv (cP (E := F) w)) (y : _), (∀ z, Valued.v (κ z) = Valued.v z) ∧ y ≠ 0 ∧
    y ∈ TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (iwahoriCharacterGL4 D θ σ w κ i z)) ∧
    (w ∈ D.Yu → ∃ U : ℕ → Ql l, Near c.T (U 1) (c.eta θ w (D.ϖ w) * c.ev (algebraMap _ _ (D.u w))) ∧
      (∀ j ≤ 4, j = 1 ∨ (θ.Unr w ∧ θ.Unr (cP (E := F) w) ∧ cP (E := F) w ∈ D.Yu) → TameTaylorWilesSystems.hkR (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4)
        (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (iwahoriCharacterGL4 D θ σ w κ i z)) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ w) (TameTaylorWilesSystems.firstS 4 j)) y = ι (U j) • y) ∧
      (θ.Unr w → θ.Unr (cP (E := F) w) → cP (E := F) w ∈ D.Yu →
        Near c.T (qw w * U 2 / U 1 * D.u w) (c.eta θ w (D.ϖ w) * qw w) ∧
        Near c.T (qw w ^ 2 * U 3 / U 2) (((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) * qw w ^ 2 *
          c.ev (algebraMap _ _ (D.u (cP (E := F) w)))) ∧
        Near c.T (qw w ^ 3 * U 4 / U 3 * D.u (cP (E := F) w))
          (((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) * qw w ^ 3)))
def IsLimitOfGL4CuspForms (ι : Ql l ≃+* ℂ) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)) : Prop :=
  ∃ (J : Type) (_ : Finite J) (Pi : J → Cusp F (Fin 4)) (σ : J → D.S →+* Ol l) (b : J → Gd D (X ∪ R) × ℕ → Ol l),
    (∀ j, UnitaryTraceFormula.Coh 0 (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧
      (∀ w ∉ D.Y ∪ X ∪ R, w ≠ w₀ → w ≠ cP (E := F) w₀ → ((Pi j).loc w).Sph) ∧
      (∀ o : OE E, (σ j (algebraMap _ _ o) : Ql l) = o) ∧
      (∀ x, ι (b j x) = (UnitaryTraceFormula.NormalizedHeckePolynomial 4 x.1.1 (AutomorphicTensorProduct.sat ((Pi j).loc x.1.1))).coeff x.2) ∧ ∀ w ∈ D.Y, AtY ι c θ (σ j) (Pi j) w) ∧
    SatisfiesPointRelations c.T (Sum.elim (fun x : Gd D (X ∪ R) × ℕ => (c.P4 θ x.1.1).coeff x.2) fun z : D.S => c.ev (D.s z))
      fun j => Sum.elim (b j) (σ j)
def DegreeShiftingStatement (ι : Ql l ≃+* ℂ) (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (𝔞 : Ideal D.T₀) (δ : ℕ) : Prop :=
  ∀ w₀ ∈ UnitaryTraceFormula.ovP F l, ∀ (Av : Finset (Pl F)) (E₁ : Cf l), E ≤ E₁ → FiniteDimensional ℚ_[l] E₁ →
    ∃ (E' : Cf l) (X : Finset (Pl F)) (I : Type) (_ : Finite I) (c : I → Pc D E'), E₁ ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧
      Disjoint X Av ∧ (∀ w ∈ X, cP (E := F) w ∈ X) ∧ (⨅ i, RingHom.ker (c i).ev) ^ δ ≤ 𝔞 ∧
      ∀ i, (c i).Ok ρb w₀ X ∧ ∀ θ R, Adm (c i) X θ R → IsLimitOfGL4CuspForms ι (c i) w₀ X θ R
def TWp (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (w : Pl F) : Prop := w ∈ D.Yu ∧ rs E (D.u w) ^ 2 ≠ 1 ∧
  ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → Unram F P ρb ∧ (ρb φ⁻¹).val.charpoly.IsRoot (rs E (D.u w))
structure MatchesHeckeType (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R) (ρ : Rep 2 A.R) : Prop where
  lift : IsLift E (Gal F) ρb (maximalIdeal A.R) ρ
  det : ∀ g ∈ Gal F, algebraMap _ A.R (PolarisedDeformation.integralCyclotomicChar E g) * (ρ g).val.det = 1
  unr : ∀ w ∉ D.Y, w ∉ UnitaryTraceFormula.ovP F l → ∀ P, TameTaylorWilesSystems.Ov w P → Unram F P ρ
  tr : ∀ w ∉ D.B, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → (ρ φ⁻¹).val.trace = ev (D.t w)
  fl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A ρ
  tw : ∀ w, TWp D ρb w → TWp D ρb (cP (E := F) w) → ∀ P φ β, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → D.u w * β = 1 →
    TaylorWilesSplitCondition F P φ⁻¹ (D.u w) β A ρ (fun g => ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g)))
  ih : ∀ w ∈ D.Y, (∀ P, TameTaylorWilesSystems.Ov w P ∨ TameTaylorWilesSystems.Ov (cP (E := F) w) P → ∀ g ∈ loc F P, ρb g = 1) →
    (∃ n : ℕ, n.Prime ∧ n ≠ l ∧ 2 < n ∧ qw w ≡ 1 [MOD n]) → ∀ P, TameTaylorWilesSystems.Ov w P →
    Ihc F P ρ (fun g => ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g)))
def TorsionLocalGlobalCompatibilityPGL2 (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (𝔞 : Ideal D.T₀) (δ : ℕ) : Prop := 𝔞 = ⊤ ∨
  ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧ Function.Surjective ev ∧ MatchesHeckeType D ρb A ev ρ ∧
    RingHom.ker ev ^ δ ≤ 𝔞
structure Res (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  bs : UnitaryTraceFormula.IsLargeCMField F 5 ∧ AutomorphicTensorProduct.IsUnramifiedCMField F ∧ PolarisedDeformation.CM (PolarisedDeformation.kp F) F
  ovr : Over E (Gal F) ρb
  irr : Irr (Gal F) ρb
  det : ∀ g ∈ Gal F, rs E (PolarisedDeformation.integralCyclotomicChar E g) * (ρb g).val.det = 1
  fl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    ∃ s ∈ Lifts (loc F P) ρb, TameTaylorWilesSystems.Box 2 1 F P s ∧ PadicHodge.D.dR 2 l F P s fun _ => {0, 1}
  big : ∀ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F → ∃ h ∈ ⁅Gal F, Gal F⁆, ((ρb h).val - 1).det ≠ 0 ∧ ((ρb (s * h * s⁻¹)).val - 1).det ≠ 0
  gen : ∃ σ : G, (∀ x : G, x * σ * x⁻¹ ∈ Gal F) ∧ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 12 ≠ 1 ∧
    ∀ (x s : G) (α β α' β' : kl l), s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F →
      (ρb (x * σ * x⁻¹)).val.charpoly = (X - C α) * (X - C β) →
      (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly = (X - C α') * (X - C β') → α ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) * β ∧
        α * α' ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 2 * (β * β') ∧ α * α' ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 4 * (β * β')
def Main2 : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (𝔞 : Ideal D.T₀) (δ : ℕ), PolarisedDeformation.Lrg C l F → D.Ok → Res F E ρb → DegreeShiftingStatement ι D ρb 𝔞 δ →
  TorsionLocalGlobalCompatibilityPGL2 D ρb 𝔞 (2 * δ)
def DistinctConjugateCharacters : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (𝔞 : Ideal D.T₀) (δ : ℕ) (w : Pl F), PolarisedDeformation.Lrg C l F → D.Ok → Res F E ρb →
  DegreeShiftingStatement ι D ρb 𝔞 δ → 𝔞 ≠ ⊤ → w ∈ D.Yu → (∃ n : ℕ, n.Prime ∧ n ≠ l ∧ 2 < n ∧ qw w ≡ 1 [MOD n]) →
  (∀ σ : D.S →+* Ol l, ∀ v, v = w ∨ v = cP (E := F) w → ∃ y, Valued.v y = 1 ∧ σ (D.d v 0 y) ≠ σ (D.d v 1 y)) →
  ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → (ρb φ⁻¹).val.charpoly.IsRoot (rs E (D.u w))
end LocalGlobalTorsion
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}
def IsArtinGaloisCharacter (F : Fld) [NumberField F] {A : Type} [CommRing A] (Θ : G → Aˣ) (η : ∀ w : Pl F, Fv w → Aˣ) : Prop :=
  IsHom (Gal F) Θ ∧ LcOn (Gal F) Θ ∧ ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = η w (TameTaylorWilesSystems.rc w P g)
structure GaloisFamily (ι : Ql l ≃+* ℂ) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F))
    (Θ : G → c.T.Rˣ) {J : Type} (r : J → Rep 4 (Ol l)) (σ : J → D.S →+* Ol l) (t : G → c.T.R) : Prop where
  fam : Fam (Gal F) c.T 4 (fun z : D.S => c.ev (D.s z)) t r fun j => σ j
  art : IsArtinGaloisCharacter F Θ (c.eta θ)
  frob : ∀ w ∉ D.B ∪ X ∪ R, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
    t φ⁻¹ = -(c.P4 θ w).coeff 3 ∧ t (φ⁻¹ * φ⁻¹) = (c.P4 θ w).coeff 3 ^ 2 - 2 * (c.P4 θ w).coeff 2
  pi : ∀ j, ∃ Pi : Cusp F (Fin 4), UnitaryTraceFormula.Coh 0 Pi ∧ UnitaryTraceFormula.SphIn Pi ∧
    (∀ w ∉ D.Y ∪ X ∪ R, w ≠ w₀ → w ≠ cP (E := F) w₀ → (Pi.loc w).Sph) ∧ (∀ o : OE E, (σ j (algebraMap _ _ o) : Ql l) = o) ∧
    (∀ w ∈ D.Y, AtY ι c θ (σ j) Pi w) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen (r j)) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual F (r j) ∧
    ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l → (Pi.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P (r j) (UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat (Pi.loc w)))
def conjugateTwistBlock {A : Type} [CommRing A] (s : G) (Θ : G → Aˣ) (e : G → Aˣ) (ρ : Rep 2 A) : Rep 2 A :=
  fun g => (e g * (Θ (s * g * s⁻¹))⁻¹) • ρ (s * g * s⁻¹)
def IsInvSqCyclotomic (E : Cf l) {A : Type} [CommRing A] [Algebra (OE E) A] (e : G → Aˣ) : Prop :=
  ∀ g, (e g : A) * algebraMap _ A (PolarisedDeformation.integralCyclotomicChar E g) ^ 2 = 1
structure CoreOut (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (ρ : Rep 2 c.T.R)
    (Z : Finset (Pl F)) : Prop where
  lift : IsLift E' (Gal F) ρb (maximalIdeal c.T.R) ρ
  det : ∀ g ∈ Gal F, algebraMap _ c.T.R (PolarisedDeformation.integralCyclotomicChar E' g) * (ρ g).val.det = 1
  tr : ∀ w ∉ D.B ∪ X, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → (ρ φ⁻¹).val.trace = c.ev (D.t w)
  blk : ∀ θ R, Adm c X θ R → Disjoint R Z → (∃ q ∈ R, ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧ (q ∉ D.Y ∨
    ∀ P, TameTaylorWilesSystems.Ov q P ∨ TameTaylorWilesSystems.Ov (cP (E := F) q) P → ∀ g ∈ Ine P ⊓ Gal F, ρb g = 1)) →
    ∀ (Θ : G → c.T.Rˣ) (J : Type) (r : J → Rep 4 (Ol l)) σ t, GaloisFamily ι c w₀ X θ R Θ r σ t →
    ∀ s (e : G → c.T.Rˣ), s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F → IsHom (Gal F) e → IsInvSqCyclotomic E' e →
      Blk (Gal F) c.T t (twistAux₂ Θ ρ) (conjugateTwistBlock s Θ e ρ)
structure PieceHypotheses (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) : Prop where
  ok : D.Ok
  w0 : w₀ ∈ UnitaryTraceFormula.ovP F l
  xc : ∀ w ∈ X, cP (E := F) w ∈ X
  res : Res F E ρb
  pc : c.Ok ρb w₀ X
  fd : FiniteDimensional ℚ_[l] E'
  le : E ≤ E'
  ζ : ∃ ζ : OE E', IsPrimitiveRoot ζ 53
  big : 60 < l
  lft : ∀ θ R, Adm c X θ R → IsLimitOfGL4CuspForms ι c w₀ X θ R
def PcY (D : PGL2HeckeData F E) (E' : Cf l) : Prop :=
  ∀ w ∈ D.Y, ∀ n : ℕ, n.Prime → n ≠ l → 2 < n → qw w ≡ 1 [MOD n] → ∃ ζ : OE E', IsPrimitiveRoot ζ n
structure PieceType₂ (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (w₀ : Pl F) (X : Finset (Pl F)) (A : CompleteNoetherianLocalAlgebra E') (ev : D.T₀ →+* A.R)
    (ρ : Rep 2 A.R) : Prop where
  lift : IsLift E' (Gal F) ρb (maximalIdeal A.R) ρ
  det : ∀ g ∈ Gal F, algebraMap _ A.R (PolarisedDeformation.integralCyclotomicChar E' g) * (ρ g).val.det = 1
  unr : ∀ w ∉ D.Y ∪ X, w ∉ UnitaryTraceFormula.ovP F l → ∀ P, TameTaylorWilesSystems.Ov w P → Unram F P ρ
  tr : ∀ w ∉ D.B ∪ X, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → (ρ φ⁻¹).val.trace = ev (D.t w)
  fl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (∀ w, TameTaylorWilesSystems.Ov w P → w ≠ w₀ ∧ w ≠ cP (E := F) w₀) →
    Cov (loc F P) ρb (fun s => TameTaylorWilesSystems.Box 2 1 F P s ∧ PadicHodge.D.dR 2 l F P s fun _ => {0, 1}) A ρ
  tw : ∀ w, TWp D ρb w → TWp D ρb (cP (E := F) w) → ∀ P φ (α β : OE E'), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
    (α : Ql l) = D.u w → α * β = 1 →
    TaylorWilesSplitCondition F P φ⁻¹ α β A ρ (fun g => ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g)))
  ih : ∀ w ∈ D.Y, (∀ P, TameTaylorWilesSystems.Ov w P ∨ TameTaylorWilesSystems.Ov (cP (E := F) w) P → ∀ g ∈ loc F P, ρb g = 1) →
    (∃ n : ℕ, n.Prime ∧ n ≠ l ∧ 2 < n ∧ qw w ≡ 1 [MOD n]) → ∀ P, TameTaylorWilesSystems.Ov w P →
    Ihc F P ρ (fun g => ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g)))

def RC.sq {A : Type} [CommRing A] (θ : RC F A) : RC F A where
  η := θ.η ^ 2
  op := Subgroup.isOpen_mono (fun a (h : a ∈ θ.η.ker) => by
    simp only [MonoidHom.mem_ker] at h ⊢; simp [h]) θ.op
  triv a := by simp [θ.triv a]
namespace T
def RayClassGaloisCharacters : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (A : Type) [CommRing A] (η : RC F A), Finite A →
  ∃ Θ : G → Aˣ, IsArtinGaloisCharacter F Θ η.loc
def Cyc : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (w : Pl F) (P : Ideal Zb) (g : G) (n M : ℕ),
  TameTaylorWilesSystems.Ov w P → (l : Zb) ∈ P → Dec P ≤ Gal F → g ∈ Ine P ⊓ Gal F → ‖eps l g - n‖ ≤ ‖(l : Ql l)‖ ^ M →
  Valued.v (TameTaylorWilesSystems.rc w P g - n) ≤ WithZero.exp (-(M : ℤ))
def LocalTwistIsCrystalline : Prop := ∀ (l : ℕ) [Fact l.Prime] (E' : Cf l) (F : Fld) [NumberField F] [IsCMField F] (A : CompleteNoetherianLocalAlgebra E')
  (ψ : RC F A.R) (θ : RC F (OE E')) (Θ : G → A.Rˣ) (w : Pl F) (P : Ideal Zb) (k : ℕ), FiniteDimensional ℚ_[l] E' →
  Finite A.R → TameTaylorWilesSystems.Ov w P → (l : Zb) ∈ P → Dec P ≤ Gal F → k ≤ 2 → θ.Unr w → (∀ a, ∃ o : OE E', (ψ.η a : A.R) = algebraMap _ _ o) →
  (∀ n : ℕ, ¬ l ∣ n → (ψ.loc w (n : Fv w) : A.R) * (n : A.R) ^ k = 1) →
  IsArtinGaloisCharacter F Θ (fun v y => ψ.loc v y * Units.map (algebraMap (OE E') A.R).toMonoidHom (θ.loc v y)) →
  ∃ (ψ' : G → (OE E')ˣ) (ψ₁ : Rep 1 (Ol l)), IsRep (loc F P) ψ₁ ∧ (∀ g, (gen ψ₁ g).val 0 0 = ((ψ' g : OE E') : Ql l)) ∧
    TameTaylorWilesSystems.Box 1 2 F P ψ₁ ∧ ∀ g ∈ loc F P, (Θ g : A.R) = algebraMap _ _ (ψ' g : OE E')
def Chr : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (n : ℕ) (Z : Finset (Pl F))
  (χ : ∀ w : Pl F, (Fv w)ˣ →* Multiplicative (ZMod n)) (B : Finset ℕ), n.Prime → n ≠ 2 →
  (∀ w ∈ Z, ∀ y : (Fv w)ˣ, Valued.v ((y : Fv w) - 1) < 1 → χ w y = 1) →
  ∃ θ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Multiplicative (ZMod n), IsOpen (θ.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) ∧ (∀ a : Fˣ, θ (AutomorphicRepresentationsGL.principalIdele₂ F a).2 = 1) ∧
    (∀ w ∈ Z, ∀ y, θ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = χ w y) ∧ ∀ w ∉ Z, ∀ y : (Fv w)ˣ, θ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 ≠ 1 → Valued.v (y : Fv w) = 1 →
      ∃ r : ℕ, r.Prime ∧ r ∉ B ∧ qw w = r ∧ (∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → Ine P ≤ Gal F) ∧
        (∀ y : (Fv w)ˣ, Valued.v ((y : Fv w) - 1) < 1 → θ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1) ∧
        ∀ w' ∉ Z, w' ≠ w → (r : 𝓞 F) ∈ w'.asIdeal → ∀ y : (Fv w')ˣ, Valued.v (y : Fv w') = 1 → θ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w' y).2 = 1
def AdmEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X Z Av : Finset (Pl F)) (χ : ∀ w : Pl F, Fv w → (OE E')ˣ),
  PieceHypotheses ι ρb c w₀ X → Disjoint Z X → (∀ w ∈ Z, w ∉ UnitaryTraceFormula.ovP F l) → (∀ w ∈ Z, cP (E := F) w ≠ w) →
  (∀ w ∈ Z, ∃ n : ℕ, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ (∀ y, χ w y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧
    ∀ y, Valued.v (y - 1) < 1 → χ w y = 1) →
  ∃ θ R q, (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧ (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧
    q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧ Adm c X θ R ∧ Adm c X θ.sq R
def GaloisFamilyExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) θ R, PieceHypotheses ι ρb c w₀ X →
  IsLimitOfGL4CuspForms ι c w₀ X θ R → ∃ Θ J r σ t, GaloisFamily ι c w₀ X θ R Θ (J := J) r σ t
def Core : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X Av : Finset (Pl F)), PieceHypotheses ι ρb c w₀ X →
  ∃ ρ Z, CoreOut ι ρb c w₀ X ρ Z ∧ Disjoint Z Av
def Piece : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)), PolarisedDeformation.Lrg C l F → PieceHypotheses ι ρb c w₀ X → PcY D E' →
  Disjoint X D.B → ∃ ρ, PieceType₂ D ρb w₀ X c.T c.ev ρ
def Glue : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (𝔞 : Ideal D.T₀) (δ : ℕ), PolarisedDeformation.Lrg C l F → D.Ok → Res F E ρb → DegreeShiftingStatement ι D ρb 𝔞 δ →
  (∀ (E' : Cf l) (c : Pc D E') w₀ X, PieceHypotheses ι ρb c w₀ X → PcY D E' → Disjoint X D.B → ∃ ρ, PieceType₂ D ρb w₀ X c.T c.ev ρ) →
  TorsionLocalGlobalCompatibilityPGL2 D ρb 𝔞 (2 * δ)
end T
end LocalGlobalTorsion
end
end
section

namespace LocalGlobalTorsion.T
theorem main_of_glue_of_piece (hg : Glue) (hp : Piece) : Main2 := by
  obtain ⟨Cg, hg⟩ := hg
  obtain ⟨Cp, hp⟩ := hp
  refine ⟨max Cg Cp, ?_⟩
  intro l _ F _ _ ι E D ρb 𝔞 δ hL hok hres hds
  have mono : ∀ C, C ≤ max Cg Cp → PolarisedDeformation.Lrg C l F := fun C hC => ⟨lt_of_le_of_lt hC hL.1, hL.2⟩
  exact hg l F ι E D ρb 𝔞 δ (mono _ (le_max_left _ _)) hok hres hds
    (fun E' c w₀ X hP hY hX => hp l ι E E' F D ρb c w₀ X (mono _ (le_max_right _ _)) hP hY hX)
end LocalGlobalTorsion.T
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 40000

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}

theorem nilp (A : CompleteNoetherianLocalAlgebra E') [Finite A.R] : ∃ N, maximalIdeal A.R ^ N = ⊥ := by
  have := IsArtinianRing.isNilpotent_jacobson_bot (R := A.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at this
  obtain ⟨N, h⟩ := this
  exact ⟨N, by simpa using h⟩

section
variable {T₀ : Type} [CommRing T₀] [Algebra (OE E) T₀] {I : Type} [Finite I] (T : I → CompleteNoetherianLocalAlgebra E')
  (ev : ∀ i, T₀ →+* (T i).R)

def evP : T₀ →+* ((i : I) → (T i).R) := RingHom.pi ev
abbrev PieceQuotient : Type := T₀ ⧸ RingHom.ker (evP T ev)
def ιB : PieceQuotient T ev →+* ((i : I) → (T i).R) := RingHom.kerLift (evP T ev)
theorem ιB_inj : Function.Injective (ιB T ev) := RingHom.kerLift_injective _
theorem ιB_mk (x : T₀) (i : I) : ιB T ev (Ideal.Quotient.mk _ x) i = ev i x := rfl
def pr (i : I) : PieceQuotient T ev →+* (T i).R := (Pi.evalRingHom _ i).comp (ιB T ev)
theorem pieceProjection_mk (x : T₀) (i : I) : pr T ev i (Ideal.Quotient.mk _ x) = ev i x := rfl
theorem pieceQuotient_eq_zero_of_projections (x : PieceQuotient T ev) (h : ∀ i, pr T ev i x = 0) : x = 0 :=
  ιB_inj T ev (by rw [map_zero]; exact funext h)
def bI : Ideal (PieceQuotient T ev) := ⨅ i, (maximalIdeal (T i).R).comap (pr T ev i)
theorem mem_bI {x : PieceQuotient T ev} : x ∈ bI T ev ↔ ∀ i, pr T ev i x ∈ maximalIdeal (T i).R := by
  simp [bI]
theorem ker_evP_eq_iInf : RingHom.ker (evP T ev) = ⨅ i, RingHom.ker (ev i) := by
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_iInf]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

variable [∀ i, Finite (T i).R]
instance finite_pieceQuotient : Finite (PieceQuotient T ev) := Finite.of_injective _ (ιB_inj T ev)
theorem nontriv [Nonempty I] : Nontrivial (PieceQuotient T ev) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have := congrArg (pr T ev i) h
  simp at this
theorem bI_nil : ∃ N, bI T ev ^ N = ⊥ := by
  have h := fun i => nilp (T i)
  choose N hN using h
  obtain ⟨M, hM⟩ := Finite.exists_le N
  refine ⟨M, eq_bot_iff.2 fun x hx => (Submodule.mem_bot _).2 (pieceQuotient_eq_zero_of_projections T ev x fun i => ?_)⟩
  have h1 : bI T ev ^ M ≤ (maximalIdeal (T i).R ^ M).comap (pr T ev i) :=
    (Ideal.pow_right_mono (iInf_le _ i) M).trans (Ideal.le_comap_pow _ M)
  have h2 := h1 hx
  rw [Ideal.mem_comap] at h2
  have h3 : maximalIdeal (T i).R ^ M ≤ ⊥ := (hN i) ▸ Ideal.pow_le_pow_right (hM i)
  simpa using h3 h2

variable (hres : ∀ x : T₀, ∃ o : OE E, ∀ i, ev i (x - algebraMap _ _ o) ∈ maximalIdeal (T i).R)
  (hlam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ∀ i, ev i (algebraMap _ _ o) ∈ maximalIdeal (T i).R)
include hlam in
theorem algebraMap_mem_bI_of_norm_lt_one (o : OE E) (ho : ‖(o : Ql l)‖ < 1) : algebraMap _ (PieceQuotient T ev) o ∈ bI T ev :=
  (mem_bI T ev).2 fun i => by
    rw [← Ideal.Quotient.mk_algebraMap, pieceProjection_mk]; exact hlam o ho i
include hres in
theorem exists_sub_algebraMap_mem_bI (r : PieceQuotient T ev) : ∃ o : OE E, r - algebraMap _ (PieceQuotient T ev) o ∈ bI T ev := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨o, ho⟩ := hres x
  refine ⟨o, (mem_bI T ev).2 fun i => ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← map_sub, pieceProjection_mk]; exact ho i

def GluedCoefficientRing [Nonempty I] : CompleteNoetherianLocalAlgebra E :=
  have := nontriv T ev
  artinianCompleteLocal (B := PieceQuotient T ev) (bI_nil T ev).choose_spec (algebraMap_mem_bI_of_norm_lt_one T ev hlam) (exists_sub_algebraMap_mem_bI T ev hres)
theorem Ak_ring_eq_Bq [Nonempty I] : (GluedCoefficientRing T ev hres hlam).R = PieceQuotient T ev := rfl
theorem maximalIdeal_Ak_eq_bI [Nonempty I] : maximalIdeal (GluedCoefficientRing T ev hres hlam).R = bI T ev := by
  have := nontriv T ev
  exact artinianCompleteLocal_max (B := PieceQuotient T ev) (bI_nil T ev).choose_spec (algebraMap_mem_bI_of_norm_lt_one T ev hlam) (exists_sub_algebraMap_mem_bI T ev hres)
def evA [Nonempty I] : T₀ →ₐ[OE E] (GluedCoefficientRing T ev hres hlam).R := Ideal.Quotient.mkₐ (OE E) (RingHom.ker (evP T ev))
theorem evA_surjective [Nonempty I] : Function.Surjective (evA T ev hres hlam) := Ideal.Quotient.mkₐ_surjective (OE E) (RingHom.ker (evP T ev))
theorem ker_evA_eq_iInf [Nonempty I] : RingHom.ker (evA T ev hres hlam) = ⨅ i, RingHom.ker (ev i) := by
  rw [← ker_evP_eq_iInf]
  exact Ideal.Quotient.mkₐ_ker (OE E) (RingHom.ker (evP T ev))
def prA [Nonempty I] (i : I) : (GluedCoefficientRing T ev hres hlam).R →+* (T i).R := pr T ev i
theorem prA_evA [Nonempty I] (i : I) (x : T₀) : prA T ev hres hlam i (evA T ev hres hlam x) = ev i x := rfl
theorem eq_zero_of_forall_prA_eq_zero [Nonempty I] (x : (GluedCoefficientRing T ev hres hlam).R) (h : ∀ i, prA T ev hres hlam i x = 0) : x = 0 :=
  pieceQuotient_eq_zero_of_projections T ev x h
theorem mem_maximalIdeal_iff_forall_prA [Nonempty I] {x : (GluedCoefficientRing T ev hres hlam).R} :
    x ∈ maximalIdeal (GluedCoefficientRing T ev hres hlam).R ↔ ∀ i, prA T ev hres hlam i x ∈ maximalIdeal (T i).R := by
  rw [maximalIdeal_Ak_eq_bI]; exact mem_bI T ev
instance prA_loc [Nonempty I] (i : I) : IsLocalHom (prA T ev hres hlam i) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ maximalIdeal (GluedCoefficientRing T ev hres hlam).R := h
  exact ((mem_maximalIdeal_iff_forall_prA T ev hres hlam).1 h1 i) hx⟩
end
end LocalGlobalTorsion.T.RepresentationGluing
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
def cjT {A : Type} [CommRing A] (s : G) (Θ e : G → Aˣ) : G → Aˣ := fun g => e g * (Θ (s * g * s⁻¹))⁻¹
def Nin (F : Fld) [NumberField F] (S : Set (Pl F)) : Subgroup G :=
  Subgroup.closure {n | ∃ w ∈ S, ∃ P, TameTaylorWilesSystems.Ov w P ∧ n ∈ Ine P ⊓ Gal F}
def ConjugationActionOnPlaces : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (s : G), s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F →
  (∀ g ∈ Gal F, s * g * s⁻¹ ∈ Gal F) ∧ s * s ∈ Gal F ∧ ∀ (w : Pl F) (P : Ideal Zb), TameTaylorWilesSystems.Ov w P →
    TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) ∧ (∀ φ, IsFrob F P φ → IsFrob F (s • P) (s * φ * s⁻¹)) ∧
    ∀ n ∈ Ine P ⊓ Gal F, s * n * s⁻¹ ∈ Ine (s • P) ⊓ Gal F
def GalP : Prop := ∀ (F : Fld) [NumberField F] (h : G) (w : Pl F) (P : Ideal Zb), h ∈ Gal F → TameTaylorWilesSystems.Ov w P →
  TameTaylorWilesSystems.Ov w (h • P) ∧ ∀ n ∈ Ine P ⊓ Gal F, h * n * h⁻¹ ∈ Ine (h • P) ⊓ Gal F
def CyclotomicCharacterLocallyConstant : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T : CompleteNoetherianLocalAlgebra E) (H : Subgroup G), Finite T.R →
  (∀ g, IsUnit (PolarisedDeformation.integralCyclotomicChar E g)) ∧ (∀ g h, PolarisedDeformation.integralCyclotomicChar E (g * h) = PolarisedDeformation.integralCyclotomicChar E g * PolarisedDeformation.integralCyclotomicChar E h) ∧
  LcOn H fun g => algebraMap (OE E) T.R (PolarisedDeformation.integralCyclotomicChar E g)
def CharacterValuesAtFrobenius₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E'))
  (Θ : G → c.T.Rˣ) (s : G) (e : G → c.T.Rˣ) (w : Pl F) (P : Ideal Zb) (φ : G), PieceHypotheses ι ρb c w₀ X →
  IsArtinGaloisCharacter F Θ (c.eta θ) → s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F → IsHom (Gal F) e → IsInvSqCyclotomic E' e → w ∉ D.B ∪ X →
  cP (E := F) w ≠ w → θ.Unr w → θ.Unr (cP (E := F) w) → TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
  algebraMap (OE E') c.T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) * (qw w : c.T.R) = 1 ∧ Θ φ⁻¹ = c.eta θ w (D.ϖ w) ∧
  (cjT s Θ e φ⁻¹ : c.T.R) = (qw w : c.T.R) ^ 2 * (((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) : c.T.R)
def InertV : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E'))
  (Θ : G → c.T.Rˣ) (s : G) (e : G → c.T.Rˣ) (v : Pl F) (P : Ideal Zb) (n : G), PieceHypotheses ι ρb c w₀ X →
  IsArtinGaloisCharacter F Θ (c.eta θ) → s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F → IsHom (Gal F) e → IsInvSqCyclotomic E' e → v ∉ X →
  v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ≠ v → TameTaylorWilesSystems.Ov v P → n ∈ Ine P ⊓ Gal F →
  Valued.v (TameTaylorWilesSystems.rc v P n) = 1 ∧ (Θ n : c.T.R) = algebraMap (OE E') c.T.R (θ.loc v (TameTaylorWilesSystems.rc v P n) : OE E') ∧ e n = 1 ∧
  (θ.Unr (cP (E := F) v) → cjT s Θ e n = 1)
def RamEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (θ : RC F (OE E')) (q : Pl F), (∃ n : ℕ, ¬ l ∣ n ∧ ∀ a, θ.η a ^ n = 1) → ¬ θ.Unr q → q ∉ UnitaryTraceFormula.ovP F l →
  ∃ (P : Ideal Zb) (τ : G) (N : ℕ) (ζ : OE E'), TameTaylorWilesSystems.Ov q P ∧ τ ∈ Ine P ⊓ Gal F ∧ 1 < N ∧ ¬ l ∣ N ∧
    IsPrimitiveRoot ζ N ∧ ((θ.loc q (TameTaylorWilesSystems.rc q P τ) : (OE E')ˣ) : OE E') = ζ
def TraceInertiaInvariant : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E'))
  (R : Finset (Pl F)) (Θ : G → c.T.Rˣ) (J : Type) (r : J → Rep 4 (Ol l)) (σ : J → D.S →+* Ol l) (t : G → c.T.R)
  (v : Pl F) (P : Ideal Zb) (n g : G), PieceHypotheses ι ρb c w₀ X → GaloisFamily ι c w₀ X θ R Θ r σ t → v ∉ D.Y ∪ X ∪ R →
  v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ∉ UnitaryTraceFormula.ovP F l → TameTaylorWilesSystems.Ov v P → n ∈ Ine P ⊓ Gal F → g ∈ Gal F → t (g * n) = t g
def TraceOneEqFour : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E'))
  (R : Finset (Pl F)) (Θ : G → c.T.Rˣ) (J : Type) (r : J → Rep 4 (Ol l)) (σ : J → D.S →+* Ol l) (t : G → c.T.R),
  FiniteDimensional ℚ_[l] E' → Finite c.T.R → GaloisFamily ι c w₀ X θ R Θ r σ t → t 1 = 4
def ExS : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F], ∃ s, s ∈ Gal (PolarisedDeformation.kp F) ∧ s ∉ Gal F
end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.GeometricFrobeniusDensity
section mat
variable {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
def sym2 : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 + M 1 1 * M 2 2 - M 1 2 * M 2 1
     + M 0 0 * M 3 3 - M 0 3 * M 3 0 + M 1 1 * M 3 3 - M 1 3 * M 3 1 + M 2 2 * M 3 3 - M 2 3 * M 3 2
def sym3 : R :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0
     + M 0 0 * M 1 1 * M 3 3 - M 0 0 * M 1 3 * M 3 1 - M 0 1 * M 1 0 * M 3 3 + M 0 1 * M 1 3 * M 3 0 + M 0 3 * M 1 0 * M 3 1 - M 0 3 * M 1 1 * M 3 0
     + M 0 0 * M 2 2 * M 3 3 - M 0 0 * M 2 3 * M 3 2 - M 0 2 * M 2 0 * M 3 3 + M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 2 0 * M 3 2 - M 0 3 * M 2 2 * M 3 0
     + M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1
def sym4 : R :=
  M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1
     - M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0
     + M 0 2 * M 1 0 * M 2 1 * M 3 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0
     - M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0
theorem charpoly_eq : M.charpoly = X ^ 4 + C (-(M 0 0 + M 1 1 + M 2 2 + M 3 3)) * X ^ 3 + C (sym2 M) * X ^ 2 +
    C (-sym3 M) * X + C (sym4 M) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, sym2, sym3, sym4, Matrix.charmatrix_apply, Matrix.submatrix_apply,
    map_add, map_sub, map_neg, map_mul]
  simp [Fin.succAbove, Matrix.diagonal, Fin.sum_univ_succ, Matrix.one_apply]
  ring
theorem coeff_three : M.charpoly.coeff 3 = -(M 0 0 + M 1 1 + M 2 2 + M 3 3) := by
  rw [charpoly_eq]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
theorem coeff_two : M.charpoly.coeff 2 = sym2 M := by
  rw [charpoly_eq]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
theorem trace_eq : M.trace = -M.charpoly.coeff 3 := by
  rw [coeff_three, neg_neg]; simp [Matrix.trace, Fin.sum_univ_succ]; ring
theorem trace_sq : (M * M).trace = M.charpoly.coeff 3 ^ 2 - (M.charpoly.coeff 2 + M.charpoly.coeff 2) := by
  rw [coeff_three, coeff_two]
  simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply, sym2]
  ring
end mat
variable {l : ℕ} [Fact l.Prime]
theorem coeff_of (ι : Ql l ≃+* ℂ) {r : Rep 4 (Ol l)} {g : G} {H : ℂ[X]}
    (h : (gen r g).val.charpoly.map ι.toRingHom = H) {b : Ol l} {i : ℕ} (hb : ι b = H.coeff i) :
    (r g).val.charpoly.coeff i = b := by
  have e : (gen r g).val = (r g).val.map (algebraMap (Ol l) (Ql l)) := rfl
  rw [e, Matrix.charpoly_map, Polynomial.map_map] at h
  rw [← h, coeff_map] at hb
  exact Subtype.ext (ι.injective hb).symm
section clo
variable {E : Cf l} {T : CompleteNoetherianLocalAlgebra E} {A B J : Type} {y : A → T.R} {z : B → T.R} {vy : J → A → Ol l} {vz : J → B → Ol l}
theorem satisfiesPointRelations_subst (S : B → MvPolynomial A (Ol l)) (h : SatisfiesPointRelations T y vy)
    (h1 : ∀ j b, MvPolynomial.eval (vy j) (S b) = vz j b)
    (h2 : ∀ (R : Type) [CommRing R] (u : Ol l →+* R) (v : T.R →+* R), Cmp T u v → ∀ b,
      MvPolynomial.eval₂ u (fun a => v (y a)) (S b) = v (z b)) : SatisfiesPointRelations T z vz := by
  intro R _ u v hc Q hQ
  have e := h R u v hc (MvPolynomial.bind₁ S Q) (fun j => by
    have := MvPolynomial.eval₂Hom_bind₁ (RingHom.id (Ol l)) (vy j) S Q
    have e' : (fun i => MvPolynomial.eval₂Hom (RingHom.id (Ol l)) (vy j) (S i)) = vz j := funext fun b => h1 j b
    rw [e'] at this
    exact this.trans (hQ j))
  have := MvPolynomial.eval₂Hom_bind₁ u (fun a => v (y a)) S Q
  have e' : (fun i => MvPolynomial.eval₂Hom u (fun a => v (y a)) (S i)) = fun a => v (z a) :=
    funext fun b => h2 R u v hc b
  rw [e'] at this
  exact this.symm.trans e
end clo
section eta
variable {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}
def productRayClassCharacter (c : Pc D E') (θ : RC F (OE E')) : RC F c.T.R where
  η := c.ψ.η * (Units.map (algebraMap (OE E') c.T.R).toMonoidHom).comp θ.η
  op := Subgroup.isOpen_mono (H₁ := c.ψ.η.ker ⊓ θ.η.ker) (fun a h => by
    have h1 : c.ψ.η a = 1 := h.1
    have h2 : θ.η a = 1 := h.2
    simp [MonoidHom.mem_ker, h1, h2]) (by simpa [Subgroup.coe_inf] using c.ψ.op.inter θ.op)
  triv a := by simp [c.ψ.triv a, θ.triv a]
theorem productRayClassCharacter_loc (c : Pc D E') (θ : RC F (OE E')) : (productRayClassCharacter c θ).loc = c.eta θ := by
  funext w y
  by_cases h : y = 0
  · simp [RC.loc, Pc.eta, h]
  · simp [RC.loc, Pc.eta, h, productRayClassCharacter]
end eta
end LocalGlobalTorsion.T.GeometricFrobeniusDensity
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
variable {F : Fld} [NumberField F]

def vex (w : Pl F) (y : Fv w) : ℤ :=
  if h : y = 0 then 0 else -Multiplicative.toAdd (WithZero.unzero ((Valuation.ne_zero_iff _).2 h : Valued.v y ≠ 0))

theorem valued_eq_exp_neg_valExp {w : Pl F} {y : Fv w} (h : y ≠ 0) : Valued.v y = WithZero.exp (-vex w y) := by
  have hv : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 h
  simp only [vex, dif_neg h, neg_neg]
  exact (WithZero.coe_unzero hv).symm

theorem valuationExponent_eq {w : Pl F} {y : Fv w} (h : y ≠ 0) {k : ℤ} (hk : Valued.v y = WithZero.exp (-k)) : vex w y = k := by
  have := (valued_eq_exp_neg_valExp h).symm.trans hk
  have := WithZero.exp_injective this
  omega

theorem valuationExponent_mul {w : Pl F} {y z : Fv w} (hy : y ≠ 0) (hz : z ≠ 0) : vex w (y * z) = vex w y + vex w z := by
  refine valuationExponent_eq (mul_ne_zero hy hz) ?_
  rw [map_mul, valued_eq_exp_neg_valExp hy, valued_eq_exp_neg_valExp hz, ← WithZero.exp_add]
  congr 1; ring

theorem valExp_eq_zero_of_valued_eq_one {w : Pl F} {y : Fv w} (h : Valued.v y = 1) : vex w y = 0 := by
  have hy : y ≠ 0 := fun e => by simp [e] at h
  refine valuationExponent_eq hy ?_
  rw [h, neg_zero, WithZero.exp_zero]

theorem valuationExponent_uniformizer {w : Pl F} {y : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif y) : vex w (y : Fv w) = 1 := valuationExponent_eq y.ne_zero h

theorem v_one_of {w : Pl F} {y : Fv w} (h : Valued.v (y - 1) < 1) : Valued.v y = 1 := by
  have e : y = (y - 1) + 1 := by ring
  have h' : Valued.v (y - 1) < Valued.v (1 : Fv w) := by rw [map_one]; exact h
  rw [e, Valuation.map_add_eq_of_lt_right _ h', map_one]

def chi {M : Type} [Group M] (w : Pl F) (u : M) : ∀ v : Pl F, Fv v → M := fun v y => if v = w then u ^ vex v y else 1

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
namespace AdmissibleCharacterExistence
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

structure Base (c : Pc D E') (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)) : Prop where
  ord : ∃ n : ℕ, ¬ l ∣ n ∧ ∀ a, θ.η a ^ n = 1
  tame : ∀ w y, Valued.v (y - 1) < 1 → θ.loc w y = 1
  unr : ∀ w ∉ R, θ.Unr w
  cj : ∀ w ∈ R, cP (E := F) w ∈ R ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l ∧ w ∉ X

def AdmissibleGenericity (c : Pc D E') (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)) : Prop :=
  ∀ B : Finset ℕ, ∃ q : ℕ, q.Prime ∧ q ∉ B ∧ (∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Dec P ≤ Gal F) ∧
    ∀ w ∈ UnitaryTraceFormula.ovP F q, w ∉ D.B ∪ X ∪ R ∧ ∃ α : Fin 4 → kl l, IsGenericQuadruple (q : kl l) α ∧
      ∀ i, Rsd c.T ((c.P4 θ w).coeff i) ((∏ j, (Polynomial.X - C (α j))).coeff i)

def NoncongruenceProperty (c : Pc D E') (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)) : Prop :=
  ∀ (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (Z : Finset (Pl F)), IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) → ∃ w ∉ D.B ∪ X ∪ R ∪ Z,
    cP (E := F) w ≠ w ∧ (∃ a : Fˣ, ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (D.ϖ w)).2 ∈ U) ∧ qw w ≡ 1 [MOD l] ∧
    ∃ H : (kl l)[X], (∀ i, Rsd c.T ((c.P4 θ w).coeff i) (H.coeff i)) ∧ H.eval 1 ≠ 0

theorem adm_mk {c : Pc D E'} {X : Finset (Pl F)} {θ : RC F (OE E')} {R : Finset (Pl F)} (hb : Base c X θ R)
    (hg : AdmissibleGenericity c X θ R) (hn : NoncongruenceProperty c X θ R) : Adm c X θ R :=
  ⟨hb.ord, hb.tame, hb.unr, hb.cj, hg, hn⟩

theorem loc_sq {A : Type} [CommRing A] (θ : RC F A) (w : Pl F) (y : Fv w) : θ.sq.loc w y = θ.loc w y ^ 2 := by
  unfold RC.loc
  split_ifs <;> simp [RC.sq]

theorem base_sq {c : Pc D E'} {X : Finset (Pl F)} {θ : RC F (OE E')} {R : Finset (Pl F)} (hb : Base c X θ R) :
    Base c X θ.sq R := by
  obtain ⟨n, hn, h⟩ := hb.ord
  refine ⟨⟨n, hn, fun a => ?_⟩, fun w y hy => ?_, fun w hw y hy => ?_, hb.cj⟩
  · show (θ.η a ^ 2) ^ n = 1
    rw [← pow_mul, mul_comm, pow_mul, h a, one_pow]
  · rw [loc_sq, hb.tame w y hy, one_pow]
  · rw [loc_sq, hb.unr w hw y hy, one_pow]


def Tw (ρb : Rep 2 (kl l)) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)) : Prop :=
  ∃ (r : ℕ) (q : Pl F), r.Prime ∧ r ≠ l ∧ r ≠ 53 ∧ qw q = r ∧ q ∈ R ∧
    (∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → Ine P ≤ Gal F ∧ ∀ g ∈ Ine P, ρb g = 1) ∧
    (∀ w : Pl F, (r : 𝓞 F) ∈ w.asIdeal → w ∉ X ∧ (w ≠ q → θ.Unr w)) ∧
    ∃ u : Fv q, Valued.v u = 1 ∧ ∀ k : ℕ, θ.loc q u ^ k = 1 → 53 ∣ k

theorem tw_sq {ρb : Rep 2 (kl l)} {X : Finset (Pl F)} {θ : RC F (OE E')} {R : Finset (Pl F)} (h : Tw ρb X θ R) :
    Tw ρb X θ.sq R := by
  obtain ⟨r, q, hr, hrl, hr53, hq, hqR, hI, hU, u, hu, h53⟩ := h
  refine ⟨r, q, hr, hrl, hr53, hq, hqR, hI, fun w hw => ⟨(hU w hw).1, fun hne y hy => ?_⟩, u, hu, fun k hk => ?_⟩
  · rw [loc_sq, (hU w hw).2 hne y hy, one_pow]
  · rw [loc_sq, ← pow_mul] at hk
    have h2 := h53 _ hk
    exact (Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 53 2)).1 h2

theorem adm_of_parts {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X Z Av : Finset (Pl F)}
    {χ : ∀ w : Pl F, Fv w → (OE E')ˣ} (hP : PieceHypotheses ι ρb c w₀ X)
    (hth : ∃ (θ : RC F (OE E')) (R : Finset (Pl F)) (q : Pl F), (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧
      (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧ q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧
      Base c X θ R ∧ Tw ρb X θ R)
    (hgen : ∀ (θ : RC F (OE E')) (R : Finset (Pl F)), PieceHypotheses ι ρb c w₀ X → Base c X θ R → Tw ρb X θ R → AdmissibleGenericity c X θ R)
    (hnoc : ∀ (θ : RC F (OE E')) (R : Finset (Pl F)), PieceHypotheses ι ρb c w₀ X → Base c X θ R → NoncongruenceProperty c X θ R) :
    ∃ (θ : RC F (OE E')) (R : Finset (Pl F)) (q : Pl F), (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧
      (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧ q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧
      Adm c X θ R ∧ Adm c X θ.sq R := by
  obtain ⟨θ, R, q, h1, h2, h3, h4, h5, h6, hb, htw⟩ := hth
  exact ⟨θ, R, q, h1, h2, h3, h4, h5, h6, adm_mk hb (hgen θ R hP hb htw) (hnoc θ R hP hb),
    adm_mk (base_sq hb) (hgen _ R hP (base_sq hb) (tw_sq htw)) (hnoc _ R hP (base_sq hb))⟩

def ThetaEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X Z Av : Finset (Pl F)) (χ : ∀ w : Pl F, Fv w → (OE E')ˣ),
  PieceHypotheses ι ρb c w₀ X → Disjoint Z X → (∀ w ∈ Z, w ∉ UnitaryTraceFormula.ovP F l) → (∀ w ∈ Z, cP (E := F) w ≠ w) →
  (∀ w ∈ Z, ∃ n : ℕ, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ (∀ y, χ w y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧
    ∀ y, Valued.v (y - 1) < 1 → χ w y = 1) →
  ∃ (θ : RC F (OE E')) (R : Finset (Pl F)) (q : Pl F), (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧
    (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧ q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧
    Base c X θ R ∧ Tw ρb X θ R
def GenEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)),
  PieceHypotheses ι ρb c w₀ X → Base c X θ R → Tw ρb X θ R → AdmissibleGenericity c X θ R
def NoncongruenceExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)),
  PieceHypotheses ι ρb c w₀ X → Base c X θ R → NoncongruenceProperty c X θ R
def SplitDeg1 : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (w : Pl F), (qw w).Prime →
  (∀ P : Ideal Zb, P.IsMaximal → ((qw w : ℕ) : Zb) ∈ P → Ine P ≤ Gal F) → cP (E := F) w ≠ w
def PrimeEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] [IsCMField F] (ρb : Rep 2 (kl l)),
  Res F E ρb → ∀ B : Finset ℕ, ∃ (r : ℕ) (q : Pl F), r.Prime ∧ r ∉ B ∧ r ≡ 1 [MOD 53] ∧ qw q = r ∧
    ∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → Ine P ≤ Gal F ∧ ∀ g ∈ Ine P, ρb g = 1
def TameCharacterOrder53 : Prop := ∀ (F : Fld) [NumberField F] (q : Pl F), (qw q).Prime → qw q ≡ 1 [MOD 53] →
  ∃ χ : (Fv q)ˣ →* Multiplicative (ZMod 53), (∀ y : (Fv q)ˣ, Valued.v ((y : Fv q) - 1) < 1 → χ y = 1) ∧
    ∃ u : (Fv q)ˣ, Valued.v (u : Fv q) = 1 ∧ χ u ≠ 1

theorem admEx_of (h1 : ThetaEx) (h2 : GenEx) (h3 : NoncongruenceExists) : T.AdmEx := by
  intro l _ ι E E' F _ _ D ρb c w₀ X Z Av χ hP hZX hZl hZc hχ
  exact adm_of_parts hP (h1 l ι E E' F D ρb c w₀ X Z Av χ hP hZX hZl hZc hχ)
    (fun θ R hP hb ht => h2 l ι E E' F D ρb c w₀ X θ R hP hb ht) (fun θ R hP hb => h3 l ι E E' F D ρb c w₀ X θ R hP hb)

end AdmissibleCharacterExistence
end LocalGlobalTorsion
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
namespace AdmissibleCharacterExistence
set_option linter.unusedSectionVars false
variable {F : Fld} [NumberField F]

def homOf {K : Type} [Field K] {A : Type} [CommGroup A] (f : K → A)
    (h : ∀ y z, y ≠ 0 → z ≠ 0 → f (y * z) = f y * f z) : Kˣ →* A where
  toFun y := f y
  map_one' := by
    have e := h 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  map_mul' y z := by simpa using h y z y.ne_zero z.ne_zero

theorem homOf_apply {K : Type} [Field K] {A : Type} [CommGroup A] (f : K → A)
    (h : ∀ y z, y ≠ 0 → z ≠ 0 → f (y * z) = f y * f z) (y : Kˣ) : homOf f h y = f y := rfl

def iota {R : Type} [CommRing R] {ζ : Rˣ} {n : ℕ} (h : IsPrimitiveRoot ζ n) : Multiplicative (ZMod n) →* Rˣ :=
  (Subgroup.zpowers ζ).subtype.comp (AddMonoidHom.toMultiplicativeLeft h.zmodEquivZPowers.toAddMonoidHom)

theorem iota_inj {R : Type} [CommRing R] {ζ : Rˣ} {n : ℕ} (h : IsPrimitiveRoot ζ n) : Function.Injective (iota h) := by
  intro a b e
  exact Multiplicative.toAdd.injective (h.zmodEquivZPowers.injective (Additive.toMul.injective (Subtype.val_injective e)))

def dlog {R M : Type} [CommRing R] [Monoid M] {ζ : Rˣ} {n : ℕ} (h : IsPrimitiveRoot ζ n) (f : M →* Rˣ)
    (hf : ∀ y, f y ∈ Subgroup.zpowers ζ) : M →* Multiplicative (ZMod n) :=
  (AddMonoidHom.toMultiplicativeRight h.zmodEquivZPowers.symm.toAddMonoidHom).comp (f.codRestrict _ hf)

theorem iota_dlog {R M : Type} [CommRing R] [Monoid M] {ζ : Rˣ} {n : ℕ} (h : IsPrimitiveRoot ζ n) (f : M →* Rˣ)
    (hf : ∀ y, f y ∈ Subgroup.zpowers ζ) (y : M) : iota h (dlog h f hf y) = f y := by
  simp [iota, dlog, AddMonoidHom.toMultiplicativeLeft, AddMonoidHom.toMultiplicativeRight]

theorem mem_zpowers_of_pow_eq_one {R : Type} [CommRing R] [IsDomain R] {ζ x : Rˣ} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot ζ n)
    (hx : x ^ n = 1) : x ∈ Subgroup.zpowers ζ := by
  obtain ⟨i, -, e⟩ := (IsPrimitiveRoot.coe_units_iff.2 h).eq_pow_of_pow_eq_one
    (show (x : R) ^ n = 1 by rw [← Units.val_pow_eq_pow_val, hx, Units.val_one])
  exact ⟨i, Units.ext (by simpa using e)⟩

theorem prim_of {M : Type} [CommMonoid M] {x : M} {n : ℕ} (hn : n.Prime) (hx : x ^ n = 1) (h1 : x ≠ 1) :
    IsPrimitiveRoot x n := by
  have d := orderOf_dvd_of_pow_eq_one hx
  rcases hn.eq_one_or_self_of_dvd _ d with e | e
  · exact absurd (orderOf_eq_one_iff.1 e) h1
  · exact e ▸ IsPrimitiveRoot.orderOf x

def rcProd {A : Type} [CommRing A] (s : Finset ℕ) (θs : ℕ → RC F A) : RC F A where
  η := ∏ n ∈ s, (θs n).η
  op := by
    have ho : IsOpen (⋂ n ∈ s, ((θs n).η.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) := isOpen_biInter_finset fun n _ => (θs n).op
    have hsub : (⋂ n ∈ s, ((θs n).η.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) ⊆ ((∏ n ∈ s, (θs n).η).ker : Set _) := by
      intro a ha
      simp only [Set.mem_iInter, SetLike.mem_coe, MonoidHom.mem_ker] at ha ⊢
      rw [MonoidHom.finsetProd_apply]
      exact Finset.prod_eq_one ha
    have h1 : (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) ∈ ⋂ n ∈ s, ((θs n).η.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) :=
      Set.mem_iInter₂.2 fun n _ => (θs n).η.map_one
    exact Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (ho.mem_nhds h1) hsub)
  triv a := by rw [MonoidHom.finsetProd_apply]; exact Finset.prod_eq_one fun n _ => (θs n).triv a

theorem loc_prod {A : Type} [CommRing A] (s : Finset ℕ) (θs : ℕ → RC F A) (w : Pl F) (y : Fv w) :
    (rcProd s θs).loc w y = ∏ n ∈ s, (θs n).loc w y := by
  unfold RC.loc
  split_ifs <;> simp [rcProd, MonoidHom.finsetProd_apply]

end AdmissibleCharacterExistence
end LocalGlobalTorsion
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace LocalGlobalTorsion.T
namespace RayClassIdeleCharacter
variable {F : Fld} [NumberField F] {A : Type} [CommRing A]
def mu (η : RC F A) : WeilDeligneTheory.IdeleGroup₄ F →* Aˣ := η.η.comp (MonoidHom.snd _ _)
lemma mu_open (η : RC F A) : IsOpen ((mu η).ker : Set (WeilDeligneTheory.IdeleGroup₄ F)) :=
  η.op.preimage continuous_snd
lemma mu_principal_idele (η : RC F A) (u : Fˣ) : mu η (WeilDeligneTheory.principalIdele₄ F u) = 1 := η.triv u
lemma atF_localIdele (w : TameTaylorWilesSystems.Pl F) (b : (TameTaylorWilesSystems.Fv w)ˣ) : WeilDeligneTheory.IsLocalIdeleAtFinitePlace w b (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w b) := by
  refine ⟨rfl, AutomorphicRepresentationsGL.ev_update_self w 1 b.val, fun v hv => AutomorphicRepresentationsGL.ev_update_ne hv 1 b.val⟩
end RayClassIdeleCharacter
open RayClassIdeleCharacter
theorem cft_holds : RayClassGaloisCharacters := fun F _ _ A _ η hA => by
  have : Finite Aˣ := Finite.of_injective _ Units.val_injective
  have hc : WeilDeligneTheory.CFT := ClassFieldsTheory.classFieldTheory_of_reciprocity
  obtain ⟨χ, N, hN, h1, h2⟩ := WeilDeligneTheory.F.hecke_surj hc (mu η) (mu_open η) inferInstance (mu_principal_idele η)
  let _ : TopologicalSpace Aˣ := ⊥
  have : DiscreteTopology Aˣ := ⟨rfl⟩
  have h3 : Continuous χ := continuous_of_continuousAt_one χ (by
    rw [ContinuousAt, map_one, nhds_discrete Aˣ, Filter.tendsto_pure]
    exact (Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf (Gal F))
      (fun g hg => MonoidHom.mem_ker.2 (h1 g (Subgroup.mem_subgroupOf.1 hg))) ((isOpen_Gal N).preimage continuous_subtype_val)).mem_nhds (one_mem _))
  refine ⟨fun g => if h : g ∈ Gal F then χ ⟨g, h⟩ else 1, fun a ha b hb => ?_, ⟨N, hN, fun g hg u hu hN' => ?_⟩,
    fun w P g hO hg hr => ?_⟩
  · simp only [ha, hb, mul_mem ha hb, dif_pos]
    exact map_mul χ ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [hg, mul_mem hg hu, dif_pos]
    rw [show (⟨g * u, mul_mem hg hu⟩ : Gal F) = ⟨g, hg⟩ * ⟨u, hu⟩ from rfl, map_mul, h1 ⟨u, hu⟩ hN', mul_one]
  · have hgF : g ∈ Gal F := hg.2
    have hW : g ∈ (WeilDeligneTheory.Pt.mk F inferInstance w P hO.1 hO.2).W := by
      by_contra hn
      exact hr (by simp [TameTaylorWilesSystems.rc, hO, WeilDeligneTheory.subgroupExtendByZero₃, hn])
    have e : TameTaylorWilesSystems.rc w P g = ((WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk F inferInstance w P hO.1 hO.2) ⟨g, hW⟩ : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) := by
      simp [TameTaylorWilesSystems.rc, hO, WeilDeligneTheory.subgroupExtendByZero₃, hW]
    have k := WeilDeligneTheory.F.hecke_loc hc h3 w P hO.1 hO.2 ⟨g, hW⟩ ⟨g, hgF⟩ _ rfl (atF_localIdele w _)
    rw [h2] at k
    simp only [hgF, dif_pos, RC.loc, hr, dite_false]
    have e2 : Units.mk0 (TameTaylorWilesSystems.rc w P g) hr = WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk F inferInstance w P hO.1 hO.2) ⟨g, hW⟩ := Units.ext e
    rw [e2, ← k]
    rfl
end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T.GaloisCharacterChoice
variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} {E : Cf l}

lemma res_pow (fd : FiniteDimensional ℚ_[l] E) (a : (OE E)ˣ) :
    ∃ e : ℕ, 0 < e ∧ ‖(((a : OE E) : Ql l)) ^ e - 1‖ < 1 := by
  obtain ⟨f, -, -, -, i, -, mm⟩ := LocalLiftingRing.oEx l E fd
  have : Finite (rs E).range := f
  let b : ((rs E).range)ˣ := Units.map (rs E).rangeRestrict.toMonoidHom a
  have ho : IsOfFinOrder b := isOfFinOrder_of_finite b
  obtain ⟨m, m0, hm⟩ : ∃ m : ℕ, 0 < m ∧ b ^ m = 1 := ⟨orderOf b, ho.orderOf_pos, pow_orderOf_eq_one b⟩
  refine ⟨m, m0, ?_⟩
  have h2 : rs E ((a : OE E) ^ m - 1) = 0 := by
    have := congrArg (fun u : ((rs E).range)ˣ => ((u : (rs E).range) : kl l)) hm
    simpa [b, sub_eq_zero, map_sub] using this
  have h3 : ((a : OE E) ^ m - 1) ∈ maximalIdeal (OE E) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (hu.map (rs E)).ne_zero h2
  simpa using (mm _).1 h3

lemma isClosed_coefficientRing (fd : FiniteDimensional ℚ_[l] E) : IsClosed {x : Ql l | x ∈ OE E} := by
  have : FiniteDimensional ℚ_[l] E.toSubmodule := fd
  have c1 : IsClosed (E.toSubmodule : Set (Ql l)) := E.toSubmodule.complete_of_finiteDimensional.isClosed
  have c2 : IsClosed (Metric.closedBall (0 : Ql l) 1) := Metric.isClosed_closedBall
  convert c1.inter c2 using 1
  ext x
  simp [mem_coefficientRing_iff]

lemma le_of_norm_entry_le_one_by_one {c : ℝ} {X : B.Mx l 1} (h : ‖X 0 0‖ ≤ c) : B.EntrywiseNormLe c X := fun i j => by
  rwa [Subsingleton.elim i 0, Subsingleton.elim j 0]

lemma ent_mul (X Y : B.Mx l 1) : (X * Y) 0 0 = X 0 0 * Y 0 0 := by
  simp [Matrix.mul_apply]

theorem ex_unr (fd : FiniteDimensional ℚ_[l] E) (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {φ : G}
    (hφ : IsFrob k P φ) (a : (OE E)ˣ) : ∃ u : G → (OE E)ˣ, IsHom (loc k P) u ∧ u φ = a ∧
      (∀ σ ∈ Ine P ⊓ Gal k, u σ = 1) ∧ ∀ ε > 0, ∃ N : Fld, FiniteDimensional ℚ N ∧
        ∀ g ∈ loc k P, g ∈ Gal N → ‖((u g : OE E) : Ql l) - 1‖ ≤ ε := by
  set x : Ql l := ((a : OE E) : Ql l) with hx
  have x1 : ‖x‖ ≤ 1 := (mem_coefficientRing_iff.1 (a : OE E).2).2
  have xO : ∀ m : ℕ, x ^ m ∈ OE E := fun m => pow_mem (a : OE E).2 m
  obtain ⟨e, e0, he⟩ := res_pow fd a
  let M : Ol l → B.Mx l 1 := fun _ => Matrix.diagonal fun _ => x
  have Mp : ∀ s (m : ℕ), M s ^ m = Matrix.diagonal fun _ => x ^ m := fun s m => by
    simp only [M, Matrix.diagonal_pow]; rfl
  have cl : ‖(l : Ql l)‖ ≤ max ‖(l : Ql l)‖ ‖x ^ e - 1‖ := le_max_left _ _
  have c1 : max ‖(l : Ql l)‖ ‖x ^ e - 1‖ < 1 := max_lt B.norm_p he
  obtain ⟨W, w1, w2, w3, w4⟩ := B.unrFam hk hP hφ M (fun s => le_of_norm_entry_le_one_by_one (by simpa [M] using x1)) e0 cl c1
    fun s => le_of_norm_entry_le_one_by_one (by rw [Mp s]; simpa using le_max_right _ _)
  let f : G → Ql l := fun g => W 0 g 0 0
  have fm : ∀ b ∈ loc k P, ∀ c ∈ loc k P, f (b * c) = f b * f c := fun b hb c hc => by
    simp only [f, w1 0 b hb c hc, ent_mul]
  have fφ : f φ = x := by simp [f, w2, M]
  have fi : ∀ σ ∈ Ine P ⊓ Gal k, f σ = 1 := fun σ hσ => by simp [f, w3 0 σ hσ]
  have f1 : f 1 = 1 := fi 1 (one_mem _)
  have ap : ∀ ε > 0, ∃ (d : G → ℕ) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g ∈ loc k P, ‖f g - x ^ d g‖ ≤ ε) ∧
      ∀ g ∈ loc k P, g ∈ Gal N → d g = 0 := fun ε he => by
    obtain ⟨d, N, a1, a2, a3⟩ := w4 ε he
    refine ⟨d, N, a1, fun g hg => ?_, a3⟩
    have := a2 g hg 0 0 0
    rw [Matrix.sub_apply, Mp 0] at this
    simpa [f] using this
  have fO : ∀ g ∈ loc k P, f g ∈ OE E := fun g hg => by
    refine (isClosed_coefficientRing fd).closure_subset_iff.2 (Set.Subset.refl _) (Metric.mem_closure_iff.2 fun ε he => ?_)
    obtain ⟨d, N, -, a2, -⟩ := ap (ε / 2) (by positivity)
    refine ⟨x ^ d g, xO _, ?_⟩
    rw [dist_eq_norm]
    exact (a2 g hg).trans_lt (by linarith)
  let u : G → (OE E)ˣ := fun g => if h : g ∈ loc k P then
    ⟨⟨f g, fO g h⟩, ⟨f g⁻¹, fO _ (inv_mem h)⟩,
      Subtype.ext (by show f g * f g⁻¹ = 1; rw [← fm _ h _ (inv_mem h), mul_inv_cancel, f1]),
      Subtype.ext (by show f g⁻¹ * f g = 1; rw [← fm _ (inv_mem h) _ h, inv_mul_cancel, f1])⟩ else 1
  have uv : ∀ g ∈ loc k P, ((u g : OE E) : Ql l) = f g := fun g hg => by simp [u, hg]
  have hf := B.frob_loc hk hP hφ
  refine ⟨u, fun b hb c hc => Units.ext (Subtype.ext ?_), Units.ext (Subtype.ext ?_), fun σ hσ => Units.ext (Subtype.ext ?_),
    fun ε he => ?_⟩
  · simp only [Units.val_mul]
    show ((u (b * c) : OE E) : Ql l) = ((u b : OE E) : Ql l) * ((u c : OE E) : Ql l)
    rw [uv _ (mul_mem hb hc), uv _ hb, uv _ hc, fm b hb c hc]
  · rw [uv _ hf, fφ]
  · rw [uv _ (B.mem_loc_of_mem_inertia hσ), fi σ hσ]; rfl
  · obtain ⟨d, N, a1, a2, a3⟩ := ap ε he
    refine ⟨N, a1, fun g hg hN => ?_⟩
    rw [uv g hg]
    simpa [a3 g hg hN] using a2 g hg
end LocalGlobalTorsion.T.GaloisCharacterChoice
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField IsDedekindDomain
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.GaloisCharacterChoice
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {E : Cf l}

lemma rc_open {A : Type} [CommRing A] (η : RC F A) (w : Pl F) :
    ∃ M : ℕ, ∀ y : (Fv w)ˣ, Valued.v ((y : Fv w) - 1) ≤ WithZero.exp (-(M : ℤ)) → η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1 := by
  have o : IsOpen {y : (Fv w)ˣ | η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1} :=
    η.op.preimage (continuous_snd.comp (AutomorphicRepresentationsGL.continuous_localIdeleInclusion w))
  have h1 : (1 : (Fv w)ˣ) ∈ {y : (Fv w)ˣ | η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1} := by
    show η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w 1).2 = 1
    have : AutomorphicRepresentationsGL.localIdeleEmbedding₂ w 1 = 1 := (AutomorphicRepresentationsGL.jIH w).map_one
    rw [this]; simp
  obtain ⟨V, hV, e⟩ := (Units.isEmbedding_val₀.isInducing.isOpen_iff).1 o
  have mV : (1 : Fv w) ∈ V := by
    have : (1 : (Fv w)ˣ) ∈ Units.val ⁻¹' V := e ▸ h1
    simpa using this
  have h2 : (fun y : Fv w => y + 1) ⁻¹' V ∈ nhds (0 : Fv w) :=
    (continuous_add_right (1 : Fv w)).continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds mV)
  obtain ⟨n, hn⟩ := WeilDeligneTheory.F.small w h2
  refine ⟨n.natAbs, fun y hy => ?_⟩
  have h3 := hn ((y : Fv w) - 1) (hy.trans (WithZero.exp_le_exp.2 (by omega)))
  have : y ∈ Units.val ⁻¹' V := by simpa using h3
  rw [e] at this
  exact this

lemma v_nat (w : Pl F) {n : ℕ} (h : (n : 𝓞 F) ∉ w.asIdeal) : Valued.v ((n : Fv w)) = 1 := by
  have h3 : ((n : ℕ) : Fv w) = algebraMap F (Fv w) (algebraMap (𝓞 F) F (n : 𝓞 F)) := by simp
  have h4 : ∀ e : F, Valued.v (algebraMap F (Fv w) e) = w.valuation F e :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w
  rw [h3, h4]
  exact le_antisymm (w.valuation_le_one _) (not_lt.1 fun c => h ((w.valuation_lt_one_iff_mem _).1 c))

lemma natCast_notMem_asIdeal_of_not_dvd {w : Pl F} (hl : (l : 𝓞 F) ∈ w.asIdeal) {n : ℕ} (hn : ¬ l ∣ n) : (n : 𝓞 F) ∉ w.asIdeal := by
  intro hm
  have c : IsCoprime (l : ℤ) (n : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (((Fact.out : l.Prime).coprime_iff_not_dvd).2 hn)
  obtain ⟨a, b, e⟩ := c.map (Int.castRingHom (𝓞 F))
  have : (1 : 𝓞 F) ∈ w.asIdeal := by
    rw [← e]
    simp only [eq_intCast, Int.cast_natCast]
    exact add_mem (Ideal.mul_mem_left _ _ hl) (Ideal.mul_mem_left _ _ hm)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

lemma alg_zero {A : Type} [CommRing A] [Algebra (OE E) A] {t : ℕ} (ht : (l : A) ^ t = 0) (o : OE E)
    (h : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ t) : algebraMap (OE E) A o = 0 := by
  have l0 : (l : Ql l) ≠ 0 := B.p_ne
  have lE : ((l : Ql l) ^ t) ≠ 0 := pow_ne_zero _ l0
  have zm : (o : Ql l) / (l : Ql l) ^ t ∈ OE E := mem_coefficientRing_iff.2 ⟨div_mem (mem_coefficientRing_iff.1 o.2).1 (pow_mem (natCast_mem E l) t), by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ (by simpa using h) (by positivity)⟩
  have e : o = (l : OE E) ^ t * ⟨_, zm⟩ := Subtype.ext (by
    push_cast
    field_simp)
  rw [e, map_mul, map_pow, map_natCast, ht, zero_mul]

lemma nil_l (A : CompleteNoetherianLocalAlgebra E) [Finite A.R] : ∃ t : ℕ, (l : A.R) ^ t = 0 := by
  have nil : IsNilpotent (maximalIdeal A.R) := by
    have := IsArtinianRing.isNilpotent_jacobson_bot (R := A.R)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
  obtain ⟨t, ht⟩ := nil
  have m : (l : A.R) ∈ maximalIdeal A.R := by
    have := A.lam (l : OE E) (by simpa using B.norm_p (p := l))
    simpa using this
  refine ⟨t, ?_⟩
  have := Ideal.pow_mem_pow m t
  rw [ht] at this
  simpa using this

lemma eps_appr (M : ℕ) (hM : 0 < M) (g : G) : ∃ n : ℕ, ¬ l ∣ n ∧ ‖eps l g - n‖ ≤ ‖(l : Ql l)‖ ^ M := by
  let c : ℤ_[l]ˣ := cyclotomicCharacter Qb l g.toRingEquiv
  have e : eps l g = algebraMap ℚ_[l] (Ql l) (((c : ℤ_[l]) : ℚ_[l])) := rfl
  have h := PadicInt.appr_spec M (c : ℤ_[l])
  refine ⟨(c : ℤ_[l]).appr M, fun hd => ?_, ?_⟩
  · have d1 : (l : ℤ_[l]) ∣ (c : ℤ_[l]) - ((c : ℤ_[l]).appr M : ℤ_[l]) :=
      (dvd_pow_self _ hM.ne').trans (Ideal.mem_span_singleton.1 h)
    have d2 : (l : ℤ_[l]) ∣ (((c : ℤ_[l]).appr M : ℕ) : ℤ_[l]) := by exact_mod_cast (Nat.cast_dvd_cast hd)
    have d3 : (l : ℤ_[l]) ∣ (c : ℤ_[l]) := by simpa using dvd_add d1 d2
    exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit d3 c.isUnit)
  · have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 h
    have e2 : eps l g - (((c : ℤ_[l]).appr M : ℕ) : Ql l) =
        algebraMap ℚ_[l] (Ql l) ((((c : ℤ_[l]) - (((c : ℤ_[l]).appr M : ℕ) : ℤ_[l]) : ℤ_[l])) : ℚ_[l]) := by
      rw [e]; simp
    have e3 : ‖(l : Ql l)‖ = (l : ℝ)⁻¹ := by
      have : (l : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
      rw [this, norm_algebraMap', Padic.norm_p]
    rw [e2, norm_algebraMap', e3, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact h2

lemma loc_u {A : Type} [CommRing A] (η : RC F A) (w : Pl F) (y : (Fv w)ˣ) : η.loc w y = η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 := by
  rw [RC.loc, dif_neg y.ne_zero, Units.mk0_val]

section
variable {A : CompleteNoetherianLocalAlgebra E} {ψ : RC F A.R} {θ : RC F (OE E)} {Θ : G → A.Rˣ} {w : Pl F} {P : Ideal Zb} {k : ℕ}

lemma inertia_value_mul_epsO_pow_eq_one [Finite A.R] (hcyc : Cyc) (hov : TameTaylorWilesSystems.Ov w P) (hl : (l : Zb) ∈ P) (hdec : Dec P ≤ Gal F) (hθ : θ.Unr w)
    (hn : ∀ n : ℕ, ¬ l ∣ n → (ψ.loc w (n : Fv w) : A.R) * (n : A.R) ^ k = 1)
    (art : IsArtinGaloisCharacter F Θ (fun v y => ψ.loc v y * Units.map (algebraMap (OE E) A.R).toMonoidHom (θ.loc v y)))
    {σ : G} (hσ : σ ∈ Ine P ⊓ Gal F) : (Θ σ : A.R) * algebraMap (OE E) A.R (PolarisedDeformation.integralCyclotomicChar E σ) ^ k = 1 := by
  obtain ⟨t, ht⟩ := nil_l (l := l) A
  obtain ⟨M₀, hM⟩ := rc_open ψ w
  obtain ⟨n, n1, n2⟩ := eps_appr (l := l) (M₀ + t + 1) (by omega) σ
  have hc := hcyc l F w P σ n (M₀ + t + 1) hov hl hdec hσ n2
  set y := TameTaylorWilesSystems.rc w P σ with hy
  have lw : (l : 𝓞 F) ∈ w.asIdeal := by
    rw [← hov.2]
    show algebraMap (𝓞 F) Zb (l : 𝓞 F) ∈ P
    simpa using hl
  have vn : Valued.v ((n : Fv w)) = 1 := v_nat w (natCast_notMem_asIdeal_of_not_dvd lw n1)
  have lt1 : WithZero.exp (-((M₀ + t + 1 : ℕ) : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    push_cast; omega
  have vy : Valued.v y = 1 := by
    have e : y = (n : Fv w) + (y - n) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [vn]; exact hc.trans_lt lt1), vn]
  have y0 : y ≠ 0 := fun e => by simp [e] at vy
  have n0 : (n : Fv w) ≠ 0 := fun e => by simp [e] at vn
  have z1 : ψ.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y y0 * (Units.mk0 (n : Fv w) n0)⁻¹)).2 = 1 := hM _ (by
    have e : ((Units.mk0 y y0 * (Units.mk0 (n : Fv w) n0)⁻¹ : (Fv w)ˣ) : Fv w) - 1 = (y - n) * (n : Fv w)⁻¹ := by
      simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
      field_simp
    rw [e, map_mul, map_inv₀, vn, inv_one, mul_one]
    refine hc.trans (WithZero.exp_le_exp.2 ?_)
    push_cast; omega)
  have e1 : ψ.loc w y = ψ.loc w n := by
    have a1 : Units.mk0 y y0 = (Units.mk0 y y0 * (Units.mk0 (n : Fv w) n0)⁻¹) * Units.mk0 (n : Fv w) n0 := by simp
    rw [show y = ((Units.mk0 y y0 : (Fv w)ˣ) : Fv w) from rfl, loc_u,
      show (n : Fv w) = ((Units.mk0 (n : Fv w) n0 : (Fv w)ˣ) : Fv w) from rfl, loc_u]
    conv_lhs => rw [a1, AutomorphicRepresentationsGL.localIdeleInclusion_mul, Prod.snd_mul, map_mul, z1, one_mul]
  have e2 : Θ σ = ψ.loc w n := by
    have a : Θ σ = ψ.loc w y * Units.map (algebraMap (OE E) A.R).toMonoidHom (θ.loc w y) :=
      art.2.2 w P σ hov (B.mem_loc_of_mem_inertia hσ) y0
    rw [a, hθ y vy, map_one, mul_one, e1]
  have e3 : algebraMap (OE E) A.R (PolarisedDeformation.integralCyclotomicChar E σ) = (n : A.R) := by
    have := alg_zero (E := E) ht (PolarisedDeformation.integralCyclotomicChar E σ - (n : OE E)) (by
      have : ((PolarisedDeformation.integralCyclotomicChar E σ - (n : OE E) : OE E) : Ql l) = eps l σ - n := by simp [PolarisedDeformation.integralCyclotomicChar]
      rw [this]
      exact n2.trans (pow_le_pow_of_le_one (norm_nonneg _) B.norm_p.le (by omega)))
    rw [map_sub, map_natCast, sub_eq_zero] at this
    exact this
  rw [e2, e3]
  exact hn n n1

lemma frob_val (fd : FiniteDimensional ℚ_[l] E) (val : ∀ a, ∃ o : OE E, (ψ.η a : A.R) = algebraMap _ _ o) (hov : TameTaylorWilesSystems.Ov w P)
    (art : IsArtinGaloisCharacter F Θ (fun v y => ψ.loc v y * Units.map (algebraMap (OE E) A.R).toMonoidHom (θ.loc v y)))
    {φ : G} (hφ : IsFrob F P φ) (hf : φ ∈ loc F P) : ∃ b : (OE E)ˣ, Θ φ = Units.map (algebraMap (OE E) A.R).toMonoidHom b := by
  have hW : φ ∈ (WeilDeligneTheory.Pt.mk F inferInstance w P hov.1 hov.2).W := WeilDeligneTheory.mem_weilGroup_of_isFrob hφ
  have e : TameTaylorWilesSystems.rc w P φ = ((WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk F inferInstance w P hov.1 hov.2) ⟨φ, hW⟩ : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) := by
    simp [TameTaylorWilesSystems.rc, hov, WeilDeligneTheory.subgroupExtendByZero₃, hW]
  have y0 : TameTaylorWilesSystems.rc w P φ ≠ 0 := by rw [e]; exact Units.ne_zero _
  have a1 : Θ φ = ψ.loc w (TameTaylorWilesSystems.rc w P φ) * Units.map (algebraMap (OE E) A.R).toMonoidHom (θ.loc w (TameTaylorWilesSystems.rc w P φ)) :=
    art.2.2 w P φ hov hf y0
  obtain ⟨-, -, -, -, i, -, mm⟩ := LocalLiftingRing.oEx l E fd
  obtain ⟨o, ho⟩ := val (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 _ y0)).2
  have ou : IsUnit o := by
    by_contra h
    have m1 := A.lam o ((mm o).1 ((mem_maximalIdeal _).2 h))
    rw [← ho] at m1
    exact (mem_maximalIdeal _).1 m1 (Units.isUnit _)
  obtain ⟨o', rfl⟩ := ou
  refine ⟨o' * θ.loc w (TameTaylorWilesSystems.rc w P φ), ?_⟩
  rw [a1, map_mul]
  congr 1
  refine Units.ext ?_
  rw [RC.loc, dif_neg y0]
  exact ho
end
end LocalGlobalTorsion.T.GaloisCharacterChoice
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
def IsAttachedGaloisRep {F : Fld} [NumberField F] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (Pi : Cusp F (Fin 4)) (r : Rep 4 (Ol l)) : Prop :=
  IsRep (Gal F) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) ∧ ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l → (Pi.loc w).Sph →
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat (Pi.loc w)))
namespace T
def GaloisIwahoriEigenvectorWeilRep : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
  (r : Rep 4 (Ol l)) (w : Pl F) (P : Ideal Zb) (ϖ : (Fv w)ˣ) (χ : Fin 4 → Fv w → Ql l) (y : _) (U : ℕ → Ql l),
  AutomorphicTensorProduct.IsUnramifiedCMField F → UnitaryTraceFormula.Coh 0 Pi → IsAttachedGaloisRep ι Pi r → TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P → cP (E := F) w ≠ w → TameTaylorWilesSystems.Unif ϖ →
  (∀ i, TameTaylorWilesSystems.IsTameChar w (χ i)) → y ≠ 0 → y ∈ TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (χ i z)) →
  (∀ j ≤ 4, U j ≠ 0 ∧ TameTaylorWilesSystems.hkR (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (χ i z))
    (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 j)) y = ι (U j) • y) →
  (∀ i j, i ≠ j → (∃ z, Valued.v z = 1 ∧ χ i z ≠ χ j z) ∨ (qw w : Ql l) * ((qw w : Ql l) ^ i.val * U (i + 1) / U i) ≠
    (qw w : Ql l) ^ j.val * U (j + 1) / U j) →
  TameTaylorWilesSystems.PSg w P r ϖ χ fun i => (qw w : Ql l) ^ i.val * U (i + 1) / U i
def GaloisIwahoriU1EigenvectorWeilRep : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
  (r : Rep 4 (Ol l)) (w : Pl F) (P : Ideal Zb) (ϖ : (Fv w)ˣ) (χ : Fin 4 → Fv w → Ql l) (y : _) (u : Ql l),
  AutomorphicTensorProduct.IsUnramifiedCMField F → UnitaryTraceFormula.Coh 0 Pi → IsAttachedGaloisRep ι Pi r → TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P → cP (E := F) w ≠ w → TameTaylorWilesSystems.Unif ϖ →
  (∀ i, TameTaylorWilesSystems.IsTameChar w (χ i)) → y ≠ 0 → y ∈ TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (χ i z)) →
  TameTaylorWilesSystems.hkR (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (χ i z))
    (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 1)) y = ι u • y →
  (∀ i j, i ≠ j → ∃ z, Valued.v z = 1 ∧ χ i z ≠ χ j z) → ∃ c, c 0 = u ∧ TameTaylorWilesSystems.PSg w P r ϖ χ c
def RtU : Prop := ∀ (l : ℕ) [Fact l.Prime] (z c : Fin 4 → Ol l), 8 < l → (∃ N, 0 < N ∧ ∀ i, z i ^ N = 1 ∧ c i ^ N = 1) →
  (∀ n : ℕ, ∃ x : Ol l, ∑ i, z i ^ n - ∑ i, c i ^ n = (l : Ol l) * x) →
  (Finset.univ.val.map z) = Finset.univ.val.map c
def FsI : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
  (w : Pl F) (χ : Fin 4 → Fv w → Ql l) (a : Fin 4 → ℕ) (κ : Fv w → ZMod l) (S : Finset (Pl F)),
  UnitaryTraceFormula.IsLargeCMField F 5 → AutomorphicTensorProduct.IsUnramifiedCMField F → (∀ v ∈ UnitaryTraceFormula.ovP F l, cP (E := F) v ≠ v) → UnitaryTraceFormula.Coh 0 Pi → UnitaryTraceFormula.SphIn Pi → cP (E := F) w ≠ w → w ∉ UnitaryTraceFormula.ovP F l →
  (∀ i, TameTaylorWilesSystems.IsTameChar w (χ i)) → (∀ i z, ‖χ i z‖ ≤ 1) → TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (χ i z)) ≠ ⊥ →
  (∀ y z, Valued.v y = 1 → Valued.v z = 1 → κ (y * z) = κ y + κ z) → (∃ y, Valued.v y = 1 ∧ κ y ≠ 0) →
  (∀ y, Valued.v (y - 1) < 1 → κ y = 0) → w ∈ S → (∀ v ∈ S, cP (E := F) v ∈ S) → UnitaryTraceFormula.ovP F l ⊆ S →
  (∀ v ∉ S, (Pi.loc v).Sph) →
  ∃ (J : Type) (_ : Finite J) (Pi' : J → Cusp F (Fin 4)) (ζ : J → Ol l) (b : J → UnitaryTraceFormula.Ix 4 S → Ol l) (b₀ : UnitaryTraceFormula.Ix 4 S → Ol l),
    UnitaryTraceFormula.IsEv ι (fun v => AutomorphicTensorProduct.sat (Pi.loc v)) b₀ ∧
    (∀ j, UnitaryTraceFormula.Coh 0 (Pi' j) ∧ UnitaryTraceFormula.SphIn (Pi' j) ∧ (∀ v ∉ S, ((Pi' j).loc v).Sph) ∧
      UnitaryTraceFormula.IsEv ι (fun v => AutomorphicTensorProduct.sat ((Pi' j).loc v)) (b j) ∧ ζ j ^ l = 1 ∧ ζ j ≠ 1 ∧
      TameTaylorWilesSystems.Iso ((Pi' j).loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z =>
        ι (χ i z * ((ζ j : Ql l) ^ (a i * (κ z).val)))) ≠ ⊥) ∧
    ∀ Q : MvPolynomial (Option (UnitaryTraceFormula.Ix 4 S)) (Ol l), (∀ j, MvPolynomial.eval (fun o => o.elim (ζ j) (b j)) Q = 0) →
      (l : Ol l) ∣ MvPolynomial.eval (fun o => o.elim 1 b₀) Q
def GaloisInertiaSeparatedBlocks : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] [IsCMField F] (Pi : Cusp F (Fin 4))
  (r : Rep 4 (Ol l)) (w : Pl F) (P : Ideal Zb) (χ : Fin 4 → Fv w → Ql l), 8 < l → UnitaryTraceFormula.IsLargeCMField F 5 → AutomorphicTensorProduct.IsUnramifiedCMField F → (∀ v ∈ UnitaryTraceFormula.ovP F l, cP (E := F) v ≠ v) →
  UnitaryTraceFormula.Coh 0 Pi → UnitaryTraceFormula.SphIn Pi → (∃ S : Finset (Pl F), ∀ v ∉ S, (Pi.loc v).Sph) → IsAttachedGaloisRep ι Pi r → TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P →
  cP (E := F) w ≠ w → qw w ≡ 1 [MOD l] → (∀ i, TameTaylorWilesSystems.IsTameChar w (χ i)) → (∀ i z, ‖χ i z‖ ≤ 1) →
  (∀ i j, i.val < 2 → 2 ≤ j.val → ∃ z, Valued.v z = 1 ∧ ‖χ i z - χ j z‖ = 1) →
  TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (χ i z)) ≠ ⊥ →
  ∀ g ∈ Ine P ⊓ Gal F, (gen r g).val.charpoly = ∏ i, (X - C (χ i (TameTaylorWilesSystems.rc w P g)))
def IhOf2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (X J : Type) (x : X → T.R) t
  (r : J → Rep 4 (Ol l)) val (ρ₁ ρ₂ : Rep 2 T.R) (g : G) (D : Fin 2 → X) (b : kl l), Std k T → Fam (Gal k) T 4 x t r val →
  Blk (Gal k) T t ρ₁ ρ₂ → g ∈ Gal k →
  (∀ j, ∃ c₂ c₃ : Ol l, residue _ c₂ = b ∧ residue _ c₃ = b ∧ (r j g).val.charpoly =
    (Polynomial.X - C (val j (D 0))) * (Polynomial.X - C (val j (D 1))) * (Polynomial.X - C c₂) * (Polynomial.X - C c₃)) →
  (∀ i j, residue _ (val j (D i)) ≠ b) →
  (∀ o : OE E, rs E o = b → IsUnit ((ρ₁ g).val.charpoly.eval (algebraMap _ T.R o))) →
  (ρ₁ g).val.charpoly = (Polynomial.X - C (x (D 0))) * (Polynomial.X - C (x (D 1)))
end T
end LocalGlobalTorsion
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T

def RootOfUnityExtension : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (n : ℕ), FiniteDimensional ℚ_[l] E → 0 < n →
  ∃ E₁ : Cf l, E ≤ E₁ ∧ FiniteDimensional ℚ_[l] E₁ ∧ ∃ ζ : OE E₁, IsPrimitiveRoot ζ n

def TameCharacterExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (w : Pl F) (n : ℕ) (ζ : OE E),
  n.Prime → n ≠ l → Ideal.absNorm w.asIdeal ≡ 1 [MOD n] → IsPrimitiveRoot ζ n →
  ∃ χ : Fv w → (OE E)ˣ, (∀ y, χ y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → χ (y * z) = χ y * χ z) ∧
    (∀ y, Valued.v (y - 1) < 1 → χ y = 1) ∧ ∃ y, Valued.v y = 1 ∧ rs E (χ y : OE E) ≠ 1

def ReciprocityOnInertia : Prop := ∀ (F : Fld) [NumberField F] (w : Pl F) (P : Ideal Zb), TameTaylorWilesSystems.Ov w P →
  (∀ g ∈ Ine P ⊓ Gal F, Valued.v (TameTaylorWilesSystems.rc w P g) = 1) ∧
    ∀ y : Fv w, Valued.v y = 1 → ∃ g ∈ Ine P ⊓ Gal F, TameTaylorWilesSystems.rc w P g = y

def LgW : Prop := ∀ (F : Fld) [NumberField F] (w : Pl F) (P : Ideal Zb) (φ : G) (ϖ : (Fv w)ˣ),
  TameTaylorWilesSystems.Ov w P → IsFrob F P φ → TameTaylorWilesSystems.Unif ϖ → ∃ φ' ∈ loc F P, TameTaylorWilesSystems.rc w P φ' = ϖ ∧ φ'⁻¹ * φ⁻¹ ∈ Ine P ⊓ Gal F

def CyclotomicTrivialOnInertia : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∉ P →
  ∀ g ∈ Ine P, rs E (PolarisedDeformation.integralCyclotomicChar E g) = 1

def CyclotomicUnitValues : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (g h : G),
  IsUnit (PolarisedDeformation.integralCyclotomicChar E g) ∧ PolarisedDeformation.integralCyclotomicChar E (g * h) = PolarisedDeformation.integralCyclotomicChar E g * PolarisedDeformation.integralCyclotomicChar E h

def LgS : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F], PolarisedDeformation.CM (PolarisedDeformation.kp F) F → ∃ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F

def TriangularDiagonalIntegral : Prop := ∀ (l : ℕ) [Fact l.Prime] (r : Rep 4 (Ol l)) (X : GL (Fin 4) (Ql l)) (g : G),
  (cj X (gen r) g).val.BlockTriangular id → ∀ i, (cj X (gen r) g).val i i ∈ Ol l

def LocalCharactersTame : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F] (D : PGL2HeckeData F E)
  (θ : RC F (OE E')) (σ : D.S →+* Ol l) (w : Pl F) (κ : Fv w ≃+* Fv (cP (E := F) w)), D.Ok →
  (∀ z, Valued.v (κ z) = Valued.v z) → (∀ v y, Valued.v (y - 1) < 1 → θ.loc v y = 1) →
  (∀ i, TameTaylorWilesSystems.IsTameChar w (iwahoriCharacterGL4 D θ σ w κ i)) ∧ ∀ v (y z : Fv v), y ≠ 0 → z ≠ 0 → θ.loc v (y * z) = θ.loc v y * θ.loc v z

def PlaceOverExists : Prop := ∀ (F : Fld) [NumberField F] (l : ℕ), l.Prime → ∃ w : Pl F, w ∈ UnitaryTraceFormula.ovP F l

def InertiaNormal : Prop := ∀ (F : Fld) (P : Ideal Zb) (g i : G), g ∈ loc F P → i ∈ Ine P ⊓ Gal F → g⁻¹ * i * g ∈ Ine P ⊓ Gal F

def ResidualDiagonalCharacters : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (r : Rep 4 (Ol l)) (X : GL (Fin 4) (Ql l)) (φ : G) (I : Subgroup G),
  IsHom (Gal F) r → φ ∈ Gal F → I ≤ Gal F → (∀ a b, a ≠ b → (cj X (gen r) φ).val a b = 0) →
  (∀ g ∈ I, ∀ a b, a ≠ b → (cj X (gen r) g).val a b = 0) →
  ∃ x : Fin 4 → G → kl l, (∀ k, x k 1 = 1) ∧
    (∀ k, ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∀ h ∈ Submonoid.closure (insert φ (I : Set G)),
      x k (g * h) = x k g * x k h) ∧
    (∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∑ k, x k g = residue (Ol l) (r g).val.trace) ∧
    ∀ g ∈ Submonoid.closure (insert φ (I : Set G)), ∀ k, ∃ a : Ol l, (a : Ql l) = (cj X (gen r) g).val k k ∧
      x k g = residue (Ol l) a

end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
def ThirdPlaceExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F], UnitaryTraceFormula.IsLargeCMField F 5 →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F) →
  ∀ w₀ ∈ UnitaryTraceFormula.ovP F l, ∃ w₁ ∈ UnitaryTraceFormula.ovP F l, w₁ ≠ w₀ ∧ w₁ ≠ cP (E := F) w₀
def Zeta53 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E →
  ∃ E₁ : Cf l, E ≤ E₁ ∧ FiniteDimensional ℚ_[l] E₁ ∧ ∃ ζ : OE E₁, IsPrimitiveRoot ζ 53
def CovWDescC : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l) (C : CompleteNoetherianLocalAlgebra E) (I : Type) [Finite I] [Nonempty I]
  (T : I → CompleteNoetherianLocalAlgebra E') (p : ∀ i, C.R →+* (T i).R) (H : Subgroup G) (n : ℕ) (ρb : Rep n (kl l))
  (S : Rep n (Ol l) → Prop) (R : Rep n C.R) (ρ : ∀ i, Rep n (T i).R) (X : ∀ i, GL (Fin n) (T i).R),
  E ≤ E' → FiniteDimensional ℚ_[l] E → FiniteDimensional ℚ_[l] E' → Finite C.R → (∀ i, Finite (T i).R) →
  (∀ x, (∀ i, p i x = 0) → x = 0) → (∀ x, x ∈ maximalIdeal C.R ↔ ∀ i, p i x ∈ maximalIdeal (T i).R) →
  (∀ i (o : OE E) (o' : OE E'), (o : Ql l) = o' → p i (algebraMap _ _ o) = algebraMap _ _ o') →
  (∀ s s' : Rep n (Ol l), IsRep H s → IsRep H s' → (∃ Z : GL (Fin n) (Ql l), ∀ g ∈ H, gen s' g = Z * gen s g * Z⁻¹) →
    S s → S s') →
  IsLift E H ρb (maximalIdeal C.R) R →
  (∀ i, ∀ g ∈ H, ρ i g = X i * Matrix.GeneralLinearGroup.map (p i) (R g) * (X i)⁻¹) →
  (∀ i, Cov H ρb S (T i) (ρ i)) → DerivedPatching.CoveredByFlatLiftAfterInjection H ρb S C R
def LargeSplit : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (P : Ideal Zb), P.IsMaximal →
  (l : Zb) ∈ P → Dec P ≤ Gal F → Large E F P
end LocalGlobalTorsion.T.RepresentationGluing
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T
namespace GaloisCharacterChoice
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {E : Cf l}

def integersToAlgClosureIntegers (E : Cf l) : OE E →+* Ol l where
  toFun x := ⟨x, x.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def cyclotomicCharacterUnit (E : Cf l) (g : G) : (OE E)ˣ :=
  ⟨PolarisedDeformation.integralCyclotomicChar E g, PolarisedDeformation.integralCyclotomicChar E g⁻¹, Subtype.ext (by
    show eps l g * eps l g⁻¹ = 1
    rw [← GaloisComparison.eps_mul, mul_inv_cancel, GaloisComparison.eps_one]), Subtype.ext (by
    show eps l g⁻¹ * eps l g = 1
    rw [← GaloisComparison.eps_mul, inv_mul_cancel, GaloisComparison.eps_one])⟩

lemma cyclotomicCharacterUnit_mul (a b : G) : cyclotomicCharacterUnit E (a * b) = cyclotomicCharacterUnit E a * cyclotomicCharacterUnit E b :=
  Units.ext (Subtype.ext (GaloisComparison.eps_mul l a b))

lemma integersToAlgClosureIntegers_cyclotomicCharacterUnit (g : G) : Units.map (integersToAlgClosureIntegers E).toMonoidHom (cyclotomicCharacterUnit E g) = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g :=
  Units.ext (Subtype.ext (WeilDeligneTheory.A.coe_integralCyclotomicCharacter g).symm)

lemma gen_c1 (χ : G → (Ol l)ˣ) (g : G) : (gen (PolarisedDeformation.c1 χ) g).val 0 0 = ((χ g : Ol l) : Ql l) := by
  simp [gen, TensorProductLifting.diagonalCharacters_val₂]

lemma isCh_of_isHom_of_continuous {H : Subgroup G} {f : G → (Ol l)ˣ} (h : IsHom H f)
    (hc : ∀ ε > 0, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ‖((f g : Ol l) : Ql l) - 1‖ ≤ ε) :
    TensorProductLifting.IsCh H f := by
  refine ⟨h, ?_⟩
  let Fn : G → Ql l := fun g => ((f g : Ol l) : Ql l)
  have fm : ∀ a ∈ H, ∀ b ∈ H, Fn (a * b) = Fn a * Fn b := fun a ha b hb => by simp [Fn, h a ha b hb]
  have f1 : Fn 1 = 1 := by simp [Fn, h.one]
  have h1 : ContinuousWithinAt Fn H 1 := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, fN, hN⟩ := hc (ε / 2) (by positivity)
    have := fN
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Gal N).mem_nhds (one_mem _)), self_mem_nhdsWithin] with g hg hg'
    rw [f1, dist_eq_norm]
    exact (hN g hg' hg).trans_lt (by linarith)
  intro g hg
  have h2 : ContinuousWithinAt (fun y => Fn g * Fn (g⁻¹ * y)) H g := by
    refine continuousWithinAt_const.mul ?_
    exact ContinuousWithinAt.comp_of_eq (f := fun y => g⁻¹ * y) h1 (by fun_prop)
      (fun y hy => H.mul_mem (H.inv_mem hg) hy) (by simp)
  have h3 : ∀ y ∈ H, Fn y = Fn g * Fn (g⁻¹ * y) := fun y hy => by
    rw [← fm _ hg _ (H.mul_mem (H.inv_mem hg) hy), mul_inv_cancel_left]
  exact h2.congr h3 (h3 g hg)

theorem box_of {P : Ideal Zb} {k : ℕ} (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    {χ : G → (Ol l)ˣ} (hc : TensorProductLifting.IsCh (loc F P) χ) (hk : k ≤ 2)
    (hi : ∀ g ∈ Ine P ⊓ Gal F, χ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ))) : TameTaylorWilesSystems.Box 1 2 F P (PolarisedDeformation.c1 χ) := by
  obtain ⟨c, d⟩ := AutomorphicRepresentationsGL.LB.cyclotomicPowRep_crystalline_deRham PadicHodge.padicHodgeFacts_holds fd (-(k : ℤ)) hP hl
  have t : LocalLiftingRing.At l F P := ⟨fd, hP, hl⟩
  have := PadicHodge.laws'.ine 1 l F P (fun _ => χ) (fun _ g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ))) t (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hc)
    (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _) (fun _ g hg => hi g hg) c
  refine ⟨this.1, _, this.2 _ d, fun j _ a ha => ?_⟩
  simp only [neg_neg, Multiset.mem_singleton] at ha
  subst ha
  omega
end GaloisCharacterChoice
open GaloisCharacterChoice

theorem psiL_of_cyc (hcyc : Cyc) : LocalTwistIsCrystalline := by
  intro l _ E' F _ _ A ψ θ Θ w P k fd fin hov hl hdec hk hθ val hn art
  have hP := hov.1
  have hF : FiniteDimensional ℚ F := inferInstance
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hf := B.frob_loc hF hP hφ
  obtain ⟨b, hb⟩ := frob_val fd val hov art hφ hf
  obtain ⟨u, u1, u2, u3, u4⟩ := ex_unr fd hF hP hφ (b * cyclotomicCharacterUnit E' φ ^ k)
  let ψ' : G → (OE E')ˣ := fun g => (cyclotomicCharacterUnit E' g)⁻¹ ^ k * u g
  let χ : G → (Ol l)ˣ := fun g => Units.map (integersToAlgClosureIntegers E').toMonoidHom (ψ' g)
  have hχ : χ = fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ)) * Units.map (integersToAlgClosureIntegers E').toMonoidHom (u g) := funext fun g => by
    simp only [χ, ψ', map_mul, map_pow, map_inv, integersToAlgClosureIntegers_cyclotomicCharacterUnit, zpow_neg, zpow_natCast, inv_pow]
  have cu : TensorProductLifting.IsCh (loc F P) fun g => Units.map (integersToAlgClosureIntegers E').toMonoidHom (u g) :=
    isCh_of_isHom_of_continuous (fun a ha c hc => by simp only [u1 a ha c hc, map_mul]) fun ε he => by
      obtain ⟨N, fN, hN⟩ := u4 ε he
      exact ⟨N, fN, hN⟩
  have cχ : TensorProductLifting.IsCh (loc F P) χ := by
    rw [hχ]
    exact WeilDeligneTheory.A.isWeilCharacter_mul (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _) cu
  have rψ : IsRep (loc F P) (PolarisedDeformation.c1 χ) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => cχ
  have hi : ∀ g ∈ Ine P ⊓ Gal F, χ g = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-(k : ℤ)) := fun g hg => by
    rw [hχ]
    simp [u3 g hg]
  have hΘ : IsHom (loc F P) Θ := fun a ha c hc => art.1 a ha.2 c hc.2
  let Z : G → A.Rˣ := fun g => Units.map (algebraMap (OE E') A.R).toMonoidHom (ψ' g)
  have hψ' : IsHom (loc F P) ψ' := fun a ha c hc => by
    simp only [ψ', u1 a ha c hc, cyclotomicCharacterUnit_mul, mul_inv, mul_pow]
    exact mul_mul_mul_comm _ _ _ _
  have hZ : IsHom (loc F P) Z := fun a ha c hc => by simp only [Z, hψ' a ha c hc, map_mul]
  have Zφ : Z φ = Θ φ := by
    have : ψ' φ = b := by
      simp only [ψ', u2, inv_pow]
      rw [mul_comm b, inv_mul_cancel_left]
    simp only [Z, this, hb]
  have Zi : ∀ σ ∈ Ine P ⊓ Gal F, Z σ = Θ σ := fun σ hσ => by
    have := fin
    have e := inertia_value_mul_epsO_pow_eq_one hcyc hov hl hdec hθ hn art hσ
    have e' : Θ σ * Units.map (algebraMap (OE E') A.R).toMonoidHom (cyclotomicCharacterUnit E' σ) ^ k = 1 := Units.ext e
    rw [eq_inv_of_mul_eq_one_left e']
    simp [Z, ψ', u3 σ hσ]
  have := fin
  obtain ⟨t, ht⟩ := nil_l (l := l) A
  obtain ⟨N₂, f₂, h₂⟩ := B.near' rψ (ε := ‖(l : Ql l)‖ ^ t) (pow_pos (norm_pos_iff.2 B.p_ne) t)
  obtain ⟨N₁, f₁, h₁⟩ := art.2.1
  refine ⟨ψ', PolarisedDeformation.c1 χ, rψ, fun g => gen_c1 χ g, box_of hF hP hl cχ hk hi, fun g hg => ?_⟩
  obtain ⟨a, σ, v, s1, s2, s3, rfl⟩ := (LocalLiftingRing.unr F P φ hF hP hφ).1 (N₁ ⊔ N₂) (fd_sup f₁ f₂) g hg
  have Θv : Θ v = 1 := by
    have := h₁ 1 (one_mem _) v s2.2 (Gal_sup_le_left s3)
    rwa [one_mul, hΘ.one] at this
  have Zv : Z v = 1 := by
    have n := h₂ v s2 (Gal_sup_le_right s3) 0 0
    rw [Matrix.sub_apply, gen_c1] at n
    have z := alg_zero (E := E') ht ((ψ' v : OE E') - 1) (by simpa [χ, integersToAlgClosureIntegers] using n)
    rw [map_sub, map_one, sub_eq_zero] at z
    exact Units.ext z
  have m1 := B.mem_loc_of_mem_inertia s1
  have m2 := pow_mem hf a
  have key : Θ (σ * φ ^ a * v) = Z (σ * φ ^ a * v) := by
    rw [hΘ _ (mul_mem m1 m2) _ s2, hΘ _ m1 _ m2, hΘ.pow hf, hZ _ (mul_mem m1 m2) _ s2, hZ _ m1 _ m2, hZ.pow hf,
      Θv, Zv, Zi σ s1, Zφ]
  exact congrArg Units.val key
end LocalGlobalTorsion.T
end
end
