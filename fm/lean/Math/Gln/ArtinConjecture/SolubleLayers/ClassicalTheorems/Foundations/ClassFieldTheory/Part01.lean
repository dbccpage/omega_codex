import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
namespace ComplementsTheory
namespace AdelicNorms.AdeleRingInstances
end AdelicNorms.AdeleRingInstances
namespace AdelicNorms.Red
end AdelicNorms.Red
namespace AdelicPlaces
end AdelicPlaces
namespace AdelicPlaces.Red
end AdelicPlaces.Red
namespace AdelicSymplecticBasics
end AdelicSymplecticBasics
namespace IdelicClassFields.A
end IdelicClassFields.A
namespace IdelicClassFields.D
end IdelicClassFields.D
namespace IdelicClassFields.I
end IdelicClassFields.I
namespace IdelicClassFields.K
end IdelicClassFields.K
namespace IdelicClassFields.Loc
end IdelicClassFields.Loc
namespace IdelicClassFields.T
end IdelicClassFields.T
namespace IdelicClassFields.Th
end IdelicClassFields.Th
namespace GaloisLiftingCohomology.GaloisCohomology.Closed
end GaloisLiftingCohomology.GaloisCohomology.Closed
namespace GaloisLiftingCohomology.GaloisCohomology.GroupRingTracePairing
end GaloisLiftingCohomology.GaloisCohomology.GroupRingTracePairing
namespace GaloisLiftingCohomology.GaloisCohomology.TateCohomologyVanishing
end GaloisLiftingCohomology.GaloisCohomology.TateCohomologyVanishing
namespace GaloisLiftingCohomology.GaloisCohomology.AdmissibleGaloisModule
end GaloisLiftingCohomology.GaloisCohomology.AdmissibleGaloisModule
namespace GaloisLiftingCohomology.GaloisCohomology.NBGluingOverComponents
end GaloisLiftingCohomology.GaloisCohomology.NBGluingOverComponents
namespace GaloisLiftingCohomology.GaloisCohomology.ProjectiveDimensionLeOneAt
end GaloisLiftingCohomology.GaloisCohomology.ProjectiveDimensionLeOneAt
namespace GaloisLiftingCohomology.GaloisCohomology.TransferComparison
end GaloisLiftingCohomology.GaloisCohomology.TransferComparison
namespace GaloisLiftingCohomology.GaloisCohomology.SplittingModuleAugmentation₂
end GaloisLiftingCohomology.GaloisCohomology.SplittingModuleAugmentation₂
namespace GaloisLiftingCohomology.GaloisCohomology.CharacterInjectivity₂
end GaloisLiftingCohomology.GaloisCohomology.CharacterInjectivity₂
namespace TotallyRealLocalGeneralLinear
end TotallyRealLocalGeneralLinear
namespace ClassFieldAuxiliary
end ClassFieldAuxiliary
namespace AuxiliaryResultsFirst
end AuxiliaryResultsFirst
namespace RationalPlaceCompletion.PadicCompletionRank
end RationalPlaceCompletion.PadicCompletionRank
namespace LocalCyclicSolvable.KummerFinitenessHom
end LocalCyclicSolvable.KummerFinitenessHom
namespace LocalCyclicSolvable.KummerFinitenessOpenSubgroups
end LocalCyclicSolvable.KummerFinitenessOpenSubgroups
namespace LocalCyclicSolvable.KummerFinitenessPrimeIndex
end LocalCyclicSolvable.KummerFinitenessPrimeIndex
namespace LocalCyclicSolvable.KummerFinitenessInductionBase
end LocalCyclicSolvable.KummerFinitenessInductionBase
namespace LocalCyclicSolvable.KummerFinitenessInductionStep
end LocalCyclicSolvable.KummerFinitenessInductionStep
namespace LocalCyclicSolvable.KummerFinitenessCyclicGenerator
end LocalCyclicSolvable.KummerFinitenessCyclicGenerator
namespace LocalCyclicSolvable.PrimeQuotient
end LocalCyclicSolvable.PrimeQuotient
namespace LocalCyclicSolvable.KummerFinitenessCyclicSolvable
end LocalCyclicSolvable.KummerFinitenessCyclicSolvable
namespace AuxiliaryResultsSecond
end AuxiliaryResultsSecond
namespace TA
end TA
namespace TB9
end TB9
namespace TotallyRealFieldSetting
end TotallyRealFieldSetting
namespace TotallyRealFieldSetting.Loc
end TotallyRealFieldSetting.Loc
namespace TotallyRealFieldSetting.AmbientData₂
end TotallyRealFieldSetting.AmbientData₂
namespace TC9
end TC9
namespace TC9.AmbientData₃
end TC9.AmbientData₃
namespace AuxiliaryResultsThird
end AuxiliaryResultsThird
namespace AdelicConjugation
end AdelicConjugation
namespace WeilGroupLocal
end WeilGroupLocal
namespace WeilGroupLocal.A
end WeilGroupLocal.A
namespace WeilGroupLocal.B
end WeilGroupLocal.B
namespace WeilGroupLocal.F
end WeilGroupLocal.F
namespace WeilGroupLocal.L
end WeilGroupLocal.L
namespace WeilGroupLocal.R
end WeilGroupLocal.R
section
open Filter Topology
namespace S10
universe u
noncomputable def trPow (T : Multiset ℂ) (j : ℕ) : ℂ := (T.map (· ^ j)).sum
end S10
end
section
open NumberField IsDedekindDomain Filter
namespace TotallyRealFieldSetting
structure Loc where
  Irr : Type
  dim : Irr → ℕ
  one : Irr
  dual : Irr → Irr
  ten : Irr → Irr → Multiset Irr
  cu : Irr → Irr
  len : Irr → ℕ
  unr : Irr → Prop
  ev : Irr → ℂ
  q : ℝ
  Linv : Irr → ℂ → ℂ
  eps : Irr → ℂ → ℂ
abbrev RatAlgebraicClosure₃ : Type := AlgebraicClosure ℚ
structure TotallyRealField₂ where
  K : IntermediateField ℚ RatAlgebraicClosure₃
  fd : FiniteDimensional ℚ K
  tr : IsTotallyReal K
local instance inst_TC0Statement1_31 (F : TotallyRealField₂) : NumberField F.K := { to_finiteDimensional := F.fd }
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TotallyRealFieldSetting.inst_TC0Statement1_31
noncomputable local instance inst_TC0Statement1_32 : Preorder TotallyRealField₂ := Preorder.lift TotallyRealField₂.K
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TotallyRealFieldSetting.inst_TC0Statement1_32
abbrev FinitePlaceOf (F : TotallyRealField₂) : Type := HeightOneSpectrum (𝓞 F.K)
abbrev InfinitePlaceOf (F : TotallyRealField₂) : Type := InfinitePlace F.K
abbrev Pl (F : TotallyRealField₂) : Type := FinitePlaceOf F ⊕ InfinitePlaceOf F
noncomputable def incl {F K : TotallyRealField₂} (h : F ≤ K) : F.K →+* K.K :=
  (IntermediateField.inclusion (show F.K ≤ K.K from h)).toRingHom
noncomputable def belowF {F K : TotallyRealField₂} (h : F ≤ K) (w : FinitePlaceOf K) : FinitePlaceOf F :=
  letI := (incl h).toAlgebra
  w.under (𝓞 F.K)
noncomputable def finitePlaceAbsNorm {F : TotallyRealField₂} (v : FinitePlaceOf F) : ℕ := Ideal.absNorm v.asIdeal
noncomputable def eIdx {F K : TotallyRealField₂} (h : F ≤ K) (w : FinitePlaceOf K) : ℕ :=
  sSup {n | (belowF h w).asIdeal.map (RingOfIntegers.mapRingHom (incl h)) ≤ w.asIdeal ^ n}
noncomputable def fIdx {F K : TotallyRealField₂} (h : F ≤ K) (w : FinitePlaceOf K) : ℕ := Nat.log (finitePlaceAbsNorm (belowF h w)) (finitePlaceAbsNorm w)
noncomputable def deg {F K : TotallyRealField₂} (h : F ≤ K) : Pl K → ℕ :=
  Sum.elim (fun w => eIdx h w * fIdx h w) fun _ => 1
open Classical in
noncomputable def indChar {G : Type} [Group G] (H : Subgroup G) (χ : H →* ℂˣ) (g : G) : ℂ :=
  ∑ᶠ x : G ⧸ H, if h : x.out⁻¹ * g * x.out ∈ H then (χ ⟨_, h⟩ : ℂ) else 0
end TotallyRealFieldSetting
end
section
open scoped NumberField Pointwise
open IsDedekindDomain
namespace TB9
abbrev Qb : Type := AlgebraicClosure ℚ
abbrev G : Type := Qb ≃ₐ[ℚ] Qb
abbrev AlgebraicIntegers₂ : Type := 𝓞 Qb
abbrev Fld : Type := IntermediateField ℚ Qb
noncomputable def Gal (k : Fld) : Subgroup G := k.fixingSubgroup
noncomputable def Dec (P : Ideal AlgebraicIntegers₂) : Subgroup G := MulAction.stabilizer G P
noncomputable def Ine (P : Ideal AlgebraicIntegers₂) : Subgroup G := P.inertia G
def GalOver (k N : Fld) : Prop := k ≤ N ∧ ∀ g ∈ Gal k, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N
def IsFrob (k : Fld) (P : Ideal AlgebraicIntegers₂) (g : G) : Prop :=
  g ∈ Gal k ∧ ∀ x : AlgebraicIntegers₂, g • x - x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ∈ P
def SplitAt (P : Ideal AlgebraicIntegers₂) (k N : Fld) : Prop := Dec P ⊓ Gal k ≤ Gal N
def UnramAt (P : Ideal AlgebraicIntegers₂) (k : Fld) : Prop := Ine P ≤ Gal k
def UnramIn (p : ℕ) (k : Fld) : Prop := ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → (p : AlgebraicIntegers₂) ∈ P → UnramAt P k
noncomputable def ord {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (u : kˣ) : ℤ :=
  - WithZero.log (v.valuation k (u : k))
noncomputable def loc {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    kˣ →* (v.adicCompletion k)ˣ :=
  Units.map (algebraMap k (v.adicCompletion k)).toMonoidHom
def Chebotarev : Prop :=
  ∀ (k N : Fld), FiniteDimensional ℚ N → GalOver k N → ∀ g ∈ Gal k, ∀ B : Finset ℕ,
    (∀ p ∈ B, p.Prime) → ∃ P : Ideal AlgebraicIntegers₂, P.IsMaximal ∧ (∀ p ∈ B, (p : AlgebraicIntegers₂) ∉ P) ∧
      Ine P ⊓ Gal k ≤ Gal N ∧ ∃ φ, IsFrob k P φ ∧ φ⁻¹ * g ∈ Gal N
def VFinite : Prop :=
  ∀ (k : Fld) [NumberField k] (r : ℕ), 0 < r → ∀ P : Finset (HeightOneSpectrum (𝓞 k)),
    ∃ U : Finset kˣ, ∀ u : kˣ, (∀ v ∉ P, (r : ℤ) ∣ ord v u) → ∃ u₀ ∈ U, ∃ b : kˣ, u = u₀ * b ^ r
end TB9
end
section
open scoped NumberField
open IsDedekindDomain NumberField
namespace TC9
section
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
abbrev FiniteAdelesOf : Type := FiniteAdeleRing (𝓞 E) E
abbrev Pl : Type := HeightOneSpectrum (𝓞 E)
noncomputable def cPl (w : Pl E) : Pl E :=
  HeightOneSpectrum.comap (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom
    (IsCMField.ringOfIntegersComplexConj E).surjective w
structure AdConj where
  c : FiniteAdelesOf E ≃+* FiniteAdelesOf E
  invol : ∀ x, c (c x) = x
  ext : ∀ a : E, c (algebraMap E (FiniteAdelesOf E) a) = algebraMap E (FiniteAdelesOf E) (IsCMField.complexConj E a)
  val : ∀ (x : FiniteAdelesOf E) (w : Pl E), Valued.v (c x (cPl E w)) = Valued.v (x w)
end
def AdConjExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Nonempty (AdConj E)
end TC9
end
section
open scoped NumberField Pointwise Matrix
open IsDedekindDomain TB9
namespace TC9
abbrev LadicAlgebraicClosure (l : ℕ) [Fact l.Prime] : Type := PadicAlgCl l
noncomputable abbrev LadicClosureIntegers (l : ℕ) [Fact l.Prime] : ValuationSubring (LadicAlgebraicClosure l) :=
  (Valued.v : Valuation (LadicAlgebraicClosure l) NNReal).valuationSubring
section
variable {m l : ℕ} [Fact l.Prime] {A : Type}
def IsHom {M : Type} [Monoid M] (H : Subgroup G) (r : G → M) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b
noncomputable def loc (k : Fld) (P : Ideal AlgebraicIntegers₂) : Subgroup G := Dec P ⊓ Gal k
def Off (B : Finset ℕ) (P : Ideal AlgebraicIntegers₂) : Prop := ∀ p ∈ B, p.Prime → (p : AlgebraicIntegers₂) ∉ P
def Same (k : Fld) (P P' : Ideal AlgebraicIntegers₂) : Prop := ∃ g ∈ Gal k, P' = g • P
noncomputable def cyc (n : ℕ) : Fld := IntermediateField.adjoin ℚ {z : Qb | z ^ n = 1}
def IsTotallyRealNumberField₃ (k : Fld) : Prop := FiniteDimensional ℚ k ∧ NumberField.IsTotallyReal k
def Tame [CommRing A] (P : Ideal AlgebraicIntegers₂) (t : ℕ) (θ : G → Aˣ) : Prop :=
  IsHom (Ine P) θ ∧ (∀ g, θ g ^ t = 1) ∧ (∃ g ∈ Ine P, θ g ≠ 1) ∧
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal N, θ g = 1
end
end TC9
end
section
open scoped NumberField Pointwise Matrix
open IsDedekindDomain TB9
namespace TC9
def Hermite : Prop :=
  ∀ (k : Fld) (B : Finset ℕ) (n : ℕ), FiniteDimensional ℚ k → ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ Ω : Fld, FiniteDimensional ℚ Ω → k ≤ Ω → k.relfinrank Ω ≤ n →
      (∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal Ω) → Ω ≤ N
def TameExists : Prop :=
  ∀ (P : Ideal AlgebraicIntegers₂) (q t : ℕ), P.IsMaximal → q.Prime → t.Prime → q ≠ t → (q : AlgebraicIntegers₂) ∈ P →
    ∃ θ : G → ℂˣ, Tame P t θ
end TC9
end
section
open scoped NumberField Pointwise
open IsDedekindDomain
namespace TB9
local instance instAlgClosed₂ : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TB9.instAlgClosed₂
local instance instAlg : Algebra.IsAlgebraic ℚ Qb := IsAlgClosure.isAlgebraic
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TB9.instAlg
local instance instGal : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TB9.instGal
lemma mem_Gal {k : Fld} {g : G} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  simp [Gal, IntermediateField.mem_fixingSubgroup_iff]
lemma Gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k :=
  fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)
lemma mem_of_fixed {k : Fld} {x : Qb} (h : ∀ g ∈ Gal k, g x = x) : x ∈ k := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  exact h
lemma coe_smul (g : G) (x : AlgebraicIntegers₂) : ((g • x : AlgebraicIntegers₂) : Qb) = g (x : Qb) := rfl
lemma coe_alg (k : Fld) (a : 𝓞 k) : ((algebraMap (𝓞 k) AlgebraicIntegers₂ a : AlgebraicIntegers₂) : Qb) = ((a : k) : Qb) := rfl
lemma smul_alg {k : Fld} {g : G} (hg : g ∈ Gal k) (a : 𝓞 k) :
    g • algebraMap (𝓞 k) AlgebraicIntegers₂ a = algebraMap (𝓞 k) AlgebraicIntegers₂ a := by
  apply NumberField.RingOfIntegers.ext
  rw [coe_smul, coe_alg]; exact mem_Gal.1 hg _ (a : k).2
lemma exists_alg {k : Fld} (x : AlgebraicIntegers₂) (hx : (x : Qb) ∈ k) : ∃ a : 𝓞 k, algebraMap (𝓞 k) AlgebraicIntegers₂ a = x := by
  have hi : IsIntegral ℤ (⟨x, hx⟩ : k) :=
    (isIntegral_algHom_iff (k.val.restrictScalars ℤ) k.val.injective).1 x.2
  exact ⟨⟨⟨x, hx⟩, hi⟩, NumberField.RingOfIntegers.ext rfl⟩
local instance commGal (k : Fld) : SMulCommClass (Gal k) (𝓞 k) AlgebraicIntegers₂ :=
  ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, Subgroup.smul_def, Subgroup.smul_def, smul_mul',
      smul_alg g.2]⟩
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TB9.commGal
local instance invGal (k : Fld) : Algebra.IsInvariant (𝓞 k) AlgebraicIntegers₂ (Gal k) :=
  ⟨fun x hx => exists_alg x (mem_of_fixed fun g hg => congrArg (fun y : AlgebraicIntegers₂ => (y : Qb)) (hx ⟨g, hg⟩))⟩
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TB9.invGal
lemma isClosed_Gal (k : Fld) : IsClosed (Gal k : Set G) := InfiniteGalois.fixingSubgroup_isClosed k
lemma isOpen_Gal (k : Fld) [FiniteDimensional ℚ k] : IsOpen (Gal k : Set G) :=
  IntermediateField.fixingSubgroup_isOpen k
local instance compGal (k : Fld) : CompactSpace (Gal k) :=
  isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TB9.compGal
lemma contGal (k : Fld) : @ContinuousSMul (Gal k) AlgebraicIntegers₂ _ _ ⊥ := by
  letI : TopologicalSpace AlgebraicIntegers₂ := ⊥
  haveI : DiscreteTopology AlgebraicIntegers₂ := ⟨rfl⟩
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  have h := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Qb) (x : Qb)
  have := h.preimage (continuous_subtype_val (p := fun g => g ∈ Gal k))
  convert this using 1
  ext g
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_preimage]
  exact ⟨fun h => congrArg (fun y : AlgebraicIntegers₂ => (y : Qb)) h, fun h => NumberField.RingOfIntegers.ext h⟩
lemma trans_primes (k : Fld) (P Q : Ideal AlgebraicIntegers₂) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) : ∃ g ∈ Gal k, Q = g • P := by
  letI : TopologicalSpace AlgebraicIntegers₂ := ⊥
  haveI : DiscreteTopology AlgebraicIntegers₂ := ⟨rfl⟩
  haveI := contGal k
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := Gal k) P Q h
  exact ⟨g, g.2, hg⟩
lemma mem_Dec {P : Ideal AlgebraicIntegers₂} {g : G} : g ∈ Dec P ↔ g • P = P := Iff.rfl
lemma mem_Ine {P : Ideal AlgebraicIntegers₂} {g : G} : g ∈ Ine P ↔ ∀ x, g • x - x ∈ P := Iff.rfl
lemma smul_mem_iff_of_Dec {P : Ideal AlgebraicIntegers₂} {g : G} (hg : g ∈ Dec P) (x : AlgebraicIntegers₂) :
    g • x ∈ P ↔ x ∈ P := by
  conv_lhs => rw [← mem_Dec.1 hg]
  exact Ideal.smul_mem_pointwise_smul_iff
lemma mem_Dec_of {P : Ideal AlgebraicIntegers₂} {g : G} (h : ∀ x, g • x ∈ P ↔ x ∈ P) : g ∈ Dec P := by
  rw [mem_Dec]; ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h, smul_inv_smul]
lemma Ine_le_Dec (P : Ideal AlgebraicIntegers₂) : Ine P ≤ Dec P := fun g hg => mem_Dec_of fun x =>
  ⟨fun h => by simpa using P.sub_mem h (hg x), fun h => by simpa using P.add_mem (hg x) h⟩
lemma surj_res (k : Fld) (P : Ideal AlgebraicIntegers₂) [P.IsPrime] (σ : (AlgebraicIntegers₂ ⧸ P) ≃+* (AlgebraicIntegers₂ ⧸ P))
    (hσ : ∀ a : 𝓞 k, σ (Ideal.Quotient.mk P (algebraMap _ _ a)) =
      Ideal.Quotient.mk P (algebraMap _ _ a)) :
    ∃ g ∈ Gal k, g ∈ Dec P ∧ ∀ x, Ideal.Quotient.mk P (g • x) = σ (Ideal.Quotient.mk P x) := by
  letI : TopologicalSpace AlgebraicIntegers₂ := ⊥
  haveI : DiscreteTopology AlgebraicIntegers₂ := ⟨rfl⟩
  haveI := contGal k
  let σ' : (AlgebraicIntegers₂ ⧸ P) ≃ₐ[𝓞 k ⧸ P.under (𝓞 k)] (AlgebraicIntegers₂ ⧸ P) :=
    AlgEquiv.ofRingEquiv (f := σ) (fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact hσ a)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal k)
    (P.under (𝓞 k)) P σ'
  refine ⟨g.1.1, g.1.2, g.2, fun x => ?_⟩
  have := congrArg (fun f => f (Ideal.Quotient.mk P x)) hg
  simp only [Ideal.Quotient.stabilizerHom_apply] at this
  exact this
noncomputable def resAut (P : Ideal AlgebraicIntegers₂) (g : G) (hg : g ∈ Dec P) : (AlgebraicIntegers₂ ⧸ P) ≃+* (AlgebraicIntegers₂ ⧸ P) :=
  Ideal.quotientEquiv P P (MulSemiringAction.toRingEquiv G AlgebraicIntegers₂ g) (by
    have := mem_Dec.1 hg
    exact this.symm)
lemma resAut_mk (P : Ideal AlgebraicIntegers₂) (g : G) (hg : g ∈ Dec P) (x : AlgebraicIntegers₂) :
    resAut P g hg (Ideal.Quotient.mk P x) = Ideal.Quotient.mk P (g • x) := rfl
lemma exists_mul_mem_inertia₂ (N : Fld) (P : Ideal AlgebraicIntegers₂) [P.IsPrime] (g : G)
    (hg : ∀ a : 𝓞 N, g • algebraMap (𝓞 N) AlgebraicIntegers₂ a - algebraMap (𝓞 N) AlgebraicIntegers₂ a ∈ P) :
    ∃ h ∈ Gal N, g * h ∈ Ine P := by
  have h1 : P.under (𝓞 N) = (g⁻¹ • P).under (𝓞 N) := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
    exact ⟨fun h => by simpa using P.add_mem (hg a) h, fun h => by simpa using P.sub_mem h (hg a)⟩
  obtain ⟨h, hN, hh⟩ := trans_primes N P (g⁻¹ • P) h1
  have hD : g * h ∈ Dec P := by rw [mem_Dec, mul_smul, ← hh, smul_inv_smul]
  obtain ⟨h2, h2N, h2D, h2e⟩ := surj_res N P (resAut P _ hD) (fun a => by
    rw [resAut_mk, mul_smul, smul_alg hN, Ideal.Quotient.eq]; exact hg a)
  refine ⟨h * h2⁻¹, mul_mem hN (inv_mem h2N), fun x => ?_⟩
  have := h2e (h2⁻¹ • x)
  rw [smul_inv_smul, resAut_mk, eq_comm, Ideal.Quotient.eq] at this
  simpa [mul_smul] using this
end TB9
end
section
open scoped NumberField Pointwise
open IsDedekindDomain
namespace TB9
lemma nf (k : Fld) [FiniteDimensional ℚ k] : NumberField k := NumberField.mk
local instance under_max (k : Fld) (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] : (P.under (𝓞 k)).IsMaximal :=
  Ideal.IsMaximal.under (𝓞 k) P
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TB9.under_max
lemma under_ne_bot (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] : P.under (𝓞 k) ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField k)
noncomputable def placeUnderMaximalIdeal₂ (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] :
    HeightOneSpectrum (𝓞 k) := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩
lemma nat_mem_under (k : Fld) (P : Ideal AlgebraicIntegers₂) (n : ℕ) : (n : 𝓞 k) ∈ P.under (𝓞 k) ↔ (n : AlgebraicIntegers₂) ∈ P := by
  simp [Ideal.under, Ideal.mem_comap]
attribute [local instance] Ideal.Quotient.field
lemma frob_pow {k : Fld} {P : Ideal AlgebraicIntegers₂} {φ : G} (h : IsFrob k P φ) (j : ℕ) (x : AlgebraicIntegers₂) :
    Ideal.Quotient.mk P (φ ^ j • x) =
      Ideal.Quotient.mk P x ^ (Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (h.2 _), map_pow, ih, ← pow_mul, pow_succ]
lemma frob_Dec {k : Fld} [NumberField k] {P : Ideal AlgebraicIntegers₂} [P.IsMaximal] {φ : G} (h : IsFrob k P φ) :
    φ ∈ Dec P := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  refine mem_Dec_of fun x => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq.2 (h.2 _), map_pow, pow_eq_zero_iff Nat.card_pos.ne']
lemma exists_frob (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₂) [P.IsMaximal] : ∃ φ, IsFrob k P φ := by
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  let _ := Fintype.ofFinite (𝓞 k ⧸ P.under (𝓞 k))
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 k ⧸ P.under (𝓞 k)) (AlgebraicIntegers₂ ⧸ P)
  obtain ⟨g, hg, -, h⟩ := surj_res k P σ.toRingEquiv (fun a => σ.commutes (Ideal.Quotient.mk _ a))
  refine ⟨g, hg, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, h, map_pow, Nat.card_eq_fintype_card]
  rfl
lemma aut_eq_frob {K L : Type} [Field K] [Field L] [Algebra K L] [Finite K]
    [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) (s : Set L) (hs : s.Finite) :
    ∃ j : ℕ, ∀ x ∈ s, σ x = x ^ (Nat.card K ^ j) := by
  let _ := Fintype.ofFinite K
  have : Finite s := hs
  let E := IntermediateField.adjoin K s
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite E := Module.finite_of_finite K
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).2
    (σ.restrictNormal E)
  refine ⟨j, fun x hx => ?_⟩
  have h1 := σ.restrictNormal_commutes E ⟨x, IntermediateField.subset_adjoin K s hx⟩
  rw [← hj] at h1
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at h1
  rw [Nat.card_eq_fintype_card]
  exact h1.symm
lemma cyc {k : Fld} [NumberField k] (N : Fld) [FiniteDimensional ℚ N] (hkN : k ≤ N)
    {P : Ideal AlgebraicIntegers₂} [P.IsMaximal] {φ : G} (h : IsFrob k P φ) {g : G} (hg : g ∈ Gal k)
    (hD : g ∈ Dec P) : ∃ j : ℕ, ∃ i ∈ Ine P ⊓ Gal k, ∃ n ∈ Gal N, g = φ ^ j * i * n := by
  have := nf N
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have : Finite (𝓞 N ⧸ P.under (𝓞 N)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot N P)
  let σ : (AlgebraicIntegers₂ ⧸ P) ≃ₐ[𝓞 k ⧸ P.under (𝓞 k)] (AlgebraicIntegers₂ ⧸ P) :=
    AlgEquiv.ofRingEquiv (f := resAut P g hD) (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change resAut P g hD (Ideal.Quotient.mk P (algebraMap _ _ a)) = _
      rw [resAut_mk, smul_alg hg]; rfl)
  obtain ⟨j, hj⟩ := aut_eq_frob σ _
    (Set.finite_range (algebraMap (𝓞 N ⧸ P.under (𝓞 N)) (AlgebraicIntegers₂ ⧸ P)))
  have hφ : φ ^ j ∈ Dec P := pow_mem (frob_Dec h) j
  obtain ⟨n, hn, hi⟩ := exists_mul_mem_inertia₂ N P ((φ ^ j)⁻¹ * g) (fun a => by
    rw [← smul_mem_iff_of_Dec hφ, smul_sub, mul_smul, smul_inv_smul, ← Ideal.Quotient.eq,
      frob_pow h]
    exact hj _ ⟨Ideal.Quotient.mk _ a, rfl⟩)
  refine ⟨j, _, ⟨hi, ?_⟩, n⁻¹, inv_mem hn, by group⟩
  exact (Gal k).mul_mem (mul_mem (inv_mem (pow_mem h.1 j)) hg) (Gal_anti hkN hn)
lemma exists_nat_dvd (x : AlgebraicIntegers₂) (hx : x ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ x ∣ (n : AlgebraicIntegers₂) := by
  have h := Ideal.comap_ne_bot_of_integral_mem (R := ℤ) hx (Ideal.mem_span_singleton_self x)
    (Algebra.IsIntegral.isIntegral x)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨n.natAbs, by simpa using hn0, ?_⟩
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hn
  rcases Int.natAbs_eq n with e | e
  · rw [e] at hn; simpa using hn
  · rw [e] at hn; simpa using hn
lemma finite_orbit (x : AlgebraicIntegers₂) : (Set.range fun g : G => g • x).Finite := by
  have hx : IsIntegral ℚ (x : Qb) := Algebra.IsIntegral.isIntegral _
  refine Set.Finite.of_finite_image (f := fun y : AlgebraicIntegers₂ => (y : Qb))
    ((Polynomial.rootSet_finite (minpoly ℚ (x : Qb)) Qb).subset ?_)
    (fun a _ b _ h => NumberField.RingOfIntegers.ext h)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero hx, ?_⟩
  change Polynomial.aeval (g (x : Qb)) _ = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
lemma ram_one (x : AlgebraicIntegers₂) : ∃ n : ℕ, n ≠ 0 ∧ ∀ P : Ideal AlgebraicIntegers₂, (n : AlgebraicIntegers₂) ∉ P → ∀ g ∈ Ine P, g • x = x := by
  classical
  have : ∀ y : AlgebraicIntegers₂, ∃ n : ℕ, n ≠ 0 ∧ (y ≠ x → (y - x) ∣ (n : AlgebraicIntegers₂)) := fun y => by
    by_cases h : y = x
    · exact ⟨1, one_ne_zero, fun h' => (h' h).elim⟩
    · obtain ⟨n, h1, h2⟩ := exists_nat_dvd (y - x) (sub_ne_zero.2 h)
      exact ⟨n, h1, fun _ => h2⟩
  choose f hf0 hf using this
  refine ⟨∏ y ∈ (finite_orbit x).toFinset, f y, Finset.prod_ne_zero_iff.2 fun y _ => hf0 y,
    fun P hP g hg => ?_⟩
  by_contra hne
  apply hP
  have h1 : f (g • x) ∣ ∏ y ∈ (finite_orbit x).toFinset, f y :=
    Finset.dvd_prod_of_mem _ (by simp)
  exact P.mem_of_dvd ((hf _ hne).trans (Nat.cast_dvd_cast h1)) (hg x)
lemma ram_finite (k : Fld) [FiniteDimensional ℚ k] :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ P : Ideal AlgebraicIntegers₂, (n : AlgebraicIntegers₂) ∉ P → Ine P ≤ Gal k := by
  classical
  have := nf k
  choose f hf0 hf using ram_one
  let b := NumberField.RingOfIntegers.basis k
  refine ⟨∏ i, f (algebraMap _ _ (b i)), Finset.prod_ne_zero_iff.2 fun y _ => hf0 _,
    fun P hP g hg => mem_Gal.2 fun x hx => ?_⟩
  have h1 : ∀ i, g ((NumberField.integralBasis k i : k) : Qb) = (NumberField.integralBasis k i : k) :=
    fun i => by
      have := hf (algebraMap _ _ (b i)) P (fun h => hP (P.mem_of_dvd
        (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) h)) g hg
      rw [NumberField.integralBasis_apply]
      exact congrArg (fun y : AlgebraicIntegers₂ => (y : Qb)) this
  have h2 : (g.toLinearMap ∘ₗ k.val.toLinearMap) = k.val.toLinearMap :=
    (NumberField.integralBasis k).ext h1
  exact congrArg (fun f => f (⟨x, hx⟩ : k)) h2
end TB9
end
section
open scoped NumberField Pointwise
open IsDedekindDomain
namespace TB9
lemma kummer_eq {P : Ideal AlgebraicIntegers₂} [hP : P.IsPrime] {r : ℕ} (hr : (r : AlgebraicIntegers₂) ∉ P) {y y' : AlgebraicIntegers₂}
    (hy : y ∉ P) (h : y' ^ r = y ^ r) (hd : y' - y ∈ P) : y' = y := by
  by_contra hne
  have h1 := geom_sum₂_mul y' y r
  rw [h, sub_self, mul_eq_zero, or_iff_left (sub_ne_zero.2 hne)] at h1
  have h2 := congrArg (Ideal.Quotient.mk P) h1
  rw [RingHom.map_geom_sum₂, Ideal.Quotient.eq.2 hd, geom_sum₂_self, map_zero, ← map_natCast
    (Ideal.Quotient.mk P), ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h2
  rcases hP.mem_or_mem h2 with h | h
  · exact hr h
  · exact hy (hP.mem_of_pow_mem _ h)
lemma inertia_smul_rootOfUnity {P : Ideal AlgebraicIntegers₂} [hP : P.IsPrime] {r : ℕ} (hr : (r : AlgebraicIntegers₂) ∉ P) {z : AlgebraicIntegers₂}
    (hz : z ^ r = 1) {g : G} (hg : g ∈ Ine P) : g • z = z := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  refine kummer_eq hr (fun h => hP.ne_top ?_) (by rw [← smul_pow', hz, smul_one]) (hg z)
  rw [Ideal.eq_top_iff_one, ← hz]; exact P.pow_mem_of_mem h _ (Nat.pos_of_ne_zero hr0)
lemma valued_loc {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (x : k) :
    Valued.v (algebraMap k (v.adicCompletion k) x) = v.valuation k x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
lemma approx {k : Fld} [NumberField k] (v : HeightOneSpectrum (𝓞 k)) {r : ℕ} (u : kˣ)
    (z : (v.adicCompletion k)ˣ) (h : loc v u = z ^ r) :
    ∃ c : k, v.valuation k (c ^ r / u - 1) < 1 := by
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer k
  set K := v.adicCompletion k
  have hp' : Valued.v (algebraMap k K p) = WithZero.exp (-1 : ℤ) := by rw [valued_loc, hp]
  have hlt : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hn := Valued.locally_const (x := algebraMap k K p) (by rw [hp']; exact WithZero.exp_ne_zero)
  have hu : algebraMap k K u = (z : K) ^ r := congrArg Units.val h
  have hu0 : algebraMap k K u ≠ 0 := by rw [hu]; exact pow_ne_zero _ z.ne_zero
  have hc : Continuous fun w : K => w ^ r / algebraMap k K u - 1 + algebraMap k K p := by
    fun_prop
  have hz : (fun w : K => w ^ r / algebraMap k K u - 1 + algebraMap k K p) z = algebraMap k K p := by
    simp only; rw [← hu, div_self hu0]; ring
  have hn' := (hc.tendsto' (z : K) _ hz) hn
  obtain ⟨c, hc⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).mem_nhds hn'
  refine ⟨c, ?_⟩
  rw [← valued_loc]
  have e : algebraMap k K (c ^ r / u - 1) =
      (algebraMap k K c ^ r / algebraMap k K u - 1 + algebraMap k K p) - algebraMap k K p := by
    simp
  rw [e]
  refine Valuation.map_sub_lt _ ?_ (hp' ▸ hlt)
  have : Valued.v (algebraMap k K c ^ r / algebraMap k K u - 1 + algebraMap k K p) =
    Valued.v (algebraMap k K p) := hc
  rw [this, hp']; exact hlt
lemma dvd_ord {k N : Fld} [NumberField k] [FiniteDimensional ℚ N] (hN : GalOver k N)
    {P : Ideal AlgebraicIntegers₂} [P.IsMaximal] (hI : Ine P ⊓ Gal k ≤ Gal N) {r : ℕ} (u : kˣ) {y : Qb}
    (hyN : y ∈ N) (hy : y ^ r = ((u : k) : Qb)) : (r : ℤ) ∣ ord (placeUnderMaximalIdeal₂ k P) u := by
  let N' : IntermediateField k Qb := IntermediateField.extendScalars hN.1
  have : IsGalois k Qb := IsGalois.tower_top_of_isGalois ℚ k Qb
  have hres : ∀ s : Qb ≃ₐ[k] Qb, s.restrictScalars ℚ ∈ Gal k := fun s =>
    mem_Gal.2 fun x hx => s.commutes ⟨x, hx⟩
  have : IsGalois k N' := by
    rw [← InfiniteGalois.normal_iff_isGalois]
    refine ⟨fun n hn s => ?_⟩
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
    exact mem_Gal.1 (hN.2 _ (hres s) (n.restrictScalars ℚ) (mem_Gal.2 hn))
  have : FiniteDimensional ℚ N' := ‹FiniteDimensional ℚ N›
  have : NumberField N' := NumberField.mk
  let Q : Ideal (𝓞 N') := P.under (𝓞 N')
  have : Q.IsMaximal := Ideal.IsMaximal.under _ P
  have : Q.LiesOver (P.under (𝓞 k)) := ⟨by
    simp only [Q, Ideal.under_under]⟩
  have hQ : Q.inertia (N' ≃ₐ[k] N') = ⊥ := by
    rw [eq_bot_iff]
    intro s hs
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := N') Qb s
    have hc : ∀ x : N', ((AlgEquiv.restrictNormalHom N' g x : N') : Qb) = g x := fun x =>
      AlgEquiv.restrictNormal_commutes g N' x
    obtain ⟨h, hh, hi⟩ := exists_mul_mem_inertia₂ N P (g.restrictScalars ℚ) (fun a => by
      have := hs a
      have e : (g.restrictScalars ℚ) • algebraMap (𝓞 N) AlgebraicIntegers₂ a - algebraMap (𝓞 N) AlgebraicIntegers₂ a =
          algebraMap (𝓞 N') AlgebraicIntegers₂ (AlgEquiv.restrictNormalHom N' g • (show 𝓞 N' from a) - (show 𝓞 N' from a)) := by
        rw [map_sub]; congr 1
        exact NumberField.RingOfIntegers.ext (hc _).symm
      rw [e]; exact this)
    have h1 := hI ⟨hi, (Gal k).mul_mem (hres g) (Gal_anti hN.1 hh)⟩
    have h2 : g.restrictScalars ℚ ∈ Gal N := by simpa using mul_mem h1 (inv_mem hh)
    rw [Subgroup.mem_bot]
    ext x
    rw [hc]; exact mem_Gal.1 h2 x x.2
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have he := Ideal.card_inertia_eq_ramificationIdxIn (G := N' ≃ₐ[k] N') (P.under (𝓞 k)) Q
  rw [hQ, Subgroup.card_bot, Ideal.ramificationIdxIn_eq_ramificationIdx _ Q (N' ≃ₐ[k] N'),
    ← Ideal.ramificationIdx'_eq_ramificationIdx (P.under (𝓞 k)) Q (under_ne_bot k P)] at he
  let w : HeightOneSpectrum (𝓞 N') := ⟨Q, inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (NumberField.RingOfIntegers.not_isField _)⟩
  have : w.asIdeal.LiesOver (placeUnderMaximalIdeal₂ k P).asIdeal := ‹Q.LiesOver (P.under (𝓞 k))›
  have hv := HeightOneSpectrum.valuation_liesOver N' (placeUnderMaximalIdeal₂ k P) w (u : k)
  have e : algebraMap k N' u = (⟨y, hyN⟩ : N') ^ r := Subtype.ext hy.symm
  change _ ^ (P.under (𝓞 k)).ramificationIdx' Q = _ at hv
  rw [← he, pow_one, e, map_pow] at hv
  rw [ord, hv, WithZero.log_pow, dvd_neg, nsmul_eq_mul]
  exact dvd_mul_right _ _
end TB9
end
section
open scoped NumberField Pointwise
open IsDedekindDomain
namespace TB9
lemma exists_conj (φ : Qb →+* ℂ) : ∃ c : G, ∀ x, φ (c x) = (starRingEnd ℂ) (φ x) := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ψ : Qb →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp φ).toRatAlgHom
  exact ⟨ψ.restrictNormal' Qb, fun x => ψ.restrictNormal_commutes Qb x⟩
lemma exists_ext (k : Fld) (ψ : k →+* ℂ) : ∃ φ : Qb →+* ℂ, ∀ x : k, φ x = ψ x := by
  let _ : Algebra k ℂ := ψ.toAlgebra
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let φ : Qb →ₐ[k] ℂ := IsAlgClosed.lift
  exact ⟨φ.toRingHom, fun x => φ.commutes x⟩
lemma exists_normal (N : Fld) [FiniteDimensional ℚ N] :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ N ≤ N' ∧ ∀ g : G, ∀ h ∈ Gal N', g * h * g⁻¹ ∈ Gal N' := by
  refine ⟨IntermediateField.normalClosure ℚ N Qb, inferInstance,
    IntermediateField.le_normalClosure N, fun g h hh => ?_⟩
  have : IsGalois ℚ (IntermediateField.normalClosure ℚ N Qb) :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normalClosure.normal ℚ N Qb }
  exact ((InfiniteGalois.normal_iff_isGalois _).2 this).conj_mem h hh g
lemma Gal_sup (k k' : Fld) : Gal (k ⊔ k') = Gal k ⊓ Gal k' := IntermediateField.fixingSubgroup_sup
lemma fd_adjoin (y : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
lemma mem_Gal_adjoin {y : Qb} {g : G} : g ∈ Gal (IntermediateField.adjoin ℚ {y}) ↔ g y = y := by
  refine ⟨fun h => mem_Gal.1 h y (IntermediateField.mem_adjoin_simple_self ℚ y), fun h => ?_⟩
  have : IntermediateField.adjoin ℚ {y} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer G y) h) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)
lemma exists_places (k : Fld) [NumberField k] (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 k)), ∀ v, v ∈ S ↔ ∃ p ∈ B, (p : 𝓞 k) ∈ v.asIdeal := by
  have : {v : HeightOneSpectrum (𝓞 k) | ∃ p ∈ B, (p : 𝓞 k) ∈ v.asIdeal}.Finite := by
    refine (B.finite_toSet.biUnion fun p hp => Ideal.finite_factors
      (I := Ideal.span {(p : 𝓞 k)}) (by simpa using (hB p hp).ne_zero)).subset ?_
    rintro v ⟨p, hp, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, Ideal.dvd_span_singleton.2 h⟩
  exact ⟨this.toFinset, fun v => by simp⟩
lemma prime_unique {R : Type} [CommRing R] {P : Ideal R} (hP : P ≠ ⊤) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (h1 : (p : R) ∈ P) (h2 : (q : R) ∈ P) : p = q := by
  by_contra h
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := R) ((Nat.coprime_primes hp hq).2 h)
  exact hP ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)))
lemma exists_prime_mem {P : Ideal AlgebraicIntegers₂} [hP : P.IsPrime] {n : ℕ} (hn : n ≠ 0) (h : (n : AlgebraicIntegers₂) ∈ P) :
    ∃ p ∈ n.primeFactors, (p : AlgebraicIntegers₂) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => exact (hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h))).elim
  | prime p hp => exact ⟨p, by simp [hp, hp.ne_zero], h⟩
  | mul a b ha hb =>
    have := mul_ne_zero_iff.1 hn
    rw [Nat.cast_mul] at h
    rw [Nat.primeFactors_mul this.1 this.2]
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨p, h1, h2⟩ := ha this.1 h; exact ⟨p, Finset.mem_union_left _ h1, h2⟩
    · obtain ⟨p, h1, h2⟩ := hb this.2 h; exact ⟨p, Finset.mem_union_right _ h1, h2⟩
lemma exists_prime_under (P : Ideal AlgebraicIntegers₂) [hP : P.IsMaximal] : ∃ p : ℕ, p.Prime ∧ (p : AlgebraicIntegers₂) ∈ P := by
  have := nf ⊥
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (under_ne_bot ⊥ P)
  obtain ⟨n, hn, hd⟩ := exists_nat_dvd (algebraMap _ AlgebraicIntegers₂ x) (fun h => hx0 (by
    apply NumberField.RingOfIntegers.ext
    have := congrArg (fun y : AlgebraicIntegers₂ => (y : Qb)) h
    exact Subtype.ext this))
  obtain ⟨p, h1, h2⟩ := exists_prime_mem hn (P.mem_of_dvd hd hx)
  exact ⟨p, Nat.prime_of_mem_primeFactors h1, h2⟩
end TB9
end
section
open scoped NumberField Pointwise Matrix
open IsDedekindDomain TB9
namespace TC9
variable {m l : ℕ} [Fact l.Prime] {A : Type} {H H' : Subgroup G} {F F' K E₀ k k' : Fld}
  {P P' : Ideal AlgebraicIntegers₂}
lemma Gal_sup_le_left : Gal (k ⊔ k') ≤ Gal k := Gal_anti le_sup_left
lemma Gal_sup_le_right : Gal (k ⊔ k') ≤ Gal k' := Gal_anti le_sup_right
lemma mem_Gal_sup {g : G} : g ∈ Gal (k ⊔ k') ↔ g ∈ Gal k ∧ g ∈ Gal k' := by rw [Gal_sup]; rfl
lemma loc_le : loc k P ≤ Gal k := inf_le_right
lemma loc_mono (h : k ≤ k') : loc k' P ≤ loc k P := inf_le_inf_left _ (Gal_anti h)
lemma mem_Dec_smul {g x : G} : x ∈ Dec (g • P) ↔ g⁻¹ * x * g ∈ Dec P := by
  simp only [mem_Dec, mul_smul, inv_smul_eq_iff]
lemma mem_Ine_smul {g x : G} : x ∈ Ine (g • P) ↔ g⁻¹ * x * g ∈ Ine P := by
  simp only [mem_Ine, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]
  exact ⟨fun h y => by simpa using h (g • y), fun h y => by simpa using h (g⁻¹ • y)⟩
end TC9
end
section
open scoped NumberField Pointwise Matrix
open IsDedekindDomain TB9
namespace TC9
variable {F F' K E₀ k k' N : Fld} {P P' : Ideal AlgebraicIntegers₂}
lemma Gal_bot (g : G) : g ∈ Gal ⊥ := by simp [Gal]
lemma bot_int (a : 𝓞 (⊥ : Fld)) : ∃ n : ℤ, a = n := by
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 (a : (⊥ : Fld)).2
  have hi : IsIntegral ℤ x := by
    rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Qb).injective, hx]
    exact (algebraMap (𝓞 (⊥ : Fld)) AlgebraicIntegers₂ a).2
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact ⟨n, NumberField.RingOfIntegers.ext (Subtype.ext (by simpa using hx.symm))⟩
lemma int_mem {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₂) ∈ P) (n : ℤ) :
    (n : AlgebraicIntegers₂) ∈ P ↔ (p : ℤ) ∣ n := by
  refine ⟨fun hn => by_contra fun hd => hP.ne_top ?_, fun ⟨c, e⟩ => by
    rw [e]; push_cast; exact P.mul_mem_right _ h⟩
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hd).map
    (Int.castRingHom AlgebraicIntegers₂)
  rw [Ideal.eq_top_iff_one, ← e]
  exact P.add_mem (P.mul_mem_left _ (by simpa using h)) (P.mul_mem_left _ hn)
lemma under_bot {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₂) ∈ P) (n : ℤ) :
    (n : 𝓞 (⊥ : Fld)) ∈ P.under (𝓞 (⊥ : Fld)) ↔ (p : ℤ) ∣ n := by
  rw [← int_mem hp hP h]; simp [Ideal.under, Ideal.mem_comap]
lemma same_bot {p : ℕ} (hp : p.Prime) (hP : P.IsMaximal) (hP' : P'.IsMaximal) (h : (p : AlgebraicIntegers₂) ∈ P)
    (h' : (p : AlgebraicIntegers₂) ∈ P') : ∃ g : G, P' = g • P := by
  obtain ⟨g, -, e⟩ := trans_primes ⊥ P P' (Ideal.ext fun a => by
    obtain ⟨n, rfl⟩ := bot_int a; rw [under_bot hp hP h, under_bot hp hP' h'])
  exact ⟨g, e⟩
lemma ram_bound (hN : FiniteDimensional ℚ N) : ∃ n : ℕ, ∀ p : ℕ, p.Prime → n < p → UnramIn p N := by
  obtain ⟨n, hn, h⟩ := ram_finite N
  refine ⟨n, fun p hp hlt P hP hpP => h P fun hnP => ?_⟩
  have := (int_mem hp hP hpP n).1 (by simpa using hnP)
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (by exact_mod_cast this)) (by omega)
lemma mem_Gal_cyc {n : ℕ} {g : G} : g ∈ Gal (cyc n) ↔ ∀ z : Qb, z ^ n = 1 → g z = z := by
  refine ⟨fun h z hz => mem_Gal.1 h z (IntermediateField.subset_adjoin _ _ hz), fun h => ?_⟩
  have : cyc n ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [cyc, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer G z)).2 (h z hz) hf
  exact mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (this hx) g
    (Subgroup.mem_zpowers g)
lemma fd_cyc {n : ℕ} (hn : 0 < n) : FiniteDimensional ℚ (cyc n) := by
  classical
  have : Finite {z : Qb | z ^ n = 1} := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : Qb)).toFinset.finite_toSet fun z hz => ?_
    simpa [Polynomial.mem_nthRoots hn] using hz
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
lemma Same.under (h : Same k P P') : P.under (𝓞 k) = P'.under (𝓞 k) := by
  obtain ⟨g, hg, rfl⟩ := h
  ext a
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    smul_alg (inv_mem hg)]
end TC9
end
section
open scoped NumberField Pointwise Matrix
open IsDedekindDomain TB9
namespace TC9
variable {m l : ℕ} [Fact l.Prime] {k N E₀ : Fld} {P : Ideal AlgebraicIntegers₂} {H : Subgroup G}
lemma mem_ladicClosureIntegers_iff {x : LadicAlgebraicClosure l} : x ∈ LadicClosureIntegers l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← PadicAlgCl.valuation_coe]; exact_mod_cast Iff.rfl
lemma exists_over {p : ℕ} (hp : p.Prime) : ∃ P : Ideal AlgebraicIntegers₂, P.IsMaximal ∧ (p : AlgebraicIntegers₂) ∈ P := by
  obtain ⟨P, a, b⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₂)
    (Ideal.span {(p : ℤ)}) (P_max := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.1 hp).irreducible) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int (algebraMap ℤ AlgebraicIntegers₂))]; exact bot_le)
  have : (p : ℤ) ∈ P.comap (algebraMap ℤ AlgebraicIntegers₂) := b ▸ Ideal.mem_span_singleton_self _
  exact ⟨P, a, by simpa using this⟩
end TC9
end
section
open scoped NumberField Pointwise Matrix TensorProduct
open IsDedekindDomain TB9 TC9 TC9.AmbientData₃ AlgebraicGeometry IsLocalRing
namespace ClassFieldAuxiliary
noncomputable def qq (k : Fld) (P : Ideal AlgebraicIntegers₂) : ℕ := Nat.card (𝓞 k ⧸ P.under (𝓞 k))
end ClassFieldAuxiliary
end
section
open scoped NumberField Pointwise Matrix Classical
open TB9 TC9
noncomputable section
namespace WeilGroupLocal
def InertiaSubgroupOver (k : Fld) (P : Ideal AlgebraicIntegers₂) : Subgroup G := Ine P ⊓ Gal k
def IsDeg (k : Fld) (P : Ideal AlgebraicIntegers₂) (g : G) (n : ℤ) : Prop :=
  g ∈ Gal k ∧ ∃ a b : ℕ, n = (a : ℤ) - b ∧
    ∀ x : AlgebraicIntegers₂, (g • x) ^ ClassFieldAuxiliary.qq k P ^ b - x ^ ClassFieldAuxiliary.qq k P ^ a ∈ P
def WW (k : Fld) (P : Ideal AlgebraicIntegers₂) : Subgroup G := Subgroup.closure {φ | IsFrob k P φ}
def deg (k : Fld) (P : Ideal AlgebraicIntegers₂) (g : G) : ℤ := Classical.epsilon (IsDeg k P g)
def Phi (k : Fld) (P : Ideal AlgebraicIntegers₂) : G := (Classical.epsilon (IsFrob k P))⁻¹
def nrm (k : Fld) (P : Ideal AlgebraicIntegers₂) (s : ℂ) (g : G) : ℂ := (ClassFieldAuxiliary.qq k P : ℂ) ^ ((deg k P g : ℂ) * s)
abbrev Mat (n : ℕ) (E : Type) : Type := Matrix (Fin n) (Fin n) E
section reps
variable {E : Type} [Field E] {n : ℕ}
def extendByZero₄ {A : Type} [Zero A] {H : Subgroup G} (f : H → A) : G → A :=
  fun g => if h : g ∈ H then f ⟨g, h⟩ else 0
def ch {H : Subgroup G} (ρ : H →* Mat n E) : G → E := extendByZero₄ fun g => (ρ g).trace
def Smooth {k : Fld} {P : Ideal AlgebraicIntegers₂} (ρ : WW k P →* Mat n E) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : WW k P, (g : G) ∈ InertiaSubgroupOver k P → (g : G) ∈ Gal N → ρ g = 1
def Irred {H : Type} [Group H] (ρ : H →* Mat n E) : Prop := 0 < n ∧
  ∀ V : Submodule E (Fin n → E), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def Bdd {H : Type} [Group H] (ρ : H →* Mat n ℂ) : Prop := ∃ C : ℝ, ∀ g i j, ‖ρ g i j‖ ≤ C
end reps
def IsCh (k : Fld) (P : Ideal AlgebraicIntegers₂) (n : ℕ) (θ : G → ℂ) : Prop :=
  ∃ ρ : WW k P →* Mat n ℂ, Smooth ρ ∧ θ = ch ρ
def IsIrr (k : Fld) (P : Ideal AlgebraicIntegers₂) (θ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : WW k P →* Mat n ℂ), Smooth ρ ∧ Irred ρ ∧ Bdd ρ ∧ θ = ch ρ
def IrreducibleWeilCharacter (k : Fld) (P : Ideal AlgebraicIntegers₂) : Type := {θ : G → ℂ // IsIrr k P θ}
def triv (H : Subgroup G) : G → ℂ := extendByZero₄ fun _ : H => 1
theorem isIrr_triv (k : Fld) (P : Ideal AlgebraicIntegers₂) : IsIrr k P (triv (WW k P)) := by
  refine ⟨1, 1, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩, ⟨one_pos, fun V _ => ?_⟩, ⟨1, fun g i j => ?_⟩, ?_⟩
  · exact (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V
  · rw [Subsingleton.elim i j]; simp
  · funext g; simp [triv, ch, extendByZero₄]
def trivialWeilCharacter (k : Fld) (P : Ideal AlgebraicIntegers₂) : IrreducibleWeilCharacter k P := ⟨_, isIrr_triv k P⟩
def mk0 (k : Fld) (P : Ideal AlgebraicIntegers₂) (θ : G → ℂ) : IrreducibleWeilCharacter k P := if h : IsIrr k P θ then ⟨θ, h⟩ else trivialWeilCharacter k P
def irreducibleDecomposition (k : Fld) (P : Ideal AlgebraicIntegers₂) (θ : G → ℂ) : Multiset (IrreducibleWeilCharacter k P) :=
  Classical.epsilon fun M => (M.map fun a => a.1).sum = θ
def dec (k : Fld) (P : Ideal AlgebraicIntegers₂) (θ : G → ℂ) : Multiset (IrreducibleWeilCharacter k P × ℝ) :=
  Classical.epsilon fun M => (M.map fun a => a.1.1 * nrm k P a.2).sum = θ
def conjRestrictCharacter (H : Subgroup G) (s : G) (θ : G → ℂ) : G → ℂ := extendByZero₄ fun g : H => θ (s⁻¹ * g * s)
def inducedCharacter₂ (H H' : Subgroup G) (θ : G → ℂ) : G → ℂ :=
  extendByZero₄ fun g : H => ∑ᶠ x : H ⧸ H'.subgroupOf H, θ ((x.out⁻¹ * g * x.out : H) : G)
def IsUnramifiedWeilCharacter {k : Fld} {P : Ideal AlgebraicIntegers₂} (a : IrreducibleWeilCharacter k P) : Prop := ∀ g ∈ InertiaSubgroupOver k P, a.1 g = 1
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Matrix Classical
open TB9 TC9 IsDedekindDomain MeasureTheory NumberField
noncomputable section
namespace WeilGroupLocal
structure Pt where
  k : Fld
  fd : FiniteDimensional ℚ k
  v : HeightOneSpectrum (𝓞 k)
  P : Ideal AlgebraicIntegers₂
  max : P.IsMaximal
  ov : P.under (𝓞 k) = v.asIdeal
namespace Pt
local instance instNumberFieldPointField (x : Pt) : NumberField x.k := { to_finiteDimensional := x.fd }
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.WeilGroupLocal.Pt.instNumberFieldPointField
abbrev K (x : Pt) : Type := x.v.adicCompletion x.k
abbrev D (x : Pt) : Subgroup G := TC9.loc x.k x.P
abbrev W (x : Pt) : Subgroup G := WW x.k x.P
abbrev q (x : Pt) : ℕ := ClassFieldAuxiliary.qq x.k x.P
local instance instMeasurableSpacePointCompletion (x : Pt) : MeasurableSpace x.K := borel _
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.WeilGroupLocal.Pt.instMeasurableSpacePointCompletion
def FieldWithPlaceLe (x y : Pt) : Prop := x.k ≤ y.k ∧ x.P = y.P
def IsExt (x y : Pt) (f : x.K →+* y.K) : Prop := Continuous f ∧ ∀ (a : x.k) (b : y.k),
  (a : Qb) = b → f (algebraMap x.k x.K a) = algebraMap y.k y.K b
def nm (x y : Pt) (b : y.K) : x.K :=
  if h : ∃ f, IsExt x y f then (letI := h.choose.toAlgebra; Algebra.norm x.K b) else 0
def tr (x y : Pt) (b : y.K) : x.K :=
  if h : ∃ f, IsExt x y f then (letI := h.choose.toAlgebra; Algebra.trace x.K y.K b) else 0
def LocalNormSet (x y : Pt) : Set x.Kˣ := {a | ∃ b : y.Kˣ, (a : x.K) = nm x y b}
def IsAbelianLocalExtension (x y : Pt) : Prop := FieldWithPlaceLe x y ∧ ∀ a ∈ x.D, ∀ b ∈ x.D, a * b * a⁻¹ * b⁻¹ ∈ y.D
def Unif (x : Pt) (π : x.K) : Prop := Valued.v π = WithZero.exp (-1 : ℤ)
end Pt
abbrev Ab (H : Subgroup G) : Type := TopologicalAbelianization H
def toAb {H : Subgroup G} (g : H) : Ab H := QuotientGroup.mk g
def IsPhiL (x : Pt) (φ : x.Kˣ →* Ab x.D) : Prop :=
  (∀ (π : x.Kˣ) (g : x.D), x.Unif π → φ π = toAb g → IsFrob x.k x.P g) ∧
  ∀ y : Pt, x.IsAbelianLocalExtension y → (∀ (a : x.Kˣ) (g : x.D), φ a = toAb g → ((g : G) ∈ y.D ↔ a ∈ x.LocalNormSet y)) ∧
    ∀ g : x.D, ∃ (a : x.Kˣ) (g' : x.D), φ a = toAb g' ∧ (g' : G)⁻¹ * g ∈ y.D
def localArtinMap (x : Pt) : x.Kˣ →* Ab x.D := Classical.epsilon (IsPhiL x)
def localWeilReciprocity (x : Pt) : x.W →* x.Kˣ := Classical.epsilon fun r =>
  ∀ (w : x.W) (g : x.D), (g : G) = w → localArtinMap x (r w) = (toAb g)⁻¹
def chQ (x : Pt) (χ : x.Kˣ →* ℂˣ) : G → ℂ := extendByZero₄ fun w : x.W => (χ (localWeilReciprocity x w) : ℂ)
def nPsi (x : Pt) (ψ : AddChar x.K Circle) : ℤ :=
  sSup {n : ℤ | ∀ y : x.K, Valued.v y ≤ WithZero.exp n → ψ y = 1}
def cond (x : Pt) (χ : x.Kˣ →* ℂˣ) : ℕ := sInf {m : ℕ | ∀ u : x.Kˣ, Valued.v (u : x.K) = 1 →
  Valued.v ((u : x.K) - 1) ≤ WithZero.exp (-(m : ℤ)) → χ u = 1}
def Pt.O (x : Pt) : Set x.K := {y | Valued.v y ≤ 1}
def tate (x : Pt) (χ : x.Kˣ →* ℂˣ) (ψ : AddChar x.K Circle) (dx : Measure x.K) : ℂ :=
  if cond x χ = 0 then
    ((χ (Classical.epsilon fun π : x.Kˣ => x.Unif π) : ℂ) * x.q) ^ nPsi x ψ * (dx.real x.O : ℝ)
  else ∫ y in {y : x.K | Valued.v y = WithZero.exp ((cond x χ : ℤ) + nPsi x ψ)},
    (if h : y = 0 then 0 else ((χ (Units.mk0 y h))⁻¹ : ℂˣ) * (ψ y : ℂ)) ∂dx
def GoodPsi (x : Pt) (ψ : AddChar x.K Circle) : Prop := Continuous ψ ∧ ψ ≠ 1
abbrev EpsFun : Type := ∀ x : Pt, AddChar x.K Circle → Measure x.K → (G → ℂ) → ℂ
structure IsEps (e : EpsFun) : Prop where
  ne : ∀ x ψ dx n θ, GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ → e x ψ dx θ ≠ 0
  iso : ∀ (x : Pt) P' hP' ho' ψ dx n θ, ∀ s ∈ Gal x.k, P' = s • x.P → GoodPsi x ψ →
    dx.IsAddHaarMeasure → IsCh x.k x.P n θ →
    e ⟨x.k, x.fd, x.v, P', hP', ho'⟩ ψ dx (conjRestrictCharacter (WW x.k P') s θ) = e x ψ dx θ
  add : ∀ x ψ dx n n' θ θ', GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ →
    IsCh x.k x.P n' θ' → e x ψ dx (θ + θ') = e x ψ dx θ * e x ψ dx θ'
  meas : ∀ x ψ dx n θ (a : NNReal), GoodPsi x ψ → dx.IsAddHaarMeasure → IsCh x.k x.P n θ → a ≠ 0 →
    e x ψ (a • dx) θ = (a : ℝ) ^ n * e x ψ dx θ
  ind : ∀ (x y : Pt) ψ ψ' dx dy n θ θ', x.FieldWithPlaceLe y → GoodPsi x ψ → (∀ b, ψ' b = ψ (x.tr y b)) →
    dx.IsAddHaarMeasure → dy.IsAddHaarMeasure → IsCh y.k y.P n θ → IsCh y.k y.P n θ' →
    e x ψ dx (inducedCharacter₂ x.W y.W θ) * e y ψ' dy θ' = e x ψ dx (inducedCharacter₂ x.W y.W θ') * e y ψ' dy θ
  one : ∀ x ψ dx (χ : x.Kˣ →* ℂˣ), GoodPsi x ψ → dx.IsAddHaarMeasure → Continuous χ →
    e x ψ dx (chQ x χ) = tate x χ ψ dx
def weilEpsilonFactor : EpsFun := Classical.epsilon IsEps
def IsStd (x : Pt) (ψ : AddChar x.K Circle) : Prop := (∀ y ∈ x.O, ψ y = 1) ∧ ∀ a : x.k,
  (∀ w : HeightOneSpectrum (𝓞 x.k), w ≠ x.v → w.valuation x.k a ≤ 1) →
    ψ (algebraMap x.k x.K a) = Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ x.k a : ℚ)))
def psi (x : Pt) : AddChar x.K Circle := Classical.epsilon (IsStd x)
def sd (x : Pt) (ψ : AddChar x.K Circle) : Measure x.K := Classical.epsilon fun dx =>
  dx.IsAddHaarMeasure ∧ dx.real x.O = (x.q : ℝ) ^ (-(nPsi x ψ : ℝ) / 2)
abbrev IdeleGroup₂ (k : Type) [Field k] [NumberField k] : Type :=
  (({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) ×
    (FiniteAdeleRing (𝓞 k) k)ˣ
section
variable {k : Type} [Field k] [NumberField k]
def IsLocalIdeleAt (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) (a : IdeleGroup₂ k) : Prop :=
  a.1 = 1 ∧ a.2.val v = b ∧ ∀ w, w ≠ v → a.2.val w = 1
def principalIdele₃ (k : Type) [Field k] [NumberField k] : kˣ →* IdeleGroup₂ k :=
  ((MonoidHom.pi fun w : {w : InfinitePlace k // w.IsReal} =>
      Units.map (InfinitePlace.embedding_of_isReal w.2).toMonoidHom).prod
    (MonoidHom.pi fun w : {w : InfinitePlace k // w.IsComplex} =>
      Units.map w.1.embedding.toMonoidHom)).prod (FiniteAdeleRing.unitEmbedding (𝓞 k) k)
end
def IsConjAt (k : Fld) (v : InfinitePlace k) (c : G) : Prop := ∃ φ : Qb →+* ℂ,
  InfinitePlace.mk (φ.comp (algebraMap k Qb)) = v ∧ ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)
def NmI (k L : Fld) [NumberField k] : Set (IdeleGroup₂ k) := {a |
  (∀ v P hP ho (y : Pt), Pt.FieldWithPlaceLe ⟨k, inferInstance, v, P, hP, ho⟩ y → y.k = L →
    ∃ b : y.Kˣ, a.2.val v = Pt.nm ⟨k, inferInstance, v, P, hP, ho⟩ y b) ∧
  ∀ v c, IsConjAt k v.1 c → c ∉ Gal L → 0 < (a.1.1 v : ℝ)}
def AbG (k L : Fld) : Prop := k ≤ L ∧ FiniteDimensional ℚ L ∧
  ∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal L
def IsPhiG (k : Fld) [NumberField k] (φ : IdeleGroup₂ k →* Ab (Gal k)) : Prop := Continuous φ ∧
  (∀ v P hP ho (b : (v.adicCompletion k)ˣ) a (g : TC9.loc k P), IsLocalIdeleAt v b a →
    localArtinMap ⟨k, inferInstance, v, P, hP, ho⟩ b = toAb g → φ a = toAb ⟨g, g.2.2⟩) ∧
  (∀ v (b : ℝˣ), (0 < (b : ℝ) → φ ((Pi.mulSingle v b, 1), 1) = 1) ∧ ((b : ℝ) < 0 →
    ∀ c : Gal k, IsConjAt k v.1 c → φ ((Pi.mulSingle v b, 1), 1) = toAb c)) ∧
  ∀ z, φ ((1, z), 1) = 1
def globalArtinMap (k : Fld) [NumberField k] : IdeleGroup₂ k →* Ab (Gal k) := Classical.epsilon (IsPhiG k)
def hecke (k : Fld) [NumberField k] {A : Type} [CommGroup A] (χ : Gal k →* A) : IdeleGroup₂ k →* A :=
  Classical.epsilon fun μ => ∀ (a : IdeleGroup₂ k) (g : Gal k), globalArtinMap k a = toAb g → μ a = (χ g)⁻¹
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Matrix Classical
open TB9 TC9 IsDedekindDomain NumberField
noncomputable section
namespace WeilGroupLocal
abbrev IndecomposableWeilDeligne (x : Pt) : Type := IrreducibleWeilCharacter x.k x.P × ℕ
def seg (x : Pt) (j : ℕ) (s : ℂ) : G → ℂ := ∑ i ∈ Finset.range (j + 1), nrm x.k x.P (s + (j : ℂ) / 2 - i)
def weilDeligneEpsilonFactor (x : Pt) (ψ : AddChar x.K Circle) (a : IndecomposableWeilDeligne x) (s : ℂ) : ℂ :=
  weilEpsilonFactor x ψ (sd x ψ) (a.1.1 * seg x a.2 s) * if IsUnramifiedWeilCharacter a.1 then
    ∏ i ∈ Finset.range a.2, -(a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2 - (i + 1 : ℕ)))) else 1
def locOf (x : Pt) : TotallyRealFieldSetting.Loc where
  Irr := IndecomposableWeilDeligne x
  dim a := ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
  one := (trivialWeilCharacter x.k x.P, 0)
  dual a := (mk0 x.k x.P fun g => a.1.1 g⁻¹, a.2)
  ten a b := (irreducibleDecomposition x.k x.P (a.1.1 * b.1.1)).bind fun c =>
    (Multiset.range (min a.2 b.2 + 1)).map fun i => (c, a.2 + b.2 - 2 * i)
  cu a := (a.1, 0)
  len a := a.2 + 1
  unr a := a.2 = 0 ∧ IsUnramifiedWeilCharacter a.1
  ev a := a.1.1 (Phi x.k x.P)
  q := x.q
  Linv a s := if IsUnramifiedWeilCharacter a.1 then 1 - a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) else 1
  eps := weilDeligneEpsilonFactor x (psi x)
def weilDeligneInduction (x y : Pt) (s : G) (a : IndecomposableWeilDeligne y) : Multiset (IndecomposableWeilDeligne x) :=
  (irreducibleDecomposition x.k x.P (conjRestrictCharacter x.W s⁻¹ (inducedCharacter₂ (WW x.k y.P) y.W a.1.1))).map fun c => (c, a.2)
def mv (x y : Pt) : G := Classical.epsilon fun s => s ∈ Gal x.k ∧ y.P = s • x.P
theorem exists_over (k : Fld) [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    ∃ P : Ideal AlgebraicIntegers₂, P.IsMaximal ∧ P.under (𝓞 k) = v.asIdeal := by
  have := v.isMaximal
  obtain ⟨P, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AlgebraicIntegers₂) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 k) AlgebraicIntegers₂)).1
        (FaithfulSMul.algebraMap_injective _ _)]
      exact bot_le)
  exact ⟨P, h1, h2⟩
def ptV (k : Fld) [NumberField k] (v : HeightOneSpectrum (𝓞 k)) : Pt :=
  ⟨k, inferInstance, v, (exists_over k v).choose, (exists_over k v).choose_spec.1,
    (exists_over k v).choose_spec.2⟩
def ptP (k : Fld) (fd : FiniteDimensional ℚ k) (P : Ideal AlgebraicIntegers₂) (hP : P.IsMaximal) : Pt :=
  haveI : NumberField k := { to_finiteDimensional := fd }
  haveI : (P.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  ⟨k, fd, ⟨P.under (𝓞 k), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField k)⟩, P, hP, rfl⟩
open TotallyRealFieldSetting
abbrev pt (K : TotallyRealField₂) (v : FinitePlaceOf K) : Pt := ptV K.K v
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Matrix Classical
open TB9 TC9 IsDedekindDomain NumberField
noncomputable section
namespace WeilGroupLocal
def LocRec : Prop := ∀ x : Pt, ∃! φ, IsPhiL x φ
def LocEx : Prop := ∀ (x : Pt) (U : Subgroup x.Kˣ),
  (∃ y, x.IsAbelianLocalExtension y ∧ (U : Set x.Kˣ) = x.LocalNormSet y) ↔ IsOpen (U : Set x.Kˣ) ∧ U.FiniteIndex
def LocNorm : Prop := ∀ x y : Pt, x.FieldWithPlaceLe y → ∀ (b : y.Kˣ) (a : x.Kˣ) (g : y.D) (g' : x.D),
  (g' : G) = g → (a : x.K) = x.nm y b → localArtinMap y b = toAb g → localArtinMap x a = toAb g'
def GlobRec : Prop := ∀ (k : Fld) [NumberField k], (∃! φ, IsPhiG k φ) ∧ (∀ u, globalArtinMap k (principalIdele₃ k u) = 1) ∧
  ∀ L, AbG k L → (∀ a (g : Gal k), globalArtinMap k a = toAb g →
      ((g : G) ∈ Gal L ↔ ∃ u, ∃ b ∈ NmI k L, a = principalIdele₃ k u * b)) ∧
    ∀ g : Gal k, ∃ a, ∃ g' : Gal k, globalArtinMap k a = toAb g' ∧ (g' : G)⁻¹ * g ∈ Gal L
def GlobEx : Prop := ∀ (k : Fld) [NumberField k] (U : Subgroup (IdeleGroup₂ k)), IsOpen (U : Set (IdeleGroup₂ k)) →
  U.FiniteIndex → (principalIdele₃ k).range ≤ U →
  ∃ L, AbG k L ∧ ∀ a, a ∈ U ↔ ∃ u, ∃ b ∈ NmI k L, a = principalIdele₃ k u * b
def Cheb : Prop := ∀ (k L : Fld) [NumberField k], FiniteDimensional ℚ L → GalOver k L →
  ∀ C : Set (Gal k ⧸ (Gal L).subgroupOf (Gal k)),
    (∀ g h : Gal k, (g : Gal k ⧸ _) ∈ C → ((h * g * h⁻¹ : Gal k) : Gal k ⧸ _) ∈ C) →
    NumberField.Set.HasDirichletDensity {v : HeightOneSpectrum (𝓞 k) |
      ∀ P : Ideal AlgebraicIntegers₂, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → InertiaSubgroupOver k P ≤ Gal L ∧
        ∀ φ : Gal k, IsFrob k P φ → (φ : Gal k ⧸ _) ∈ C}
      ((C.ncard : ℝ) / Nat.card (Gal k ⧸ (Gal L).subgroupOf (Gal k)))
def DeligneEpsilonExistsUnique : Prop := (∃ e, IsEps e) ∧ ∀ e e', IsEps e → IsEps e' → ∀ x ψ dx n θ, GoodPsi x ψ →
  dx.IsAddHaarMeasure → IsCh x.k x.P n θ → e x ψ dx θ = e' x ψ dx θ
structure ClassFieldTheoryStatements : Prop where
  lr : LocRec
  le : LocEx
  ln : LocNorm
  gr : GlobRec
  ge : GlobEx
end WeilGroupLocal
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
abbrev Pl := HeightOneSpectrum (𝓞 F)
abbrev LocalCompletion₂ (v : Pl F) := v.adicCompletion F
variable (S0 : Finset (Pl F)) (n : ℕ)
abbrev Mat (R : Type) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R
abbrev Sp (R : Type) [CommRing R] := Matrix.symplecticGroup (Fin n) R
abbrev SymplecticFinitePlacePoints := (v : S0) → Sp n (LocalCompletion₂ F v)
abbrev SymplecticSAdicPoints := (InfinitePlace F → Sp n ℝ) × SymplecticFinitePlacePoints F S0 n
abbrev GeneralLinearSAdicPoints := (InfinitePlace F → GL (Fin n) ℝ) × ((v : S0) → GL (Fin n) (LocalCompletion₂ F v))
variable {F S0 n}
def toV (v : Pl F) : F →+* LocalCompletion₂ F v := algebraMap F (LocalCompletion₂ F v)
def matrixSupNorm₂ {m k R : Type} [Fintype m] [Fintype k] [NormedRing R] (A : Matrix m k R) : ℝ :=
  ‖(fun i j => A i j : m → k → R)‖
def ht (g : SymplecticSAdicPoints F S0 n) : ℝ :=
  ⨆ w, max (matrixSupNorm₂ (g.1 w : Mat n ℝ)) (matrixSupNorm₂ (((g.1 w)⁻¹ : Sp n ℝ) : Mat n ℝ))
def pl (g : Mat n F) (σ : Fin n → Fin n ⊕ Fin n) : F := (Matrix.of fun i j => g (Sum.inr i) (σ j)).det
def nc (σ : Fin n → Fin n ⊕ Fin n) : ℤ := (Finset.univ.filter fun j => (σ j).isLeft).card
def hB (g : Mat n F) (T : ℕ) : ℝ :=
  ∏ w : InfinitePlace F, ⨆ σ, w (pl g σ) * (T : ℝ) ^ (2 * nc σ - 2 * n)
def hT (a : GeneralLinearSAdicPoints F S0 n) : ℝ :=
  ((∏ w, |(a.1 w).val.det|) * ∏ v, ‖(a.2 v).val.det‖)⁻¹
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
open AdelicSymplecticBasics
section gen
variable {A : Type} [CommRing A] {n : ℕ}
local instance (priority := high) sp_measurableSpace [TopologicalSpace A] : MeasurableSpace (Sp n A) := borel _
scoped[ComplementsTheory] attribute [instance high] ComplementsTheory.TA.sp_measurableSpace
local instance (priority := high) glMeas {ι : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace A] :
    MeasurableSpace (GL ι A) := borel _
scoped[ComplementsTheory] attribute [instance high] ComplementsTheory.TA.glMeas
end gen
section loc
variable {F : Type} [Field F] [NumberField F] (n : ℕ) (v : Pl F)
local instance (priority := high) fvMeas : MeasurableSpace (LocalCompletion₂ F v) := borel _
scoped[ComplementsTheory] attribute [instance high] ComplementsTheory.TA.fvMeas
def residueCardReal : ℝ := Ideal.absNorm v.asIdeal
def unif : (LocalCompletion₂ F v)ˣ := Classical.epsilon fun x => ‖x.val‖ = (residueCardReal v)⁻¹
end loc
end TA
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
open AdelicSymplecticBasics
def hc {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then MvPolynomial.eval t (MvPolynomial.hsymm ι ℂ k.toNat) else 0
end TA
end
end
section
open Finset Filter Topology NumberField IsDedekindDomain
namespace S10
theorem summable_finsupp_prod {P : Type*} (w : P → ℝ) (h0 : ∀ p, 0 ≤ w p) (h1 : ∀ p, w p ≤ 1 / 2)
    (hs : Summable w) : Summable fun e : P →₀ ℕ => e.prod fun p k => w p ^ k := by
  classical
  refine summable_of_sum_le (c := Real.exp (2 * ∑' p, w p))
    (fun e => prod_nonneg fun p _ => pow_nonneg (h0 p) _) fun T => ?_
  let F : Finset P := T.biUnion Finsupp.support
  have hF : ∀ e ∈ T, e.support ⊆ F := fun e he => subset_biUnion_of_mem _ he
  let n : ℕ := T.sup (fun e => F.sup e) + 1
  let r : (P →₀ ℕ) → F → ℕ := fun e p => e p
  have inj : Set.InjOn r T := by
    intro a ha b hb h
    ext p
    by_cases hp : p ∈ F
    · exact congrFun h ⟨p, hp⟩
    · rw [Finsupp.notMem_support_iff.1 fun x => hp (hF a ha x),
        Finsupp.notMem_support_iff.1 fun x => hp (hF b hb x)]
  calc ∑ e ∈ T, e.prod (fun p k => w p ^ k) = ∑ e ∈ T, ∏ p : F, w p ^ r e p := by
        refine sum_congr rfl fun e he => ?_
        rw [Finsupp.prod_of_support_subset _ (hF e he) _ (by simp),
          prod_coe_sort F fun p => w p ^ e p]
    _ = ∑ x ∈ T.image r, ∏ p : F, w p ^ x p := (sum_image (f := fun x => ∏ p : F, w p ^ x p) inj).symm
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : F => range n), ∏ p : F, w p ^ x p := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
          fun _ _ _ => prod_nonneg fun p _ => pow_nonneg (h0 p) _
        obtain ⟨e, he, rfl⟩ := mem_image.1 hx
        refine Fintype.mem_piFinset.2 fun p => mem_range.2 (Nat.lt_succ_of_le ?_)
        exact (le_sup (f := e) p.2).trans (le_sup (f := fun e : P →₀ ℕ => F.sup e) he)
    _ = ∏ p : F, ∑ k ∈ range n, w p ^ k := (prod_univ_sum _ _).symm
    _ ≤ ∏ p : F, Real.exp (2 * w p) := by
        refine prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => pow_nonneg (h0 p) _) fun p _ => ?_
        have a := h0 p
        have b := h1 p
        have c := (summable_geometric_of_lt_one a (by linarith)).sum_le_tsum (range n)
          fun _ _ => pow_nonneg a _
        rw [tsum_geometric_of_lt_one a (by linarith)] at c
        refine c.trans (le_trans ?_ (Real.add_one_le_exp _))
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
    _ ≤ _ := by
        rw [← Real.exp_sum, ← mul_sum, sum_coe_sort F w]
        gcongr
        exact hs.sum_le_tsum _ fun p _ => h0 p
variable (K : Type) [Field K] [NumberField K]
theorem ideal_summable_iff {s : ℝ} (hs : 0 < s) :
    (Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ↔
      LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) s := by
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff,
    summable_sigma_of_nonneg fun _ => by simp only [Function.comp]; positivity,
    LSeriesSummable, ← summable_norm_iff (f := LSeries.term _ _)]
  refine (and_iff_right fun n => ?_).trans (summable_congr fun n => ?_)
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
    exact Summable.of_finite
  · have : ∀ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ∘
          (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I)) ⟨n, y⟩
          = (n : ℝ) ^ (-s) := fun y => by simp [y.2]
    rw [tsum_congr this, tsum_const, LSeries.norm_term_eq]
    split_ifs with h
    · simp [h, hs.ne']
    · simp [Real.rpow_neg, div_eq_mul_inv]
theorem ideal_summable {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s) := by
  rw [ideal_summable_iff K (by linarith)]
  have := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))
  obtain ⟨x, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT hs)).exists
  refine LSeriesSummable.of_re_le_re (s := x) (by simpa using h2.2.le) ?_
  by_contra h
  exact h1 (by rw [dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ h, mul_zero])
theorem ideal_not_summable :
    ¬ Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-1 : ℝ) := by
  rw [ideal_summable_iff K one_pos, LSeriesSummable, ← summable_norm_iff]
  intro h
  refine Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K)
    (tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) ?_)
  refine Filter.Tendsto.zero_mul_isBoundedUnder_le ?_
    ⟨∑' n, ‖LSeries.term (fun n => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n})
      (1 : ℝ) n‖, ?_⟩
  · have : Continuous fun s : ℝ => (s : ℂ) - 1 := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · rw [eventually_map]
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact tsum_of_norm_bounded h.hasSum fun n =>
      LSeries.norm_term_le_of_re_le_re _ (by simpa using le_of_lt hs) n
theorem two_le_norm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have a : Ideal.absNorm v.asIdeal ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
  have b : Ideal.absNorm v.asIdeal ≠ 1 := by simpa [Ideal.absNorm_eq_one_iff] using v.isPrime.ne_top
  omega
theorem primes_not_summable :
    ¬ Summable fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  intro h
  have S := summable_finsupp_prod _ (fun _ => by positivity) (fun v => by
    rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast two_le_norm K v)) h
  have ex : ∀ I : Ideal (𝓞 K), I ≠ 0 →
      ∃ e : HeightOneSpectrum (𝓞 K) →₀ ℕ, e.prod (fun v k => v.asIdeal ^ k) = I := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ x hx => exact fun _ => ⟨0, by simp [Ideal.isUnit_iff.1 hx]⟩
    | h₃ a p ha hp ih =>
      obtain ⟨e, he⟩ := ih ha
      refine fun _ => ⟨Finsupp.single ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ 1 + e, ?_⟩
      rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), he]; simp
  choose! e he using ex
  have S2 := S.comp_injective (i := fun I : ↥({0}ᶜ : Set (Ideal (𝓞 K))) => e I)
    fun a b hab => Subtype.ext (by rw [← he a a.2, ← he b b.2, show e a = e b from hab])
  refine ideal_not_summable K ((Set.finite_singleton 0).summable_compl_iff.1 (S2.congr fun I => ?_))
  simp only [Function.comp, Real.rpow_neg_one]
  conv_rhs => rw [← he I I.2]
  simp [Finsupp.prod]
end S10
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealLocalGeneralLinear
open TotallyRealFieldSetting TotallyRealFieldSetting.Loc TotallyRealFieldSetting.AmbientData₂
local instance instIsTotallyRealBaseField (K : TotallyRealField₂) : IsTotallyReal K.K := K.tr
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TotallyRealLocalGeneralLinear.instIsTotallyRealBaseField
section loc
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev GLv (ι : Type) [Fintype ι] [DecidableEq ι] (v : AdelicSymplecticBasics.Pl F) := GL ι (AdelicSymplecticBasics.LocalCompletion₂ F v)
end loc
end TotallyRealLocalGeneralLinear
end
end
section
open NumberField IsDedekindDomain MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TA
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
theorem one_lt_residueCard₄ : 1 < residueCardReal v := by
  unfold residueCardReal; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
theorem residueCard_pos : 0 < residueCardReal v := one_pos.trans (one_lt_residueCard₄ v)
theorem residueCard_ne_zero₂ : residueCardReal v ≠ 0 := (residueCard_pos v).ne'
theorem residueCard_eq_natCard_quotient : residueCardReal v = Nat.card (𝓞 F ⧸ v.asIdeal) := by
  unfold residueCardReal; rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem norm_of_val {x : LocalCompletion₂ F v} {k : ℤ} (h : Valued.v x = WithZero.exp k) : ‖x‖ = residueCardReal v ^ k := by
  rw [FinitePlace.norm_def, h, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp [residueCardReal, WithZero.exp]
variable {v} in
theorem exists_norm_zpow {x : LocalCompletion₂ F v} (hx : x ≠ 0) : ∃ k : ℤ, ‖x‖ = residueCardReal v ^ k :=
  ⟨_, norm_of_val v (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
theorem norm_unif : ‖(unif v).val‖ = (residueCardReal v)⁻¹ := by
  have : ∃ x : (LocalCompletion₂ F v)ˣ, ‖x.val‖ = (residueCardReal v)⁻¹ := by
    obtain ⟨x, hx⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-1))
    have h := norm_of_val v hx
    rw [zpow_neg_one] at h
    exact ⟨Units.mk0 x (norm_pos_iff.1 (h ▸ inv_pos.2 (residueCard_pos v))), h⟩
  exact Classical.epsilon_spec this
theorem norm_unif_zpow (k : ℤ) : ‖(unif v ^ k).val‖ = residueCardReal v ^ (-k) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_unif, inv_zpow']
variable {v}
theorem norm_lt_zpow_iff (x : LocalCompletion₂ F v) (k : ℤ) : ‖x‖ < residueCardReal v ^ (k + 1) ↔ ‖x‖ ≤ residueCardReal v ^ k := by
  by_cases hx : x = 0
  · simp [hx, zpow_pos (residueCard_pos v), (zpow_pos (residueCard_pos v) _).le]
  obtain ⟨j, hj⟩ := exists_norm_zpow hx
  rw [hj, zpow_lt_zpow_iff_right₀ (one_lt_residueCard₄ v), zpow_le_zpow_iff_right₀ (one_lt_residueCard₄ v)]; omega
theorem norm_lt_one_iff (x : LocalCompletion₂ F v) : ‖x‖ < 1 ↔ ‖x‖ ≤ (residueCardReal v)⁻¹ := by
  simpa using norm_lt_zpow_iff x (-1)
theorem mem_int_iff (x : LocalCompletion₂ F v) : x ∈ v.adicCompletionIntegers F ↔ ‖x‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valued.toNormedField.norm_le_one_iff]
theorem completion_norm_add_le {x y : LocalCompletion₂ F v} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
theorem completion_norm_sub_le {x y : LocalCompletion₂ F v} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact completion_norm_add_le hx (by rwa [norm_neg])
theorem completion_norm_add_lt {x y : LocalCompletion₂ F v} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
theorem norm_toCompletion_int_le_one (a : 𝓞 F) : ‖toV v (a : F)‖ ≤ 1 := FinitePlace.norm_le_one F v a
theorem norm_toCompletion_lt_one_iff (a : 𝓞 F) : ‖toV v (a : F)‖ < 1 ↔ a ∈ v.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem F v a
variable (v)
local instance localField_nontriviallyNormedField : NontriviallyNormedField (LocalCompletion₂ F v) where
  non_trivial := ⟨(unif v ^ (-1 : ℤ)).val, by rw [norm_unif_zpow]; simpa using one_lt_residueCard₄ v⟩
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.localField_nontriviallyNormedField
local instance fvBorel : BorelSpace (LocalCompletion₂ F v) := ⟨rfl⟩
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.fvBorel
theorem denseRange_toCompletion₂ : DenseRange (toV v) := HeightOneSpectrum.denseRange_algebraMap F v
variable {v}
theorem exists_int_approx {x : LocalCompletion₂ F v} (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : 𝓞 F, ‖x - toV v (a : F)‖ < ε := by
  obtain ⟨y, hy⟩ := (denseRange_toCompletion₂ v).exists_dist_lt x (lt_min hε one_pos)
  rw [dist_eq_norm, lt_min_iff] at hy
  have h1 : ‖toV v y‖ ≤ 1 := by simpa using completion_norm_sub_le hx hy.2.le
  have h2 : v.valuation F y ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (mem_int_iff _).2 h1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_residueCard₄ v))
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v h2
    (Units.mk0 (WithZero.exp (-k : ℤ)) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  have h3 : ‖toV v y - toV v (a : F)‖ < ε := by
    rw [norm_sub_rev, ← map_sub]
    by_cases h0 : toV v ((a : F) - y) = 0
    · rwa [h0, norm_zero]
    have e := (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v)).2 h0)).symm
    rw [norm_of_val v e]
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at ha
    have ha' : Valued.v (toV v ((a : F) - y)) < WithZero.exp (-k : ℤ) := ha
    rw [e, WithZero.exp_lt_exp] at ha'
    refine lt_trans ((zpow_lt_zpow_iff_right₀ (one_lt_residueCard₄ v)).2 ha') ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow]
  simpa using completion_norm_add_lt hy.1 h3
variable (v)
theorem exists_reps : ∃ R : Finset (LocalCompletion₂ F v), (R.card : ℝ) = residueCardReal v ∧ (∀ r ∈ R, ‖r‖ ≤ 1) ∧
    (∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ < 1 → r = r') ∧ ∀ x, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ < 1 := by
  classical
  have : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let f : (𝓞 F ⧸ v.asIdeal) → LocalCompletion₂ F v := fun c => toV v ((Quotient.out c : 𝓞 F) : F)
  have key : ∀ (a : 𝓞 F) c, ‖toV v (a : F) - f c‖ < 1 ↔ Ideal.Quotient.mk _ a = c := fun a c => by
    have e : ((a - Quotient.out c : 𝓞 F) : F) = (a : F) - ((Quotient.out c : 𝓞 F) : F) := by simp
    rw [← map_sub, ← e, norm_toCompletion_lt_one_iff, ← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
  have inj : ∀ c c', ‖f c - f c'‖ < 1 → c = c' := fun c c' h => by
    rw [← (key _ _).1 h, Ideal.Quotient.mk_out]
  refine ⟨Finset.univ.image f, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [Finset.card_image_of_injective _ fun c c' h => inj c c' (by simp [h]), residueCard_eq_natCard_quotient]; simp
  · simp only [Finset.mem_image]; rintro _ ⟨c, -, rfl⟩; exact norm_toCompletion_int_le_one _
  · simp only [Finset.mem_image]; rintro _ ⟨c, -, rfl⟩ _ ⟨c', -, rfl⟩ h; rw [inj c c' h]
  · obtain ⟨a, ha⟩ := exists_int_approx hx one_pos
    refine ⟨f (Ideal.Quotient.mk _ a), by simp, ?_⟩
    simpa using completion_norm_add_lt ha ((key a _).2 rfl)
theorem isCompact_int : IsCompact {x : LocalCompletion₂ F v | ‖x‖ ≤ 1} := by
  classical
  obtain ⟨R, -, hR, -, h⟩ := exists_reps v
  have key : ∀ k : ℕ, ∃ T : Finset (LocalCompletion₂ F v), ∀ x, ‖x‖ ≤ 1 → ∃ t ∈ T, ‖x - t‖ ≤ (residueCardReal v)⁻¹ ^ k := by
    intro k
    induction k with
    | zero => exact ⟨{0}, fun x hx => ⟨0, by simp, by rwa [sub_zero, pow_zero]⟩⟩
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨(R ×ˢ T).image fun p => p.1 + (unif v).val * p.2, fun x hx => ?_⟩
      obtain ⟨r, hr, h1⟩ := h x hx
      rw [norm_lt_one_iff] at h1
      obtain ⟨t, ht, h2⟩ := hT (((unif v)⁻¹).val * (x - r)) (by
        rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif, inv_inv]
        exact (mul_le_mul_of_nonneg_left h1 (residueCard_pos v).le).trans_eq (mul_inv_cancel₀ (residueCard_ne_zero₂ v)))
      refine ⟨_, Finset.mem_image.2 ⟨(r, t), by simp [hr, ht], rfl⟩, ?_⟩
      have e : x - (r + (unif v).val * t) = (unif v).val * (((unif v)⁻¹).val * (x - r) - t) := by
        rw [mul_sub, Units.mul_inv_cancel_left]; ring
      rw [e, norm_mul, norm_unif, pow_succ']
      exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 (residueCard_pos v)).le
  refine TotallyBounded.isCompact_of_isClosed ?_ (isClosed_le continuous_norm continuous_const)
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_residueCard₄ v))
  obtain ⟨T, hT⟩ := key k
  refine ⟨T, T.finite_toSet, fun x hx => ?_⟩
  obtain ⟨t, ht, h1⟩ := hT x hx
  simp only [Set.mem_iUnion]
  exact ⟨t, ht, by rw [Metric.mem_ball, dist_eq_norm]; exact h1.trans_lt hk⟩
theorem isClopen_ball (r : ℝ) (hr : r ≠ 0) : IsClopen {x : LocalCompletion₂ F v | ‖x‖ ≤ r} := by
  have := IsUltrametricDist.isClopen_closedBall (0 : LocalCompletion₂ F v) hr
  convert this using 1; ext; simp
theorem isOpen_int : IsOpen {x : LocalCompletion₂ F v | ‖x‖ ≤ 1} := (isClopen_ball v 1 one_ne_zero).isOpen
local instance fvProper : ProperSpace (LocalCompletion₂ F v) := by
  have : LocallyCompactSpace (LocalCompletion₂ F v) := (isCompact_int v).locallyCompactSpace_of_mem_nhds_of_addGroup
    (x := 0) ((isOpen_int v).mem_nhds (by simp))
  exact .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.fvProper
local instance localField_charZero : CharZero (LocalCompletion₂ F v) := charZero_of_injective_algebraMap (algebraMap F _).injective
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.TA.localField_charZero
theorem summable_residueCard_rpow_neg {σ : ℝ} (hσ : 1 < σ) : Summable fun v : Pl F => residueCardReal v ^ (-σ) :=
  (S10.ideal_summable F hσ).comp_injective (i := fun v : Pl F => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h
end TA
end
end
end ComplementsTheory
