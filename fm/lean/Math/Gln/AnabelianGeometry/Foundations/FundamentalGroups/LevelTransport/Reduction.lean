import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.CyclotomicFieldOrder
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.RootsFieldCardinality

noncomputable section

namespace PadicSections
namespace G

def FiniteExtensionIsFunctionField₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K → ∀ M : IntermediateField K (HE.Cl K),
    FiniteDimensional K M →
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (_ : Algebra F M), B.IsFunField F M

def GeometricKernelTransport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (M : IntermediateField E (HE.Cl E))
    (K' : Type) [Field K'] (φ : HE.Cl K' ≃+* HE.Cl E) (Φ : HE.GK K' ≃* M.fixingSubgroup),
    (∀ (σ : HE.GK K') (x : HE.Cl K'), φ (σ x) = (Φ σ : HE.GK E) (φ x)) →
    ∀ (MD : ProfiniteCorrespondenceDatum M.fixingSubgroup (HE.GK (RatFunc (ZMod p))))
      (th : M.fixingSubgroup →* HE.GK (RatFunc (ZMod p))),
    (∀ g : M.fixingSubgroup, HE.CDegIs p (g : HE.GK E) (MD.deg' g)) →
    (∀ x, HE.CDegIs p x (MD.deg x)) →
    (∀ g, MD.deg' g = ProfiniteInteger.zero ↔ MD.deg (th g) = ProfiniteInteger.zero) →
    ∀ g : HE.GK K', (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, th (Φ g) c = c) ↔
      (∀ c ∈ HE.kSet (K := K') p, g c = c)

def ConstantDegreeTransport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (M : IntermediateField E (HE.Cl E))
    (K' : Type) [Field K'] (φ : HE.Cl K' ≃+* HE.Cl E) (Φ : HE.GK K' ≃* M.fixingSubgroup),
    (∀ (σ : HE.GK K') (x : HE.Cl K'), φ (σ x) = (Φ σ : HE.GK E) (φ x)) →
    ∀ (MD : ProfiniteCorrespondenceDatum M.fixingSubgroup (HE.GK (RatFunc (ZMod p))))
      (th : M.fixingSubgroup →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    (∀ g : M.fixingSubgroup, HE.CDegIs p (g : HE.GK E) (MD.deg' g)) →
    (∀ x, HE.CDegIs p x (MD.deg x)) →
    (∀ g, MD.deg' g = ProfiniteInteger.mul a (MD.deg (th g))) →
    ∀ (g : HE.GK K') e, ActsOnConstantsWithDegree p (th (Φ g)) e → ActsOnConstantsWithDegree p g (ProfiniteInteger.mul a e)

def DegreeCongruenceTransport : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (E : Type) [Field E] [CharP E p] (M : IntermediateField E (HE.Cl E))
    (K' : Type) [Field K'] (φ : HE.Cl K' ≃+* HE.Cl E) (Φ : HE.GK K' ≃* M.fixingSubgroup),
    (∀ (σ : HE.GK K') (x : HE.Cl K'), φ (σ x) = (Φ σ : HE.GK E) (φ x)) →
    ∀ (MD : ProfiniteCorrespondenceDatum M.fixingSubgroup (HE.GK (RatFunc (ZMod p))))
      (th : M.fixingSubgroup →* HE.GK (RatFunc (ZMod p))) (ab : ℕ → ℕ+),
    (∀ b, 1 ≤ b → (ab b : ℕ) = orderOf (p : ZMod (l ^ b))) →
    (∀ g : M.fixingSubgroup, HE.CDegIs p (g : HE.GK E) (MD.deg' g)) →
    (∀ x, HE.CDegIs p x (MD.deg x)) →
    DegreeCompCongrModuli ab MD th →
    ∀ (g : HE.GK K') e e', ActsOnConstantsWithDegree p (th (Φ g)) e → ActsOnConstantsWithDegree p g e' → ∀ b : ℕ, 1 ≤ b →
      ∀ n : ℕ+, (n : ℕ) = orderOf (p : ZMod (l ^ b)) → e.1 n = e'.1 n

def InertialPairPlacesOfSubgroup (p l : ℕ) [Fact p.Prime] {E : Type} [Field E] (M : IntermediateField E (HE.Cl E))
    (th : M.fixingSubgroup →* HE.GK (RatFunc (ZMod p))) : Set (ValuationSubring (RatFunc (ZMod p))) :=
  {v | ∃ (s : ValuationSubring (HE.Cl E)) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    s ≠ ⊤ ∧ HE.below W = v ∧ ∃ ta : M.fixingSubgroup, HE.InertAt (ta : HE.GK E) s ∧
      HE.IsProLElement l (ta : HE.GK E) ∧ th ta ≠ 1 ∧ HE.InertAt (th ta) W}

def InertialPairTransport : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (E : Type) [Field E] (M : IntermediateField E (HE.Cl E))
    (K' : Type) [Field K'] (φ : HE.Cl K' ≃+* HE.Cl E) (Φ : HE.GK K' ≃* M.fixingSubgroup),
    Continuous Φ → Continuous Φ.symm →
    (∀ (σ : HE.GK K') (x : HE.Cl K'), φ (σ x) = (Φ σ : HE.GK E) (φ x)) →
    ∀ (th : M.fixingSubgroup →* HE.GK (RatFunc (ZMod p))),
    InertialPairPlacesOfSubgroup p l M th ⊆
      {v : ValuationSubring (RatFunc (ZMod p)) | ∃ (s : ValuationSubring (HE.Cl K'))
        (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), s ≠ ⊤ ∧ HE.below W = v ∧
        ∃ ta, HE.InertAt ta s ∧ HE.IsProLElement l ta ∧ (th.comp Φ.toMonoidHom) ta ≠ 1 ∧
          HE.InertAt ((th.comp Φ.toMonoidHom) ta) W}

def InertialPairsOverBase : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] (hl : l.Prime), p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    HE.InertiaSylowAlternative p l D ch t m e1 → ¬ HE.PlacesMeetInOnePlace p l D e1 t m →
    InfinitelyManyDecompositionGroupsLe (ValuationSubring (RatFunc (ZMod p))) (HE.ActivePlaces p l D e1 t m) (HE.DecompositionGroupsClosure p)
      (HE.psiOf p l D e1 t m) →
    ∀ th : (D.Km m).fixingSubgroup →* HE.GK (RatFunc (ZMod p)), Continuous th →
      ∀ a, IsDegreeScaledSection MD th a → (∀ k : ℕ, a.1 ⟨l ^ k, pow_pos hl.pos k⟩ = 1) →
      (InertialPairPlacesOfSubgroup p l (D.Km m) th).Infinite

def KummerPullBackTransport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] (M : IntermediateField E (HE.Cl E))
    (K' : Type) [Field K'] (φ : HE.Cl K' ≃+* HE.Cl E) (Φ : HE.GK K' ≃* M.fixingSubgroup),
    (∀ (σ : HE.GK K') (x : HE.Cl K'), φ (σ x) = (Φ σ : HE.GK E) (φ x)) →
    ∀ (th : M.fixingSubgroup →* HE.GK (RatFunc (ZMod p))),
    KummerClassesPullBack p (⊤ : Subgroup (HE.GK K')) ((th.comp Φ.toMonoidHom).comp (⊤ : Subgroup (HE.GK K')).subtype) →
    KummerClassesPullBack p M.fixingSubgroup th


theorem ratFuncRigidityLevelTransport_of_transports (hFF : FiniteExtensionIsFunctionField₂) (hKer : GeometricKernelTransport) (hDeg : ConstantDegreeTransport)
    (hDm : DegreeCongruenceTransport) (hHits : InertialPairTransport) (hHK : InertialPairsOverBase)
    (hTail : KummerPullBackTransport) : RatFuncRigidityLevelTransport := by
  intro hA hN hH h0 hC p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk e1 MD hCo hHo hd hM
    th hc h6 a hf ha
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := HE.charP_of_evaluation (Fact.out : p.Prime) hR.1 hR.2.2.1
  have hFD : FiniteDimensional K (D.Km m) := (hR.2.1.2.2.2.2.2.2.2.1 m).1
  obtain ⟨φ, -, Φ, hΦ, hΦ', hcomp⟩ :=
    galois_group_transport K (D.Km m) (D.Km m) (RingEquiv.refl _)
  obtain ⟨F, _, _, _, _, hF⟩ := hFF p ka K hK (D.Km m) hFD
  have hd' := hCo.2.1.2.2.1
  have hdd := hCo.2.1.2.2.2.1
  have hab : ∀ b, 1 ≤ b → (HE.abOf p l D b : ℕ) = orderOf (p : ZMod (l ^ b)) := by
    intro b _
    have h1 := card_rootsField_eq_pow p l D hl hpl b
    have h2 := CyclotomicLevelOrder.Qb_eq_pow_orderOf (D := D) (Fact.out : p.Prime) hl hpl hR.2.1 b
    rw [h1] at h2
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h2
  have hin : IsGaloisHomToRatFuncDatum p l (D.Km m) (th.comp Φ.toMonoidHom) a :=
    { cont := hc.comp hΦ
      ker := fun g => hKer p K (D.Km m) (D.Km m) φ Φ hcomp MD th hd' hdd hf.2.2 g
      deg := hDeg p K (D.Km m) (D.Km m) φ Φ hcomp MD th a hd' hdd hf.2.1
      degree_modEq := hDm p l K (D.Km m) (D.Km m) φ Φ hcomp MD th (HE.abOf p l D) hab hd' hdd h6
      hits := (hHK p l hl hpl ka K hK D hR io ch hKo m t htm htk e1 MD hCo hHo hd hM th hc a hf
        ha).mono (hHits p l K (D.Km m) (D.Km m) φ Φ hΦ hΦ' hcomp th) }
  obtain ⟨ha1, tl⟩ := hA hC hN hH h0 p l hl hpl F (D.Km m) hF (th.comp Φ.toMonoidHom) a hin
  exact ⟨ha1, hTail p K (D.Km m) (D.Km m) φ Φ hcomp th tl⟩

end G
end PadicSections
