import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.PGroupKernels
namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.InertiaProjectiveLifting

def AveragingOverCoprimeIndex : Prop :=
  ∀ (G P' P : Type) [Group G] [Group P'] [Group P] [Finite P'] (q : P' →* P),
    Function.Surjective q → (∀ a ∈ q.ker, ∀ b ∈ q.ker, a * b = b * a) →
    ∀ (G₁ : Subgroup G) [G₁.FiniteIndex], (Nat.card q.ker).Coprime G₁.index →
    ∀ (φ : G →* P) (φ₁ : G₁ →* P'), (∀ x : G₁, q (φ₁ x) = φ x) →
    ∀ (N : Subgroup G), N.Normal → (∀ n (_ : n ∈ N), ∃ hn' : n ∈ G₁, φ₁ ⟨n, hn'⟩ = 1) →
    ∃ φ' : G →* P', (∀ g, q (φ' g) = φ g) ∧ ∀ n ∈ N, φ' n = 1

theorem isOpen_normalCore_of_isOpen {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (K : Subgroup G) (hK : IsOpen (K : Set G)) :
    IsOpen (K.normalCore : Set G) := by
  have : Finite (G ⧸ K) := K.quotient_finite_of_isOpen hK
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (K.normalCore_isClosed (K.isClosed_of_isOpen hK))

variable (p : ℕ) [Fact p.Prime]

theorem exists_lift_of_lift_coprime_index (hAvg : AveragingOverCoprimeIndex) {G P' P : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group P'] [Group P] [Finite P'] (q : P' →* P)
    (hq : Function.Surjective q) (hker : IsPGroup p q.ker)
    (hab : ∀ a ∈ q.ker, ∀ b ∈ q.ker, a * b = b * a) (G₁ : Subgroup G)
    (hG₁ : IsOpen (G₁ : Set G)) (hidx : ¬ p ∣ G₁.index) (φ : G →* P) (φ₁ : G₁ →* P')
    (hφ₁ : IsLocallyConstant φ₁) (h₁ : ∀ x : G₁, q (φ₁ x) = φ x) :
    ∃ φ' : G →* P', IsLocallyConstant φ' ∧ ∀ g, q (φ' g) = φ g := by
  have : Finite (G ⧸ G₁) := G₁.quotient_finite_of_isOpen hG₁
  have : G₁.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hker
  have hcop : (Nat.card q.ker).Coprime G₁.index := by
    rw [hn]
    exact Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hidx)
  let K : Subgroup G := φ₁.ker.map G₁.subtype
  have hK : IsOpen (K : Set G) := by
    have h2 := hG₁.isOpenMap_subtype_val _ (isOpen_ker_of_isLocallyConstant φ₁ hφ₁)
    exact h2
  obtain ⟨φ', h1, h2⟩ := hAvg G P' P q hq hab G₁ hcop φ φ₁ h₁ K.normalCore inferInstance (by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := K.normalCore_le hn
    exact ⟨x.2, hx⟩)
  exact ⟨φ', isLocallyConstant_of_trivial_on_openSubgroup φ' _ (isOpen_normalCore_of_isOpen K hK) h2, h1⟩

theorem compactSpace_openSubgroup_inertia (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    CompactSpace H :=
  isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact

noncomputable def primitiveRootCharacter {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) (H : Subgroup (padicInertiaSubgroup p)) :
    H →* (ZMod p)ˣ :=
  (hζ.autToPow ℚ_[p]).comp ((padicInertiaSubgroup p).subtype.comp H.subtype)

theorem primitiveRootCharacter_spec {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) (H : Subgroup (padicInertiaSubgroup p)) (h : H) :
    ζ ^ (primitiveRootCharacter p hζ H h : ZMod p).val = ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ζ :=
  hζ.autToPow_spec ℚ_[p] ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p)

theorem primitiveRootCharacter_one {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) (H : Subgroup (padicInertiaSubgroup p)) (h : H) :
    primitiveRootCharacter p hζ H h = 1 ↔ ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ζ = ζ := by
  have hp1 : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [← primitiveRootCharacter_spec p hζ H h]
  constructor
  · intro h1
    rw [h1, Units.val_one, ZMod.val_one, pow_one]
  · intro h1
    have h2 : (primitiveRootCharacter p hζ H h : ZMod p).val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt (by rw [h1, pow_one])
    refine Units.ext (ZMod.val_injective p ?_)
    rw [h2, Units.val_one, ZMod.val_one]

theorem primitiveRootCharacter_open {ζ : PadicAlgebraicClosure p} (hζ : IsPrimitiveRoot ζ p) (H : Subgroup (padicInertiaSubgroup p)) :
    IsOpen ((primitiveRootCharacter p hζ H).ker : Set H) := by
  have h1 : IsOpen (MulAction.stabilizer (padicAbsGaloisGroup p) ζ : Set (padicAbsGaloisGroup p)) :=
    stabilizer_isOpen_of_isIntegral ζ
  have h2 : ((primitiveRootCharacter p hζ H).ker : Set H) =
      (fun h : H => ((h : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ⁻¹'
        (MulAction.stabilizer (padicAbsGaloisGroup p) ζ : Set (padicAbsGaloisGroup p)) := by
    ext h
    exact primitiveRootCharacter_one p hζ H h
  rw [h2]
  exact h1.preimage (continuous_subtype_val.comp continuous_subtype_val)

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
