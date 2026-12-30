import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Lifts
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Conjugation

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

variable (k L A F AA l S) in
theorem isGalois_extendedTower : IsGalois F (ExtendedTower k L A F AA l S) :=
  isGalois_proLTower A F AA l (ConstantAndGenericPlaces k L A F S)

variable (k L A F AA l S) in
theorem isIntegral_extendedTower : Algebra.IsIntegral F (ExtendedTower k L A F AA l S) := by
  have := isGalois_extendedTower k L A F AA l S
  infer_instance

variable (k L A F AA l S) in
theorem compactSpace_towerGaloisGroup : CompactSpace (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) := by
  have := isGalois_extendedTower k L A F AA l S
  infer_instance

variable (k L A F AA l S) in
theorem totallyDisconnectedSpace_twDe : TotallyDisconnectedSpace (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) := by
  have := isIntegral_extendedTower k L A F AA l S
  infer_instance

def EmbeddingFixingSubgroup (io : twT k L A l S →+* ExtendedTower k L A F AA l S) :
    Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) where
  carrier := {g | ∀ y, g (io y) = io y}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb y => by
    change a (b (io y)) = io y; rw [hb, ha]
  inv_mem' := fun {a} ha y => by
    change a.symm (io y) = io y
    rw [AlgEquiv.symm_apply_eq, ha]

theorem embeddingFixingSubgroup_closed (io : twT k L A l S →+* ExtendedTower k L A F AA l S) :
    IsClosed ((EmbeddingFixingSubgroup io : Subgroup _) : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) := by
  have := isIntegral_extendedTower k L A F AA l S
  have : ((EmbeddingFixingSubgroup io : Subgroup _) : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) =
      ⋂ y, (MulAction.stabilizer (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (io y) : Set _) := by
    ext g; simp [EmbeddingFixingSubgroup, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
  rw [this]
  exact isClosed_iInter fun y =>
    Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (io y))

section
variable {K M : Type} [Field K] [Field M] [Algebra K M]

theorem galoisConjMulEquiv_iff (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) (g g' : M ≃ₐ[K] M) :
    (∀ x, g' x = τ (g (τ.symm x))) ↔ g' = GaloisConjMulEquiv τ h g :=
  ⟨fun H => AlgEquiv.ext H, fun H x => by rw [H]; rfl⟩

theorem galoisConjMulEquiv_mul (τ τ' : RingAut M) (h : KeepsBaseField (K := K) τ)
    (h' : KeepsBaseField (K := K) τ') (h'' : KeepsBaseField (K := K) (τ * τ')) (g : M ≃ₐ[K] M) :
    GaloisConjMulEquiv (τ * τ' : RingAut M) h'' g = GaloisConjMulEquiv τ h (GaloisConjMulEquiv τ' h' g) := by
  ext x; rfl

theorem keepsBaseField_one : KeepsBaseField (K := K) (1 : RingAut M) :=
  ⟨fun x => ⟨x, rfl⟩, fun x => ⟨x, rfl⟩⟩

theorem keepsBaseField_mul {τ τ' : RingAut M} (h : KeepsBaseField (K := K) τ)
    (h' : KeepsBaseField (K := K) τ') : KeepsBaseField (K := K) (τ * τ') := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨y, hy⟩ := h'.1 x; obtain ⟨z, hz⟩ := h.1 y
    exact ⟨z, by change τ (τ' _) = _; rw [hy, hz]⟩
  · obtain ⟨y, hy⟩ := h.2 x; obtain ⟨z, hz⟩ := h'.2 y
    exact ⟨z, by change τ'.symm (τ.symm _) = _; rw [hy, hz]⟩

theorem keepsBaseField_pow {τ : RingAut M} (h : KeepsBaseField (K := K) τ) (n : ℕ) :
    KeepsBaseField (K := K) (τ ^ n) := by
  induction n with
  | zero => exact keepsBaseField_one
  | succ n ih => rw [pow_succ]; exact keepsBaseField_mul ih h

theorem galoisConjMulEquiv_pow (τ : RingAut M) (h : KeepsBaseField (K := K) τ) (n : ℕ) (g : M ≃ₐ[K] M) :
    GaloisConjMulEquiv (τ ^ n : RingAut M) (keepsBaseField_pow h n) g = (GaloisConjMulEquiv τ h)^[n] g := by
  induction n generalizing g with
  | zero => ext x; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [← ih]
    have e : (τ ^ (n + 1) : RingAut M) = τ * τ ^ n := pow_succ' τ n
    ext x
    change (τ ^ (n + 1) : RingAut M) (g ((τ ^ (n + 1) : RingAut M).symm x)) =
      τ ((τ ^ n : RingAut M) (g ((τ ^ n : RingAut M).symm (τ.symm x))))
    rw [e]; rfl
end

end G
end PadicSections
