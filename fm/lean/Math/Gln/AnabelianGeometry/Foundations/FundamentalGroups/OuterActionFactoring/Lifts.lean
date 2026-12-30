import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem mem_subfield_of_adjoin_eq_top {L A F : Type} [Field L] [Field A] [Field F] [Algebra A F] [Algebra L F]
    (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤) (Q : Subfield F)
    (hA : ∀ a : A, algebraMap A F a ∈ Q) (hL : ∀ a : L, algebraMap L F a ∈ Q) (f : F) : f ∈ Q := by
  let I : IntermediateField A F := Q.toIntermediateField hA
  have : IntermediateField.adjoin A (Set.range (algebraMap L F)) ≤ I :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨a, rfl⟩; exact hL a)
  rw [hF] at this
  exact this (IntermediateField.mem_top (x := f))

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

theorem map_mem_range_of_map_generators {M : Type} [Field M] [Algebra F M]
    (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤) (φ : M ≃+* M)
    (hA : ∀ a : A, ∃ f : F, φ (algebraMap F M (algebraMap A F a)) = algebraMap F M f)
    (hL : ∀ a : L, ∃ f : F, φ (algebraMap F M (algebraMap L F a)) = algebraMap F M f) (f : F) :
    ∃ f' : F, φ (algebraMap F M f) = algebraMap F M f' := by
  let Q : Subfield F := ((algebraMap F M).fieldRange).comap (φ.toRingHom.comp (algebraMap F M))
  have := mem_subfield_of_adjoin_eq_top (L := L) (A := A) hF Q
    (fun a => by obtain ⟨f, hf⟩ := hA a; exact ⟨f, hf.symm⟩)
    (fun a => by obtain ⟨f, hf⟩ := hL a; exact ⟨f, hf.symm⟩) f
  obtain ⟨f', hf'⟩ := this
  exact ⟨f', hf'.symm⟩

theorem isTowerLift_fixes_base (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (si : A ≃ₐ[L] A) (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (h : IsTowerLift io si τ) (a : L) :
    τ (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a) := by
  rw [← hio]
  exact h.1 _ _ (by simp)

theorem keepsBaseField_of_isTowerLift (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (si : A ≃ₐ[L] A) (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (h : IsTowerLift io si τ) : KeepsBaseField (K := F) τ := by
  refine ⟨map_mem_range_of_map_generators hF τ (fun a => ⟨_, h.2 a⟩)
    (fun a => ⟨_, isTowerLift_fixes_base io hio si τ h a⟩), ?_⟩
  refine map_mem_range_of_map_generators hF τ.symm (fun a => ⟨algebraMap A F (si.symm a), ?_⟩)
    (fun a => ⟨algebraMap L F a, ?_⟩)
  · rw [RingEquiv.symm_apply_eq, h.2]; simp
  · rw [RingEquiv.symm_apply_eq, isTowerLift_fixes_base io hio si τ h a]


section Grp
variable (k L A F AA l S)
abbrev ExtendedTower : Type := twT A F AA l (ConstantAndGenericPlaces k L A F S)
variable {k L A F AA l S}

theorem exists_tower_coe_eq_algEquiv_apply (si : A ≃ₐ[L] A) (y : twT k L A l S) :
    ∃ y' : twT k L A l S, (y' : A) = si (y : A) := by
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  exact ⟨si.restrictNormal (twT k L A l S) y, AlgEquiv.restrictNormal_commutes si _ y⟩

theorem isLift_one (io : twT k L A l S →+* ExtendedTower k L A F AA l S) :
    IsTowerLift io 1 (1 : RingAut (ExtendedTower k L A F AA l S)) := by
  refine ⟨fun y y' h => ?_, fun b => rfl⟩
  have : y' = y := Subtype.ext (by simpa using h)
  subst this; rfl

theorem isTowerLift_mul (io : twT k L A l S →+* ExtendedTower k L A F AA l S) {si si' : A ≃ₐ[L] A}
    {τ τ' : RingAut (ExtendedTower k L A F AA l S)} (h : IsTowerLift io si τ) (h' : IsTowerLift io si' τ') :
    IsTowerLift io (si' * si) (τ' * τ) := by
  refine ⟨fun y y' hy => ?_, fun b => ?_⟩
  · obtain ⟨y1, hy1⟩ := exists_tower_coe_eq_algEquiv_apply si y
    change τ' (τ (io y)) = io y'
    rw [h.1 y y1 hy1, h'.1 y1 y' (by rw [hy, hy1]; rfl)]
  · change τ' (τ _) = _
    rw [h.2, h'.2]; rfl

theorem isTowerLift_inv (io : twT k L A l S →+* ExtendedTower k L A F AA l S) {si : A ≃ₐ[L] A}
    {τ : RingAut (ExtendedTower k L A F AA l S)} (h : IsTowerLift io si τ) :
    IsTowerLift io si⁻¹ τ⁻¹ := by
  refine ⟨fun y y' hy => ?_, fun b => ?_⟩
  · change τ.symm (io y) = io y'
    rw [RingEquiv.symm_apply_eq, h.1 y' y]
    rw [hy]; change (y : A) = si (si.symm (y : A)); simp
  · change τ.symm _ = _
    rw [RingEquiv.symm_apply_eq, h.2]
    change _ = algebraMap F _ (algebraMap A F (si (si.symm b))); simp

theorem isTowerLift_pow (io : twT k L A l S →+* ExtendedTower k L A F AA l S) {si : A ≃ₐ[L] A}
    {τ : RingAut (ExtendedTower k L A F AA l S)} (h : IsTowerLift io si τ) (n : ℕ) :
    IsTowerLift io (si ^ n) (τ ^ n) := by
  induction n with
  | zero => simpa using isLift_one io
  | succ n ih => rw [pow_succ', pow_succ']; exact isTowerLift_mul io ih h

theorem exists_galois_eq_of_isTowerLift_one (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (io : twT k L A l S →+* ExtendedTower k L A F AA l S)
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {ρ : RingAut (ExtendedTower k L A F AA l S)} (h : IsTowerLift io 1 ρ) :
    ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧ ∀ x, j x = ρ x := by
  have hfix : ∀ f : F, ρ (algebraMap F _ f) = algebraMap F _ f := by
    intro f
    let Q : Subfield F := RingHom.eqLocusField (ρ.toRingHom.comp (algebraMap F _))
      (algebraMap F (ExtendedTower k L A F AA l S))
    exact mem_subfield_of_adjoin_eq_top (L := L) (A := A) hF Q (fun a => by
        change ρ _ = _; rw [h.2]; rfl)
      (fun a => isTowerLift_fixes_base io hio 1 ρ h a) f
  refine ⟨AlgEquiv.ofRingEquiv (f := ρ) hfix, fun y => ?_, fun x => rfl⟩
  exact h.1 y y rfl

theorem isTowerLift_eq_comp_of_isTowerLift (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (io : twT k L A l S →+* ExtendedTower k L A F AA l S)
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {si : A ≃ₐ[L] A} {τ τ' : RingAut (ExtendedTower k L A F AA l S)} (h : IsTowerLift io si τ)
    (h' : IsTowerLift io si τ') :
    ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧ ∀ x, τ' x = j (τ x) := by
  have h1 : IsTowerLift io 1 (τ' * τ⁻¹) := by
    simpa using isTowerLift_mul io (isTowerLift_inv io h) h'
  obtain ⟨j, hj, hjx⟩ := exists_galois_eq_of_isTowerLift_one hF io hio h1
  refine ⟨j, hj, fun x => ?_⟩
  rw [hjx]; change τ' x = τ' (τ.symm (τ x)); simp

theorem isTowerLift_conj_fixes_range (io : twT k L A l S →+* ExtendedTower k L A F AA l S) {si : A ≃ₐ[L] A}
    {τ : RingAut (ExtendedTower k L A F AA l S)} (h : IsTowerLift io si τ)
    (j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (hj : ∀ y, j (io y) = io y) (y : twT k L A l S) :
    τ (j (τ.symm (io y))) = io y := by
  obtain ⟨y', hy'⟩ := exists_tower_coe_eq_algEquiv_apply si⁻¹ y
  have e : τ.symm (io y) = io y' := (isTowerLift_inv io h).1 y y' hy'
  rw [e, hj, h.1 y' y]
  rw [hy']; change (y : A) = si (si.symm (y : A)); simp
end Grp

end G
end PadicSections
