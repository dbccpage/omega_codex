import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Valuations
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Universal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

variable {p : ℕ} {K k : Type} [Field K] [Field k] {X : Extension K}

instance nonempty_openNormalSubgroup : Nonempty (OpenNormalSubgroup X.E) := ⟨⊤, Subgroup.normal_top⟩

@[simp] theorem mem_geometricPart {N : OpenNormalSubgroup X.E} {γ : X.Δ} : γ ∈ geometricPart N ↔ γ.1 ∈ N := .rfl

theorem eventually_geometricPart_subset {S : Set X.Δ} (hS : S ∈ 𝓝 1) :
    ∀ᶠ N : OpenNormalSubgroup X.E in atBot, ∀ γ : X.Δ, γ.1 ∈ N → γ ∈ S := by
  obtain ⟨N, hN⟩ := (Marking.id X).exists_openNormalSubgroup hS
  filter_upwards [eventually_le_atBot N] with M le γ hγ
  simpa using hN γ (le hγ)

namespace PuncturedCover
variable (Y : PuncturedCover p X k)

abbrev F : IntermediateField k Y.E := Y.level ⊤

theorem mem_level {U : Subgroup X.Δ} {y : Y.E} : y ∈ Y.level U ↔ ∀ γ ∈ U, γ • y = y :=
  Subtype.forall

theorem mem_level_top {y : Y.E} : y ∈ Y.level ⊤ ↔ ∀ γ : X.Δ, γ • y = y := by simp [mem_level]

theorem level_antitone : Antitone Y.level := fun _ _ h _ hy =>
  Y.mem_level.2 fun γ hγ => Y.mem_level.1 hy γ (h hγ)

theorem eventually_mem_level (y : Y.E) : ∀ᶠ N in atBot, y ∈ Y.level (geometricPart N).toSubgroup :=
  (eventually_geometricPart_subset ((Y.isOpen y).mem_nhds (one_mem _))).mono fun _ h γ => h γ γ.2

instance charZero [CharZero k] : CharZero Y.E := Algebra.charZero_of_charZero k Y.E

instance isGaloisGroup : IsGaloisGroup X.Δ Y.F Y.E where
  faithful := inferInstance
  commutes := ⟨fun γ c y => by simp [Algebra.smul_def, Y.mem_level_top.1 c.2]⟩
  isInvariant := ⟨fun y h => ⟨⟨y, Y.mem_level_top.2 h⟩, rfl⟩⟩

def cover (U : Subgroup X.Δ) : IntermediateField Y.F Y.E := FixedPoints.intermediateField U

instance isGalois (U : Subgroup X.Δ) : IsGalois (Y.level U) Y.E :=
  have := Levels.isGalois Y.F Y.isOpen
  IsGalois.tower_top_of_isGalois Y.F (Y.cover U) Y.E

theorem mem_of_smul_eq {U : Subgroup X.Δ} (hU : IsClosed (U : Set X.Δ)) {γ : X.Δ}
    (h : ∀ y ∈ Y.level U, γ • y = y) : γ ∈ U :=
  (Subgroup.mem_map_iff_mem (Levels.toAlgAut_bijective Y.F Y.isOpen).1).1 <|
    (Levels.fixingSubgroup_fixedPoints Y.F Y.isOpen hU).le fun y => h y y.2

instance finiteDimensional_cover (V : OpenSubgroup X.Δ) : FiniteDimensional Y.F (Y.cover V.toSubgroup) := by
  refine .of_finrank_pos ?_
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, cover, Levels.fixingSubgroup_fixedPoints Y.F Y.isOpen V.isClosed,
    Subgroup.index_map_of_bijective (Levels.toAlgAut_bijective Y.F Y.isOpen)]
  exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

theorem trdeg_level (U : Subgroup X.Δ) : Algebra.trdeg k (Y.level U) = 1 := by
  rw [← Y.trdeg, ← trdeg_add_eq k (Y.level U) (A := Y.E), trdeg_eq_zero (R := Y.level U), add_zero]

instance isFunctionField : IsFunctionField k Y.F := by
  refine (isFunctionField_iff k Y.F).2 ⟨IntermediateField.essFiniteType_iff.2 ?_, Y.trdeg_level ⊤⟩
  convert Y.fg using 1
  exact SetLike.ext fun _ => Y.mem_level_top

instance isFunctionField_level (V : OpenSubgroup X.Δ) : IsFunctionField k (Y.level V.toSubgroup) :=
  IsFunctionField.of_finite k Y.F (Y.cover V.toSubgroup)

theorem exists_smul_eq {U : Subgroup X.Δ} (hU : IsClosed (U : Set X.Δ)) {V W : ValuationSubring Y.E}
    (h : ∀ y ∈ Y.level U, y ∈ V ↔ y ∈ W) : ∃ γ ∈ U, γ • V = W := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have isOpen (y : Y.E) : IsOpen {γ : U | γ • y = y} := (Y.isOpen y).preimage continuous_subtype_val
  obtain ⟨γ, hγ⟩ := AnabelianReciprocityLaw.Degeneration.Line.exists_mapsTo isOpen fun y hy => (h y hy).1
  obtain ⟨δ, hδ⟩ := AnabelianReciprocityLaw.Degeneration.Line.exists_mapsTo isOpen fun y hy => (h y hy).2
  have := smul_valuationSubring_eq_iff.1 <| AnabelianReciprocityLaw.Degeneration.Line.smul_eq_of_mapsTo isOpen (g := δ * γ) (V := V)
    fun y hy => mul_smul δ γ y ▸ hδ _ (hγ y hy)
  exact ⟨γ, γ.2, smul_valuationSubring_eq_iff.2 fun y => ⟨hγ y, fun hy => (this y).2 (mul_smul δ γ y ▸ hδ _ hy)⟩⟩

theorem valuation_sub_lt_one [IsAlgClosed k] {w : Place k Y.E} {γ : X.Δ} (h : γ • w.ring = w.ring) {y : Y.E}
    (hy : y ∈ w.ring) : w.ring.valuation (γ • y - y) < 1 :=
  Universal.valuation_sub_lt_one Y.F w (MulSemiringAction.toAlgHom k Y.E γ) (smul_valuationSubring_eq_iff.1 h) hy

theorem exists_place_of_mem_cuspidal {x : X.E} (hx : x ∈ X.cuspidal) :
    ∃ (γ : X.Δ) (w : Place k Y.E), γ • w.ring = w.ring ∧ γ = x := by
  obtain ⟨I, hI, hx⟩ := hx
  obtain ⟨-, w, rfl⟩ := (Y.mem_cuspGroups I).1 hI
  exact hx.imp fun _ h => ⟨w, h⟩

theorem mem_cuspidal {w : Place k Y.E} {γ : X.Δ} (h : γ • w.ring = w.ring) (ne : γ ≠ 1) : γ.1 ∈ X.cuspidal :=
  have mem : γ.1 ∈ (stabilizer X.Δ w.ring).map X.Δ.subtype := ⟨γ, h, rfl⟩
  ⟨_, (Y.mem_cuspGroups _).2 ⟨fun e => ne (Subtype.ext (e.le mem)), w, rfl⟩, mem⟩

theorem isSymmetry_deck (δ : X.Δ) : Y.IsSymmetry 1 δ (MulSemiringAction.toRingAut X.Δ Y.E δ) :=
  ⟨smul_algebraMap δ, fun γ y => by simp [MulAut.conjNormal_val, mul_smul]⟩

namespace IsSymmetry
variable {Y} {σ τ : k ≃+* k} {e f : X.E} {ε η : Y.E ≃+* Y.E}

theorem one : Y.IsSymmetry 1 1 1 := ⟨fun _ => rfl, by simp⟩

theorem mul (h : Y.IsSymmetry σ e ε) (h' : Y.IsSymmetry τ f η) : Y.IsSymmetry (σ * τ) (e * f) (ε * η) :=
  ⟨fun c => by simp [h.1, h'.1], fun γ y => by simp [h.2, h'.2]⟩

theorem inv (h : Y.IsSymmetry σ e ε) : Y.IsSymmetry σ⁻¹ e⁻¹ ε⁻¹ :=
  ⟨fun c => ε.injective (by simp [h.1]), fun γ y => ε.injective (by simp [h.2])⟩

theorem mem_level (h : Y.IsSymmetry σ e ε) (N : Subgroup X.E) [hN : N.Normal] {y : Y.E}
    (hy : y ∈ Y.level (N.subgroupOf X.Δ)) : ε y ∈ Y.level (N.subgroupOf X.Δ) := by
  refine Y.mem_level.2 <| (MulAut.conjNormal e).surjective.forall.2 fun γ hγ =>
    (h.2 γ y).symm.trans (congrArg _ (Y.mem_level.1 hy γ ?_))
  simpa [Subgroup.mem_subgroupOf, mul_assoc] using hN.conj_mem' _ hγ e

end IsSymmetry
end PuncturedCover
end MainClauses.AnabelianReciprocity.ProP.Cusps
