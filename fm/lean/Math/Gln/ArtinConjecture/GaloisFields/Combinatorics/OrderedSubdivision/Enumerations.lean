import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.PartialSums

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
namespace ArtinGaloisProofs.FanOrdering
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Enum {n : ℕ} (A : Finset E) (u : Fin n → E) : Prop where
  inj : Function.Injective u
  mem : ∀ j, u j ∈ A
  surj : ∀ v ∈ A, ∃ j, u j = v

theorem Enum.image_eq {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) :
    Finset.univ.image u = A := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ h.mem j, fun hv => h.surj v hv⟩

theorem Enum.sum {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) {M : Type} [AddCommMonoid M]
    (f : E → M) : ∑ v ∈ A, f v = ∑ j, f (u j) := by
  rw [← h.image_eq, Finset.sum_image (fun a _ b _ e => h.inj e)]

theorem Enum.card {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) : A.card = n := by
  rw [← h.image_eq, Finset.card_image_of_injective _ h.inj, Finset.card_univ, Fintype.card_fin]

theorem enum_of_card {n : ℕ} {A : Finset E} {u : Fin n → E} (hi : Function.Injective u)
    (hm : ∀ j, u j ∈ A) (hc : A.card = n) : Enum A u := by
  have him : Finset.univ.image u = A := Finset.eq_of_subset_of_card_le
    (fun v hv => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv; exact hm j)
    (by rw [Finset.card_image_of_injective _ hi, hc]; simp)
  exact ⟨hi, hm, fun v hv => by rw [← him] at hv; simpa using hv⟩

theorem exists_enum {n : ℕ} {A : Finset E} (hc : A.card = n) : ∃ u : Fin n → E, Enum A u := by
  subst hc
  refine ⟨fun j => (A.equivFin.symm j).1, enum_of_card (fun a b e => ?_) (fun j => (A.equivFin.symm j).2) rfl⟩
  exact A.equivFin.symm.injective (Subtype.ext e)

theorem Enum.comp {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) (σ : Equiv.Perm (Fin n)) :
    Enum A (u ∘ σ) :=
  enum_of_card (h.inj.comp σ.injective) (fun j => h.mem _) h.card

theorem Enum.pos_iff {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) (x : E) :
    Pos A x ↔ ∃ c : Fin n → ℝ, (∀ j, 0 < c j) ∧ ∑ j, c j • u j = x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun j => w (u j), fun j => hw _ (h.mem j), (h.sum (fun v => w v • v)).symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Function.extend u c 0, fun v hv => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := h.surj v hv
      rw [h.inj.extend_apply]
      exact hc j
    · rw [h.sum (fun v => Function.extend u c 0 v • v)]
      simp only [h.inj.extend_apply]

theorem Enum.cl_iff {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) (x : E) :
    MemClosedCone A x ↔ ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j • u j = x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun j => w (u j), fun j => hw _ (h.mem j), (h.sum (fun v => w v • v)).symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Function.extend u c 0, fun v hv => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := h.surj v hv
      rw [h.inj.extend_apply]
      exact hc j
    · rw [h.sum (fun v => Function.extend u c 0 v • v)]
      simp only [h.inj.extend_apply]

def LIs (A : Finset E) : Prop := ∀ w : E → ℝ, ∑ v ∈ A, w v • v = 0 → ∀ v ∈ A, w v = 0

theorem Enum.li {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) (hA : LIs A) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have := hA (Function.extend u g 0)
    (by rw [h.sum (fun v => Function.extend u g 0 v • v)]; simpa [h.inj.extend_apply] using hg) (u j) (h.mem j)
  rwa [h.inj.extend_apply] at this

theorem card_le [FiniteDimensional ℝ E] {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) {A : Finset E} (hA : LIs A) : A.card ≤ n := by
  obtain ⟨u, hu⟩ := exists_enum (A := A) rfl
  have := (hu.li hA).fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_eq_card_basis b0, Fintype.card_fin] at this

def cellBasis {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) {u : Fin n → E} (hli : LinearIndependent ℝ u) (hn : 0 < n) :
    Module.Basis (Fin n) ℝ E :=
  @basisOfLinearIndependentOfCardEqFinrank ℝ E _ _ _ (Fin n) _ ⟨⟨0, hn⟩⟩ u hli
    (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b0, Fintype.card_fin])

theorem coe_cellBasis {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) {u : Fin n → E} (hli : LinearIndependent ℝ u)
    (hn : 0 < n) : ⇑(cellBasis b0 hli hn) = u :=
  @coe_basisOfLinearIndependentOfCardEqFinrank ℝ E _ _ _ (Fin n) _ ⟨⟨0, hn⟩⟩ u hli _

theorem det_ne {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) {u : Fin n → E} (hli : LinearIndependent ℝ u)
    (hn : 0 < n) : b0.det u ≠ 0 := by
  have := (Module.Basis.isUnit_det b0 (cellBasis b0 hli hn)).ne_zero
  rwa [coe_cellBasis] at this

theorem span_top {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) {A : Finset E} {u : Fin n → E} (h : Enum A u)
    (hli : LinearIndependent ℝ u) (hn : 0 < n) (x : E) : x ∈ Submodule.span ℝ (↑A : Set E) := by
  have hs := (cellBasis b0 hli hn).span_eq
  rw [coe_cellBasis] at hs
  have : Set.range u = (↑A : Set E) := by
    rw [← h.image_eq]; simp
  rw [← this, hs]
  exact Submodule.mem_top

theorem cl_closed [FiniteDimensional ℝ E] {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) {A : Finset E}
    {u : Fin n → E} (h : Enum A u) (hli : LinearIndependent ℝ u) (hn : 0 < n) : IsClosed {y | MemClosedCone A y} := by
  set bu := cellBasis b0 hli hn
  have hbu : ⇑bu = u := coe_cellBasis b0 hli hn
  have hset : {y | MemClosedCone A y} = ⋂ j, {y | 0 ≤ bu.coord j y} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Module.Basis.coord_apply]
    rw [h.cl_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩ j
      rw [← hbu, Module.Basis.repr_sum_self]
      exact hc j
    · intro hy
      refine ⟨fun j => bu.repr y j, hy, ?_⟩
      rw [← hbu]
      exact bu.sum_repr y
  rw [hset]
  exact isClosed_iInter fun j => isClosed_le continuous_const
    (LinearMap.continuous_of_finiteDimensional (bu.coord j : E →ₗ[ℝ] ℝ))

def InitialFace {n : ℕ} (u : Fin n → E) (i : Fin n) : Finset E := (Finset.Iic i).image u

theorem pos_Fs {n : ℕ} (u : Fin n → E) (hu : Function.Injective u) (i : Fin n) : Pos (InitialFace u i) (psum u i) := by
  refine ⟨fun _ => 1, fun _ _ => one_pos, ?_⟩
  rw [InitialFace, Finset.sum_image (fun a _ b _ e => hu e)]
  simp [psum]

theorem card_Fs {n : ℕ} (u : Fin n → E) (hu : Function.Injective u) (i : Fin n) : (InitialFace u i).card = i.val + 1 := by
  rw [InitialFace, Finset.card_image_of_injective _ hu, Fin.card_Iic]

theorem Fs_sub {n : ℕ} {A : Finset E} {u : Fin n → E} (h : Enum A u) (i : Fin n) : InitialFace u i ⊆ A := by
  intro v hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
  exact h.mem j

theorem Fs_nonempty {n : ℕ} (u : Fin n → E) (i : Fin n) : (InitialFace u i).Nonempty :=
  ⟨u i, Finset.mem_image.2 ⟨i, Finset.mem_Iic.2 le_rfl, rfl⟩⟩

end ArtinGaloisProofs.FanOrdering
