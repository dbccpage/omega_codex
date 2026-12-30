import Gln.AlgebraicGeometry.Flattening.AlgebraDefs

open scoped nonZeroDivisors TensorProduct
open MvPolynomial

universe u

namespace FlatteningTheory

variable {n r : ℕ} {A O E : Type u} [CommRing A] [CommRing O] [CommRing E]

@[simp] lemma fmap_apply (φ : A →+* O) (w : Fr n r A) (i : Fin r) :
    fmap φ w i = MvPolynomial.map φ (w i) := rfl

@[simp] lemma fmap_zero (φ : A →+* O) : fmap φ (0 : Fr n r A) = 0 := by
  funext i; simp

lemma fmap_add (φ : A →+* O) (v w : Fr n r A) : fmap φ (v + w) = fmap φ v + fmap φ w := by
  funext i; simp

lemma fmap_sub (φ : A →+* O) (v w : Fr n r A) : fmap φ (v - w) = fmap φ v - fmap φ w := by
  funext i; simp

lemma fmap_smul (φ : A →+* O) (p : MvPolynomial (Fin n) A) (w : Fr n r A) :
    fmap φ (p • w) = MvPolynomial.map φ p • fmap φ w := by
  funext i; simp

lemma C_smul (a : A) (w : Fr n r A) : (C a : MvPolynomial (Fin n) A) • w = a • w := by
  funext i; simp [smul_eq_C_mul]

lemma fmap_const_smul (φ : A →+* O) (a : A) (w : Fr n r A) : fmap φ (a • w) = φ a • fmap φ w := by
  rw [← C_smul, fmap_smul, map_C, C_smul]

lemma fmap_sum {ι : Type*} (φ : A →+* O) (s : Finset ι) (w : ι → Fr n r A) :
    fmap φ (∑ j ∈ s, w j) = ∑ j ∈ s, fmap φ (w j) := by
  funext i; simp [Finset.sum_apply]

lemma fmap_fmap (φ : A →+* O) (ψ : O →+* E) (w : Fr n r A) :
    fmap ψ (fmap φ w) = fmap (ψ.comp φ) w := by
  funext i; simp [map_map]

lemma fmap_injective {φ : A →+* O} (h : Function.Injective φ) :
    Function.Injective (fmap φ : Fr n r A → Fr n r O) := fun _ _ e =>
  funext fun i => map_injective φ h (congrFun e i)

lemma fmap_surjective {φ : A →+* O} (h : Function.Surjective φ) :
    Function.Surjective (fmap φ : Fr n r A → Fr n r O) := fun v => by
  choose w hw using fun i => map_surjective φ h (v i)
  exact ⟨w, funext hw⟩

lemma fmap_eq_zero_iff (φ : A →+* O) (w : Fr n r A) :
    fmap φ w = 0 ↔ CoefIn (RingHom.ker φ) w := by
  simp [funext_iff, MvPolynomial.ext_iff, coeff_map, CoefIn]

lemma const_smul_mem₂ {L : Sub n r A} (a : A) {w : Fr n r A} (h : w ∈ L) : a • w ∈ L := by
  rw [← C_smul]; exact L.smul_mem _ h

lemma freeMap_mem_baseChange (φ : A →+* O) {L : Sub n r A} {w : Fr n r A} (h : w ∈ L) :
    fmap φ w ∈ bc φ L := Submodule.subset_span ⟨w, h, rfl⟩

lemma baseChange_le_iff₂ {φ : A →+* O} {L : Sub n r A} {N : Sub n r O} :
    bc φ L ≤ N ↔ ∀ w ∈ L, fmap φ w ∈ N := by
  rw [bc, Submodule.span_le, Set.image_subset_iff]; rfl

lemma baseChange_mono₂ (φ : A →+* O) {L L' : Sub n r A} (h : L ≤ L') : bc φ L ≤ bc φ L' :=
  baseChange_le_iff₂.2 fun _ hw => freeMap_mem_baseChange φ (h hw)

lemma baseChange_span₂ (φ : A →+* O) (T : Set (Fr n r A)) :
    bc φ (Submodule.span _ T) = Submodule.span _ (fmap φ '' T) := by
  refine le_antisymm (baseChange_le_iff₂.2 fun w hw => ?_)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [fmap_add]; exact add_mem hx hy
  | smul p x _ hx => rw [fmap_smul]; exact Submodule.smul_mem _ _ hx

lemma baseChange_baseChange₃ (φ : A →+* O) (ψ : O →+* E) (L : Sub n r A) :
    bc ψ (bc φ L) = bc (ψ.comp φ) L := by
  rw [bc.eq_1 φ, baseChange_span₂, Set.image_image]
  simp only [fmap_fmap]; rfl

lemma baseChange_id₂ (L : Sub n r A) : bc (RingHom.id A) L = L := by
  have : (fmap (RingHom.id A) : Fr n r A → _) = id := by funext w i; simp [MvPolynomial.map_id]
  rw [bc, this, Set.image_id, Submodule.span_eq]

lemma fg_baseChange (φ : A →+* O) {L : Sub n r A} (h : L.FG) : (bc φ L).FG := by
  obtain ⟨T, hT, rfl⟩ := Submodule.fg_def.1 h
  rw [baseChange_span₂]; exact Submodule.fg_span (hT.image _)

lemma flatQuotient_baseChange (hBC : RowBC.{u}) (φ : A →+* O) {L : Sub n r A} (h : FlatQ L) :
    FlatQ (bc φ L) := by
  let _ := φ.toAlgebra
  obtain ⟨q, hq, -⟩ := hBC n r A O L
  have : Module.Flat A (Fr n r A ⧸ L) := h
  exact Module.Flat.of_linearEquiv hq.equiv.symm

lemma fine_baseChange (hBC : RowBC.{u}) (φ : A →+* O) {L : Sub n r A} (h : Fine L) : Fine (bc φ L) :=
  ⟨fg_baseChange φ h.1, flatQuotient_baseChange hBC φ h.2⟩

lemma coefIn_iff (𝔞 : Ideal A) (w : Fr n r A) : CoefIn 𝔞 w ↔
    w ∈ (𝔞.map (C : A →+* MvPolynomial (Fin n) A)) • (⊤ : Sub n r A) := by
  constructor
  · intro h
    rw [pi_eq_sum_univ' w]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (mem_map_C_iff.2 (h i)) trivial
  · intro h i
    refine mem_map_C_iff.1 ?_
    refine Submodule.smul_induction_on (p := fun w : Fr n r A => w i ∈ 𝔞.map C) h ?_ ?_
    · intro p hp v _
      exact Ideal.mul_mem_right _ _ hp
    · intro x y hx hy
      exact add_mem hx hy

lemma mem_of_smul_mem {L : Sub n r A} (h : FlatQ L) {t : A} (ht : t ∈ A⁰) {w : Fr n r A}
    (hw : t • w ∈ L) : w ∈ L := by
  have : Module.Flat A (Fr n r A ⧸ L) := h
  have hr : IsSMulRegular (Fr n r A ⧸ L) t :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors ht
  rw [← Submodule.Quotient.mk_eq_zero] at hw ⊢
  apply hr
  simpa using hw

lemma exists_isSat (T : Set A) (L : Sub n r A) : ∃ N, IsSat T L N := by
  refine ⟨⟨⟨⟨{w | ∀ f ∈ T, ∃ k : ℕ, f ^ k • w ∈ L}, ?_⟩, ?_⟩, ?_⟩, fun _ => Iff.rfl⟩
  · intro v w hv hw f hf
    obtain ⟨k, hk⟩ := hv f hf
    obtain ⟨m, hm⟩ := hw f hf
    refine ⟨k + m, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, mul_smul]; exact const_smul_mem₂ _ hk
    · rw [pow_add, mul_smul]; exact const_smul_mem₂ _ hm
  · intro f _; exact ⟨0, by simp⟩
  · intro p w hw f hf
    obtain ⟨k, hk⟩ := hw f hf
    exact ⟨k, by rw [smul_comm]; exact L.smul_mem _ hk⟩

end FlatteningTheory
