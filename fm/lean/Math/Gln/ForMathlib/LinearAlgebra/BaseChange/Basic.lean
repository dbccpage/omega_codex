import Gln.ForMathlib.LinearAlgebra.Subspace.EchelonBasis

open Matrix Module

variable {K L ι κ : Type*} [Field K]

section Components

variable [CommRing L] [Algebra K L] [Fintype ι]

theorem Matrix.comp_map_mulVec (A : Matrix κ ι K) (φ : L →ₗ[K] K) (w : ι → L) :
    φ ∘ (A.map (algebraMap K L) *ᵥ w) = A *ᵥ φ ∘ w := by
  simp [funext_iff, mulVec, dotProduct, ← Algebra.smul_def]

theorem Matrix.map_mulVec_eq_zero_iff_forall_comp {A : Matrix κ ι K} {w : ι → L} :
    (A.map (algebraMap K L)).mulVec w = 0 ↔ ∀ φ : L →ₗ[K] K, A.mulVec (φ ∘ w) = 0 := by
  simp only [← comp_map_mulVec, funext_iff, Function.comp_apply,
    Pi.zero_apply]
  rw [forall_comm]
  exact forall_congr' fun k ↦ (forall_dual_apply_eq_zero_iff K _).symm

end Components

namespace Submodule

theorem comp_mem_span_image {R S κ : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {s : Set (κ → R)} {x : κ → R} (hx : x ∈ span R s) : f ∘ x ∈ span S ((f ∘ ·) '' s) :=
  let φ : (κ → R) →ₛₗ[f] κ → S :=
    { toFun := (f ∘ ·)
      map_add' := fun x y ↦ funext fun i ↦ map_add f (x i) (y i)
      map_smul' := fun c x ↦ funext fun i ↦ map_mul f c (x i) }
  image_span_subset_span φ s ⟨x, hx, rfl⟩

def piBaseChange (L : Type*) [CommRing L] [Algebra K L] (V : Submodule K (ι → K)) :
    Submodule L (ι → L) :=
  span L ((algebraMap K L ∘ ·) '' V)

noncomputable abbrev realSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℝ (ι → ℝ) :=
  U.piBaseChange ℝ

noncomputable abbrev complexSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℂ (ι → ℂ) :=
  U.piBaseChange ℂ

section CommRing

variable [CommRing L] [Algebra K L] {V W : Submodule K (ι → K)} {w : ι → L}

theorem piBaseChange_le {W : Submodule L (ι → L)} :
    V.piBaseChange L ≤ W ↔ ∀ v ∈ V, algebraMap K L ∘ v ∈ W :=
  span_le.trans Set.image_subset_iff

theorem piBaseChange_mono (le : V ≤ W) : V.piBaseChange L ≤ W.piBaseChange L :=
  span_mono (Set.image_mono le)

theorem piBaseChange_span (S : Set (ι → K)) :
    (span K S).piBaseChange L = span L ((algebraMap K L ∘ ·) '' S) :=
  le_antisymm (piBaseChange_le.2 fun _ ↦ comp_mem_span_image _)
    (span_mono (Set.image_mono subset_span))

@[simp] theorem piBaseChange_bot : (⊥ : Submodule K (ι → K)).piBaseChange L = ⊥ := by
  simpa using piBaseChange_span (L := L) (∅ : Set (ι → K))

theorem piBaseChange_sup :
    (V ⊔ W).piBaseChange L = V.piBaseChange L ⊔ W.piBaseChange L := by
  conv_lhs => rw [← V.span_eq, ← W.span_eq, ← span_union]
  rw [piBaseChange_span, Set.image_union, span_union]
  rfl

theorem piBaseChange_piBaseChange {F : Type*} [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] (V : Submodule K (ι → K)) :
    (V.piBaseChange F).piBaseChange L = V.piBaseChange L := by
  rw [piBaseChange.eq_1 F, piBaseChange_span, Set.image_image]
  simp [piBaseChange, Function.comp_def, ← IsScalarTower.algebraMap_apply]

variable (L) in
theorem piBaseChange_map [Fintype ι] (V : Submodule K (ι → K)) (A : Matrix κ ι K) :
    (V.map A.mulVecLin).piBaseChange L =
      (V.piBaseChange L).map (A.map (algebraMap K L)).mulVecLin := by
  simp only [piBaseChange, map_span, map_coe, Set.image_image, mulVecLin_apply]
  congr 2 with v i
  exact (algebraMap K L).map_mulVec A v i

theorem map_mulVec_mem_piBaseChange [Fintype ι] {W : Submodule K (κ → K)} {A : Matrix κ ι K}
    (mapsTo : ∀ v ∈ V, A.mulVec v ∈ W) {z : ι → L} (hz : z ∈ V.piBaseChange L) :
    (A.map (algebraMap K L)).mulVec z ∈ W.piBaseChange L :=
  piBaseChange_mono (map_le_iff_le_comap.2 mapsTo)
    ((V.piBaseChange_map L A).ge (mem_map_of_mem hz))

theorem map_mulVec_eq_of_mem_piBaseChange [Fintype ι] {A B : Matrix κ ι K}
    (eq : ∀ v ∈ V, A.mulVec v = B.mulVec v) {z : ι → L} (hz : z ∈ V.piBaseChange L) :
    (A.map (algebraMap K L)).mulVec z = (B.map (algebraMap K L)).mulVec z := by
  simpa [Matrix.map_sub, sub_mulVec, sub_eq_zero] using
    map_mulVec_mem_piBaseChange (A := A - B) (W := ⊥) (by simpa [sub_mulVec, sub_eq_zero]) hz

theorem comp_mem_of_mem_piBaseChange (hw : w ∈ V.piBaseChange L) (φ : L →ₗ[K] K) : φ ∘ w ∈ V := by
  obtain ⟨s, hs, c, rfl⟩ := (mem_span_image_iff_exists_fun L).1 hw
  convert V.sum_mem (t := .univ) fun (v : s) _ ↦ V.smul_mem (φ (c v)) (hs v.2)
  ext i
  simp [mul_comm (c _), mul_comm (φ _), ← Algebra.smul_def]

theorem algebraMap_comp_mem_piBaseChange_iff [Nontrivial L] {v : ι → K} :
    algebraMap K L ∘ v ∈ V.piBaseChange L ↔ v ∈ V := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ subset_span ⟨v, hv, rfl⟩⟩
  obtain ⟨φ, one⟩ := Projective.exists_dual_eq_one K (one_ne_zero' L)
  simpa [Function.comp_def, Algebra.algebraMap_eq_smul_one, one] using
    comp_mem_of_mem_piBaseChange hv φ

theorem piBaseChange_le_piBaseChange_iff [Nontrivial L] :
    V.piBaseChange L ≤ W.piBaseChange L ↔ V ≤ W := by
  simp only [piBaseChange_le, algebraMap_comp_mem_piBaseChange_iff]
  rfl

section Finite

variable [Finite ι]

theorem mem_piBaseChange_iff_forall_comp_mem :
    w ∈ V.piBaseChange L ↔ ∀ φ : L →ₗ[K] K, φ ∘ w ∈ V := by
  refine ⟨comp_mem_of_mem_piBaseChange, fun components ↦ ?_⟩
  obtain ⟨m, e, π, h⟩ := V.exists_isEchelonBasis
  have expansion : w = ∑ s, w (π s) • algebraMap K L ∘ e s :=
    funext fun i ↦ eval_apply_injective K <| LinearMap.ext fun φ ↦ by
      simpa [mul_comm (w _), mul_comm (φ _), ← Algebra.smul_def] using
        congrFun (h.eq_sum _ (components φ)) i
  rw [expansion]
  exact sum_smul_mem _ _ fun s _ ↦ subset_span ⟨_, h.mem s, rfl⟩

@[simp] theorem piBaseChange_top : (⊤ : Submodule K (ι → K)).piBaseChange L = ⊤ := by
  ext w
  simp [mem_piBaseChange_iff_forall_comp_mem]

theorem piBaseChange_inf :
    (V ⊓ W).piBaseChange L = V.piBaseChange L ⊓ W.piBaseChange L := by
  ext w
  simp only [mem_inf, mem_piBaseChange_iff_forall_comp_mem, forall_and]

theorem piBaseChange_iInf {α : Sort*} (V : α → Submodule K (ι → K)) :
    (⨅ a, V a).piBaseChange L = ⨅ a, (V a).piBaseChange L := by
  ext w
  simp only [mem_iInf, mem_piBaseChange_iff_forall_comp_mem]
  exact forall_comm

end Finite

variable [Fintype ι]

theorem mem_piBaseChange_comap_iff [Finite κ] {W : Submodule K (κ → K)} {A : Matrix κ ι K} :
    w ∈ (W.comap A.mulVecLin).piBaseChange L ↔ A.map (algebraMap K L) *ᵥ w ∈ W.piBaseChange L := by
  simp [mem_piBaseChange_iff_forall_comp_mem, A.comp_map_mulVec]

variable (L) in
theorem piBaseChange_ker (A : Matrix κ ι K) :
    (LinearMap.ker A.mulVecLin).piBaseChange L =
      LinearMap.ker (A.map (algebraMap K L)).mulVecLin := by
  ext w
  exact mem_piBaseChange_iff_forall_comp_mem.trans map_mulVec_eq_zero_iff_forall_comp.symm

variable (L) in
theorem piBaseChange_range (A : Matrix κ ι K) :
    A.mulVecLin.range.piBaseChange L = (A.map (algebraMap K L)).mulVecLin.range := by
  rw [← map_top, piBaseChange_map, piBaseChange_top, map_top]

theorem mem_piBaseChange_iff_forall_sum_smul_eq_zero : w ∈ V.piBaseChange L ↔
    ∀ lam : ι → K, (∀ v ∈ V, ∑ i, lam i * v i = 0) → ∑ i, lam i • w i = 0 := by
  classical
  have mem_iff (v : ι → K) : v ∈ V ↔ ∀ lam, (∀ u ∈ V, lam ⬝ᵥ u = 0) → lam ⬝ᵥ v = 0 := by
    simp [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v,
      (dotProductEquiv K ι).surjective.forall]
  have components (lam : ι → K) :
      ∑ i, lam i • w i = 0 ↔ ∀ φ : L →ₗ[K] K, lam ⬝ᵥ φ ∘ w = 0 := by
    simp [← forall_dual_apply_eq_zero_iff K (∑ i, lam i • w i), dotProduct]
  simp only [mem_piBaseChange_iff_forall_comp_mem, components, mem_iff (_ ∘ w)]
  exact forall_comm.trans (forall_congr' fun _ ↦ forall_comm)

end CommRing

section Field

variable [Field L] [Algebra K L]

theorem finrank_piBaseChange [Finite ι] (V : Submodule K (ι → K)) :
    finrank L (V.piBaseChange L) = finrank K V := by
  obtain ⟨m, e, π, h⟩ := V.exists_isEchelonBasis
  rw [h.finrank_eq, ← h.span_eq, piBaseChange_span, ← Set.range_comp', finrank_span_eq_card
    (linearIndependent_algebraMap_comp_iff.2 h.linearIndependent), Fintype.card_fin]

theorem le_of_stable_of_forall_algebraMap_comp_mem {α : Type*} [Finite ι] (D : α → L →+ L)
    (constants : ∀ c, (∀ a, D a c = D a 1 * c) → c ∈ Set.range (algebraMap K L))
    {V W : Submodule L (ι → L)} (stable : ∀ a, ∀ v ∈ V, D a ∘ v ∈ V)
    (rational : ∀ c, algebraMap K L ∘ c ∈ V → algebraMap K L ∘ c ∈ W) : V ≤ W := by
  obtain ⟨m, e, π, echelon⟩ := V.exists_isEchelonBasis
  choose c hc using fun s i ↦ constants (e s i) fun a ↦ by
    have eigen : D a ∘ e s = D a 1 • e s := by
      simpa [echelon.pivot, apply_ite (D a)] using echelon.eq_sum _ (stable a _ (echelon.mem s))
    exact congrFun eigen i
  refine echelon.span_eq.ge.trans (span_le.2 (Set.range_subset_iff.2 fun s ↦ ?_))
  simpa [Function.comp_def, hc, echelon.mem] using rational (c s)

end Field

theorem mem_piBaseChange_iff_re_im {W : Submodule ℝ (ι → ℝ)} {z : ι → ℂ} :
    z ∈ W.piBaseChange ℂ ↔ Complex.re ∘ z ∈ W ∧ Complex.im ∘ z ∈ W := by
  refine ⟨fun hz ↦ ⟨comp_mem_of_mem_piBaseChange hz Complex.reLm,
    comp_mem_of_mem_piBaseChange hz Complex.imLm⟩, fun ⟨re_mem, im_mem⟩ ↦ ?_⟩
  convert add_mem (algebraMap_comp_mem_piBaseChange_iff.2 re_mem)
    (smul_mem _ Complex.I (algebraMap_comp_mem_piBaseChange_iff.2 im_mem))
  ext i
  simp [mul_comm Complex.I]

theorem ringHom_comp_mem_piBaseChange_iff [CharZero K] [Fintype ι] {U : Submodule ℚ (ι → ℚ)}
    {E : Type*} [Field E] [CharZero E] (φ : K →+* E) {x : ι → K} :
    φ ∘ x ∈ U.piBaseChange E ↔ x ∈ U.piBaseChange K := by
  simp only [mem_piBaseChange_iff_forall_sum_smul_eq_zero, Function.comp_apply,
    ← map_rat_smul φ, ← map_sum φ,
    map_eq_zero]

theorem ringEquiv_comp_mem_complexSpan [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {a : ι → ℂ}
    (ha : a ∈ U.complexSpan) (φ : ℂ ≃+* ℂ) : φ ∘ a ∈ U.complexSpan :=
  (ringHom_comp_mem_piBaseChange_iff φ.toRingHom).2 ha

end Submodule
