import Gln.ArtinConjecture.GaloisFields.Topology.SimplicialFans.ClosedCones
set_option autoImplicit false
open NumberField Matrix Filter Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SimplicialFanClosedCones
open ArtinGalois.Z ArtinGalois.SmallRelativeCycleSubdivision ArtinSoluble
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def pick {d : ℕ} (d0 : Fin d) (t : Fin d → ℝ) : Fin d :=
  if h : ∃ i, ∀ j, t j ≤ t i then h.choose else d0

theorem pick_max {d : ℕ} (d0 : Fin d) (t : Fin d → ℝ) : ∀ j, t j ≤ t (pick d0 t) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ t ⟨d0, Finset.mem_univ _⟩
  have h : ∃ i, ∀ j, t j ≤ t i := ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  rw [pick, dif_pos h]
  exact h.choose_spec

theorem sum_single {E : Type} [AddCommMonoid E] [Module ℝ E] {d : ℕ} (j : Fin d) (v : Fin d → E) :
    ∑ k, (Pi.single j (1 : ℝ) : Fin d → ℝ) k • v k = v j := by
  rw [Fintype.sum_eq_single j (fun k hk => by simp [hk])]
  simp

theorem single_nonneg {d : ℕ} (j : Fin d) : ∀ k, 0 ≤ (Pi.single j (1 : ℝ) : Fin d → ℝ) k := by
  intro k
  rw [Pi.single_apply]
  split_ifs <;> norm_num

variable {X : Setup K N} {o : Fin (Fintype.card X.ι) ≃ X.ι} {ε : ℝ} {T : Set (Fin (Fintype.card X.ι) → X.Z)}

theorem coeff_eq_and_vertex_eq_of_sum_eq (hT : InvariantTypedFan X o ε T) {σ σ' : Fin (Fintype.card X.ι) → X.Z} (hσ : σ ∈ T) (hσ' : σ' ∈ T)
    {q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U} (h1 : ∀ i, (σ i).2 = q) (h2 : ∀ i, (σ' i).2 = q) {t t' : Fin (Fintype.card X.ι) → ℝ}
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, 0 ≤ t' i) (he : ∑ i, t i • (σ i).1 = ∑ i, t' i • (σ' i).1) :
    ∀ i, t i = t' i ∧ (t i ≠ 0 → σ i = σ' i) := by
  have l1 : ArtinGalois.FineOrderedFan.lift X (fun i => (σ i).1) q = σ := funext fun i => Prod.ext rfl (h1 i).symm
  have l2 : ArtinGalois.FineOrderedFan.lift X (fun i => (σ' i).1) q = σ' := funext fun i => Prod.ext rfl (h2 i).symm
  have H := hT.f2f q (fun i => (σ i).1) (show ArtinGalois.FineOrderedFan.lift X (fun i => (σ i).1) q ∈ T by rw [l1]; exact hσ)
    (fun i => (σ' i).1) (show ArtinGalois.FineOrderedFan.lift X (fun i => (σ' i).1) q ∈ T by rw [l2]; exact hσ') t t' ht ht' he
  intro i
  exact ⟨(H i).1, fun h0 => Prod.ext ((H i).2 h0) ((h1 i).trans (h2 i).symm)⟩

def ty (X : Setup K N) (T : Set (Fin (Fintype.card X.ι) → X.Z)) (d0 : Fin (Fintype.card X.ι)) (z : X.Z) :
    Fin (Fintype.card X.ι) :=
  if h : ∃ σ ∈ T, ∃ i, σ i = z then h.choose_spec.2.choose else d0

theorem index_eq_of_vertex_eq (hT : InvariantTypedFan X o ε T) {σ : Fin (Fintype.card X.ι) → X.Z} (hσ : σ ∈ T) (i : Fin (Fintype.card X.ι)) :
    ∀ σ' ∈ T, ∀ j, σ' j = σ i → j = i := by
  intro σ' hσ' j hj
  have H := coeff_eq_and_vertex_eq_of_sum_eq hT hσ' hσ (q := (σ i).2)
    (fun k => ((hT.fine σ' hσ').2.1 k j).trans (by rw [hj])) (fun k => (hT.fine σ hσ).2.1 k i)
    (single_nonneg j) (single_nonneg i) (by rw [sum_single, sum_single, hj])
  have h1 := (H j).1
  by_contra hne
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
  exact one_ne_zero h1

theorem vertexType_apply_vertex (hT : InvariantTypedFan X o ε T) (d0 : Fin (Fintype.card X.ι)) {σ : Fin (Fintype.card X.ι) → X.Z} (hσ : σ ∈ T)
    (i : Fin (Fintype.card X.ι)) : ty X T d0 (σ i) = i := by
  have h : ∃ σ' ∈ T, ∃ j, σ' j = σ i := ⟨σ, hσ, i, rfl⟩
  rw [ty, dif_pos h]
  exact index_eq_of_vertex_eq hT hσ i _ h.choose_spec.1 _ h.choose_spec.2.choose_spec

def good (X : Setup K N) (T : Set (Fin (Fintype.card X.ι) → X.Z)) (z : X.Z) : Prop :=
  z.1 ≠ 0 ∧ ∃ σ ∈ T, InC X σ z

def phi (X : Setup K N) (T : Set (Fin (Fintype.card X.ι) → X.Z)) (d0 : Fin (Fintype.card X.ι)) (z : X.Z) : X.Z :=
  if h : good X T z then h.2.choose (pick d0 h.2.choose_spec.2.2.choose) else z

theorem pick_eq (hT : InvariantTypedFan X o ε T) (d0 : Fin (Fintype.card X.ι)) {z : X.Z} (hz : z.1 ≠ 0)
    {σ σ' : Fin (Fintype.card X.ι) → X.Z} (hσ : σ ∈ T) (hσ' : σ' ∈ T) (h1 : ∀ i, (σ i).2 = z.2)
    (h1' : ∀ i, (σ' i).2 = z.2) {t t' : Fin (Fintype.card X.ι) → ℝ} (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, 0 ≤ t' i)
    (he : z.1 = ∑ i, t i • (σ i).1) (he' : z.1 = ∑ i, t' i • (σ' i).1) : σ' (pick d0 t') = σ (pick d0 t) := by
  have H := coeff_eq_and_vertex_eq_of_sum_eq hT hσ' hσ h1' h1 ht' ht (he'.symm.trans he)
  have et : t' = t := funext fun i => (H i).1
  rw [et]
  refine (H _).2 ?_
  rw [(H _).1]
  intro h0
  apply hz
  have h2 : ∀ j, t j = 0 := fun j => le_antisymm (by have := pick_max d0 t j; rwa [h0] at this) (ht j)
  rw [he]
  simp [h2]

theorem phi_eq (hT : InvariantTypedFan X o ε T) (d0 : Fin (Fintype.card X.ι)) {z : X.Z} (hz : z.1 ≠ 0)
    {σ : Fin (Fintype.card X.ι) → X.Z} (hσ : σ ∈ T) (h1 : ∀ i, (σ i).2 = z.2) {t : Fin (Fintype.card X.ι) → ℝ}
    (ht : ∀ i, 0 ≤ t i) (he : z.1 = ∑ i, t i • (σ i).1) : phi X T d0 z = σ (pick d0 t) := by
  have hg : good X T z := ⟨hz, σ, hσ, h1, t, ht, he⟩
  rw [phi, dif_pos hg]
  exact pick_eq hT d0 hz hσ hg.2.choose_spec.1 h1 hg.2.choose_spec.2.1 ht hg.2.choose_spec.2.2.choose_spec.1 he
    hg.2.choose_spec.2.2.choose_spec.2

theorem vact_mem_translated_cone {d : ℕ} {σ : Fin d → X.Z} {z : X.Z} (g : GL (Fin N) K) (h1 : ∀ i, (σ i).2 = z.2)
    {t : Fin d → ℝ} (he : z.1 = ∑ i, t i • (σ i).1) :
    (∀ i, (ArtinGalois.SmallTriangulationOrientation.tr X g σ i).2 = (X.vertexAction₂ g z).2) ∧ (X.vertexAction₂ g z).1 = ∑ i, t i • (ArtinGalois.SmallTriangulationOrientation.tr X g σ i).1 := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [ArtinGalois.SmallTriangulationOrientation.tr, Setup.vertexAction₂]
    rw [h1 i]
  · simp only [ArtinGalois.SmallTriangulationOrientation.tr, Setup.vertexAction₂]
    rw [he, act_sum]

theorem good_vact_of_good (hT : InvariantTypedFan X o ε T) (g : GL (Fin N) K) {z : X.Z} (h : good X T z) : good X T (X.vertexAction₂ g z) := by
  obtain ⟨hz, σ, hσ, h1, t, ht, he⟩ := h
  obtain ⟨a, b⟩ := vact_mem_translated_cone g h1 he
  exact ⟨act_ne_zero X g hz, ArtinGalois.SmallTriangulationOrientation.tr X g σ, hT.inv g σ hσ, a, t, ht, b⟩

theorem phi_vact_comm (hT : InvariantTypedFan X o ε T) (d0 : Fin (Fintype.card X.ι)) (g : GL (Fin N) K) (z : X.Z) :
    phi X T d0 (X.vertexAction₂ g z) = X.vertexAction₂ g (phi X T d0 z) := by
  by_cases hg : good X T z
  · obtain ⟨hz, σ, hσ, h1, t, ht, he⟩ := hg
    obtain ⟨a, b⟩ := vact_mem_translated_cone g h1 he
    rw [phi_eq hT d0 hz hσ h1 ht he, phi_eq hT d0 (act_ne_zero X g hz) (hT.inv g σ hσ) a ht b]
    rfl
  · have hg' : ¬ good X T (X.vertexAction₂ g z) := fun h => hg (by have := good_vact_of_good hT g⁻¹ h; rwa [vertexAction_inv_cancel] at this)
    unfold phi
    rw [dif_neg hg', dif_neg hg]

end ArtinGaloisProofs.SimplicialFanClosedCones
