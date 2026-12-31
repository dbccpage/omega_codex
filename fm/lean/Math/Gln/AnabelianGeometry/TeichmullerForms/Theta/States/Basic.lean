import Gln.AnabelianGeometry.TeichmullerForms.Theta.States.Defs

set_option autoImplicit false

open Filter Metric Set Topology
open scoped Pointwise

namespace MainClauses.AnabelianReciprocity.Forms.Theta.States

variable {K E A M : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
  [AddCommGroup A] {B C : Set E}

def IsCompactOpen (B : Set E) : Prop := IsCompact B ∧ IsOpen B

theorem IsCompactOpen.vadd (h : IsCompactOpen B) (a : E) : IsCompactOpen (a +ᵥ B) :=
  ⟨h.1.vadd a, h.2.vadd a⟩

theorem IsCompactOpen.smul (h : IsCompactOpen B) {c : K} (hc : c ≠ 0) : IsCompactOpen (c • B) :=
  ⟨h.1.smul c, h.2.smul₀ hc⟩

theorem IsCompactOpen.image (h : IsCompactOpen B) (g : E ≃L[K] E) : IsCompactOpen (g '' B) :=
  ⟨h.1.image g.continuous, g.isOpenMap _ h.2⟩

theorem isCompactOpen_closedBall [IsUltrametricDist E] [ProperSpace E] (x : E) {r : ℝ}
    (hr : 0 < r) : IsCompactOpen (closedBall x r) :=
  ⟨isCompact_closedBall x r, IsUltrametricDist.isOpen_closedBall x hr.ne'⟩

theorem closedBall_subset_of_mem [IsUltrametricDist E] {x y : E} {r R : ℝ}
    (h : x ∈ closedBall y R) (hr : r ≤ R) : closedBall x r ⊆ closedBall y R :=
  (closedBall_subset_closedBall hr).trans (IsUltrametricDist.closedBall_eq_of_mem h).ge

theorem IsCompactOpen.eventually_closedBall_subset (h : IsCompactOpen B) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ B, closedBall x r ⊆ B := by
  obtain ⟨R, hR, hB⟩ := h.1.exists_cthickening_subset_open h.2 subset_rfl
  filter_upwards [eventually_le_nhds hR] with r hr x hx
  exact (closedBall_subset_closedBall hr).trans ((closedBall_subset_cthickening hx R).trans hB)

theorem IsCompactOpen.eventually_vadd_eq (h : IsCompactOpen B) (a : E) :
    ∀ᶠ b in 𝓝 a, b +ᵥ B = a +ᵥ B := by
  filter_upwards [(tendsto_iff_dist_tendsto_zero.1 (tendsto_id (x := 𝓝 a))).eventually
    h.eventually_closedBall_subset] with b hb
  ext x
  simp only [mem_vadd_set_iff_neg_vadd_mem]
  exact ⟨fun hx => hb _ hx (by simp [dist_comm]), fun hx => hb _ hx (by simp)⟩

def IsAdditive (μ : Set E → A) : Prop :=
  ∀ B C, IsCompactOpen B → IsCompactOpen C → Disjoint B C → μ (B ∪ C) = μ B + μ C

def IsEventuallyNonzero (μ : Set E → A) (s : Ultrafilter E) (B : Set E) : Prop :=
  ∀ᶠ t : E in s, μ (t +ᵥ B) ≠ 0

variable {μ : Set E → A} {s : Ultrafilter E}

theorem not_live_iff_eventually_eq_zero : ¬ IsEventuallyNonzero μ s B ↔ ∀ᶠ t : E in s, μ (t +ᵥ B) = 0 := by
  rw [IsEventuallyNonzero, Ultrafilter.eventually_not, not_not]

theorem live_bind_iff_eventually {ι : Type*} {l : Ultrafilter ι} {s : ι → Ultrafilter E} :
    IsEventuallyNonzero μ (l.bind s) B ↔ ∀ᶠ i in l, IsEventuallyNonzero μ (s i) B := Iff.rfl

theorem not_live_empty_of_isAdditive (hμ : IsAdditive μ) : ¬ IsEventuallyNonzero μ s ∅ := by
  have h : IsCompactOpen (∅ : Set E) := ⟨isCompact_empty, isOpen_empty⟩
  have : μ ∅ = 0 := by simpa using hμ ∅ ∅ h h (by simp)
  simp [not_live_iff_eventually_eq_zero, this]

theorem IsEventuallyNonzero.nonempty (h : IsEventuallyNonzero μ s B) (hμ : IsAdditive μ) : B.Nonempty :=
  nonempty_iff_ne_empty.2 fun e => not_live_empty_of_isAdditive hμ (e ▸ h)

theorem IsEventuallyNonzero.of_union (h : IsEventuallyNonzero μ s (B ∪ C)) (hμ : IsAdditive μ) (hB : IsCompactOpen B)
    (hC : IsCompactOpen C) (hd : Disjoint B C) : IsEventuallyNonzero μ s B ∨ IsEventuallyNonzero μ s C := by
  refine Ultrafilter.eventually_or.1 (h.mono fun t ht => ?_)
  contrapose! ht
  rw [vadd_set_union, hμ _ _ (hB.vadd t) (hC.vadd t) (disjoint_vadd_set.2 hd), ht.1, ht.2, add_zero]

theorem IsEventuallyNonzero.exists_closedBall [IsUltrametricDist E] [ProperSpace E] (h : IsEventuallyNonzero μ s B)
    (hμ : IsAdditive μ) (hB : IsCompact B) {r : ℝ} (hr : 0 < r)
    (hsub : ∀ x ∈ B, closedBall x r ⊆ B) : ∃ x ∈ B, IsEventuallyNonzero μ s (closedBall x r) := by
  classical
  obtain ⟨F, hF, hcov⟩ := hB.elim_nhds_subcover (closedBall · r)
    fun x _ => closedBall_mem_nhds x hr
  rw [hcov.antisymm (iUnion₂_subset fun x hx => hsub x (hF x hx))] at h
  clear hcov
  induction F using Finset.induction_on with
  | empty => exact (not_live_empty_of_isAdditive (s := s) hμ (by simpa using h)).elim
  | insert a F _ ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.set_biUnion_insert] at h
    by_cases ha : ∃ x ∈ F, closedBall a r = closedBall x r
    · obtain ⟨x, hx, e⟩ := ha
      rw [union_eq_right.2 (subset_iUnion₂_of_subset x hx e.le)] at h
      exact ih h hF.2
    · refine (h.of_union hμ (isCompactOpen_closedBall a hr)
        ⟨F.isCompact_biUnion fun x _ => isCompact_closedBall x r,
          isOpen_biUnion fun x _ => (isCompactOpen_closedBall x hr).2⟩ ?_).elim
        (fun h => ⟨a, hF.1, h⟩) (fun h => ih h hF.2)
      exact disjoint_iUnion₂_right.2 fun x hx =>
        (IsUltrametricDist.closedBall_eq_or_disjoint a x r).resolve_left fun e => ha ⟨x, hx, e⟩

theorem isLimitOfTranslates_live_translates [ProperSpace E] (μ : Set E → A) (s : Ultrafilter E)
    (hB : IsCompactOpen B) :
    IsLimitOfTranslates {y : E | IsEventuallyNonzero μ s (y +ᵥ B)} {y : E | μ (y +ᵥ B) ≠ 0} := by
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq E
  have h (C : Set E) : ∀ᶠ t : E in s, (μ (t +ᵥ C) ≠ 0 ↔ IsEventuallyNonzero μ s C) := by
    by_cases hC : IsEventuallyNonzero μ s C
    · exact hC.mono fun t ht => iff_of_true ht hC
    · exact (not_live_iff_eventually_eq_zero.1 hC).mono fun t ht => iff_of_false (not_not.2 ht) hC
  choose t ht using fun n : ℕ =>
    ((finite_Iic n).eventually_all.2 fun i _ => h (e i +ᵥ B)).exists
  refine ⟨t, fun y => ?_⟩
  obtain ⟨i, hi : e i +ᵥ B = y +ᵥ B⟩ := he.mem_nhds (hB.eventually_vadd_eq y)
  filter_upwards [eventually_ge_atTop i] with n hn
  rw [add_vadd, ← hi]
  exact ht n i hn

variable (K) in
def IsSymmetry (D : M → Set E → A) (f : E → E) : Prop :=
  ∃ g : E ≃L[K] E, ⇑g = f ∧ ∀ m B, IsCompactOpen B → (D m (g '' B) = 0 ↔ D m B = 0)

variable {D : M → Set E → A} {f f' : E → E}

theorem isSymmetry_id : IsSymmetry K D fun x => x := ⟨.refl K E, rfl, by simp⟩

theorem IsSymmetry.comp (h : IsSymmetry K D f) (h' : IsSymmetry K D f') :
    IsSymmetry K D fun x => f (f' x) := by
  obtain ⟨g, rfl, h⟩ := h
  obtain ⟨g', rfl, h'⟩ := h'
  refine ⟨g'.trans g, rfl, fun m B hB => ?_⟩
  rw [← h' m B hB, ← h m _ (hB.image g'), image_image]
  rfl

theorem IsSymmetry.inverse (h : IsSymmetry K D f) (h' : ∀ x, f (f' x) = x) :
    IsSymmetry K D f' := by
  obtain ⟨g, rfl, h⟩ := h
  refine ⟨g.symm, funext fun x => g.symm_apply_eq.2 (h' x).symm, fun m B hB => ?_⟩
  rw [← h m _ (hB.image g.symm), g.image_symm_image]

theorem IsSymmetry.pow {c : K} (h : IsSymmetry K D fun x => c • x) (n : ℕ) :
    IsSymmetry K D fun x => c ^ n • x := by
  induction n with
  | zero => simpa using isSymmetry_id
  | succ n ih => simpa only [pow_succ, mul_smul] using ih.comp h

theorem IsSymmetry.inv {c : K} (h : IsSymmetry K D fun x => c • x) (hc : c ≠ 0) :
    IsSymmetry K D fun x => c⁻¹ • x := h.inverse (smul_inv_smul₀ hc)

def Fixes (D : M → Set E → A) (s : Ultrafilter E) (a : E) : Prop :=
  ∀ m B, IsCompactOpen B → (IsEventuallyNonzero (D m) s (a +ᵥ B) ↔ IsEventuallyNonzero (D m) s B)

def Stable (D : M → Set E → A) (P : Submodule K E) (s : Ultrafilter E) : Prop :=
  ∀ a ∈ P, Fixes D s a

theorem fixes_bind {ι : Type*} {l : Ultrafilter ι} {s : ι → Ultrafilter E} {x : ι → E} {a : E}
    (h : ∀ i, Fixes D (s i) (x i)) (hx : Tendsto x l (𝓝 a)) : Fixes D (l.bind s) a := by
  intro m B hB
  rw [live_bind_iff_eventually, live_bind_iff_eventually]
  exact eventually_congr <| (hx.eventually (hB.eventually_vadd_eq a)).mono
    fun i hi => hi ▸ h i m B hB

variable {P Q : Submodule K E}

theorem stable_bind {ι : Type*} (l : Ultrafilter ι) {s : ι → Ultrafilter E}
    (h : ∀ i, Stable D P (s i)) : Stable D P (l.bind s) :=
  fun a ha => fixes_bind (fun i => h i a ha) tendsto_const_nhds

theorem Stable.sup (hP : Stable D P s) (hQ : Stable D Q s) : Stable D (P ⊔ Q) s := by
  intro x hx m B hB
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [add_vadd, hP a ha m _ (hB.vadd b), hQ b hb m B hB]

theorem Stable.exists_move (hs : Stable D P s) (hf : IsSymmetry K D f) (hQ : ∀ x ∈ Q, f x ∈ P)
    (a : E) : ∃ s', Stable D Q s' ∧
      ∀ m B, IsCompactOpen B → (IsEventuallyNonzero (D m) s' B ↔ IsEventuallyNonzero (D m) s (a +ᵥ f '' B)) := by
  obtain ⟨g, rfl, hg⟩ := hf
  have him (x : E) (B : Set E) : g '' (x +ᵥ B) = g x +ᵥ g '' B := image_vadd_distrib g x B
  have key (m B) (hB : IsCompactOpen B) :
      IsEventuallyNonzero (D m) (s.map fun t => g.symm (t + a)) B ↔ IsEventuallyNonzero (D m) s (a +ᵥ g '' B) := by
    rw [IsEventuallyNonzero, Ultrafilter.coe_map, eventually_map]
    refine eventually_congr (.of_forall fun t => not_congr ?_)
    rw [← hg m _ (hB.vadd _), him, g.apply_symm_apply, add_vadd]
  refine ⟨_, fun x hx m B hB => ?_, key⟩
  rw [key m B hB, key m _ (hB.vadd x), him, vadd_comm]
  exact hs _ (hQ x hx) m _ ((hB.image g).vadd a)

theorem Stable.exists_zoom (hs : Stable D P s) {c : K} (hc : IsSymmetry K D fun x => c • x)
    (a : E) : ∃ s', Stable D P s' ∧
      ∀ m B, IsCompactOpen B → (IsEventuallyNonzero (D m) s' B ↔ IsEventuallyNonzero (D m) s (a +ᵥ c • B)) :=
  hs.exists_move hc (fun _ hx => P.smul_mem c hx) a

theorem vadd_smul_closedBall {c : K} (hc : c ≠ 0) (a x : E) (r : ℝ) :
    a +ᵥ c • closedBall x r = closedBall (a + c • x) (‖c‖ * r) := by
  rw [smul_closedBall' hc, vadd_closedBall, vadd_eq_add]

theorem tendsto_inv_norm_pow {δ : K} (hδ : 1 < ‖δ‖) :
    Tendsto (fun n : ℕ => ‖δ ^ n‖⁻¹) atTop (𝓝 0) := by
  simp only [norm_pow]
  exact (tendsto_pow_atTop_atTop_of_one_lt hδ).inv_tendsto_atTop

def FixesStateNonzeroOnUnitBall (D : M → Set E → A) (m : M) (P : Submodule K E) : Prop :=
  ∃ s, Stable D P s ∧ IsEventuallyNonzero (D m) s (closedBall 0 1)

theorem Stable.fixesStateOnUnitBall_of_live [IsUltrametricDist E] [ProperSpace E] (hs : Stable D P s) {m : M}
    (hD : IsAdditive (D m)) {δ : K} (hδ : 1 < ‖δ‖) (hsym : IsSymmetry K D fun x => δ • x)
    (hB : IsCompactOpen B) (h : IsEventuallyNonzero (D m) s B) : FixesStateNonzeroOnUnitBall D m P := by
  obtain ⟨n, hn⟩ := ((tendsto_inv_norm_pow hδ).eventually hB.eventually_closedBall_subset).exists
  have h0 : δ ^ n ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 (one_pos.trans hδ))
  obtain ⟨x, -, hx⟩ := h.exists_closedBall hD hB.1 (inv_pos.2 (norm_pos_iff.2 h0)) hn
  obtain ⟨s', hs', e⟩ := hs.exists_zoom ((hsym.pow n).inv h0) x
  refine ⟨s', hs', (e m _ (isCompactOpen_closedBall 0 one_pos)).2 ?_⟩
  rw [vadd_smul_closedBall (inv_ne_zero h0)]
  simpa using hx

end MainClauses.AnabelianReciprocity.Forms.Theta.States
