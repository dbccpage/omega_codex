import Gln.AnabelianGeometry.TeichmullerForms.Theta.States.Blowup

set_option autoImplicit false

open Filter Metric Set Topology
open scoped Pointwise

namespace MainClauses.AnabelianReciprocity.Forms.Theta.States

variable {K A M : Type*} [NontriviallyNormedField K] [AddCommGroup A] {δ : K} {m : M}

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] {D : M → Set E → A}

theorem isSymmetry_of_preimage [CompleteSpace K] [FiniteDimensional K E] (f : E →ₗ[K] E)
    (hf : Function.Injective f) (h : ∀ m B, IsCompactOpen B → (D m (f ⁻¹' B) = 0 ↔ D m B = 0)) :
    IsSymmetry K D f := by
  let g := (LinearEquiv.ofInjectiveEndo f hf).toContinuousLinearEquiv
  refine ⟨g, rfl, fun m B hB => ?_⟩
  rw [← h m _ (hB.image g), show ⇑g = f from rfl, hf.preimage_image]

theorem FixesStateNonzeroOnUnitBall.exists_image [IsUltrametricDist E] [ProperSpace E] {P : Submodule K E}
    (hP : FixesStateNonzeroOnUnitBall D m P) (hD : IsAdditive (D m)) (hδ : 1 < ‖δ‖)
    (hsym : IsSymmetry K D fun x => δ • x) {f : E → E} (hf : IsSymmetry K D f) :
    ∃ Q : Submodule K E, FixesStateNonzeroOnUnitBall D m Q ∧ ∀ x ∈ P, f x ∈ Q := by
  obtain ⟨s, hs, hl⟩ := hP
  obtain ⟨g, rfl, -⟩ := id hf
  obtain ⟨t, ht, e⟩ := hs.exists_move (Q := P.comap g.symm.toLinearEquiv.toLinearMap)
    (hf.inverse g.apply_symm_apply) (fun _ h => h) 0
  have hB := (isCompactOpen_closedBall (0 : E) one_pos).image g
  refine ⟨_, ht.fixesStateOnUnitBall_of_live hD hδ hsym hB ((e m _ hB).2 ?_), fun x hx => by simpa using hx⟩
  rwa [zero_vadd, g.symm_image_image]

def dead {k : Type*} [Semiring k] [Module k A] [AddCommMonoid M] [Module k M]
    (D : M →ₗ[k] Set E → A) (s : Ultrafilter E) : Submodule k M where
  carrier := {m | ∀ B, IsCompactOpen B → ¬ IsEventuallyNonzero (D m) s B}
  zero_mem' B _ := by simp [not_live_iff_eventually_eq_zero]
  add_mem' h h' B hB := not_live_iff_eventually_eq_zero.2 <| by
    filter_upwards [not_live_iff_eventually_eq_zero.1 (h B hB), not_live_iff_eventually_eq_zero.1 (h' B hB)] with t h h'
    simp [h, h']
  smul_mem' c m h B hB := not_live_iff_eventually_eq_zero.2 <| (not_live_iff_eventually_eq_zero.1 (h B hB)).mono fun t h => by simp [h]

end General

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace K V]

def scaleCopy (δ : K) (i : ι) : (ι → V) →ₗ[K] ι → V :=
  .pi fun l => (if l = i then δ else 1) • .proj l

def mixCopies (δ : K) (i j : ι) : (ι → V) →ₗ[K] ι → V :=
  .pi fun l => .proj l + (if l = i ∨ l = j then (δ - 1) / 2 else 0) • (.proj i + .proj j)

omit [Fintype ι] in
theorem scaleCopy_apply (δ : K) (i l : ι) (x : ι → V) :
    scaleCopy δ i x l = (if l = i then δ else 1) • x l := rfl

omit [Fintype ι] in
theorem mixCopies_apply (δ : K) (i j l : ι) (x : ι → V) :
    mixCopies δ i j x l = x l + (if l = i ∨ l = j then (δ - 1) / 2 else 0) • (x i + x j) := rfl

omit [Fintype ι] in
theorem leftInverse_scaleCopy (h : δ ≠ 0) (i : ι) :
    Function.LeftInverse (scaleCopy (V := V) δ⁻¹ i) (scaleCopy δ i) := fun x => funext fun l => by
  simp only [scaleCopy_apply]
  split_ifs <;> simp [h]

omit [Fintype ι] in
theorem leftInverse_mixCopies [CharZero K] (h : δ ≠ 0) (i j : ι) :
    Function.LeftInverse (mixCopies (V := V) δ⁻¹ i j) (mixCopies δ i j) :=
  fun x => funext fun l => by
  simp only [mixCopies_apply, true_or, or_true, ite_true]
  split_ifs
  · match_scalars <;> field_simp <;> ring
  · simp

variable {D : M → Set (ι → V) → A}

theorem isSymmetry_pow_smul (h : ∀ i, IsSymmetry K D (scaleCopy δ i)) (e : ι → ℕ) :
    IsSymmetry K D fun x i => δ ^ e i • x i := by
  let S : AddSubmonoid (ι → ℕ) :=
    { carrier := {e | IsSymmetry K D fun x i => δ ^ e i • x i}
      zero_mem' := by simpa using isSymmetry_id
      add_mem' := fun h h' => by simpa [pow_add, mul_smul] using IsSymmetry.comp h h' }
  change e ∈ S
  rw [pi_eq_sum_univ e]
  refine S.sum_mem fun i _ => S.nsmul_mem ?_ _
  change IsSymmetry K D _
  convert h i using 1
  ext x l
  simp [scaleCopy_apply, eq_comm]

theorem isSymmetry_smul (h : ∀ i, IsSymmetry K D (scaleCopy δ i)) :
    IsSymmetry K D fun x => δ • x := by
  simpa [Pi.smul_def] using isSymmetry_pow_smul h 1

theorem isSymmetry_scaleCopy_inv (h0 : δ ≠ 0) (h : ∀ i, IsSymmetry K D (scaleCopy δ i)) (i : ι) :
    IsSymmetry K D (scaleCopy δ⁻¹ i) :=
  (h i).inverse fun x => by simpa using leftInverse_scaleCopy (inv_ne_zero h0) i x

variable [IsUltrametricDist V] [ProperSpace V]

theorem FixesStateNonzeroOnUnitBall.map_proj {P : Submodule K (ι → V)} (hP : FixesStateNonzeroOnUnitBall D m P)
    (hD : IsAdditive (D m)) (hδ : 1 < ‖δ‖) (h : ∀ i, IsSymmetry K D (scaleCopy δ i)) (o : ι) :
    FixesStateNonzeroOnUnitBall D m ((P.map (.proj o)).map (.single K (fun _ => V) o)) := by
  choose Q hQ hPQ using fun n : ℕ => hP.exists_image hD hδ (isSymmetry_smul h)
    (isSymmetry_pow_smul (isSymmetry_scaleCopy_inv (norm_pos_iff.1 (one_pos.trans hδ)) h)
      fun i => if i = o then 0 else n)
  choose s hs hl using hQ
  obtain ⟨l, hle⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  refine ⟨l.bind s, ?_, live_bind_iff_eventually.2 (.of_forall hl)⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine fixes_bind (fun n => hs n _ (hPQ n x hx)) (.mono_left (tendsto_pi_nhds.2 fun i => ?_) hle)
  obtain rfl | hi := eq_or_ne i o
  · simp
  · simpa [hi] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := δ⁻¹)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hδ)).smul_const (x i)

variable [FiniteDimensional K V]

theorem exists_maximal_le_hyperplane (hD : ∀ m, IsAdditive (D m)) (hδ : 1 < ‖δ‖)
    (exists_pow_mul_mem₂ : ∀ i, IsSymmetry K D (scaleCopy δ i)) {o : ι}
    (hmix : ∀ i ≠ o, ∃ (f : (ι → V) → ι → V) (a b : K), IsSymmetry K D f ∧ a ≠ 0 ∧ b ≠ 0 ∧
      ∀ x, f x o = a • x o + b • x i)
    (hN : ∀ m s, ∃ v : V, ¬ IsEventuallyNonzero (D m) s (closedBall (Pi.single o v) 1))
    (h0 : ∃ m B, IsCompactOpen B ∧ D m B ≠ 0) :
    ∃ (u : V →ₗ[K] K) (P : Submodule K (ι → V)), u ≠ 0 ∧
      Maximal (fun P => ∃ m, FixesStateNonzeroOnUnitBall D m P) P ∧ ∀ x ∈ P, ∀ i, u (x i) = 0 := by
  have hsym := isSymmetry_smul exists_pow_mul_mem₂
  obtain ⟨m₀, B, hB, h0⟩ := h0
  have hbot : Stable D (⊥ : Submodule K (ι → V)) (pure 0) := fun a ha m B _ => by
    rw [(Submodule.mem_bot K).1 ha, zero_vadd]
  obtain ⟨P₀, ⟨m₁, hP₀⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun P : Submodule K (ι → V) => ∃ m, FixesStateNonzeroOnUnitBall D m P) (Submodule.map (.proj o))
    ⟨⊥, m₀, hbot.fixesStateOnUnitBall_of_live (hD m₀) hδ hsym hB (by simpa [IsEventuallyNonzero] using h0)⟩
  obtain ⟨P, hle, hP⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun P : Submodule K (ι → V) => ∃ m, FixesStateNonzeroOnUnitBall D m P) _
    ⟨m₁, hP₀.map_proj (hD m₁) hδ exists_pow_mul_mem₂ o⟩
  generalize P₀.map (.proj o) = W at hmax hle
  have hW (v) (hv : v ∈ W) : Pi.single o v ∈ P := hle ⟨v, hv, rfl⟩
  obtain ⟨m, hm⟩ := hP.1
  have htop : W ≠ ⊤ := by
    rintro rfl
    obtain ⟨s, hs, hl⟩ := hm
    obtain ⟨v, hv⟩ := hN m s
    exact hv (by simpa using (hs _ (hW v trivial) m _ (isCompactOpen_closedBall 0 one_pos)).2 hl)
  obtain ⟨u, hu, hker⟩ := W.exists_le_ker_of_lt_top htop.lt_top
  refine ⟨u, P, hu, hP, fun x hx i => hker ?_⟩
  have ho : x o ∈ W := hmax hP.1 (fun v hv => ⟨_, hW v hv, by simp⟩) ⟨x, hx, rfl⟩
  obtain rfl | hi := eq_or_ne i o
  · exact ho
  obtain ⟨f, a, b, hf, ha, hb, e⟩ := hmix i hi
  obtain ⟨Q, hQ, hPQ⟩ := hm.exists_image (hD m) hδ hsym hf
  have : f x o ∈ W := hmax ⟨m, hQ⟩
    (fun v hv => ⟨_, hPQ _ (hW _ (W.smul_mem a⁻¹ hv)), by simp [e, hi, ha]⟩) ⟨_, hPQ x hx, rfl⟩
  rwa [e, W.add_mem_iff_right (W.smul_mem a ho), W.smul_mem_iff hb] at this

theorem exists_hyperplane [ProperSpace K] [IsUltrametricDist K] [CharZero K] {k : Type*}
    [Semiring k] [Module k A] [AddCommMonoid M] [Module k M] (D : M →ₗ[k] Set (ι → V) → A)
    (hD : ∀ m, IsAdditive (D m)) (hδ0 : δ ≠ 0) (hδ : ‖δ‖ ≠ 1) {o : ι}
    (exists_pow_mul_mem₂ : ∀ i, IsSymmetry K D (scaleCopy δ i))
    (hmix : ∀ i ≠ o, IsSymmetry K D (mixCopies δ o i))
    (hZ : ∀ Q : Submodule K (ι → V), ZeroOneLawOn D Q)
    (hN : ∀ m s, ∃ v : V, ¬ IsEventuallyNonzero (D m) s (closedBall (Pi.single o v) 1))
    (h0 : ∃ m B, IsCompactOpen B ∧ D m B ≠ 0) :
    ∃ (u : V →ₗ[K] K) (M₀ : Submodule k M), u ≠ 0 ∧ M₀ ≠ ⊤ ∧ ∀ m ∉ M₀, ∀ ε > 0, ∃ y : ι → V,
      D m (closedBall y 1) ≠ 0 ∧
        D m (closedBall y 1) = D m (y +ᵥ univ.pi fun _ : ι => {t : V | ‖t‖ ≤ 1 ∧ ‖u t‖ ≤ ε}) := by
  obtain ⟨c, hc, exists_pow_mul_mem₂⟩ : ∃ c : K, 1 < ‖c‖ ∧ ∀ i, IsSymmetry K D (scaleCopy c i) := by
    obtain h | h := hδ.lt_or_gt
    · exact ⟨δ⁻¹, by rwa [norm_inv, one_lt_inv₀ (norm_pos_iff.2 hδ0)],
        isSymmetry_scaleCopy_inv hδ0 exists_pow_mul_mem₂⟩
    · exact ⟨δ, h, exists_pow_mul_mem₂⟩
  have ha : (δ + 1) / 2 ≠ 0 :=
    div_ne_zero (fun h => hδ (by simp [eq_neg_of_add_eq_zero_left h])) two_ne_zero
  have hb : (δ - 1) / 2 ≠ 0 := div_ne_zero (fun h => hδ (by simp [sub_eq_zero.1 h])) two_ne_zero
  obtain ⟨u, P, hu, ⟨⟨m₀, s₀, hs₀, hl₀⟩, hmax⟩, hPu⟩ := exists_maximal_le_hyperplane hD hc exists_pow_mul_mem₂
    (o := o) (fun i hi => ⟨_, _, _, hmix i hi, ha, hb, fun x => by
      rw [mixCopies_apply, ite_eq_left (.inl rfl)]; module⟩) hN h0
  have hT := isCompactOpen_closedBall (0 : ι → V) one_pos
  refine ⟨u, dead D s₀, hu, fun h => Submodule.eq_top_iff'.1 h m₀ _ hT hl₀, fun m hm ε hε => ?_⟩
  have hsym := isSymmetry_smul exists_pow_mul_mem₂
  have hP : FixesStateNonzeroOnUnitBall D m P :=
    by_contra fun h => hm fun B hB hl => h (hs₀.fixesStateOnUnitBall_of_live (hD m) hc hsym hB hl)
  obtain ⟨s, hs⟩ := exists_carries_of_maximal (hD m) hc hsym hZ ⟨hP, fun Q hQ => hmax ⟨m, hQ⟩⟩
  let N : Set (ι → V) := ⋂ i, (fun x => u (x i)) ⁻¹' closedBall 0 ε
  have hN : IsClopen N := isClopen_iInter_of_finite fun i =>
    (IsUltrametricDist.isClopen_closedBall 0 hε.ne').preimage
      (u.continuous_of_finiteDimensional.comp (continuous_apply i))
  have hin : IsCompactOpen (closedBall 0 1 ∩ N) := ⟨hT.1.inter_right hN.1, hT.2.inter hN.2⟩
  have hout : IsCompactOpen (closedBall 0 1 \ N) := ⟨hT.1.diff hN.2, hT.2.sdiff hN.1⟩
  have hdead : ¬ IsEventuallyNonzero (D m) s (closedBall 0 1 \ N) := fun h => by
    obtain ⟨x, hx, -, h⟩ := hs.meets _ (subset_univ _) hout h
    exact h (by simp [N, hPu x hx, hε.le])
  obtain ⟨y, hy, hy0⟩ := (hs.eventuallyNonzeroClosedBall.and (not_live_iff_eventually_eq_zero.1 hdead)).exists
  have e := hD m _ _ (hout.vadd y) (hin.vadd y) (disjoint_vadd_set.2 disjoint_sdiff_inter)
  rw [← vadd_set_union, diff_union_inter, hy0, zero_add, vadd_closedBall_zero] at e
  refine ⟨y, by simpa using hy, e.trans (congrArg (fun B => D m (y +ᵥ B)) ?_)⟩
  ext x
  simp [N, pi_norm_le_iff_of_nonneg, forall_and]

end MainClauses.AnabelianReciprocity.Forms.Theta.States
