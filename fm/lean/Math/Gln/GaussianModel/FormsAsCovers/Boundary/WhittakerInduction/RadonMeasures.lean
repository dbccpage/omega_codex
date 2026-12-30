import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.DistributionValuedMeasure
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Convex.Cone.Extension

noncomputable section
namespace FormsAsCovers.Boundary
open Filter Topology Set MeasureTheory

namespace Values
variable {E : Type*} [Values E] {x y : E} {r : ℝ}

theorem abs_smul_le (r : ℝ) (x : E) : |r • x| ≤ |r| • |x| := by
  have (r : ℝ) : r • x ≤ |r| • |x| := by
    obtain e | e := abs_choice r
    · simpa [e] using smul_le_smul_of_nonneg_left (le_abs_self x) (abs_nonneg r)
    · simpa [e] using smul_le_smul_of_nonneg_left (neg_le_abs x) (abs_nonneg r)
  exact abs_le'.2 ⟨this r, by simpa using this (-r)⟩

theorem eq_zero (h : ∀ ε : ℝ, 0 < ε → |x| ≤ ε • y) : x = 0 :=
  have ⟨a, b⟩ := abs_le'.1 (archimedean h); a.antisymm (neg_nonpos.1 b)

theorem eq_zero_of_dual {I : Type} [Countable I] [Nonempty I] (C : I → E)
    (h : ∀ f : E →ₗ[ℝ] ℝ, (∀ i, ∃ r, ∀ y, |y| ≤ C i → |f y| ≤ r) → f x = 0) : x = 0 := by
  obtain ⟨e, onto⟩ := exists_surjective_nat (Option I)
  obtain ⟨U, u⟩ := exists_unit fun k => (e k).elim x C
  have u := onto.forall (p := fun o => ∃ r : ℝ, |o.elim x C| ≤ r • |U|) |>.2 u
  let B (y : E) := {r : ℝ | 0 ≤ r ∧ |y| ≤ r • |U|}
  have add {y z r s} (a : r ∈ B y) (b : s ∈ B z) : r + s ∈ B (y + z) := ⟨add_nonneg a.1 b.1, by grw [abs_add_le, a.2, b.2, add_smul]⟩
  have smul {y r} (c : ℝ) (a : r ∈ B y) : |c| * r ∈ B (c • y) := ⟨mul_nonneg (abs_nonneg c) a.1, by grw [abs_smul_le, a.2, mul_smul]⟩
  have mem {y : E} {r : ℝ} (a : |y| ≤ r • |U|) : |r| ∈ B y := ⟨abs_nonneg r, a.trans (smul_le_smul_of_nonneg_right (le_abs_self r) (abs_nonneg U))⟩
  have zero : 0 ∈ B 0 := by simp [B]
  let F : Submodule ℝ E :=
    { carrier := {y | (B y).Nonempty}, add_mem' a b := ⟨_, add a.some_mem b.some_mem⟩, zero_mem' := ⟨0, zero⟩, smul_mem' c _ a := ⟨_, smul c a.some_mem⟩ }
  have le {y r} (a : r ∈ B y) : sInf (B y) ≤ r := csInf_le ⟨0, fun _ a => a.1⟩ a
  have pos (y) : 0 ≤ sInf (B y) := Real.sInf_nonneg fun _ a => a.1
  let N : Seminorm ℝ F := .ofSMulLE (fun y => sInf (B y)) ((le zero).antisymm (pos _))
    (fun y z => sub_le_iff_le_add.1 <| le_csInf y.2 fun _ a => sub_le_comm.1 <| le_csInf z.2 fun _ b => sub_le_iff_le_add'.2 (le (add a b)))
    fun c y => by
      rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (norm_nonneg c)]
      exact le_csInf (Set.Nonempty.image _ y.2) (forall_mem_image.2 fun _ a => le (smul c a))
  let z : F := ⟨x, _, mem (u none).choose_spec⟩
  by_contra n
  have nz : z ≠ 0 := mt (congrArg Subtype.val) n
  obtain ⟨g, eq, b⟩ := exists_extension_of_le_sublinear (.mkSpanSingleton z (N z) nz) N (fun c p y => by simp [map_smul_eq_mul, abs_of_pos p])
    (map_add_le_add N) fun ⟨y, m⟩ => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
      rw [LinearPMap.mkSpanSingleton'_apply, map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (pos x)
  obtain ⟨f, rfl⟩ := g.exists_extend
  have e : N z = 0 := ((eq ⟨z, Submodule.mem_span_singleton_self z⟩).trans (LinearPMap.mkSpanSingleton_apply ℝ ℝ nz _)).symm.trans <| h f fun i =>
    have ⟨r, a⟩ := u (some i)
    have (y) (l : |y| ≤ C i) : f y ≤ |r| := have m := mem (l.trans ((le_abs_self _).trans a)); (b ⟨y, _, m⟩).trans (le m)
    ⟨|r|, fun y l => abs_le'.2 ⟨this y l, by simpa using this (-y) (by simpa)⟩⟩
  refine n (eq_zero (y := |U|) fun ε p => ?_)
  obtain ⟨r, a, l⟩ := exists_lt_of_csInf_lt z.2 (e.trans_lt p)
  exact a.2.trans (smul_le_smul_of_nonneg_right l.le (abs_nonneg U))

end Values

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V] {K K' Ω : Set Y} {w w' : Y → V}

namespace IsWeight

theorem eq_zero (h : IsWeight K w) {y} (m : y ∉ K) : w y = 0 := not_not.1 (mt h.mem m)

theorem mono (h : IsWeight K w) (l : K ⊆ K') : IsWeight K' w := ⟨h.1, (l <| h.mem ·)⟩

theorem of_zero (c : Continuous w) (h : ∀ y ∉ K, w y = 0) : IsWeight K w := ⟨c, not_imp_comm.1 (h _)⟩

theorem sub (h : IsWeight K w) (k : IsWeight K w') : IsWeight K (w - w') := of_zero (h.1.sub k.1) fun _ m => by simp [h.eq_zero m, k.eq_zero m]

theorem sum {I : Type} [Fintype I] {w : I → Y → V} (h : ∀ i, IsWeight K (w i)) : IsWeight K (∑ i, w i) :=
  of_zero (Finset.sum_fn _ w ▸ continuous_finsetSum _ fun i _ => (h i).1) fun _ m => by simp [(h _).eq_zero m]

theorem smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 V] {f : Y → 𝕜} (h : IsWeight K w) (c : Continuous f) : IsWeight K fun y => f y • w y :=
  ⟨c.smul h.1, (h.mem <| right_ne_zero_of_smul ·)⟩

theorem re {w : Y → ℂ} (h : IsWeight K w) : IsWeight K fun y => (w y).re := of_zero (Complex.continuous_re.comp h.1) fun _ m => by simp [h.eq_zero m]

theorem exists_bound (h : IsWeight K w) (c : IsCompact K) : ∃ B > 0, ∀ y, ‖w y‖ ≤ B := by
  obtain ⟨B, p, b⟩ := (c.image h.1).isBounded.exists_pos_norm_le
  exact ⟨B, p, fun y => (em (y ∈ K)).elim (b _ <| mem_image_of_mem _ ·) fun m => by simpa [h.eq_zero m] using p.le⟩

theorem abs_le {E : Type*} [Values E] {L : (Y → ℝ) →ₗ[ℝ] E} {C : E} {w : Y → ℝ} {B : ℝ} (h : IsWeight K w)
    (b : ∀ w, IsWeight K w → (∀ y, |w y| ≤ 1) → |L w| ≤ C) (p : 0 ≤ B) (le : ∀ y, |w y| ≤ B) : |L w| ≤ B • C := by
  obtain rfl | p := p.eq_or_lt
  · simp [show w = 0 from funext fun y => abs_nonpos_iff.1 (le y)]
  grw [← smul_inv_smul₀ p.ne' w, map_smul, Values.abs_smul_le, b (B⁻¹ • w) (h.smul (f := fun _ => B⁻¹) continuous_const), abs_of_pos p]
  exact fun y => by simpa [abs_of_pos p, inv_mul_le_one₀ p] using le y

end IsWeight

theorem eventually_near [NormedSpace ℝ V] {S : Set X} {F : X → Y → V} (f : Continuous F.uncurry) (c : IsCompact K) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ π in parts S, ∀ x ∈ S, ∀ y ∈ K, ‖∑ i, π.ω i x • F (π.pt i) y - F x y‖ ≤ ε := by
  filter_upwards [eventually_fine (Q := fun a x => ∀ y ∈ K, ‖F a y - F x y‖ ≤ ε) fun a _ => c.eventually_forall_of_forall_eventually fun y _ =>
    (((f.comp (continuous_const.prodMk continuous_snd)).sub f).norm.tendsto' (a, y) 0 (by simp)).eventually (ge_mem_nhds p)] with π h x m y k
  rw [← one_smul ℝ (F x y), ← π.sum m, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  simp only [← smul_sub, norm_smul, Real.norm_of_nonneg (π.nonneg _ _)]
  exact π.mean_le m fun i z => h i x z y k

def IsRadon (Ω : Set Y) (L : (Y → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ K ⊆ Ω, IsCompact K → ∃ C, ∀ w, IsWeight K w → (∀ y, |w y| ≤ 1) → |L w| ≤ C

theorem exists_exhaustion [LocallyCompactSpace Y] [SecondCountableTopology Y] (o : IsOpen Ω) :
    ∃ A : ℕ → Set Y, (∀ i, A i ⊆ Ω ∧ IsCompact (A i)) ∧ ∀ K ⊆ Ω, IsCompact K → ∃ i, K ⊆ A i := by
  have := o.locallyCompactSpace
  let A := CompactExhaustion.choice Ω
  refine ⟨fun i => Subtype.val '' A i, fun i => ⟨by simp, (A.isCompact i).image continuous_subtype_val⟩, fun K s c => ?_⟩
  exact (A.exists_superset_of_isCompact (IsInducing.subtypeVal.isCompact_preimage' c (by simpa))).imp fun _ l y m => ⟨⟨y, s m⟩, l m, rfl⟩

namespace IsRadon
variable {L : (Y → ℝ) →ₗ[ℝ] ℝ} (h : IsRadon Ω L)
include h

theorem exists_dual (s : K ⊆ Ω) [CompactSpace K] : ∃ L' : C(K, ℝ) →L[ℝ] ℝ, ∀ w (f : C(K, ℝ)), IsWeight K w → (∀ y, f y = w y) → L' f = L w := by
  obtain ⟨C, b⟩ := h K s (isCompact_iff_compactSpace.2 ‹_›)
  let W : Submodule ℝ (Y → ℝ) := ⟨⟨⟨{w | IsWeight K w}, fun a b => .of_zero (a.1.add b.1) fun _ m => by simp [a.eq_zero m, b.eq_zero m]⟩,
    .of_zero continuous_const (by simp)⟩, fun c _ a => IsWeight.smul (f := fun _ => c) a continuous_const⟩
  let e : W →ₗ[ℝ] C(K, ℝ) := ⟨⟨fun w => ⟨fun y => w.1 y, w.2.1.comp continuous_subtype_val⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨L', eq, -⟩ := exists_extension_norm_eq _ ((L ∘ₗ W.subtype).compLeftInverse e)
  refine ⟨L', fun w f a k => ?_⟩
  have k : e ⟨w, a⟩ = f := (ContinuousMap.ext k).symm
  refine (eq ⟨f, _, k⟩).trans (LinearMap.compLeftInverse_apply_of_bdd _ _ ⟨C, fun w => ?_⟩ _ _ k)
  refine (w.2.abs_le b (norm_nonneg (e w)) fun y => ?_).trans_eq (mul_comm ..)
  by_cases m : y ∈ K
  exacts [(e w).norm_coe_le_norm ⟨y, m⟩, by simp [w.2.eq_zero m]]

variable {J : X → Y → ℝ} (j : Continuous J.uncurry) (k : ∀ R, IsCompact R → ∃ K ⊆ Ω, IsCompact K ∧ ∀ x ∈ R, ∀ y, J x y ≠ 0 → y ∈ K)
include j k

theorem continuous [LocallyCompactSpace X] : Continuous fun x => L (J x) := continuous_iff_continuousAt.2 fun a => by
  obtain ⟨R, r, m⟩ := exists_compact_mem_nhds a
  obtain ⟨K, s, c, z⟩ := k R r
  have := isCompact_iff_compactSpace.1 c
  obtain ⟨L', e⟩ := h.exists_dual s
  let F : C(X × K, ℝ) := ⟨fun p => J p.1 p.2, j.comp (continuous_id.prodMap continuous_subtype_val)⟩
  exact (L'.continuous.comp F.curry.continuous).continuousAt.congr (mem_of_superset m fun x m => e _ _ ⟨j.uncurry_left x, z x m _⟩ fun _ => rfl)

theorem integral [MeasureSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)] {f : X → ℝ} (cf : Continuous f)
    (r : HasCompactSupport f) (ci : Continuous fun y => ∫ x, J x y * f x) : L (fun y => ∫ x, J x y * f x) = ∫ x, L (J x) * f x := by
  obtain ⟨K, s, c, z⟩ := k _ r
  have := isCompact_iff_compactSpace.1 c
  obtain ⟨L', e⟩ := h.exists_dual s
  let F : C(X × K, ℝ) := ⟨fun p => J p.1 p.2, j.comp (continuous_id.prodMap continuous_subtype_val)⟩
  have i : Integrable fun x => f x • F.curry x := (cf.smul F.curry.continuous).integrable_of_hasCompactSupport r.smul_right
  have w (x) : IsWeight K (f x • J x) := ⟨(j.uncurry_left x).const_smul _, fun n => z x (subset_tsupport _ (left_ne_zero_of_mul n)) _ (right_ne_zero_of_mul n)⟩
  rw [← e _ (∫ x, f x • F.curry x) (.of_zero ci fun y m => integral_eq_zero_of_ae (.of_forall fun x => (mul_comm ..).trans ((w x).eq_zero m)))
    fun y => (ContinuousMap.integral_apply i y).trans (integral_congr_ae (.of_forall fun _ => mul_comm _ _)), ← L'.integral_comp_comm i]
  congr with x
  rw [e _ _ (w x) fun _ => rfl, map_smul, smul_eq_mul, mul_comm]

end IsRadon
end FormsAsCovers.Boundary
