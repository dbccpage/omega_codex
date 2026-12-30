import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.InvariantHessians
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Filter Topology Submodule
open Newton hiding mul
open scoped ContDiff

variable {n m : ℕ} {x : Point n} {w : Point n → ExteriorFockSpace (Idx n)}

variable (n) in
def leafForms : Submodule ℂ (Point n → ExteriorFockSpace (Idx n)) where
  carrier := {w | IsLeafForm w}
  zero_mem' := by constructor <;> simp
  add_mem' a b := ⟨fun c d e p q x s => by simp only [Pi.add_apply, mul_add, a.1 c d e p q, b.1 c d e p q],
    fun x => by simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, a.2, b.2, add_zero],
    fun x => by simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, a.3, b.3, add_zero]⟩
  smul_mem' t _ a := ⟨fun c d e p q x s => by simp only [Pi.smul_apply, mul_smul_comm, a.1 c d e p q],
    fun x => by simp only [Pi.smul_apply, map_smul, smul_comm _ t, ← Finset.smul_sum, a.2, smul_zero],
    fun x => by simp only [Pi.smul_apply, map_smul, smul_comm _ t, ← Finset.smul_sum, a.3, smul_zero]⟩

theorem eq_zero_of_rescale (l : w ∈ leafForms n) {c d} (e : ‖c * d‖ = 1) (z : w (rescale c d x) = 0) : w x = 0 :=
  let ⟨ε, p, q⟩ := exists_root e; funext fun s => by simp [← l.1 c d ε p q x s, z]

def products : ℕ → Submodule ℂ (ExteriorFockSpace (Idx n))
  | 0 => ℂ ∙ exteriorUnit
  | k + 1 => ⨆ a, (products k).map (wedge a).toLinearMap

theorem wedge_mem {k} {v : ExteriorFockSpace (Idx n)} (h : v ∈ products k) (a) : wedge a v ∈ products (k + 1) := mem_iSup_of_mem a ⟨v, h, rfl⟩

theorem single_empty : (Pi.single ∅ 1 : ExteriorFockSpace (Idx n)) = exteriorUnit := by ext; simp [exteriorUnit, Pi.single_apply]

theorem single_insert {a : Idx n} {s : Finset _} (m : a ∉ s) : Pi.single (insert a s) 1 = sortSign a (insert a s) • wedge a (Pi.single s 1) := by
  ext t
  simp only [Pi.smul_apply, ExteriorFockSpace.wedge_apply, Pi.single_apply]
  by_cases e : t = insert a s
  · simp [e, m, ExteriorFockSpace.sortSign_sq]
  · split_ifs with p q <;> first | simp; done | exact (e (q ▸ (Finset.insert_erase p).symm)).elim

theorem mem_products {k} {v : ExteriorFockSpace (Idx n)} (h : HasDegree k v) : v ∈ products k := by
  have r (s : Finset (Idx n)) : Pi.single s 1 ∈ products s.card := by
    induction s using Finset.induction_on with
    | empty => exact single_empty ▸ mem_span_singleton_self _
    | insert a s m ih => rw [Finset.card_insert_of_notMem m, single_insert m]; exact smul_mem _ _ (wedge_mem ih a)
  rw [← (Pi.basisFun ℂ _).sum_repr v]
  refine sum_mem fun s _ => ?_
  by_cases e : s.card = k
  · exact smul_mem _ _ (by simpa [e] using r s)
  · simp [h s e]

theorem hessProd_mem (k : Fin m → Fn n) (x) : hessProd k x ∈ products (2 * m) := by
  induction m with
  | zero => exact mem_span_singleton_self _
  | succ m ih => rw [hessProd_succ]; exact sum_mem fun a _ => sum_mem fun b _ => smul_mem _ _ (wedge_mem (wedge_mem (ih _) b) a)

def onChart (i : Fin n) : ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n) := wedge (idx false (.inl i)) ∘L wedge (idx true (.inl i))

theorem onChart_wedge (i : Fin n) (a v) : onChart i (wedge a v) = wedge a (onChart i v) := by
  simp only [onChart, ContinuousLinearMap.comp_apply]
  rw [ExteriorFockSpace.wedge_wedge _ a, map_neg, ExteriorFockSpace.wedge_wedge _ a, neg_neg]

theorem wedge_onChart (i : Fin n) (e v) : wedge (idx e (.inl i)) (onChart i v) = 0 := by
  have t (a : Idx n) (v) : wedge a (wedge a v) = 0 := by simpa [by₁] using by₁_twice (Pi.single a 1) v
  cases e
  · exact t ..
  · rw [← onChart_wedge]; simp [onChart, t]

def centre (x : Point n) : Fn n →ₗ[ℝ] Fn n := .id - (LinearMap.proj x ∘ₗ (Fn n).val.toLinearMap).smulRight 1

theorem centre_apply (h : Fn n) (y) : (centre x h).1 y = h.1 y - h.1 x := by simp [centre]

theorem hessL_sq (h : Fn n) : hessianLinearMap x ((2⁻¹ : ℝ) • (centre x h * centre x h)) = cross (derivLinearMap x false h) (derivLinearMap x true h) := by
  have e : cx (centre x h) = fun y => cx h y + -cx h x := funext fun y => by simp [cx, centre_apply, sub_eq_add_neg]
  have d (s) : (der s · (cx (centre x h)) x) = derivLinearMap x s h := by
    simp only [e, der_add (smooth h) contDiff_const, der_const, add_zero]; rfl
  rw [(hessianLinearMap x).map_smul]
  show _ • hessianMatrix (cx (centre x h * centre x h)) x = _
  rw [complexify_mul₃, hessianMatrix_mul (smooth _) (smooth _), d, d, show cx (centre x h) x = 0 by simp [e], zero_smul]
  ext; simp; ring

variable {i j : Fin n} (hi : x.2.1 i ≠ 0) (hj : x.2.2 j ≠ 0)
include hi hj

theorem cross_mem {a b} (p : a ∈ horizontal x) (q : b ∈ horizontal x) : cross a b ∈ span ℂ (.range (hessianLinearMap x)) := by
  have r (c : ℂ) : cross (a + c • quat b) (quat (a + c • quat b)) ∈ span ℂ (.range (hessianLinearMap x)) :=
    let ⟨f, e⟩ := exists_square hi hj (add_mem p (smul_mem _ c (quat_mem q))); subset_span ⟨_, (hessL_sq f).trans e⟩
  convert add_mem (smul_mem _ (4⁻¹ : ℂ) (sub_mem (r (-1)) (r 1))) (smul_mem _ (.I / 4 : ℂ) (sub_mem (r (-.I)) (r .I))) using 1
  simp only [map_add, quat.map_smulₛₗ, map_smul, quat_quat, map_neg, LinearMap.add_apply, LinearMap.smul_apply]
  match_scalars <;> apply Complex.ext <;> norm_num

theorem products_le : products (2 * m) ≤ (span ℂ (.range fun k : Fin m → Fn n => onChart i (hessProd k x))).comap (onChart i).toLinearMap := by
  have r (a : Idx n) : ∃ v ∈ horizontal x, ∀ u, by₁ v (onChart i u) = onChart i (wedge a u) := by
    obtain ⟨e, a, rfl⟩ : ∃ e b, a = idx e b := by rcases a with a | a; exacts [⟨false, a, rfl⟩, ⟨true, a, rfl⟩]
    refine ⟨Pi.single (idx e a) 1 - Pi.single (idx e (.inl i)) (tw e (euler x a / x.2.1 i)), mem_horizontal.2 fun e' => ?_,
      by simp [by₁, wedge_onChart, onChart_wedge]⟩
    by_cases h : e' = e <;> simp [-Fintype.sum_sum_type, mul_sub, Pi.single_apply, h, show euler x (.inl i) = x.2.1 i from rfl, mul_div_cancel₀, hi]
  induction m with
  | zero => exact (span_singleton_le_iff_mem ..).2 (subset_span ⟨0, rfl⟩)
  | succ m ih =>
    refine iSup_le fun a => map_le_iff_le_comap.2 (iSup_le fun b => map_le_iff_le_comap.2 fun u h => ?_)
    obtain ⟨⟨v, p, e⟩, v', q, e'⟩ := And.intro (r a) (r b)
    show onChart i (wedge a (wedge b u)) ∈ span ℂ _
    have c (u) : by₁ v (by₁ v' u) = by₂ (cross v v') u := by
      rw [by₁_apply]; simp only [by₁_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, sum_wedge_wedge]; rfl
    let B := LinearMap.mk₂ ℂ (by₂ (κ := Idx n)) (by simp only [by₂, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib, implies_true])
      (by simp only [by₂, Pi.smul_apply, mul_smul_comm, smul_assoc, Finset.smul_sum, implies_true])
      (by simp only [by₂, map_add, smul_add, Finset.sum_add_distrib, implies_true]) fun c _ _ => by simp only [by₂, map_smul, Finset.smul_sum, smul_comm c]
    have := apply_mem_map₂ B (cross_mem hi hj p q) (mem_comap.1 (ih h))
    rw [map₂_span_span] at this
    rw [← e, ← e', c]
    refine span_mono ?_ this
    rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact ⟨Fin.cons f k, by simp only [hessProd_succ, by₂, map_sum, map_smul, onChart_wedge]; rfl⟩

theorem exists_slice : ∃ ν : Point n → Point n, Tendsto ν (𝓝 x) (𝓝 x) ∧ (∀ᶠ y in 𝓝 x, ∃ c d, ‖c * d‖ = 1 ∧ rescale c d y = ν y) ∧
    ∀ N ∈ 𝓝 x, ∀ φ : Point n → ℝ, (∀ y ∈ N, ContDiffAt ℝ ∞ φ y) →
      ∃ h : Fn n, h.1 =ᶠ[𝓝 x] φ ∘ ν ∧ ∀ y, h.1 y ≠ 0 → ∃ c d, ‖c * d‖ = 1 ∧ rescale c d y ∈ N := by
  let r (y : Point n) := ‖y.2.1 i * y.2.2 j‖
  have pos : 0 < r x := norm_pos_iff.2 (mul_ne_zero hi hj)
  have cont : Continuous r := by fun_prop
  let ν (y : Point n) := rescale (x.2.1 i / y.2.1 i) ((r y / r x : ℝ) * (x.2.2 j / y.2.2 j)) y
  have ne {y} (h : r y ≠ 0) : y.2.1 i ≠ 0 ∧ y.2.2 j ≠ 0 := by simpa [r] using h
  have sm {y} (h : r y ≠ 0) : ContDiffAt ℝ ∞ ν y := by
    have : ContDiffAt ℝ ∞ (fun y => ((r y / r x : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y ((ContDiffAt.norm ℂ (n := ∞) (f := fun y : Point n => y.2.1 i * y.2.2 j) (by fun_prop) (norm_ne_zero_iff.1 h)).div_const _)
    have a : ContDiffAt ℝ ∞ (fun y : Point n => (y.2.1 i)⁻¹) y := .inv (by fun_prop) (ne h).1
    have b : ContDiffAt ℝ ∞ (fun y : Point n => (y.2.2 j)⁻¹) y := .inv (by fun_prop) (ne h).2
    exact contDiffAt_fst.prodMk (((contDiffAt_const.mul a).smul contDiffAt_snd.fst).prodMk ((this.mul (contDiffAt_const.mul b)).smul contDiffAt_snd.snd))
  have lim : Tendsto ν (𝓝 x) (𝓝 x) := by
    convert (sm pos.ne').continuousAt.tendsto; simp [ν, hi, hj, pos.ne']
  have same {y} (h : r y ≠ 0) : ∃ c d, ‖c * d‖ = 1 ∧ rescale c d y = ν y := ⟨_, _, by obtain ⟨a, b⟩ := ne h; simp [r]; field_simp, rfl⟩
  have inv {c d} (e : ‖c * d‖ = 1) (y) : r (rescale c d y) = r y := by simp only [r, rescale, Pi.smul_apply, smul_mul_smul_comm, norm_smul, e, one_mul]
  have keep (y) : r (ν y) = r y := by
    by_cases h : r y = 0
    · simp only [ν, h]; simp [r, rescale]
    · obtain ⟨c, d, e, k⟩ := same h; rw [← k, inv e]
  refine ⟨ν, lim, (cont.continuousAt.eventually_ne pos.ne').mono fun _ => same, fun N hN φ f => ?_⟩
  obtain ⟨δ, p, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hN ((cont.tendsto x).eventually_const_lt (half_lt_self pos)))
  let β : ContDiffBump x := ⟨δ / 2, δ, half_pos p, half_lt_self p⟩
  have supp {y} (h : β y ≠ 0) : y ∈ N ∧ r x / 2 < r y := sub (β.tsupport_eq ▸ subset_tsupport β h)
  have g : ContDiff ℝ ∞ fun y => β y * φ y := contDiff_iff_contDiffAt.2 fun y => by
    by_cases h : y ∈ tsupport β
    · exact β.contDiffAt.mul (f y (sub (β.tsupport_eq ▸ h)).1)
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 h).mono fun _ e => by simp [e])
  refine ⟨⟨fun y => β (ν y) * φ (ν y), contDiff_iff_contDiffAt.2 fun y => ?_, fun c d e y => congrArg (fun y => β y * φ y) ?_⟩,
    (lim.eventually β.eventuallyEq_one).mono fun y e => by simp [e], fun y h => ?_⟩
  · by_cases h : r y = 0
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq (((cont.tendsto y).eventually_lt_const (h ▸ half_pos pos)).mono fun y l => ?_)
      exact mul_eq_zero_of_left (not_not.1 fun h => l.not_gt (keep y ▸ (supp h).2)) _
    · exact g.contDiffAt.comp y (sm h)
  · have : c ≠ 0 ∧ d ≠ 0 := mul_ne_zero_iff.1 fun h => by simp [h] at e
    simp only [ν, inv e]
    simp only [rescale, smul_smul, Pi.smul_apply, smul_eq_mul]
    obtain ⟨hc, hd⟩ := this
    congr 3 <;> field_simp
  · have := supp (left_ne_zero_of_mul h)
    obtain ⟨c, d, e, k⟩ := same (y := y) (by rw [← keep]; linarith)
    exact ⟨c, d, e, k ▸ this.1⟩

theorem exists_local (l : IsLeafForm w) (s : ContDiff ℝ ∞ w) (deg : ∀ y, HasDegree (2 * m) (w y)) :
    ∃ v ∈ span ℂ (.range fun a : Fn n × (Fin m → Fn n) => monomial a.1 a.2), v =ᶠ[𝓝 x] w := by
  classical
  obtain ⟨ι, k, -, sp, ind⟩ := exists_linearIndependent' ℂ fun k : Fin m → Fn n => onChart i (hessProd k x)
  have := ind.finite
  have := Fintype.ofFinite ι
  let M (y) : (ι → ℂ) →L[ℂ] ExteriorFockSpace (Idx n) := ∑ a, (ContinuousLinearMap.proj a).smulRight (hessProd (k a) y)
  have hM (y c) : M y c = ∑ a, c a • hessProd (k a) y := by simp [M]
  obtain ⟨Q, hQ⟩ := (onChart i ∘L M x).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun c z =>
    funext (Fintype.linearIndependent_iff.1 ind c (by simpa [hM] using z)))
  let R := Q.toContinuousLinearMap ∘L onChart i
  have one : R ∘L M x = 1 := ContinuousLinearMap.coe_injective hQ
  have inj {u} (h : u ∈ products (2 * m)) (z : R u = 0) : onChart i u = 0 := by
    obtain ⟨c, e⟩ := (mem_span_range_iff_exists_fun ℂ).1 (sp ▸ mem_comap.1 (products_le hi hj h))
    have e : onChart i (M x c) = onChart i u := by simpa [hM] using e
    rw [← e, show c = 0 from (LinearMap.congr_fun hQ c).symm.trans ((congrArg Q e).trans z)]; simp
  have sR := (R.restrictScalars ℝ).contDiff (n := ∞)
  have sA : ContDiff ℝ ∞ fun y => R ∘L M y := by
    convert ContDiff.sum (s := .univ) fun a _ => ((ContinuousLinearMap.smulRightL ℂ (ι → ℂ) (ι → ℂ) (.proj a)).restrictScalars ℝ).contDiff.comp
      (sR.comp (closed_hessProd (k a)).1) with y
    ext1; simp [hM]
  have unit : ∀ᶠ y in 𝓝 x, IsUnit (R ∘L M y) := sA.continuous.continuousAt.eventually (Units.isOpen.mem_nhds (by simp [one]))
  let c (y) := Ring.inverse (R ∘L M y) (R (w y))
  have sc (y) (u : IsUnit (R ∘L M y)) : ContDiffAt ℝ ∞ c y :=
    (ContDiff.restrict_scalars ℝ (contDiff_fst.clm_apply contDiff_snd (𝕜 := ℂ))).contDiffAt.comp y
      ((ContDiffAt.comp (g := Ring.inverse) y (contDiffAt_ringInverse ℝ u.unit) sA.contDiffAt).prodMk (sR.comp s).contDiffAt)
  have eq : ∀ᶠ y in 𝓝 x, M y (c y) - w y = 0 := by
    filter_upwards [unit, (by fun_prop : ContinuousAt (fun y : Point n => y.2.1 i) x).eventually_ne hi] with y u ne
    have z := inj (u := M y (c y) - w y) (sub_mem (hM .. ▸ sum_mem fun a _ => smul_mem _ _ (hessProd_mem ..)) (mem_products (deg y)))
      (by rw [map_sub, sub_eq_zero]; exact congrArg (· (R (w y))) (Ring.mul_inverse_cancel _ u))
    have r (e) : radial y e (M y (c y) - w y) = 0 := by
      have : radial y e (w y) = 0 := by rw [radial_apply]; cases e; exacts [l.2 y, l.3 y]
      simp [hM, radial_hessProd, this]
    generalize M y (c y) - w y = v at z r
    simpa [onChart, radial_wedge, r, euler, ne] using congrArg (fun v => radial y true (radial y false v)) z
  obtain ⟨ν, lim, same, ext⟩ := exists_slice hi hj
  choose h e _ using fun (L : ℂ →L[ℝ] ℝ) a => ext _ unit (fun y => L (c y a)) fun y u => L.contDiff.contDiffAt.comp y (contDiffAt_pi.1 (sc y u) a)
  let v := ∑ a, (monomial (h Complex.reCLM a) (k a) + Complex.I • monomial (h Complex.imCLM a) (k a))
  have mem (S : Submodule ℂ _) (p : ∀ h a, monomial h (k a) ∈ S) : v ∈ S := sum_mem fun a _ => add_mem (p ..) (smul_mem _ _ (p ..))
  refine ⟨v, mem _ fun h a => subset_span ⟨(h, k a), rfl⟩, ?_⟩
  filter_upwards [same, lim.eventually eq, eventually_all.2 (e Complex.reCLM), eventually_all.2 (e Complex.imCLM)] with y ⟨p, q, u, r⟩ eq a b
  refine sub_eq_zero.1 (eq_zero_of_rescale (sub_mem (mem (leafForms n) fun _ _ => isLeafForm_monomial ..) l) u ?_)
  rw [r, ← eq, hM, Pi.sub_apply]
  simp only [v, Finset.sum_apply]
  congr! 2 with t
  have inv (f : Fn n) : cx f (ν y) = f.1 y := by rw [← r, cx, f.2.2 p q u]
  simp [monomial, inv, a, b, smul_smul, ← add_smul, -Complex.coe_smul, mul_comm Complex.I]

end FormsAsCovers.Infinity.Norm
