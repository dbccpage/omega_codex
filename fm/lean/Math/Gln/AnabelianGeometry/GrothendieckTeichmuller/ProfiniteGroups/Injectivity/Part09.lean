import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace CuspCircleLoop
open Classical Complex

theorem norm_unitCirclePoint_eq_one (s : ℝ) : ‖unitCirclePoint₂ s‖ = 1 := by
  have : unitCirclePoint₂ s = Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    unfold unitCirclePoint₂; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem unitCirclePoint_zero : unitCirclePoint₂ 0 = 1 := by simp [unitCirclePoint₂]
theorem unitCirclePoint_one : unitCirclePoint₂ 1 = 1 := by simp [unitCirclePoint₂]
theorem unitCirclePoint_continuous : Continuous unitCirclePoint₂ := by unfold unitCirclePoint₂; fun_prop

abbrev D {J : Type} (w : J) (z : ℂ) : Type :=
  {a : PlaneConfiguration J // ∀ j, j ≠ w → ‖a.1 j - z‖ < ‖a.1 w - z‖}

def rf {J : Type} (w : J) (z : ℂ) (q : D w z × unitInterval) (j : J) : ℂ :=
  if j = w then q.1.1.1 j else z + unitCirclePoint₂ q.2 * (q.1.1.1 j - z)

theorem homotopyConfiguration_injective {J : Type} (w : J) (z : ℂ) (q : D w z × unitInterval) :
    Function.Injective (rf w z q) := by
  have hc : unitCirclePoint₂ q.2 ≠ 0 := by rw [← norm_ne_zero_iff, norm_unitCirclePoint_eq_one]; exact one_ne_zero
  have key : ∀ k, k ≠ w → q.1.1.1 w ≠ z + unitCirclePoint₂ q.2 * (q.1.1.1 k - z) := by
    intro k hk h
    have := q.1.2 k hk
    rw [h, add_sub_cancel_left, norm_mul, norm_unitCirclePoint_eq_one, one_mul] at this
    exact lt_irrefl _ this
  intro j k h
  unfold rf at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · rw [h1] at h; exact (key k h2 h).elim
  · rw [h2] at h; exact (key j h1 h.symm).elim
  · exact q.1.1.2 (sub_left_injective (mul_left_cancel₀ hc (add_left_cancel h)))

theorem continuous_rf {J : Type} (w : J) (z : ℂ) : Continuous (rf w z) := by
  refine continuous_pi fun j => ?_
  have h : Continuous fun q : D w z × unitInterval => q.1.1.1 j :=
    (continuous_apply j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  unfold rf
  split_ifs
  · exact h
  · exact continuous_const.add ((unitCirclePoint_continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      (h.sub continuous_const))

def rot {J : Type} (w : J) (z : ℂ) : C(D w z × unitInterval, PlaneConfiguration J) :=
  ⟨fun q => ⟨rf w z q, homotopyConfiguration_injective w z q⟩, (continuous_rf w z).subtype_mk _⟩

theorem rot_zero {J : Type} (w : J) (z : ℂ) (a : D w z) : rot w z (a, 0) = a.1 := by
  ext j; change rf w z (a, 0) j = _; simp [rf, unitCirclePoint_zero]
theorem rot_one {J : Type} (w : J) (z : ℂ) (a : D w z) : rot w z (a, 1) = a.1 := by
  ext j; change rf w z (a, 1) j = _; simp [rf, unitCirclePoint_one]

def tw {J : Type} (w : J) (z : ℂ) (a : D w z) : Path a.1 a.1 :=
  ⟨⟨fun t => rot w z (a, t), by fun_prop⟩, rot_zero w z a, rot_one w z a⟩

theorem tw_comm (hs : CuspLoopStars.SquareCommutes) {J : Type} (w : J) (z : ℂ) (a : D w z) (p : Path a.1 a.1)
    (hp : ∀ s j, j ≠ w → ‖(p s).1 j - z‖ < ‖(p s).1 w - z‖) : Commute (cls p) (cls (tw w z a)) := by
  let p' : C(unitInterval, D w z) := ⟨fun s => ⟨p s, hp s⟩, p.continuous.subtype_mk _⟩
  have h0 : p' 0 = a := Subtype.ext p.source
  have h1 : p' 1 = a := Subtype.ext p.target
  let F : C(unitInterval × unitInterval, PlaneConfiguration J) := ⟨fun q => rot w z (p' q.1, q.2), by fun_prop⟩
  have h := hs _ F ⟨⟨fun s => F (s, 0), by fun_prop⟩, rfl, rfl⟩ ⟨⟨fun s => F (1, s), by fun_prop⟩, rfl, rfl⟩
    ⟨⟨fun s => F (0, s), by fun_prop⟩, rfl, rfl⟩ ⟨⟨fun s => F (s, 1), by fun_prop⟩, rfl, rfl⟩
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · congr 1
    · exact cls_congr _ _ fun s => (rot_one w z (p' s)).symm
    · exact cls_congr _ _ fun s => congrArg (fun u => rot w z (u, s)) h0.symm
  · congr 1
    · exact cls_congr _ _ fun s => congrArg (fun u => rot w z (u, s)) h1
    · exact cls_congr _ _ fun s => (rot_zero w z (p' s))

theorem twist (hs : CuspLoopStars.SquareCommutes) {I : Type} (ρ : PlaneConfiguration I) (w : I) (z : ℂ) (r : ℝ) (x : PuncturedLine ρ)
    (hj : ∀ j, j ≠ w → ‖ρ.1 j - z‖ < r) (hw : r < ‖ρ.1 w - z‖) (hx : ‖x.1 - z‖ < r) :
    ∃ T, IsClusterTwist {some w}ᶜ (inc ρ x) T ∧
      ∀ p : Path x x, (∀ s, ‖(p s).1 - z‖ < r) → Commute (profinitePathMap (inc ρ) (cls p)) T := by
  have key : ∀ y : PuncturedLine ρ, ‖y.1 - z‖ < r → ∀ o, o ≠ some w → ‖(lineToConf ρ y).1 o - z‖ < r := by
    rintro y hy (_ | j) ho
    · exact hy
    · exact hj j fun h => ho (congrArg some h)
  let a : D (some w) z := ⟨lineToConf ρ x, fun o ho => (key x hx o ho).trans hw⟩
  refine ⟨profinitePathMap mk (cls (tw (some w) z a)), ⟨lineToConf ρ x, tw (some w) z a, ⟨z, r, key x hx, ?_, ?_⟩,
    1, P.one _, by rw [one_mul, inv_one, mul_one]⟩, fun p hp => ?_⟩
  · intro o ho
    have : o = some w := by simpa using ho
    subst this; exact hw
  · refine fun s => ⟨fun o ho => ?_, fun o ho => ?_⟩
    · exact if_neg ho
    · have : o = some w := by simpa using ho
      exact if_pos this
  · rw [inc, profinitePathMap_comp, gmap_cls_eq_cls_map (lineToConf ρ)]
    exact (tw_comm hs (some w) z a (p.map (lineToConf ρ).continuous)
      fun s o ho => (key (p s) (hp s) o ho).trans hw).map (profinitePathMap mk)

theorem isPathConnected_convex_diff_singleton (S : Set ℂ) (c : ℂ) (e : ℝ) (he : 0 < e) (hS : Convex ℝ S)
    (hb : Metric.sphere c e ⊆ S) : IsPathConnected (S \ {c}) := by
  have hsp : IsPathConnected (Metric.sphere c e) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) c he.le
  have hsub : Metric.sphere c e ⊆ S \ {c} := fun y hy => ⟨hb hy, by
    rintro rfl; simp at hy; exact he.ne hy⟩
  obtain ⟨b, hb0, hj⟩ := hsp
  refine ⟨b, hsub hb0, fun y hy => ?_⟩
  have hv : y - c ≠ 0 := sub_ne_zero.2 hy.2
  have hn : 0 < ‖y - c‖ := norm_pos_iff.2 hv
  have hm : c + (e / ‖y - c‖) • (y - c) ∈ Metric.sphere c e := by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ((hj hm).mono hsub).trans (JoinedIn.of_segment_subset fun u hu =>
    ⟨hS.segment_subset (hb hm) hy.1 hu, ?_⟩)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hu
  intro h
  have hq : 0 < e / ‖y - c‖ := by positivity
  generalize e / ‖y - c‖ = q at h hq
  have h' : s • (c + q • (y - c)) + t • y = c := h
  have h2 : (s * q + t) • (y - c) = 0 := by
    have : t = 1 - s := by linarith
    subst this
    linear_combination (norm := module) h'
  rcases smul_eq_zero.1 h2 with h3 | h3
  · have := mul_nonneg hs hq.le
    have ht0 : t = 0 := by linarith
    have hs1 : s = 1 := by linarith
    rw [ht0, hs1] at h3; linarith
  · exact hv h3

def f (c z : ℂ) : ℝ := (z * (starRingEnd ℂ) c).re

theorem f_le {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) : |f c z| ≤ ‖z‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simp [hc]
theorem f_self {c : ℂ} (hc : ‖c‖ = 1) : f c c = 1 := by
  simp [f, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
theorem f_add (c y z : ℂ) : f c (y + z) = f c y + f c z := by simp [f, add_mul]
theorem f_smul (c : ℂ) (t : ℝ) (z : ℂ) : f c (t • z) = t * f c z := by simp [f]; ring

theorem f_lt {c d : ℂ} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (h : c ≠ d) : f c d < 1 ∧ ‖c + d‖ < 2 := by
  have h1 := Complex.normSq_pos.2 (sub_ne_zero.2 h.symm)
  have h2 := Complex.normSq_add d c
  rw [Complex.normSq_sub] at h1
  simp only [Complex.normSq_eq_norm_sq, hc, hd] at h1 h2
  refine ⟨by unfold f; linarith, ?_⟩
  rw [add_comm]
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)

theorem geom (I : Type) [Finite I] [Nonempty I] : ∃ (ρ : PlaneConfiguration I) (e : ℝ) (S : I → Set ℂ),
    0 < e ∧ e < 1 ∧ (∀ i, ‖ρ.1 i‖ = 1) ∧ (∀ j k, j ≠ k → ‖ρ.1 j + ρ.1 k‖ + 2 * e < 2) ∧
    (∀ j k, j ≠ k → e < ‖ρ.1 j - ρ.1 k‖) ∧ (∀ k, IsOpen (S k) ∧ Convex ℝ (S k) ∧ 0 ∈ S k ∧
      Metric.sphere (ρ.1 k) e ⊆ S k ∧ ∀ j, j ≠ k → ρ.1 j ∉ S k) ∧ ∀ z, ∃ k, z ∈ S k := by
  have hn : Nat.card I ≠ 0 := Nat.card_pos.ne'
  have hζ := Complex.isPrimitiveRoot_exp _ hn
  obtain ⟨ρ, h1⟩ : ∃ ρ : PlaneConfiguration I, ∀ i, ‖ρ.1 i‖ = 1 :=
    ⟨⟨fun i => _ ^ (Finite.equivFin I i).1, fun i j h => (Finite.equivFin I).injective
      (Fin.ext (hζ.pow_inj (Fin.is_lt _) (Fin.is_lt _) h))⟩,
      fun i => by simp only [norm_pow, hζ.norm'_eq_one hn, one_pow]⟩
  have ev : ∀ᶠ e : ℝ in nhds 0, e < 1 ∧ ∀ j k, j ≠ k → ‖ρ.1 j + ρ.1 k‖ + 2 * e < 2 ∧
      e < ‖ρ.1 j - ρ.1 k‖ ∧ f (ρ.1 j) (ρ.1 k) + e < 1 := by
    refine (eventually_lt_nhds one_pos).and (Filter.eventually_all.2 fun j =>
      Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun h => ?_)
    obtain ⟨a1, a2⟩ := f_lt (h1 j) (h1 k) (ρ.2.ne h)
    have a3 : 0 < ‖ρ.1 j - ρ.1 k‖ := norm_pos_iff.2 (sub_ne_zero.2 (ρ.2.ne h))
    filter_upwards [eventually_lt_nhds a3, eventually_lt_nhds (sub_pos.2 a1),
      eventually_lt_nhds (half_pos (sub_pos.2 a2))] with e b1 b2 b3
    exact ⟨by linarith, b1, by linarith⟩
  obtain ⟨e, ⟨he1, he⟩, he0⟩ :=
    ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have he0 : 0 < e := he0
  refine ⟨ρ, e, fun k => ⋂ j, {z | f (ρ.1 j) z - f (ρ.1 k) z < e}, he0, he1, h1,
    fun j k h => (he j k h).1, fun j k h => (he j k h).2.1, fun k => ⟨?_, ?_, ?_, ?_, ?_⟩, fun z => ?_⟩
  · exact isOpen_iInter_of_finite fun j => isOpen_lt (by unfold f; fun_prop) continuous_const
  · refine convex_iInter fun j => convex_halfSpace_lt ⟨fun y z => ?_, fun t z => ?_⟩ e
    · rw [f_add, f_add]; ring
    · rw [f_smul, f_smul, smul_eq_mul]; ring
  · exact Set.mem_iInter.2 fun j => by simpa [f] using he0
  · refine fun z hz => Set.mem_iInter.2 fun j => ?_
    change (_ : ℝ) < e
    by_cases h : j = k
    · rw [h, sub_self]; exact he0
    rw [mem_sphere_iff_norm] at hz
    have a1 := abs_le.1 (f_le (h1 j) (z - ρ.1 k))
    have a2 := abs_le.1 (f_le (h1 k) (z - ρ.1 k))
    have a3 := f_add (ρ.1 j) (z - ρ.1 k) (ρ.1 k)
    have a4 := f_add (ρ.1 k) (z - ρ.1 k) (ρ.1 k)
    rw [sub_add_cancel] at a3 a4
    have a5 := f_self (h1 k)
    have a6 := (he j k h).2.2
    linarith [a1.2, a2.1]
  · intro j h hm
    have a : (_ : ℝ) < e := Set.mem_iInter.1 hm j
    have a5 := f_self (h1 j)
    have a6 := (he k j h.symm).2.2
    linarith
  · obtain ⟨k, hk⟩ := Finite.exists_max fun k => f (ρ.1 k) z
    exact ⟨k, Set.mem_iInter.2 fun j => by change (_ : ℝ) < e; linarith [hk j]⟩

theorem isPathConnected_puncturedLine_preimage {I : Type} (ρ : PlaneConfiguration I) (W : Set ℂ) (U : Set (PuncturedLine ρ)) (hW : IsPathConnected W)
    (h1 : ∀ z ∈ W, z ∉ Set.range ρ.1) (h2 : ∀ y, y ∈ U ↔ y.1 ∈ W) : IsPathConnected U := by
  have : U = (Subtype.val : PuncturedLine ρ → ℂ) ⁻¹' W := Set.ext h2
  rw [this]
  exact hW.preimage_coe (U := {z | z ∉ Set.range ρ.1}) h1

theorem cusp (hC : TowerInjectivity.PuncturedConvexSetLoops) {I : Type} (ρ : PlaneConfiguration I) (k : I) (e : ℝ) (S : Set ℂ) (x : PuncturedLine ρ) (hx : x.1 = 0)
    (he0 : 0 < e) (he1 : e < 1) (h1 : ‖ρ.1 k‖ = 1) (hd : ∀ j, j ≠ k → e < ‖ρ.1 j - ρ.1 k‖)
    (hS : Convex ℝ S) (h0 : 0 ∈ S) (hb : Metric.sphere (ρ.1 k) e ⊆ S) (hj : ∀ j, j ≠ k → ρ.1 j ∉ S) :
    ∃ l : Path x x, IsCuspLoop ρ k x (cls l) ∧ (∀ s, ‖(l s).1‖ ≤ 1 - e ∨ ‖(l s).1 - ρ.1 k‖ = e) ∧
      ∀ p : Path x x, (∀ s, (p s).1 ∈ S) → cls p ∈ Subgroup.zpowers (cls l) := by
  have hY : ∀ z ∈ S \ {ρ.1 k}, z ∉ Set.range ρ.1 := by
    rintro _ hz ⟨j, rfl⟩
    exact hj j (fun h => hz.2 (by rw [h]; rfl)) hz.1
  let ι : C(↥(S \ {ρ.1 k}), PuncturedLine ρ) := ⟨fun y => ⟨y.1, hY _ y.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hsub : ∀ y, ‖y - ρ.1 k‖ = e → y ∈ S \ {ρ.1 k} := fun y hy => ⟨hb (mem_sphere_iff_norm.2 hy), by
    rintro rfl; simp at hy; exact he0.ne hy⟩
  obtain ⟨b0, hb1, hb2⟩ : ∃ b0 : ℂ, ‖b0 - ρ.1 k‖ = e ∧ ‖b0‖ = 1 - e := by
    refine ⟨(1 - e) • ρ.1 k, ?_, ?_⟩
    · rw [show (1 - e) • ρ.1 k - ρ.1 k = -(e • ρ.1 k) by module, norm_neg, norm_smul, h1,
        Real.norm_of_nonneg he0.le, mul_one]
    · rw [norm_smul, h1, Real.norm_of_nonneg (by linarith), mul_one]
  have hsn : ∀ s : unitInterval, ‖(s : ℝ) • b0‖ ≤ 1 - e := fun s => by
    rw [norm_smul, hb2, Real.norm_of_nonneg s.2.1]; nlinarith [s.2.2]
  have hsm : ∀ s : unitInterval, (s : ℝ) • b0 ∈ S \ {ρ.1 k} := fun s =>
    ⟨hS.smul_mem_of_zero_mem h0 (hsub b0 hb1).1 s.2, fun h => by
      have := hsn s
      rw [show (s : ℝ) • b0 = ρ.1 k from h, h1] at this; linarith⟩
  have hcn : ∀ s : unitInterval, ‖ρ.1 k + unitCirclePoint₂ s * (b0 - ρ.1 k) - ρ.1 k‖ = e := fun s => by
    rw [add_sub_cancel_left, norm_mul, norm_unitCirclePoint_eq_one, one_mul, hb1]
  let b : ↥(S \ {ρ.1 k}) := ⟨b0, hsub b0 hb1⟩
  let o : ↥(S \ {ρ.1 k}) := ⟨x.1, hx ▸ h0, fun h => x.2 ⟨k, Eq.symm h⟩⟩
  let σ : Path o b := ⟨⟨fun s => ⟨(s : ℝ) • b0, hsm s⟩, Continuous.subtype_mk (by fun_prop) _⟩,
    Subtype.ext (by simp [o, hx]), Subtype.ext (by simp [b])⟩
  have := unitCirclePoint_continuous
  let γ : Path b b := ⟨⟨fun s => ⟨ρ.1 k + unitCirclePoint₂ s * (b0 - ρ.1 k), hsub _ (hcn s)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩,
    Subtype.ext (by simp [b, unitCirclePoint_zero]), Subtype.ext (by simp [b, unitCirclePoint_one])⟩
  let σ' : Path x (ι b) := σ.map ι.continuous
  let γ' : Path (ι b) (ι b) := γ.map ι.continuous
  have hl : cls (σ'.trans (γ'.trans σ'.symm)) = (cls σ')⁻¹ * cls γ' * (cls σ')⁻¹⁻¹ := by
    rw [cls_trans, cls_trans, cls_symm, inv_inv]
  refine ⟨σ'.trans (γ'.trans σ'.symm), ⟨ι b, γ', fun j h => hb1.trans_lt (hd j h), fun s => rfl,
    (cls σ')⁻¹, P.inv (cls_mem _), hl⟩, fun s => ?_, fun p hp => ?_⟩
  · have : σ'.trans (γ'.trans σ'.symm) s ∈ Set.range (σ'.trans (γ'.trans σ'.symm)) := ⟨s, rfl⟩
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at this
    rcases this with ⟨t, h⟩ | ⟨t, h⟩ | ⟨t, h⟩ <;> rw [← h]
    · exact Or.inl (hsn t)
    · exact Or.inr (hcn t)
    · exact Or.inl (hsn t)
  · let p' : Path o o := ⟨⟨fun s => ⟨(p s).1, hp s, fun h => (p s).2 ⟨k, Eq.symm h⟩⟩,
      (continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun y : PuncturedLine ρ => y.1) p.source),
      Subtype.ext (congrArg (fun y : PuncturedLine ρ => y.1) p.target)⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
      (hC S (ρ.1 k) b γ hS (fun s => rfl) (σ.symm.trans (p'.trans σ)))
    have h2 := congrArg (profinitePathMap ι) hm
    rw [cls_trans, cls_trans, cls_symm, map_zpow, map_mul, map_mul, map_inv, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map,
      gmap_cls_eq_cls_map, cls_congr (p'.map ι.continuous) p fun _ => rfl] at h2
    have h3 : cls γ' ^ m = cls σ' * cls p * (cls σ')⁻¹ := h2
    refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
    rw [hl, conj_zpow, h3]; group

end CuspCircleLoop
open CuspCircleLoop

theorem CuspLoopStars.cuspLoopStars_STg_holds : CuspLoopStars.STg := by
  intro hG hC hs I _ hI
  have : Nonempty I := (Nat.card_pos_iff.1 (by omega)).1
  obtain ⟨ρ, e, S, he0, he1, h1, hp, hd, hS, hcov⟩ := geom I
  let x : PuncturedLine ρ := ⟨0, fun ⟨i, h⟩ => by simpa [h] using h1 i⟩
  choose l hl1 hl2 hl3 using fun k => cusp hC ρ k e (S k) x rfl he0 he1 (h1 k) (fun j => hd j k)
    (hS k).2.1 (hS k).2.2.1 (hS k).2.2.2.1 (hS k).2.2.2.2
  choose T hT1 hT2 using fun w => twist hs ρ w (-ρ.1 w) (2 - e / 2) x
    (fun j h => by rw [sub_neg_eq_add]; linarith [hp j w h])
    (by rw [sub_neg_eq_add, ← two_mul, norm_mul, h1]; simpa using he0)
    (by change ‖0 - -ρ.1 w‖ < _; rw [sub_neg_eq_add, zero_add, h1]; linarith)
  refine ⟨ρ, x, fun i => cls (l i), T, hl1, hT1, fun i w h => hT2 w _ fun s => ?_, ?_⟩
  · rw [sub_neg_eq_add]
    rcases hl2 i s with a | a
    · linarith [norm_add_le (l i s).1 (ρ.1 w), h1 w]
    · have := norm_add_le ((l i s).1 - ρ.1 i) (ρ.1 i + ρ.1 w)
      rw [← add_assoc, sub_add_cancel] at this
      linarith [hp i w h]
  · refine hG (PuncturedLine ρ) I (fun k => {y | y.1 ∈ S k}) x _
      (fun k => ⟨(hS k).1.preimage continuous_subtype_val, (hS k).2.2.1⟩)
      (Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 (hcov y.1)) (fun k j => ?_)
      fun k p h => Subgroup.zpowers_le_of_mem (Subgroup.subset_closure (Set.mem_range_self (f := fun i => cls (l i)) k)) (hl3 k p h)
    by_cases h : j = k
    · subst h
      refine isPathConnected_puncturedLine_preimage ρ _ _ (isPathConnected_convex_diff_singleton (S j) (ρ.1 j) e he0 (hS j).2.1 (hS j).2.2.2.1) ?_
        fun y => ⟨fun a => ⟨a.1, fun b => y.2 ⟨j, Eq.symm b⟩⟩, fun a => ⟨a.1, a.1⟩⟩
      rintro _ hz ⟨i, rfl⟩
      exact (hS j).2.2.2.2 i (fun a => hz.2 (by rw [a]; rfl)) hz.1
    · refine isPathConnected_puncturedLine_preimage ρ (S k ∩ S j) _ (((hS k).2.1.inter (hS j).2.1).isPathConnected
        ⟨0, (hS k).2.2.1, (hS j).2.2.1⟩) ?_ fun y => Iff.rfl
      rintro _ hz ⟨i, rfl⟩
      by_cases a : i = k
      · exact (hS j).2.2.2.2 i (fun b => h (b.symm.trans a)) hz.2
      · exact (hS k).2.2.2.2 i a hz.1

end PadicSections.GrothendieckTeichmullerTheory
