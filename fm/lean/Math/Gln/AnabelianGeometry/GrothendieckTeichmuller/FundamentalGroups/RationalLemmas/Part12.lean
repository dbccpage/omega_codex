import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

def uz (w : ℂ) : V := ![w.im, w.re]
theorem zz_I_uz_eq (w : ℂ) : zz Complex.I (uz w) = w := by
  apply Complex.ext <;> simp [zz, uz]
theorem uz_zz_I_eq (v : V) : uz (zz Complex.I v) = v := by
  ext k; fin_cases k <;> simp [zz, uz]
theorem continuous_uz₂ : Continuous uz := by unfold uz; fun_prop
theorem continuous_periodCoord_I : Continuous (zz Complex.I) := by unfold zz; fun_prop
theorem lattice_one_of_lattice_two {v : V} (h : Lat 2 v) : Lat 1 v := fun k => by
  obtain ⟨m, e⟩ := h k; exact ⟨2 * m, by simp [e]⟩
theorem lat_neg {n : ℤ} {v : V} (h : Lat n v) : Lat n (-v) := fun k => by
  obtain ⟨m, e⟩ := h k; exact ⟨-m, by simp [e]⟩
theorem lat_add {n : ℤ} {v w : V} (h : Lat n v) (h' : Lat n w) : Lat n (v + w) := fun k => by
  obtain ⟨m, e⟩ := h k; obtain ⟨m', e'⟩ := h' k
  exact ⟨m + m', by simp [e, e', mul_add]⟩
theorem not_pole {v : V} (h : ¬ Lat 1 v) : ¬ Pole v := fun p => h (by
  have := lat_add (lattice_one_of_lattice_two p) (w := ![0, 1]) fun k => by
    fin_cases k; exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  rwa [sub_add_cancel] at this)

theorem lat_ev (c z : V) : ∀ᶠ v in 𝓝[≠] z, ¬ Lat 1 (v - c) := by
  have s : {v ∈ Metric.ball z (1 / 2) | Lat 1 (v - c)}.Subsingleton := by
    rintro a ⟨ha, la⟩ b ⟨hb, lb⟩
    ext k
    obtain ⟨m, e⟩ := la k
    obtain ⟨n, f⟩ := lb k
    have h := (dist_le_pi_dist a b k).trans (dist_triangle_right a b z)
    rw [Metric.mem_ball] at ha hb
    simp only [Pi.sub_apply, one_mul] at e f
    have e2 : a k - b k = ((m - n : ℤ) : ℝ) := by push_cast; linarith
    have : |((m - n : ℤ) : ℝ)| < 1 := by rw [← e2, ← Real.dist_eq]; linarith
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
    rw [this] at e2; simpa [sub_eq_zero] using e2
  have o := ((s.finite.subset (Set.sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds
    (x := z) (by simp))
  filter_upwards [mem_nhdsWithin_of_mem_nhds o, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2))]
    with v h1 h2 h3 l
  exact h1 ⟨⟨h3, l⟩, h2⟩

theorem admissible_update {K : Type} {A : K → V} (h : IsAdmissibleTuple A) (u : K) {v : V} (h0 : ¬ Lat 1 v)
    (h1 : ∀ j, j ≠ u → ¬ Lat 2 (v - A j) ∧ ¬ Lat 2 (v + A j)) : IsAdmissibleTuple (Function.update A u v) := by
  refine ⟨fun i => ?_, fun i j n => ?_⟩
  · by_cases e : i = u
    · subst e; simpa using h0
    · simpa [e] using h.1 i
  · by_cases e : i = u
    · subst e; simpa [n.symm] using h1 j n.symm
    · by_cases f : j = u
      · subst f
        simp only [Function.update_self, Function.update_of_ne e]
        exact ⟨fun c => (h1 i e).1 (by simpa using lat_neg c), fun c => (h1 i e).2 (add_comm v _ ▸ c)⟩
      · simpa [e, f] using h.2 i j n

theorem eventually_admissible_update {K : Type} [Finite K] {A : K → V} (h : IsAdmissibleTuple A) (u : K) (z : V) :
    ∀ᶠ v in 𝓝[≠] z, IsAdmissibleTuple (Function.update A u v) := by
  filter_upwards [lat_ev 0 z, eventually_all.2 fun j => lat_ev (A j) z,
    eventually_all.2 fun j => lat_ev (-A j) z] with v a b c
  exact admissible_update h u (by simpa using a) fun j _ =>
    ⟨fun l => b j (lattice_one_of_lattice_two l), fun l => c j (by simpa using lattice_one_of_lattice_two l)⟩

def associatedPoint₂ {K : Type} (x : X K) (u : K) (v : V) (h : IsAdmissibleTuple (Function.update x.1.2 u v)) : MovingPointFibre x u :=
  ⟨⟨(x.1.1, Function.update x.1.2 u v), h⟩, rfl, fun _ n => Function.update_of_ne n _ _⟩
theorem fb_eq {K : Type} {x : X K} {u : K} (y : MovingPointFibre x u) :
    y.1.1 = (x.1.1, Function.update x.1.2 u (y.1.1.2 u)) := by
  refine Prod.ext y.2.1 (funext fun i => ?_)
  by_cases e : i = u
  · subst e; simp
  · simp [e, y.2.2 i e]

theorem k1_emb {K : Type} (x : X K) (u : K) :
    IsEmbedding (fun y : MovingPointFibre x u => zz Complex.I (y.1.1.2 u)) := by
  refine IsEmbedding.of_comp (g := fun w => (x.1.1, Function.update x.1.2 u (uz w)))
    (continuous_periodCoord_I.comp (by fun_prop)) (continuous_const.prodMk (continuous_const.update u continuous_uz₂)) ?_
  convert (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal : IsEmbedding fun y : MovingPointFibre x u => y.1.1)
  funext y
  simp only [Function.comp, uz_zz_I_eq]
  exact (fb_eq y).symm

theorem k1_ev {K : Type} [Finite K] (x : X K) (u : K) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∈ Set.range fun y : MovingPointFibre x u => zz Complex.I (y.1.1.2 u) := by
  have t : Tendsto uz (𝓝[≠] z) (𝓝[≠] (uz z)) :=
    continuous_uz₂.continuousWithinAt.tendsto_nhdsWithin fun w h e => h (by
      have := congrArg (zz Complex.I) (Set.mem_singleton_iff.1 e)
      simpa [zz_I_uz_eq] using this)
  filter_upwards [t.eventually (eventually_admissible_update x.2 u (uz z))] with w h
  exact ⟨associatedPoint₂ x u _ h, by simp [associatedPoint₂, zz_I_uz_eq]⟩

def cw (e : El) {K : Type} [Finite K] (x : X K) : PlaneConfiguration (Fin 3 ⊕ K) := (e.cov.rep K x).choose
theorem wm_eq_mk_cw (e : El) {K : Type} [Finite K] (x : X K) : e.Wm K x = PadicSections.GrothendieckTeichmullerTheory.mk (cw e x) :=
  (e.cov.rep K x).choose_spec.2
theorem cw_coe_apply (e : El) {K : Type} [Finite K] (x : X K) (i) :
    (cw e x).1 i = e.W x.1.1 (Sum.elim ep x.1.2 i) := by
  rw [cw, (e.cov.rep K x).choose_spec.1]; cases i <;> rfl

theorem fg_bij {I J : Type} (r : J ≃ I) (g : G (M I)) :
    profinitePathMap (fg r.symm.toEmbedding) (profinitePathMap (fg r.toEmbedding) g) = g := by
  rw [← profinitePathMap_comp, ← fg_trans]
  convert gmap_id_apply g
  ext ⟨a⟩
  exact congrArg PadicSections.GrothendieckTeichmullerTheory.mk (Subtype.ext (funext fun i => by simp [forgetConfiguration]))

theorem inc_inj {I : Type} [Nontrivial I] (a : PlaneConfiguration I) : Function.Injective (inc a) := by
  intro z w h
  obtain ⟨c, d, -, e⟩ := Quotient.exact h
  obtain ⟨i, j, n⟩ := exists_pair_ne I
  have e1 : a.1 i = c * a.1 i + d := e (some i)
  have e2 : a.1 j = c * a.1 j + d := e (some j)
  have e3 : w.1 = c * z.1 + d := e none
  have c1 : c = 1 := mul_right_cancel₀ (sub_ne_zero.2 (a.2.ne n)) (by linear_combination e2 - e1)
  subst c1
  exact Subtype.ext (by linear_combination e1 - e3)

end PadicSections.GrothendieckTeichmullerTheory.R
