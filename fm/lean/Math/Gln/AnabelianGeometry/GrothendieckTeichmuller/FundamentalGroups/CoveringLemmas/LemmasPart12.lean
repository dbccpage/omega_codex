import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set Classical

variable {I : Type}

private abbrev W (A : Set I) : Type := PlaneConfiguration (Option {k // k ∉ A}) × PlaneConfiguration A

private def ClusterParameterSet (A : Set I) : Set (W A × ℝ) :=
  {y | 0 < y.2 ∧ ∀ i k, y.2 * ‖y.1.2.1 i‖ < ‖y.1.1.1 (some k) - y.1.1.1 none‖}

private def ex (s : unitInterval) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))

private theorem ex_norm (s : unitInterval) : ‖ex s‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (s : ℝ) : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ex, this, Complex.norm_exp_ofReal_mul_I]

private theorem ex_zero : ex 0 = 1 := by simp [ex]
private theorem ex_one : ex 1 = 1 := by simp [ex, Complex.exp_two_pi_mul_I]
private theorem ex_cont : Continuous ex := by unfold ex; fun_prop

private def rot (A : Set I) (w : unitInterval × ClusterParameterSet A) (i : I) : ℂ :=
  if h : i ∈ A then w.2.1.1.1.1 none + ex w.1 * (w.2.1.2 * w.2.1.1.2.1 ⟨i, h⟩)
  else w.2.1.1.1.1 (some ⟨i, h⟩)

private theorem rot_inj (A : Set I) (w : unitInterval × ClusterParameterSet A) : Function.Injective (rot A w) := by
  obtain ⟨s, ⟨⟨c, d⟩, e⟩, he, hy⟩ := w
  have key : ∀ i k, c.1 none + ex s * (e * d.1 i) ≠ c.1 (some k) := by
    intro i k h
    have := hy i k
    simp only at this he
    rw [← h] at this
    simp [ex_norm, abs_of_pos he] at this
  have h0 : ex s ≠ 0 := Complex.exp_ne_zero _
  have h1 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  intro i j h
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp only [rot, hi, hj, dif_pos, dif_neg,
    not_false_eq_true] at h
  · exact congrArg Subtype.val
      (d.2 (mul_left_cancel₀ h1 (mul_left_cancel₀ h0 (add_left_cancel h))))
  · exact absurd h (key _ _)
  · exact absurd h.symm (key _ _)
  · exact congrArg Subtype.val (Option.some.inj (c.2 h))

private theorem cev {J : Type} (j : J) : Continuous (fun c : PlaneConfiguration J => c.1 j) :=
  (continuous_apply j).comp continuous_subtype_val

private def clusterRotation (A : Set I) : C(unitInterval × ClusterParameterSet A, PlaneConfiguration I) :=
  ⟨fun w => ⟨rot A w, rot_inj A w⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hw : Continuous (fun w : unitInterval × ClusterParameterSet A => w.2.1) :=
      continuous_subtype_val.comp continuous_snd
    by_cases hi : i ∈ A <;> simp only [rot, hi, dif_pos, dif_neg, not_false_eq_true]
    · exact ((cev _).comp hw.fst.fst).add ((ex_cont.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp hw.snd).mul ((cev _).comp hw.fst.snd)))
    · exact (cev _).comp hw.fst.fst⟩

private def prC (A : Set I) : C(ClusterParameterSet A, PlaneConfiguration I) :=
  ⟨fun y => clusterRotation A (0, y), by fun_prop⟩

private def hty (A : Set I) : (prC A).Homotopy (prC A) where
  toContinuousMap := clusterRotation A
  map_zero_left _ := rfl
  map_one_left y := by
    refine Subtype.ext (funext fun i => ?_)
    change rot A (1, y) i = rot A (0, y) i
    simp only [rot, ex_zero, ex_one]

private theorem lift (A : Set I) (hA : A.Nonempty) (b : PlaneConfiguration I) (z : ℂ) (r : ℝ)
    (h1 : ∀ i ∈ A, ‖b.1 i - z‖ < r) (h2 : ∀ i ∉ A, r < ‖b.1 i - z‖) :
    ∃ y : ClusterParameterSet A, prC A y = b ∧ ∀ s, (∀ i ∈ A, ((hty A).evalAt y s).1 i = z + ex s * (b.1 i - z)) ∧
      ∀ i ∉ A, ((hty A).evalAt y s).1 i = b.1 i := by
  obtain ⟨i0, hi0⟩ := hA
  have hr : 0 < r := (norm_nonneg _).trans_lt (h1 i0 hi0)
  have hz : ∀ k ∉ A, b.1 k ≠ z := fun k hk h => by
    have := h2 k hk
    rw [h, sub_self, norm_zero] at this
    linarith
  have hc : Function.Injective
      (fun o : Option {k // k ∉ A} => o.elim z (fun k => b.1 k.1)) := by
    rintro (_ | k) (_ | l) h
    · rfl
    · exact absurd h.symm (hz _ l.2)
    · exact absurd h (hz _ k.2)
    · exact congrArg some (Subtype.ext (b.2 h))
  have hd : Function.Injective (fun i : A => b.1 i.1 - z) := fun i j h =>
    Subtype.ext (b.2 (sub_left_injective h))
  let y : ClusterParameterSet A := ⟨((⟨_, hc⟩, ⟨_, hd⟩), 1), one_pos, fun i k => by
    have := (h1 _ i.2).trans (h2 _ k.2)
    simpa using this⟩
  have H : ∀ s, (∀ i ∈ A, rot A (s, y) i = z + ex s * (b.1 i - z)) ∧
      ∀ i ∉ A, rot A (s, y) i = b.1 i := fun s =>
    ⟨fun i hi => by simp [rot, hi, y], fun i hi => by simp [rot, hi, y]⟩
  refine ⟨y, Subtype.ext (funext fun i => ?_), H⟩
  change rot A (0, y) i = _
  by_cases hi : i ∈ A
  · rw [(H 0).1 i hi, ex_zero]; ring
  · exact (H 0).2 i hi

private theorem eps [Finite I] (A : Set I) : ∃ ε : W A → ℝ, Continuous ε ∧
    ∀ w, (w, ε w) ∈ ClusterParameterSet A := by
  have := Fintype.ofFinite I
  have hne : ∀ (w : W A) k, w.1.1 (some k) - w.1.1 none ≠ 0 := fun w k h =>
    Option.some_ne_none k (w.1.2 (sub_eq_zero.1 h))
  refine ⟨fun w => ((1 + ‖w.2.1‖) * (1 + ‖fun k => (w.1.1 (some k) - w.1.1 none)⁻¹‖))⁻¹, ?_,
    fun w => ⟨by simp only; positivity, fun i k => ?_⟩⟩
  · refine Continuous.inv₀ ?_ (fun w => by positivity)
    refine (continuous_const.add (continuous_subtype_val.comp continuous_snd).norm).mul
      (continuous_const.add (continuous_pi fun k => ?_).norm)
    exact (((cev _).comp continuous_fst).sub ((cev _).comp continuous_fst)).inv₀ (hne · k)
  · simp only
    have a := norm_le_pi_norm w.2.1 i
    have b := norm_le_pi_norm (fun k => (w.1.1 (some k) - w.1.1 none)⁻¹) k
    have c := norm_pos_iff.2 (hne w k)
    have d := norm_nonneg w.2.1
    rw [inv_mul_lt_iff₀ (by positivity)]
    simp only [norm_inv] at b
    rw [inv_le_iff_one_le_mul₀ c] at b
    generalize ‖fun k => (w.1.1 (some k) - w.1.1 none)⁻¹‖ = N at *
    generalize ‖w.1.1 (some k) - w.1.1 none‖ = x at *
    have : 1 ≤ (1 + N) * x := by nlinarith
    rw [mul_assoc]
    nlinarith

private theorem seg (A : Set I) (w : W A) (e e' : ℝ) (h : (w, e) ∈ ClusterParameterSet A) (h' : (w, e') ∈ ClusterParameterSet A) :
    JoinedIn (ClusterParameterSet A) (w, e) (w, e') := by
  have hc : OrdConnected {t : ℝ | (w, t) ∈ ClusterParameterSet A} := ⟨fun x hx y hy t ht =>
    ⟨lt_of_lt_of_le hx.1 ht.1, fun i k =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) (hy.2 i k)⟩⟩
  obtain ⟨p, hp⟩ := (hc.convex.isPathConnected ⟨e, h⟩).joinedIn e h e' h'
  exact ⟨p.map (Continuous.prodMk_right w), hp⟩

private theorem conn (completionFactA : Cnn) [Finite I] (A : Set I) (x y : ClusterParameterSet A) : Joined x y := by
  obtain ⟨ε, hε, hm⟩ := eps A
  obtain ⟨⟨v, e⟩, hx⟩ := x
  obtain ⟨⟨w, e'⟩, hy⟩ := y
  have h1 := ((completionFactA (Option {k // k ∉ A})).1.joined v.1 w.1).somePath
  have h2 := ((completionFactA A).1.joined v.2 w.2).somePath
  have h3 : JoinedIn (ClusterParameterSet A) (v, ε v) (w, ε w) :=
    ⟨(h1.prod h2).map (continuous_id.prodMk hε), fun _ => hm _⟩
  exact (((seg A v _ _ hx (hm v)).trans h3).trans (seg A w _ _ (hm w) hy)).joined_subtype

private theorem turn_eq (A : Set I) (hA : A.Nonempty) (b : PlaneConfiguration I) (γ : Path b b)
    (h : Turn A γ) : ∃ y : ClusterParameterSet A, prC A y = b ∧ discretePathClass ((hty A).evalAt y) = discretePathClass γ := by
  obtain ⟨z, r, h1, h2, h3⟩ := h
  obtain ⟨y, rfl, hy⟩ := lift A hA b z r h1 h2
  refine ⟨y, rfl, congrArg discretePathClass (Path.ext (funext fun s => Subtype.ext (funext fun i => ?_)))⟩
  by_cases hi : i ∈ A
  · rw [(hy s).1 i hi, (h3 s).1 i hi]; rfl
  · rw [(hy s).2 i hi, (h3 s).2 i hi]

private theorem turn_empty (b : PlaneConfiguration I) (γ : Path b b) (h : Turn ∅ γ) : discretePathClass γ = 1 := by
  obtain ⟨z, r, -, -, h3⟩ := h
  have : γ = Path.refl b :=
    Path.ext (funext fun s => Subtype.ext (funext fun i => (h3 s).2 i (notMem_empty i)))
  have h := ucls_path_trans (Path.refl b) (Path.refl b)
  rw [Path.refl_trans_refl] at h
  rw [this]
  exact mul_eq_left.1 h.symm

theorem turn_central_of (homotopy_holds : HomotopyStatement) (completionFactA : Cnn) :
    ClusterTurnsExistAndConjugate := by
  intro I _ A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine ⟨fun b z r _ _ => ⟨Path.refl b, fun s => ⟨fun i hi => hi.elim, fun _ _ => rfl⟩⟩,
      fun a b γ δ hγ hδ => ⟨_, ⟨((completionFactA I).1.joined a b).somePath, rfl⟩, ?_⟩⟩
    rw [turn_empty _ _ hγ, turn_empty _ _ hδ, mul_one, one_mul]
  · refine ⟨fun b z r h1 h2 => ?_, fun a b γ δ hγ hδ => ?_⟩
    · obtain ⟨y, rfl, hy⟩ := lift A hA b z r h1 h2
      exact ⟨_, hy⟩
    · obtain ⟨x, rfl, hx⟩ := turn_eq A hA a γ hγ
      obtain ⟨y, rfl, hy⟩ := turn_eq A hA b δ hδ
      have p := (conn completionFactA A x y).somePath
      have := (homotopy_holds _ _ _ _ (hty A) x y).1 _ ⟨p, rfl⟩
      rw [hx, hy] at this
      exact ⟨_, ⟨p.map (prC A).continuous, by rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]⟩, this⟩

end PadicSections.GrothendieckTeichmullerTheory.T
