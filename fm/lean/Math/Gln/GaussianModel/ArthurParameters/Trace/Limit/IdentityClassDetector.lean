import Gln.GaussianModel.ArthurParameters.Trace.Limit.SubvarietyMorphism

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Limit
open RamanujanBound Variety Chow Satake Cartan
open Trace (HasClass bundle)
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {C : Cartan ι}
  {G : Chevalley C n} {D w : List C.Node}

theorem against_prod {T : Cut.Cone k} (y : T.B.Point) {l : List T.B.G} (e : l.length = y.dim) :
    (whole T).against (.trivial ℂ Unit ℂ) y ((l.map Test.chern).prod ((whole T).of _ 1 T.B.O)) = degree (.single y 1) (l.map c₁).prod := by
  have z : y ∈ (whole T).Z := (mem_whole T y)
  have o {V : T.B.Mod} (c : T.B.Coherent V) : V.IsCoherentSupportedIn ((whole T).dom (.trivial ℂ Unit ℂ) 1) := ⟨c, by simp⟩
  have := Covering.Compatible.degree_prod_chern_gen (C := whole T) (ρ := .trivial ℂ Unit ℂ) (φ := fun _ => .id) (fun _ _ _ _ _ => rfl) z e.ge 1
  rw [degree_single, ite_eq_left e]
  refine .trans ?_ (this.trans (by simp))
  obtain ⟨f, h : plainTwists T f = _⟩ : (l.map Test.chern).prod ∈ (plainTwists T).range := list_prod_mem (List.forall_mem_map.2 fun g _ =>
    ⟨log (T.B.dim + 1) (.single (-g, 0) 1), (map_log ..).trans (by rw [plainTwists_single, Test.chern, Test.todd_eq _ T.B.dim.lt_succ_self]; rfl)⟩)
  have (g : T.B.G) : (whole T).against (.trivial ℂ Unit ℂ) y (Test.twist g ((whole T).of _ 1 T.B.O)) =
      Test.degree (fun _ => .id) (Test.twist g ((whole T).gen (.trivial ℂ Unit ℂ) y 1)) := by
    rw [show (whole T).gen (.trivial ℂ Unit ℂ) y 1 = (whole T).of _ 1 y.sheaf from Covering.gen_eq_of z _, Test.twist_of (o .of_finite), Test.twist_of (o .of_finite),
      Cut.against_of (m := 1) z (o .of_finite) fun _ _ _ => rfl, Covering.Compatible.degree_of (C := whole T) (ρ := .trivial ℂ Unit ℂ) (φ := fun _ => .id) (fun _ _ _ _ _ => rfl) (b := 1) (o .of_finite) fun _ _ => rfl, Cut.chi_of_flat (V := T.B.O.twist g) (fun x _ => inferInstanceAs (Module.Flat x.Ring (x.Stalk T.B.A))),
      Mod.euler_congr ((T.B.cutMap y.ideal).pullLine g).hom (.of_bijective (Mod.equiv ((T.B.cutMap y.ideal).pullLine g)).bijective), Mod.euler_twist, Mod.euler_twist]
    exact congrArg (· • _) (euler_cut ..)
  simp [← h, plainTwists, AddMonoidAlgebra.lift_apply, map_finsuppSum, this]

theorem forgets_against (F : G.ConeData w k) {y : F.cone.B.Point} {μ} {c : ℂ} (ne : c ≠ 0) (loc : Trace.Localises (.single ((down F).pt y) c) bundle μ) : ∃ a ≠ 0,
    ∀ v ∈ (Satake.H w).L y.dim, ∀ z, HasClass (push (down F).pt z) v → Forgets (∑ ε, μ ε * v ε) (a * (whole F.cone).against _ y (pure F.cone z)) := by
  obtain ⟨a, ha, e⟩ := (isMap (down F) isUpperSet_univ).push_single (y := F.cone.B.generic) trivial
  obtain ⟨b, hb, f⟩ := (isMap (down F) isUpperSet_univ).push_single (y := y) trivial
  replace ha : (a : ℂ) ≠ 0 := mod_cast ha.2 (dim_down F _)
  replace hb : (b : ℂ) ≠ 0 := mod_cast hb.2 (dim_down F _)
  refine ⟨a * c / b, by simp [*, -NNRat.cast_eq_zero], fun v m x r => ?_⟩
  let P (d : ℕ) (v : Satake.Sub w → Frac ι) := ∃ z, HasClass (push (down F).pt z) v ∧ ∀ l : List (G.B w k).G, ∃ t, Forgets (∑ ε, μ ε * (l.map (bundle ε)).prod * v ε) t ∧
    (l.length + d = y.dim → t = a * c / b * (whole F.cone).against _ y (((l.map (down F).deg).map Test.chern).prod (pure F.cone z)))
  suffices P y.dim v from have ⟨z, q, h⟩ := this; by
    rw [show pure F.cone x = pure F.cone z from test_rat (p := ringChar k) (by rw [dom_whole]; exact rat_of_class F r q)]; simpa using h []
  refine line_induction (P := P) m (fun _ => ⟨0, by simpa using hasClass_zero, fun _ => ⟨0, by simpa using .zero⟩⟩)
    ⟨.single F.cone.B.generic (a : ℂ)⁻¹, ?_, fun l => ⟨degree (.single ((down F).pt y) c) (l.map c₁).prod, ?_, fun len => .symm ?_⟩⟩ ?_ ?_ ?_ ?_
  · rw [e, mul_inv_cancel₀ ha]; exact Word.Basis.hasClass_one (F.map_bijective.2.forall.2 fun y => (down F).pt_mono (F.cone.B.generic_le y))
  · convert loc (l.map c₁).prod using 1
    simp [map_list_prod, Function.comp_def, fun ε : Satake.Sub w => Chow.Sym.lift_c₁ (G := (G.B w k).G) (bundle ε)]; rfl
  · rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, pure_generic, against_prod y (by simpa using len)]
    conv_rhs => rw [← mul_div_cancel₀ c hb, ← f, degree_down, ← Finsupp.smul_single_one, map_smul]
    simp [map_list_prod, Function.comp_def]; field_simp
  · rintro d v v' ⟨z, p, h⟩ ⟨z', q, h'⟩
    exact ⟨z + z', by simpa using hasClass_add .one p q, fun l => have ⟨t, p, e⟩ := h l; have ⟨t', q, f⟩ := h' l
      ⟨t + t', by simpa [mul_add, Finset.sum_add_distrib] using p.add q, fun d => by simp [e d, f d, mul_add]⟩⟩
  · rintro d v t ⟨z, p, h⟩
    exact ⟨t • z, by simpa using hasClass_smul t p, fun l => have ⟨s, p, e⟩ := h l
      ⟨t * s, by simpa [Finset.smul_sum] using p.smul t, fun d => by simp [e d, mul_left_comm t]⟩⟩
  · rintro d v t m ⟨z, p, h⟩
    exact ⟨0, by simpa using hasClass_add (forgets_form m one_ne_zero) p hasClass_zero,
      fun l => ⟨0, by simpa [Finset.mul_sum, mul_left_comm t] using (forgets_form m one_ne_zero).mul (h l).choose_spec.1⟩⟩
  rintro d v g ⟨z, p, h⟩
  refine ⟨chern ((down F).deg g) z, (Trace.Localises.mul (g := g) p fun P => by
    rw [degree_down, degree_down, degree_chern, map_mul (Chow.Sym.map _), Chow.Sym.map_c₁]).congr fun _ => by congr! 2; ring!, fun l => ?_⟩
  rw [show pure F.cone (chern _ z) = Test.chern _ (pure F.cone z) from test_chern (p := ringChar k) (by rw [dom_whole]; simp) _]
  simpa [mul_assoc, add_assoc, add_comm 1] using h (l ++ [g])

theorem exists_isProbe_detector_smul_one [Nonempty ι] (F : G.ConeData (D ++ D.reverse) k) (one : F.q = 1) : ∃ c ≠ (0 : ℂ), HasClassOfMorphism F (F.detector one).z (c • 1 : Mat D D) := by
  obtain ⟨⟨A, probe⟩, dim, -, c, ne, cls⟩ := And.intro (exists_hasClassOfMorphism F rfl (F.detector one).mem) (F.class_detector one)
  obtain ⟨a, ne, h⟩ := forgets_against F ne cls
  have len : (D ++ D.reverse).length = D.length + D.length := by simp
  refine ⟨a⁻¹, inv_ne_zero ne, probe.core, .smul _ .one, fun {z P} d red => ?_⟩
  obtain ⟨Q, r⟩ := exists_reduces (d := D.length) ((bend_mem_iff_isHom (d := 0) probe.hom.flip.keeps rfl).2 probe.hom.flip.cast)
  refine (probe.against d r).trans (sub_eq_zero.1 (eq_zero_of_class F ((degree.flip Q - degree.flip P) ∘ₗ push (down F).pt) (fun j v m x p => sub_eq_zero.2 ?_) z))
  obtain ⟨z, q, d, -⟩ := exists_class F m
  change degree (push (down F).pt x) Q = degree (push (down F).pt x) P
  rw [p.unique q]
  obtain rfl | ne' := eq_or_ne j D.length
  · refine (probe.against (fun y m => by have := d y m; omega) r).symm.trans (HasValue.unique ?_ (red.integral ⟨_, len⟩ q))
    convert (h v (dim ▸ m) z q).smul a⁻¹ using 1
    · simp only [integral_apply, Finset.smul_sum, Trace.tangent, Even.neg_one_pow ⟨_, len⟩, flip_smul, flip_one, Pi.mul_apply, correspondenceCycle, Matrix.smul_apply]
      congr! 1; simp only [Algebra.smul_def]; ring
    · simp [ne]
  obtain e | ⟨y, m⟩ := z.support.eq_empty_or_nonempty
  · simp [Finsupp.support_eq_empty.1 e]
  have := (pure_down F (z := z) (d := y.dim)).2 fun x n => by have := d x n; have := d y m; omega
  have no : (D.length : ℤ) ≠ y.dim := by have := d y m; omega
  rw [r.degree_eq_zero this no, red.degree_eq_zero this no]

end ArthurParameters.Limit
