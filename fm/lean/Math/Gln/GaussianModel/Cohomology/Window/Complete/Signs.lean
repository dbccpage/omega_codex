import Gln.GaussianModel.Cohomology.Window.Complete.Series
import Gln.GaussianModel.Cohomology.Window.Ray.LongWindow
import Gln.GaussianModel.Cohomology.Window.Ray.Exact
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function Filter Topology Finset
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R]

theorem exists_size_freeOn (g : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (V : Type) [AddCommGroup V] [Module k V] [Module R V]
    [IsScalarTower k R V] [Module.Finite R V] [Module.Projective R V], (X.freeOn R V g).IsSheaf ∧ (X.freeOn R V g).size = C * rdim R V ∧
      (X.freeOn R V g).cl = rdim R V • ClassSpace.twist g 1 :=
  ⟨∑ n ∈ range X.width, ∑ i ∈ range X.width, X.O.h i (n • X.pol + g), by positivity, fun R _ _ _ _ V _ _ _ _ _ _ =>
    have c : X.Coherent X.O := .of_finite
    ⟨(Rep.isSheaf_times V c).twist g, by simp only [Rep.size, Rep.total, Rep.dimH_twist (X.O.times R V), Rep.dimH_times (R := R) V c, sum_mul],
      by rw [← ClassSpace.twist_cl g (X.O.times R V), ClassSpace.cl_times c, map_smul, ClassSpace.ord_O]⟩⟩

theorem exists_halving {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {Q : ℝ → E → Prop} (h : ∀ x r, 0 < r → ‖x‖ ≤ r → ∃ y, ‖x - y‖ ≤ r / 2 ∧ Q r y) {x : E} {r : ℝ}
    (pos : 0 < r) (l : ‖x‖ ≤ r) : ∃ y : ℕ → E, HasSum y x ∧ ∀ n, Q (r * (1 / 2) ^ n) (y n) := by
  choose! g near q using h
  obtain ⟨z, rfl, succ⟩ : ∃ z : ℕ → E, z 0 = x ∧ ∀ n, z (n + 1) = z n - g (z n) (r * (1 / 2) ^ n) :=
    ⟨fun n => n.rec x fun n z => z - g z (r * (1 / 2) ^ n), rfl, fun _ => rfl⟩
  have b (n) : ‖z n‖ ≤ r * (1 / 2) ^ n := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ]; exact (near _ _ (by positivity) ih).trans_eq (by ring)
  have s := (Summable.of_norm_bounded (summable_geometric_two.mul_left r) b).hasSum
  exact ⟨_, by simpa only [succ, sub_sub_cancel, sum_range_one] using s.sub ((hasSum_nat_add_iff' 1).2 s), fun n => q _ _ (by positivity) (b n)⟩

namespace Long
variable [X.IsSmooth] {σ : Type} [Fintype σ] [LinearOrder σ] {S : X.System σ} {n : ℕ} (L : Long S n)

theorem exists_reach_sheaf (d : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (M : X.Rep R), M.IsSheaf → M.Regular S.deg (d + S.deg) →
    L.window.Reach (C * M.size) (ClassSpace.twist d M.cl) := by
  choose C pos b using fun i : Set.Ioc 0 (n : ℤ) => Rep.exists_total_le (i.1 • S.deg + d)
  refine ⟨∑ i, C i, sum_nonneg fun i _ => pos i, fun R _ _ _ _ M s reg => ?_⟩
  have good (i : ℤ) (l : 0 < i) : (M.twist d).Good (i • S.deg) := by
    obtain ⟨i, rfl⟩ := Int.eq_succ_of_zero_lt l
    exact Mod.good_twist.2 ((congrArg M.Good (by module)).mp (reg i))
  let e (i : Set.Ioc 0 (n : ℤ)) := (LinearEquiv.ofBijective _ (Rep.bijective_toCohomology_part (good i i.2.1))).symm
  have fin (i : Set.Ioc 0 (n : ℤ)) : Module.Finite R ((M.twist d).Part (i.1 • S.deg)) := have := (s.twist d).finite 0 (i.1 • S.deg); .equiv (e i)
  have proj (i : Set.Ioc 0 (n : ℤ)) : Module.Projective R ((M.twist d).Part (i.1 • S.deg)) := have := (s.twist d).projective 0 (i.1 • S.deg); .of_equiv (e i)
  obtain ⟨V, f, r, ⟨E⟩⟩ := Ray.exists_restricts S n (M.twist d)
  obtain ⟨a, c⟩ := L.restricts (s.twist d) good r
  refine ⟨V, .equiv E.symm, .of_equiv E.symm, a, ?_, c.trans (ClassSpace.twist_cl ..).symm⟩
  rw [realModuleDim_congr E, realModuleDim_pi, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← Rep.dimH_of_good (good i i.2.1), Rep.dimH_twist]
  exact (Rep.dimH_le_total ..).trans (b i R M s)

theorem regular_freeOn (L : Long S n) (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] (d : X.G) : (X.freeOn R V (-d)).Regular S.deg (d + S.deg) :=
  fun i => Mod.good_twist.2 (by apply GaussianCohomology.ClassSpace.Line.good_copies; exact (congrArg X.O.Good (by module)).mp (L.spans.veryAmple.good (n := i + 1) (by omega)))

theorem exists_reach_one : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R], AllRanks R → ∀ c ≥ (0 : ℝ), L.window.Reach (C * c) (c • 1 : ClassSpace X R) := by
  obtain ⟨C, p, h⟩ := L.exists_reach_sheaf 0
  obtain ⟨D, q, f⟩ := exists_size_freeOn (-0 : X.G)
  refine ⟨C * D, by positivity, fun R _ _ _ _ all c pos => ?_⟩
  obtain ⟨m, l⟩ := exists_nat_gt c
  have : (0 : ℝ) < m := by linarith
  obtain ⟨e, he⟩ := all (c / m) ⟨by positivity, (div_le_one this).2 l.le⟩
  have dim : rdim R (Fin m → R ∙ e) = c := by simp [he, mul_div_cancel₀ _ this.ne']
  obtain ⟨s, a, b⟩ := f R (Fin m → R ∙ e)
  exact (h R _ s (L.regular_freeOn _ 0)).mono (by rw [a, dim, mul_assoc]) (by rw [b, dim]; simp)

theorem exists_signs : ∃ d, ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (E : X.Rep R), E.Standard → ∀ x, x = E.cl ∨ x = -E.cl →
    ∃ c ∈ Set.Icc 0 (C * E.size), L.window.Reach (C * E.size) (c • 1 + ClassSpace.twist d x) := by
  have ample := L.spans.veryAmple.polarises.ample
  obtain ⟨m, reg⟩ := (Rep.eventually_regularFrom X.ample_pol X.ample_pol (.inr ample) 0 0).exists
  generalize 0 + m • X.pol = g at reg
  obtain ⟨d, hd⟩ : ∃ d, g + Fintype.card σ • S.deg = d := ⟨_, rfl⟩
  have hd' : g + (Fintype.card σ + 1) • S.deg = d + S.deg := by rw [← hd]; module
  obtain ⟨C, pC, reach⟩ := L.exists_reach_sheaf d
  obtain ⟨D, pD, free⟩ := exists_size_freeOn (-d)
  obtain ⟨T, pT, total⟩ := Rep.exists_total_le d
  refine ⟨d, C * (D * T) + C + T, by positivity, fun R _ _ _ _ E st => ?_⟩
  obtain ⟨M, like, reg⟩ : ∃ M : X.Rep R, E.Like M ∧ M.Regular S.deg g := ⟨_, E.like_H, fun i => (reg R E st i).good⟩
  have s := like.isSheaf (st.isSheaf X.ample_pol)
  have := M.size_nonneg
  have p : 0 ≤ C * (D * T) * M.size ∧ 0 ≤ C * M.size ∧ 0 ≤ T * M.size := by refine ⟨?_, ?_, ?_⟩ <;> positivity
  rw [like.size, like.cl]
  rintro _ (rfl | rfl)
  · exact ⟨0, ⟨le_rfl, by positivity⟩, (reach R M s (hd' ▸ reg.add _)).mono (by linarith) (by rw [zero_smul, zero_add])⟩
  have good : M.Good d := hd ▸ reg _
  let e := (LinearEquiv.ofBijective _ (Rep.bijective_toCohomology_part good)).symm
  have : Module.Finite R (M.Part d) := have := s.finite 0 d; .equiv e
  have : Module.Projective R (M.Part d) := have := s.projective 0 d; .of_equiv e
  have dim : rdim R (M.Part d) ≤ T * M.size := (Rep.dimH_of_good good).ge.trans ((Rep.dimH_le_total ..).trans (total R M s))
  obtain ⟨sheaf, size, cl⟩ := free R (M.Part d)
  have first := hd' ▸ L.regular_freeOn (R := R) (M.Part d) d
  obtain ⟨f, span⟩ : ∃ f : X.freeOn R (M.Part d) (-d) ⟶ M, M.spanDeg {g + Fintype.card σ • S.deg} ≤ f.hom.range := ⟨M.fromFree .id, Mod.spanDeg_le.2 <| by
    rintro _ rfl m h; exact ⟨_, (M.fromFree_tmul (g := d) .id 1 ⟨m, hd ▸ h⟩).trans (one_smul ..)⟩⟩
  generalize X.freeOn R (M.Part d) (-d) = N at *
  have short : (Rep.ker f).Short N M := .of_shortExact (Rep.fromKer f) f <| .ker <| Mod.null_of_ray (M := .coker f.mod) (g := d) ample fun i => Mod.quot_deg_eq_bot fun m h =>
    span (reg.mem_spanDeg (n := Fintype.card σ + i) (by omega) (by omega) (M.mem_of_eq h (by rw [← hd]; module)))
  have ker := short.isSheaf₁ sheaf s
  have r : (Rep.ker f).Regular S.deg (d + S.deg) := hd' ▸ reg.ker ample (by omega) f.mod first fun m h => span (reg.mem_spanDeg (by omega) (by omega) h)
  refine ⟨rdim R (M.Part d), ⟨realModuleDim_nonneg, by linarith⟩, (reach R _ ker r).mono ?_ ?_⟩
  · grw [short.size₁ sheaf s, size, dim]; linarith
  · rw [eq_sub_of_add_eq (short.cl ker s).symm, cl, map_sub, map_smul, ClassSpace.twist_twist, add_neg_cancel, ClassSpace.twist_zero, map_neg, sub_eq_add_neg]

theorem exists_reach_twist : ∃ d, ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ (F R N : Type) [Ring F] [Algebra k F] [Norm F] [Neumann F] [Ring R] [Algebra k R] [Norm R] [Neumann R]
    [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k F R N), AllRanks F → ∀ (x : ClassSpace X R) (r : ℝ), 0 < r → ‖x‖ ≤ r →
      L.window.Reach (D * r) ((C * r) • 1 + ClassSpace.map P.right (ClassSpace.twist d x)) := by
  obtain ⟨d, C, pC, signs⟩ := L.exists_signs
  obtain ⟨D, pD, one⟩ := L.exists_reach_one
  refine ⟨d, 4 * (C + 1), by positivity, (D + 1) * (4 * (C + 1)), by positivity, fun F R N _ _ _ _ _ _ _ _ _ _ _ _ P all x r pos l => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : ClassSpace X R →L[ℝ] ClassSpace X N, ∀ x, ClassSpace.map P.right (ClassSpace.twist d x) = T x := ⟨ClassSpace.map P.right ∘L ClassSpace.twist d, fun _ => rfl⟩
  have one := one N (all.map P.left)
  let Q (r : ℝ) : Set (ClassSpace X R) := {y | L.window.Reach ((D + 1) * r) (r • 1 + T y)}
  have mono {r s} (l : r ≤ s) : Q r ⊆ Q s := fun y h => (Reach.add h (one (s - r) (by linarith))).mono (by linarith) (by module)
  have add {r s x y} (a : x ∈ closure (Q r)) (b : y ∈ closure (Q s)) : x + y ∈ closure (Q (r + s)) :=
    map_mem_closure₂ continuous_add a b fun _ a _ b => (Reach.add a b).mono (by linarith) (by rw [map_add]; module)
  have smul {E : X.Rep R} (st : E.Standard) {y} (e : y = E.cl ∨ y = -E.cl) {a : ℝ} (pos : 0 ≤ a) : a • y ∈ closure (Q (a * (C * E.size))) := by
    obtain ⟨c, ⟨p, l⟩, h⟩ := signs R E st y e
    have := E.size_nonneg
    refine mem_closure_of_tendsto (((tendsto_nat_floor_mul_div_atTop pos).comp tendsto_natCast_atTop_atTop).smul_const y) ((eventually_gt_atTop 0).mono fun m pm => ?_)
    have q := Reach.sum fun _ : Fin ⌊a * m⌋₊ => h.divide P all pm
    simp only [Fin.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv, map_add, map_smul, ClassSpace.map_one, hT] at q
    have lt : (⌊a * m⌋₊ / m : ℝ) ≤ a := (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity))
    have pt : (0 : ℝ) ≤ ⌊a * m⌋₊ / m := by positivity
    dsimp only [comp_apply]
    generalize (⌊a * m⌋₊ / m : ℝ) = t at q lt pt
    exact mono (r := t * (C * E.size)) (by gcongr) ((q.add (one (t * (C * E.size - c)) (mul_nonneg pt (sub_nonneg.2 l)))).mono
      (by linarith [show 0 ≤ D * t * c by positivity]) (by rw [map_smul]; module))
  obtain ⟨y, sum, h⟩ := exists_halving (Q := fun r y => y ∈ Q (2 * (C + 1) * r)) (fun x r pos l => by
    obtain ⟨c, st, near, size⟩ := ClassSpace.exists_approx x (half_pos pos)
    have : (c.sum fun E a => a • E.cl) ∈ closure (Q (C * c.sum fun E a => |a| * E.size)) := by
      rw [Finsupp.mul_sum, Finsupp.sum, Finsupp.sum]
      generalize c.support = s at st
      induction s using Finset.cons_induction with
      | empty => exact subset_closure ((one 0 le_rfl).mono (by simp) (by simp))
      | cons E s _ ih =>
        rw [forall_mem_cons] at st
        rw [sum_cons, sum_cons, mul_left_comm]
        refine add ?_ (ih st.2)
        obtain e | e := abs_choice (c E)
        exacts [by simpa only [e] using smul st.1 (.inl rfl) (abs_nonneg (c E)), by simpa only [e, neg_smul_neg] using smul st.1 (.inr rfl) (abs_nonneg (c E))]
    obtain ⟨y, a, b⟩ := mem_closure_iff.1 this {y | ‖x - y‖ < r / 2} (isOpen_lt (by fun_prop) continuous_const) near
    exact ⟨y, le_of_lt a, mono (by grw [size, l]; nlinarith) b⟩) pos l
  have geo := (hasSum_geometric_two.mul_left r).mul_left (2 * (C + 1))
  exact (Reach.series h (geo.mul_left (D + 1)) ((geo.smul_const 1).add (T.hasSum sum))).mono (by linarith) (by rw [hT]; module)

theorem exists_reach : ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ (F R N : Type) [Ring F] [Algebra k F] [Norm F] [Neumann F] [Ring R] [Algebra k R] [Norm R] [Neumann R]
    [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k F R N), AllRanks F → ∀ x : ClassSpace X R, ‖x‖ ≤ ε → L.window.Reach 2⁻¹ (c • 1 + ClassSpace.map P.right x) := by
  obtain ⟨d, C, pC, D, pD, h⟩ := L.exists_reach_twist
  obtain ⟨T, pT, b⟩ := ClassSpace.exists_norm_twist_le (-d)
  refine ⟨C * (2⁻¹ / D), by positivity, 2⁻¹ / D / (T + 1), by positivity, fun F R N _ _ _ _ _ _ _ _ _ _ _ _ P all x l => ?_⟩
  rw [le_div_iff₀ (by positivity)] at l
  exact (h F R N P all (ClassSpace.twist (-d) x) (2⁻¹ / D) (by positivity) (by linarith [b R x, norm_nonneg x])).mono (mul_div_cancel₀ _ pD.ne').le (by simp)

end Long
end GaussianCohomology.Window
