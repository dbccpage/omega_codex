import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.AveragingHypotheses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Joint
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Fintype α] [Fintype ι] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀}
  {turn : (α → Cover.Model.Special G.n) → P → P} {u v B Z : P → ℝ} {mid : P → P}

section
variable (R : Diagonal.True.Footed C.𝓖 X turn)

def IsBased (u : P → ℝ) : Prop := ∃ v w, R.Comes v ∧ R.Comes w ∧ u = v - w

variable {R}

theorem comes_congr (h : R.Comes u) (e : u = v := by module) : R.Comes v := e ▸ h

theorem cone_congr (h : u ∈ R.map.base.cone) (e : u = v := by module) : v ∈ R.map.base.cone := e ▸ h

theorem comes_zero : R.Comes 0 := comes_congr (R.comes_size.smul le_rfl)

namespace IsBased

theorem of (h : R.Comes u) : IsBased R u := ⟨u, 0, h, comes_zero, (sub_zero _).symm⟩

theorem neg : IsBased R u → IsBased R (-u) | ⟨v, w, a, b, e⟩ => ⟨w, v, b, a, e ▸ neg_sub ..⟩

theorem add : IsBased R u → IsBased R v → IsBased R (u + v) | ⟨_, _, a, b, e⟩, ⟨_, _, c, d, f⟩ => ⟨_, _, a.add c, b.add d, e ▸ f ▸ sub_add_sub_comm ..⟩

theorem sup : IsBased R u → IsBased R v → IsBased R (u ⊔ v) | ⟨_, _, a, b, e⟩, ⟨_, _, c, d, f⟩ => ⟨_, _, (a.add d).sup (b.add c), b.add d, by
  rw [e, f, sup_sub, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]⟩

theorem inf (a : IsBased R u) (b : IsBased R v) : IsBased R (u ⊓ v) := by simpa only [neg_sup, neg_neg] using (a.neg.sup b.neg).neg

theorem exists_above : IsBased R u → ∃ B ∈ R.map.base.cone, B + u ∈ R.map.base.cone ∧ B - u ∈ R.map.base.cone := by
  rintro ⟨v, w, a, b, rfl⟩
  have key {v} (a : R.Comes v) : ∀ᶠ M : ℝ in atTop, v + M • R.size ∈ R.map.base.cone := by
    obtain ⟨v, c, rfl⟩ := a
    obtain ⟨M, l⟩ := Divisors.exists_le c
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 0] with t big z
    refine R.mem_cone.2 ⟨.add ⟨v, c, rfl⟩ (R.comes_size.smul z), fun p => ?_⟩
    change 0 ≤ R.pull v p + t * R.pull majorant p
    obtain ⟨q, e⟩ | e := R.map.isPull.apply p <;> rw [e, e]
    exacts [by linarith [(abs_le.1 (l q)).1, mul_le_mul_of_nonneg_right big (majorant_pos q).le], by simp]
  obtain ⟨M, a, b⟩ := ((key a).and (key b)).exists
  exact ⟨_, add_mem a b, cone_congr (add_mem a a), cone_congr (add_mem b b)⟩

end IsBased

variable (R mid) in
structure IsLow {b : Scales.Band P} (k : List (Scales.LinePolynomialData d b)) (x : Scales.Point b) : Prop where
  core : R.Comes (-x.core)
  flat : x.core ∘ mid = x.core
  bound : ∃ u ∈ R.map.base.cone, u ∘ mid = u ∧ x.core ≤ u
  inner : IsBased R (x.inner k)⁺

end

variable {w : FactorWithLines C.pr C.total X} {s : ℝ} {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} (serves : R.Serves w) (ρ : Rig w s) (c : Pick w)

theorem Rig.length_lineTestList : (ρ.lineTestList c).length = w.spare.length + w.l.length := by simp [lineTestList, spare, ← c.eq]

include serves

theorem Rig.mem_lineTestList {υ} : υ ∈ (ρ.lineTestList c).map (·.υ) ↔ ∃ i, exp s • R.along.υ i = υ := by
  have e : (ρ.lineTestList c).map (·.υ) = (w.spare ++ w.l.map fun x p => (x.1 p).2).map (exp s • ·) := by
    rw [lineTestList, List.map_append, List.map_pmap, List.map_pmap, List.map_append]
    refine congrArg₂ _ ((List.pmap_eq_map (f := id) ..).trans (List.map_id _)) ((List.pmap_eq_map (f := fun x : ((P → C.T.P × ℝ) × ℂ) × Bool => exp s • fun q => (x.1.1 q).2) ..).trans ?_)
    simp [← c.eq]
  rw [e, List.mem_map]
  simp only [List.mem_append, or_comm (a := _ ∈ w.spare)]; simp only [← List.mem_append, serves.lines, exists_exists_eq_and]

theorem Rig.mem_cone : ρ.b.Z ∈ R.map.base.cone := by
  rw [ρ.base]
  refine list_sum_mem (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => R.mem_cone.2 ⟨serves.comes_wall m _ _, fun _ => C.classes.far.nonneg _⟩,
    List.forall_mem_map.2 fun υ m => R.mem_cone.2 ⟨.sup ?_ comes_zero, posPart_nonneg _⟩⟩)
  obtain ⟨υ, mem, rfl⟩ := List.mem_map.1 (show υ ∈ (w.l.map (fun x p => (x.1 p).2) ++ w.spare).map (exp s • ·) by rwa [List.map_append, List.map_map])
  obtain ⟨i, rfl⟩ := (serves.lines υ).1 mem
  exact (R.lines i).1 _

variable {ρ} in
theorem Rig.IsTrue.isLow {x} (h : ρ.IsTrue x) (middle : IsMiddle w mid) : IsLow mid R.toFooted (ρ.lineTestList c) x := by
  have unit {u} (m : u ∈ baseUnits w s) : R.Comes (-u) ∧ ∀ q, u (mid q) = u q := by
    obtain ⟨⟨_, ⟨f, rfl⟩, rfl⟩, g, e⟩ := And.intro m (exists_scale (G := G) (-s))
    obtain ⟨φ, same⟩ : ∃ φ, ∀ c : Grand.Chain (Graph.base G.n), (g • c).G f = c.G φ := ⟨g⁻¹ • f - f 0 • g⁻¹ • Grand.Chain.origin _ - (∫ x, f x) • g⁻¹ • Grand.Test.mirror (Grand.Chain.origin _),
      fun _ => by simp only [Grand.Chain.smul_G, map_sub, LinearMap.map_smul, smul_eq_mul]⟩
    exact ⟨comes_congr (R.unit (-φ)) (funext fun p => by change _ = -(Exact.scale (-s) (C.pr (w.σ p))).det.G f; rw [e, same, map_neg]),
      fun q => by simp only [Function.comp_apply, middle.base]⟩
  have anomaly (p : ℚ) : R.Comes (-fun q => (C.pr (w.σ q)).det.anomaly p) := comes_congr (R.unit _) (funext fun q => map_neg (C.pr (w.σ q)).det.G _)
  have fast : ρ.b.z ∈ R.map.base.cone := ρ.eq.1 ▸ R.mem_cone.2 ⟨comes_congr (((anomaly 2).smul (t := (Real.log 2)⁻¹) (by positivity)).sup comes_zero) (funext fun _ => by
    simp [Choices.fast, Grand.Chain.z, div_eq_inv_mul, mul_max_of_nonneg _ _ (show 0 ≤ (Real.log 2)⁻¹ by positivity)]), w.grid.first.1⟩
  have top : IsBased R.toFooted (Scales.top (ρ.lineTestList c)) := List.foldrRecOn (ρ.lineTestList c) _ (.of comes_zero) fun _ k y m =>
    let ⟨i, e⟩ := (ρ.mem_lineTestList serves c).1 (List.mem_map_of_mem m); .sup (.of (comes_congr ((R.lines i).1 _) e)) k
  have band : R.Comes (-ρ.b.V) := ρ.eq.2.1 ▸ R.neg_band_mem_base w s
  obtain ⟨B, good, holds⟩ | ⟨x, concave, finite⟩ := h
  · obtain ⟨le, u, m, e⟩ := B.shape _ (.head _)
    have core : R.Comes (-B.core) := by simpa only [e, neg_inf] using (((unit (m 0)).1.sup (unit (m 1)).1).sup (unit (m 2)).1).sup (unit (m 3)).1
    refine ⟨core, funext fun q => by change B.core (mid q) = B.core q; simp only [e, Pi.inf_apply, fun i => (unit (m i)).2],
      ⟨_, fast, funext fun q => by simp only [ρ.eq.1, Function.comp_apply, middle.base], le⟩, Eq.subst (funext fun q => ?_)
        (((IsBased.of core).neg.inf ((IsBased.of ((R.mem_cone.1 fast).1.smul zero_le_three)).add top.neg)).sup (.of comes_zero))⟩
    have z : 0 ≤ Scales.top (ρ.lineTestList c) := List.foldrRecOn (ρ.lineTestList c) _ le_rfl fun _ k _ _ => le_sup_of_le_right k
    change max (min (- -B.core q) (3 * ρ.b.z q + -Scales.top _ q)) 0 = max (min (B.core q) (3 * ρ.b.a q - Scales.top (ρ.lineTestList c) q)) 0
    have a : max (ρ.b.a q) 0 = ρ.b.z q := congrFun ρ.b.eq q
    replace z : 0 ≤ Scales.top (ρ.lineTestList c) q := z q
    generalize Scales.top (ρ.lineTestList c) q = t, ρ.b.z q = y, ρ.b.a q = b, B.core q = x at a z
    clear * - a z; grind
  replace unit f := unit ⟨_, ⟨f, rfl⟩, rfl⟩
  have plus f : R.Comes fun q => (C.T.moved C.k (foot w s q)).det.G f := comes_congr (unit (-f)).1 (funext fun _ => by simp)
  have key (a b c : ℝ) : max (-a + b) (-c) = -min (a - b) c := by rw [neg_inf, neg_sub, neg_add_eq_sub]
  have flat {u : _ → ℝ} : (u ∘ foot w s) ∘ mid = u ∘ foot w s := funext fun q => by simp only [Function.comp_apply, middle.base]
  refine ⟨comes_congr (((R.neg_band_mem_base w s).add (((plus (Boxes.margin _ x.m)).smul (Rat.cast_nonneg.2 x.pos.le)).sup comes_zero)).sup (unit (Boxes.legOver x.v).val).1)
      (funext fun _ => key ..), flat,
    ⟨_, R.mem_cone.2 ⟨(plus (Boxes.legOver x.v).val).sup comes_zero, le_sup_right⟩, flat (u := fun q => max ((C.T.moved C.k q).det.G _) 0), fun _ => min_le_of_right_le (le_max_left ..)⟩,
    .sup ?_ (.of comes_zero)⟩
  simpa [Scales.Point.inner, Scales.strict, sub_eq_add_neg] using (IsBased.of band).neg.add top.neg

omit serves

variable (mid) in
structure IsSlow (U A : P → ℝ) (M : ℕ) (ϰ : ℝ) (H : (convex P).Convex) : Prop where
  small : ϰ ∈ Set.Ioc 0 1
  large : majorant + majorant ∘ mid ≤ ϰ • H.1
  le : H.1 ≤ A
  above : IsConvex (H.1 - (2 : ℝ) • U - majorant ∘ mid)
  middle : IsConvex ((2 : ℝ) • H.1 - H.1 ∘ mid)
  killer : IsConvex ((M : ℝ)⁻¹ • H.1 - ϰ • A ∘ mid)
  twice : H.1 ∘ mid ≤ (2 : ℝ) • H.1

theorem exists_slow (inscribes : X.NearlyContainsPolytopes) (pulls : Exact.Pulls mid) (idem : ∀ q, mid (mid q) = mid q) {U : P → ℝ} (cU : IsConvex U) {M : ℕ} (pos : 0 < M) :
    ∃ A, IsConvex A ∧ ∀ L : (convex P).Convex, ∃ L' : (convex P).Convex, (∃ k : ℝ, L'.1 = L.1 + k • majorant + (L.1 ∘ mid + k • majorant ∘ mid)) ∧
      ∀ ν > (0 : ℝ), ∃ H, IsSlow mid U A M (4 * M)⁻¹ H ∧ L.1 ∈ Deg H ∧
      IsConvex ((2 : ℝ) • (U + U ∘ mid) + (4 * M + 2 : ℝ) • (majorant + majorant ∘ mid) + ν • L'.1 - H.1) := by
  obtain ⟨n, _, ⟨t, ne, rfl⟩, near⟩ := inscribes cU 1 one_pos
  obtain ⟨u, unit, low⟩ : ∃ u ∈ Grand.Limit.units P, ∀ p, u p - majorant p ≤ U p :=
    ⟨_, X.unit n ne.choose, fun p => by linarith [(near p).1, t.le_sup' (X.val n p) ne.choose_spec]⟩
  have cm : IsConvex (majorant (P := P)) := Divisors.majorant_mem
  have M1 : (1 : ℝ) ≤ M := mod_cast pos
  have m0 (p : P) := mul_pos (one_pos.trans_le M1) (majorant_pos p)
  obtain ⟨V, cV, eV⟩ : ∃ V, IsConvex V ∧ ∀ p, V p = 2 * (U p - u p) + 4 * M * majorant p :=
    ⟨_, ((cU.add (.of_unit (neg_mem unit))).const_mul zero_le_two).add (cm.const_mul (c := 4 * M) (by positivity)), fun _ => rfl⟩
  have both {u} (c : IsConvex u) : IsConvex fun p => u p + u (mid p) := c.add (pulls c)
  refine ⟨_, both (cV.add (cm.const_mul zero_le_three)), fun L => ?_⟩
  obtain ⟨k, bound⟩ := Divisors.exists_le L.2
  have cL := IsConvex.add L.2 (cm.const_mul (abs_nonneg k))
  refine ⟨⟨_, both cL⟩, ⟨|k|, rfl⟩, fun ν ν0 => ?_⟩
  obtain ⟨y, y0, less, tiny⟩ := ((eventually_le_nhds ν0).and (Hall.Angles.Ordinary.small_mul (2 * |k|) one_pos)).exists_gt
  have range (p) : y * (L.1 p + |k| * majorant p) ∈ Set.Icc 0 (majorant p) := by
    have := abs_le.1 ((bound p).trans (mul_le_mul_of_nonneg_right (le_abs_self k) (majorant_pos p).le))
    exact ⟨mul_nonneg y0.le (by linarith), by nlinarith [majorant_pos p]⟩
  have rest := cV.add (cm.const_mul zero_le_two)
  have cY := rest.add (cL.const_mul y0.le)
  refine ⟨⟨_, both cY⟩, ⟨⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, fun p => (le_inv_mul_iff₀ (by positivity)).2 ?_, fun p => ?_,
    (((((IsConvex.of_unit (neg_mem unit)).const_mul zero_le_two).add (cm.const_mul (c := 4 * M + 2) (by positivity))).add (cL.const_mul y0.le)).add (pulls ((cV.add cm).add (cL.const_mul y0.le)))).congr
      fun p => by dsimp; rw [eV p]; ring, (cY.const_mul zero_le_two).congr fun p => by dsimp; rw [idem]; ring,
    (((cY.add (pulls (cL.const_mul y0.le))).add ((pulls (cV.add cm)).const_mul (c := 2⁻¹) (by simp))).const_mul (c := (M : ℝ)⁻¹) (by positivity)).congr
      fun p => by dsimp; rw [idem]; field_simp; ring, fun p => by dsimp; rw [idem]; linarith [eV p, (range p).1, low p, m0 p]⟩, ⟨y⁻¹, ?_⟩,
    (both (((IsConvex.of_unit unit).const_mul zero_le_two).add (cL.const_mul (sub_nonneg.2 less)))).congr fun p => by dsimp; rw [eV, eV]; ring⟩
  · dsimp; rw [eV, eV]; linarith [(range p).1, (range (mid p)).1, low p, low (mid p)]
  · dsimp; linarith [(range p).2, (range (mid p)).2]
  have key := ((rest.add (pulls cY)).const_mul (inv_pos.2 y0).le).add (cm.const_mul (abs_nonneg k))
  exact ⟨((key.add L.2).add L.2).congr fun p => by dsimp; field_simp; ring, key.congr fun p => by dsimp; field_simp; ring⟩

variable (R mid) in
structure IsFast {b : Scales.Band P} (k : List (Scales.LinePolynomialData d b)) (x : Scales.Point b) (r : ℝ) (M : ℕ) (Z : P → ℝ) (t : ℝ) : Prop where
  pos : 0 < t
  core : x.core ∘ mid = x.core
  mem : Z ∈ R.map.base.cone
  above : Z - b.Z ∈ R.map.base.cone
  ends : Z - r • ∑ i, |R.along.υ i| ∈ R.map.base.cone
  ample : ∃ ν > (0 : ℝ), Z - ν • R.size ∈ R.map.base.cone
  small : ∀ g ∈ [x.core, x.inner k, x.core ⊓ x.inner k], (M : ℝ)⁻¹ • Z + t • g⁺ ∈ R.map.base.cone ∧ (M : ℝ)⁻¹ • Z - t • g⁺ ∈ R.map.base.cone
  flat : ∃ B ∈ R.map.base.cone, B ∘ mid = B ∧ Z - B ∈ R.map.base.cone ∧ (convex P).Dominates ((M : ℝ)⁻¹ • B) (t • x.core⁺)

variable (R) in
theorem ends_mem : ∑ i, |R.along.υ i| ∈ R.map.base.cone :=
  sum_mem fun i _ => R.mem_cone.2 ⟨.sup (comes_congr ((R.lines i).1 1)) (comes_congr ((R.lines i).1 (-1))), abs_nonneg _⟩

theorem IsLow.exists_fast {b : Scales.Band P} {k : List (Scales.LinePolynomialData d b)} {x} (h : IsLow mid R.toFooted k x) (base : b.Z ∈ R.map.base.cone) {r : ℝ} (r0 : 0 ≤ r) {M : ℕ} (pos : 0 < M)
    (m₄ : v ∈ R.map.base.cone) : ∃ B ∈ R.map.base.cone, B - v ∈ R.map.base.cone ∧ ∀ ν > (0 : ℝ), IsFast mid R k x r M (b.Z + r • ∑ i, |R.along.υ i| + ν • B) ((M : ℝ)⁻¹ * ν) := by
  have core : IsBased R.toFooted x.core⁺ := .sup (neg_neg x.core ▸ (IsBased.of h.core).neg) (.of comes_zero)
  obtain ⟨⟨B₁, m₁, k₁⟩, B₂, m₂, k₂⟩ := And.intro core.exists_above h.inner.exists_above
  obtain ⟨⟨B₃, m₃, k₃⟩, u, mem, flat, le⟩ := And.intro (Eq.subst (motive := IsBased _) (sup_inf_right x.core (x.inner k) 0).symm (core.inf h.inner)).exists_above h.bound
  have part := h.core.sup comes_zero; have cu := (R.mem_cone.1 mem).1
  have m₀ : -x.core ⊔ 0 + (u + -x.core) ∈ R.map.base.cone := R.mem_cone.2 ⟨part.add (cu.add h.core), add_nonneg le_sup_right (sub_nonneg.2 le)⟩
  have first := R.mem_cone.2 ⟨R.comes_size, R.size_nonneg⟩; have size := add_mem first m₄; have ends := R.map.base.cone.smul_mem r0 (ends_mem R)
  have all := add_mem (add_mem m₁ m₂) m₃
  refine ⟨_, add_mem (add_mem size m₀) all, cone_congr (add_mem (add_mem first m₀) all), fun ν ν0 => ?_⟩
  have times {u} (m : u ∈ R.map.base.cone) := R.map.base.cone.smul_mem ν0.le m
  have more {u} (m : u ∈ R.map.base.cone) := add_mem (add_mem base ends) (times m)
  have small {u} (m : u ∈ R.map.base.cone) := R.map.base.cone.smul_mem (inv_nonneg.2 M.cast_nonneg) (more (add_mem (add_mem size m₀) m))
  have whole := add_mem (add_mem size m₀) all
  refine ⟨by positivity, h.flat, more whole, cone_congr (add_mem ends (times whole)), cone_congr (add_mem base (times whole)), ⟨ν, ν0, cone_congr (more (add_mem m₄ (add_mem m₀ all)))⟩, ?_,
    _, times m₀, show ν • (-(x.core ∘ mid) ⊔ 0 + (u ∘ mid + -(x.core ∘ mid))) = _ by rw [h.flat, flat], cone_congr (more (add_mem size all)), ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨k₁.imp (fun m => cone_congr (small (add_mem (add_mem m m₂) m₃))) fun m => cone_congr (small (add_mem (add_mem m m₂) m₃)),
      k₂.imp (fun m => cone_congr (small (add_mem (add_mem m₁ m) m₃))) fun m => cone_congr (small (add_mem (add_mem m₁ m) m₃)),
      k₃.imp (fun m => cone_congr (small (add_mem (add_mem m₁ m₂) m)) (by rw [posPart_def]; module)) fun m => cone_congr (small (add_mem (add_mem m₁ m₂) m)) (by rw [posPart_def]; module), nofun⟩
  rw [smul_smul]
  refine dominates_smul ⟨((part.add part).add cu).convex.congr fun p => ?_, ((h.core.add h.core).add cu).convex.congr fun p => ?_⟩ (by positivity)
  all_goals simp only [posPart_def, Pi.add_apply, Pi.sub_apply, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]; generalize x.core p = a, u p = b; clear * -; grind

theorem IsFast.isApt {b : Scales.Band P} {k : List (Scales.LinePolynomialData d b)} {x r M t U A ϰ H D N} (f : IsFast mid R k x r M Z t) (h : IsSlow mid (U + b.U) A M ϰ H) (cU : IsConvex U)
    (pulls : Exact.Pulls mid) (slow : ∀ m ∈ D, 0 ≤ m ∧ (convex P).Dominates H.1 m) (o : N ∈ Set.Icc 1 M) :
    IsApt R.toFooted H.1 Z (t • (x.core ⊓ x.inner k)⁺) D N b fun j : Bool => t • (cond j x.core (x.inner k))⁺ := by
  have cv {u} (m : u ∈ R.map.base.cone) : IsConvex u := R.map.base.convex m
  have le {u v} (m : u - v ∈ R.map.base.cone) : v ≤ u := sub_nonneg.1 (R.mem_cone.1 m).2
  have small {N : ℕ} (o : N ∈ Set.Icc 1 M) (g m) : (N : ℝ)⁻¹ • Z + t • g⁺ ∈ R.map.base.cone ∧ (N : ℝ)⁻¹ • Z - t • g⁺ ∈ R.map.base.cone :=
    have more := R.map.base.cone.smul_mem (sub_nonneg.2 (inv_anti₀ (Nat.cast_pos.2 o.1) (Nat.cast_le (α := ℝ) |>.2 o.2))) f.mem
    (f.small g m).imp (cone_congr <| add_mem more ·) (cone_congr <| add_mem more ·)
  have one (g m) := small ⟨le_rfl, o.1.trans o.2⟩ g m
  simp only [Nat.cast_one, inv_one, one_smul] at one
  have cm : IsConvex (majorant ∘ mid) := pulls Divisors.majorant_mem
  refine ⟨H.2, ⟨ϰ, h.small.1, (le_add_of_nonneg_right fun _ => (majorant_pos _).le).trans h.large⟩,
    ⟨((h.above.add cm).add (cU.const_mul zero_le_two)).congr fun _ => by dsimp; ring, cv f.above⟩, f.mem, f.ample.imp fun _ => .imp_right le,
    ⟨smul_nonneg f.pos.le (posPart_nonneg _), (one _ (by simp)).imp cv cv⟩, slow, fun j => ?_⟩
  have m : cond j x.core (x.inner k) ∈ [x.core, x.inner k, x.core ⊓ x.inner k] := by cases j <;> simp
  exact ⟨⟨smul_le_smul_of_nonneg_left (posPart_mono (by cases j; exacts [inf_le_right, inf_le_left])) f.pos.le, le (one _ m).2⟩, (one _ m).2, (small o _ m).imp cv cv⟩

end FormsAsCovers.Summit.Far.Short
