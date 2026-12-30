import Gln.GaussianModel.ArthurParameters.Trace.Limit.SubvarietyMorphism

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Limit
open RamanujanBound Variety Chow Satake Cartan
open Trace (HasClass bundle)
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {C : Cartan ι}
  {G : Chevalley C n} {D w : List C.Node} (F : G.ConeData w k)

theorem value_Δ : ∃ r : ℝ, 0 < r ∧ HasValue (spec F) (Δ C) ((-1) ^ (positive C).card * r) := by
  refine ⟨∏ α ∈ positive C, F.q * -F.ξ (α.wt, 0), Finset.prod_pos fun α m => mul_pos (mod_cast Nat.pos_of_ne_zero F.q_ne_zero)
    (neg_pos.2 (mod_cast F.contracts.root (a := ⟨α, 0⟩) (by simpa [positive, AffRoot.Pos] using m))), ?_⟩
  rw [Complex.ofReal_prod, ← Finset.prod_neg]
  exact Finset.prod_hom_rel (r := HasValue (spec F)) .one fun α _ _ => .mul (by simpa [Word.Basis.cls] using value_cls F (α.wt, 0))

theorem exists_eigenvectorSplitting [Nonempty ι] (hw : w = D ++ D.reverse) {x : Mat D D} (prim : IsPrimitive x) {l}
    (hl : ∀ ε : Satake.Sub w, Trace.bundle ε F.lam = l (walk D ε.1)) {c s : ℝ} (abs : |s| = 1) (pos : 0 < s * c)
    (low : ∀ j < (positive C).card, moment l x j = 0) (top : moment l x (positive C).card = (c : ℂ) • Δ C) :
    ∃ m : F.cone.EigenvectorSplitting, ∑ d ∈ m.weights, |m.mass d| ≤ Fintype.card (Satake.Sub D) ^ 2 ∧ m.Positive (positive C).card ∧
      (∃ z ∈ on (F.cone.B.zeros F.cone.core), (∀ y ∈ z.support, y.dim = D.length) ∧ Trace.HasClass (push F.map.pt z) (correspondenceCycle x w) ∧
        (m.x.sum fun a r => r • (whole F.cone).gen (.trivial ℂ Unit ℂ) (F.cone.point a.1) 1) = pure F.cone z) ∧
      ∀ y (A : Mat D D), HasClassOfMorphism F y A → x * A * x = (s * m.profile y : ℂ) • x := by
  classical
  have reg := isRegular_spec F
  have len : w.length = D.length + D.length := by simp [hw]
  obtain ⟨⟨h, a, poly⟩, φ, forget, gen, deg⟩ := And.intro (exists_polynomials F) (exists_forget F.cone)
  obtain ⟨S, r, hS, small, rank⟩ := exists_ranks reg prim
  let e (y : C.AffWeyl) : ℤ := -⌊(val (spec F) (l y)).re⌋
  have wt (ε : Satake.Sub w) : HasValue (spec F) (l (walk D ε.1)) (-e (walk D ε.1)) ∧ weight F ε F.cone.lam = -e (walk D ε.1) := by
    have := hl ε ▸ value_bundle F ε F.lam
    rw [show F.cone.lam = F.map.deg F.lam from F.smul_lam]; simp [e, this.eq, this]
  have reach {y} (m : y ∈ S) : ∃ ε : Satake.Sub w, walk D ε.1 = y := by
    obtain ⟨ε, rfl⟩ := (hS y).1 m
    exact ⟨⟨ε.1 ++ ε.1, by simp [len]⟩, by simp⟩
  let mass (d : ℤ) := ∑ y ∈ S with e y = d, r y
  have moments (j : ℕ) : HasValue (spec F) (moment l x j) ((-1) ^ j * (∑ d ∈ S.image e, mass d * (d : ℝ) ^ j : ℝ)) := by
    convert value_moment reg prim.hom (l := fun y => if y ∈ S then l y else 0) (e := fun y => if y ∈ S then -e y else 0) (n := j)
      (fun y => by split_ifs with m; exacts [(reach m).elim fun ε p => p ▸ (wt ε).1, .zero]) (rank _) using 1
    · simp [moment, hS]
    rw [← S.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem e]
    simp only [mass, Finset.sum_mul, Complex.ofReal_sum, Finset.mul_sum]; congr! 2 with d _ y m
    simp [Finset.mem_filter.1 m, neg_pow (d : ℂ), mul_left_comm]
  have first : 0 < s * ∑ d ∈ S.image e, mass d * (d : ℝ) ^ (positive C).card := by
    obtain ⟨t, lt, v⟩ := value_Δ F
    have := (moments _).unique (top ▸ v.smul c)
    rw [smul_eq_mul, mul_left_comm (c : ℂ), mul_right_inj' (by simp), ← Complex.ofReal_mul, Complex.ofReal_inj] at this
    rw [this, ← mul_assoc]; positivity
  have parts (d : ℤ) : ∃ f, (∀ ε : Satake.Sub w, walk w ε.1 = 1 →
      atPoint (weight F ε) f = if e (walk D ε.1) = d then val (spec F) (correspondenceCycle x w ε) • a • h ^ D.length else 0) ∧
      ∀ y (A : Mat D D) (b : ℂ), HasClassOfMorphism F y A → x * A * x = b • x → F.cone.degree y (twists _ _ f (.of _ F.cone.stack.O)) = mass d * b := by
    have v := hasValue_bend_weigh reg hw prim.hom fun y => if e y = d then 1 else 0
    have pairs := pairs_weigh prim hw (rank fun y => if e y = d then 1 else 0)
    obtain ⟨Y, mem, same⟩ := exists_lower reg hw v D.length fun d ψ a l => by
      simpa using pairs d (by omega) ψ 0 a (by simpa using prim.negative a (by omega)) fun _ => rfl
    obtain ⟨⟨f, p, q⟩, z, cls, dim, -⟩ := And.intro (poly _ Y mem) (exists_class F mem)
    refine ⟨f, fun ε c => by simp [p, (same ε c).eq], fun y A b probe eq => ?_⟩
    have m := (bend_mem_iff_isHom (d := 0) probe.hom.flip.keeps hw).2 probe.hom.flip.cast
    obtain ⟨P, red⟩ := exists_reduces (d := D.length) m
    rw [deg y probe.core, ← q z cls, probe.against (fun y m => by have := dim y m; omega) red]
    obtain ⟨t, const⟩ := forms_zero (r := integral w (Y * correspondenceCycle (Satake.flip A) w)) (by simpa [len] using integral_mem (mul_mem_word mem m rfl))
    refine ((red.integral ⟨_, len⟩ cls).unique (const ▸ HasValue.one.smul t)).trans (((HasValue.one (φ := spec F)).smul t).unique ?_)
    have (ε : Satake.Sub w) : HasValue (spec F) ((Y ε - correspondenceCycle (weigh (fun y => if e y = d then 1 else 0) x) w ε) * correspondenceCycle (Satake.flip A) w ε / euler w ε.1) 0 := by
      by_cases z : correspondenceCycle (Satake.flip A) w ε = 0
      · simpa [z] using .zero
      obtain ⟨u, ne, hu⟩ := reg.walls w ε.1 1
      simpa [euler, Algebra.smul_def] using (((same ε (probe.hom.flip.keeps.walk_eq_one_of_correspondenceCycle_ne_zero hw ε z)).sub (v ε)).mul (hasValue_form _ (word_forms m ε))).div
        (hu.smul (sign ε.1)) (by simp [sign, ne])
    convert (HasValue.sum .univ fun ε _ => this ε).add (pairs 0 le_rfl A b probe.hom eq (by simp)) using 1
    · simp [← const, integral_apply, sub_mul, sub_div]
    · simp [mass, Finset.sum_filter, apply_ite]
  choose f hf degree using parts
  have mem := (bend_mem_iff_isHom prim.hom.keeps hw).2 prim.hom
  obtain ⟨⟨g, p, q⟩, z, cls, dim, o⟩ := And.intro (poly D.length _ mem) (exists_class F mem)
  obtain ⟨X, core, eq⟩ := F.exists_core (f := g.coeff) (mapDomain_eq_zero F (p := (· ≠ 1)) fun ε ne => by
    simp [p, not_not.1 (mt (prim.hom.keeps.walk_eq_one_of_correspondenceCycle_ne_zero hw ε) ne), HasValue.zero.eq])
  rw [← twists_apply] at eq
  obtain ⟨d₀, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul first.ne')
  replace ne : (mass d₀ : ℂ) ≠ 0 := mod_cast left_ne_zero_of_mul ne
  have sq : (s * s : ℂ) = 1 := mod_cast (abs_mul_abs_self s).symm.trans (by simp [abs])
  let profile (y) := s * (F.cone.degree y (twists _ _ (f d₀) (.of _ F.cone.stack.O)) / mass d₀)
  have key (y) (A : Mat D D) (probe : HasClassOfMorphism F y A) : x * A * x = (s * profile y : ℂ) • x := by
    obtain ⟨b, e⟩ := prim.scalar probe.hom
    simp [profile, degree _ y A b probe e, ne, ← mul_assoc (s : ℂ), sq, e]
  refine ⟨⟨X, core, S.image e, Finset.forall_mem_image.2 fun y m => ?_, fun d => twists _ _ (f d) (.of _ F.cone.stack.O), ?_, fun d _ => ?_, (s * mass ·), profile, fun d _ y m => ?_⟩,
    .trans ?_ small, ⟨_, le_rfl, fun j lt => ?_, by simpa only [mul_assoc, ← Finset.mul_sum]⟩,
    ⟨z, o (prim.hom.keeps.walk_eq_one_of_correspondenceCycle_ne_zero hw), fun y m => by have := dim y m; omega, cls, by simp only [q z cls, ← forget, eq, map_finsuppSum, map_smul, gen]⟩, key⟩
  · obtain ⟨ε, rfl⟩ := reach m
    rw [← abs_neg, ← (wt ε).2]; exact F.abs_weight_lam _
  · rw [← LinearMap.sum_apply, ← map_sum, twists_eq F (g := g) fun ε c => ?_]
    · have r : Cut.KGroup.IsRule .univ fun V : F.cone.stack.Mod => (Cut.KGroup.of _ V : F.cone.K) :=
        ⟨Cut.KGroup.isAdditive_of _, fun _ d => Cut.KGroup.of_eq_zero (d.mono_left (Set.subset_univ _))⟩
      have (V : F.cone.stack.Mod) [Module.Finite F.cone.stack.A V] (g) : Cut.KGroup.lift (fun V : F.cone.stack.Mod => (Cut.KGroup.of _ V : F.cone.K))
          (Cut.KGroup.twist g (.of .univ V)) = Cut.KGroup.twist g (.of _ V) := by rw [Cut.KGroup.twist_of .of_finite, Cut.KGroup.twist_of .of_finite, r.lift_of .of_finite]
      simpa only [twists_apply, map_finsuppSum, map_smul, this] using congr(Cut.KGroup.lift (fun V : F.cone.stack.Mod => (Cut.KGroup.of _ V : F.cone.K)) $eq)
    have : walk D ε.1 ∈ S := by
      subst hw; obtain ⟨ε, rfl⟩ := Sub.append.surjective ε
      simp [hS]
    simp only [map_sum, hf _ ε c, p, Finset.sum_ite_eq, Finset.mem_image_of_mem e this, ite_true]
  · rw [← twists_single, ← Module.End.mul_apply, ← map_mul]
    refine twists_eq F fun ε c => ?_
    rw [map_mul, atPoint_single, hf d ε c, (wt ε).2]; simp +contextual
  · obtain ⟨A, probe⟩ := exists_hasClassOfMorphism F hw m
    rw [degree d y A _ probe (key y A probe)]; push_cast; ring
  · rw [← S.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem e]
    exact Finset.sum_le_sum fun d _ => by simpa [abs] using Finset.abs_sum_le_sum_abs _ _
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 ((moments j).unique (low j lt ▸ .zero))).resolve_left (by simp)))

end ArthurParameters.Limit
