import Gln.GaussianModel.ArthurParameters.Trace.Limit.DegreeAsTrace
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.RetracingClass
import Gln.GaussianModel.ArthurParameters.BottSamelson.ClosedGalleryCycles

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open RamanujanBound Variety Chow Satake Cartan
open Trace (HasClass bundle tangent Localises)
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n} {w : List C.Node}

theorem exists_kernel : ∀ w : List C.Node, ∃ (J : Type) (_ : Fintype J) (P c : J → Satake.Sub w → Frac ι), (∀ j, (∃ d, P j ∈ (Satake.H w).L d) ∧ ∃ d, c j ∈ (Satake.H w).L d) ∧
    ∀ ε ε', ∑ j, P j ε * c j ε' = if ε = ε' then tangent ε else 0
  | [] => ⟨Unit, inferInstance, 1, 1, fun _ => and_self_iff.2 ⟨0, const_mem_word one_mem_forms _⟩, fun ε ε' => by
      simp [Subsingleton.elim ε ε', tangent, List.eq_nil_of_length_eq_zero ε'.2]⟩
  | s :: w => by
    obtain ⟨J, _, P, c, mem, e⟩ := exists_kernel w
    let up (b : Bool) (v : Satake.Sub w → Frac ι) (ε : Satake.Sub (s :: w)) := Obj.up s.aff (root s.aff ^ b.toNat • v) (Sub.cons.symm ε)
    have m (b) {d v} (m : v ∈ (Satake.H w).L d) : up b v ∈ (Satake.H (s :: w)).L (b.toNat + d) :=
      (Satake.Same.word ..).mem.2 (Obj.up_mem _ (Obj.left _ (pow_mem_forms (root_mem _) _) m))
    refine ⟨Bool × J, inferInstance, fun j => (-2⁻¹ : ℂ) • up j.1 (P j.2), fun j => up (!j.1) (c j.2),
      fun j => ⟨⟨_, Submodule.smul_mem _ _ (m _ (mem _).1.choose_spec)⟩, _, m _ (mem _).2.choose_spec⟩, Sub.cons.surjective.forall₂.2 fun ⟨a, x⟩ ⟨b, y⟩ => ?_⟩
    trans -2⁻¹ * (step s.aff a • root s.aff + step s.aff b • root s.aff) * ∑ j, step s.aff a • P j x * step s.aff b • c j y
    · rw [Fintype.sum_prod_type_right, Finset.mul_sum]; congr! 1; simp [up, Algebra.smul_def (R := ℂ), map_ofNat]; ring
    obtain rfl | ne := eq_or_ne a b
    · simp only [← smul_mul', ← Finset.smul_sum, e]
      by_cases h : x = y <;> simp [h, tangent, euler_cons]; ring
    · cases a <;> cases b <;> simp at ne ⊢

theorem degree_scale {z : Chow.Cycle (G.B w k)} {d : ℕ} (h : ∀ y ∈ z.support, y.dim = d) {c : ℂ} (ne : c ≠ 0) (P) :
    degree z (Chow.Sym.lift (c • c₁) P) = c ^ d * degree z P := by
  obtain ⟨μ, l, -⟩ := Word.Basis.exists_multiplicities (G := G) (k := k) (w := w) ⊥ (z := z) (by simp)
  refine (l.rescale (d := d) (mod_cast h) ne _).unique ?_
  convert (l P).smul (c ^ d) using 1
  rw [Finset.smul_sum]; congr! 1 with ε
  rw [← smul_mul_assoc]; exact congrArg₂ (· * ·) (by simp) (Chow.Sym.ext (φ := (Chow.Sym.lift _).comp (Chow.Sym.lift _)) (by simp [ne]) P)

theorem Reduces.degree_eq_zero {z : Chow.Cycle (G.B w k)} {d : ℕ} (h : ∀ y ∈ z.support, y.dim = d) {j v P} (r : Reduces (w := w) j v P) (ne : j ≠ d) : degree z P = 0 := by
  have e : Chow.Sym.lift ((2 : ℂ) • c₁) P = (2 : ℂ) ^ j • P := (r.1 c₁ 2).trans (congrArg _ (Chow.Sym.map_id P))
  refine (mul_eq_mul_right_iff.1 ((map_smul (degree z) _ _).symm.trans ((congrArg _ e).symm.trans (degree_scale h two_ne_zero P)))).resolve_left fun e => ?_
  exact ne (zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by simp) (by simpa using congr(‖$e‖)))

theorem hasClass_zero : HasClass (0 : Chow.Cycle (G.B w k)) 0 := fun _ => by simpa using .zero

theorem hasClass_add {z z' : Chow.Cycle (G.B w k)} {v v' c} {r : Frac ι} (h : Forgets r c) (p : HasClass z v) (q : HasClass z' v') : HasClass (c • z + z') (r • v + v') :=
  (Word.Basis.localises_add h p q).congr (by simp [add_div, mul_div_assoc])

theorem hasClass_sum {J : Type} [Fintype J] {z : J → Chow.Cycle (G.B w k)} {v : J → _} {r : J → Frac ι} {c : J → ℂ} (h : ∀ j, Forgets (r j) (c j))
    (p : ∀ j, HasClass (z j) (v j)) : HasClass (∑ j, c j • z j) (∑ j, r j • v j) :=
  Finset.sum_hom_rel (r := HasClass) hasClass_zero fun j _ _ => hasClass_add (h j) (p j)

theorem hasClass_smul {z : Chow.Cycle (G.B w k)} {v} (c : ℂ) (p : HasClass z v) : HasClass (c • z) (c • v) := (p.smul c).congr (by simp [smul_div_assoc])

variable (F : G.ConeData w k) {z z' : Chow.Cycle F.cone.B}

def down : Variety.Map F.cone.B (G.B w k) := F.map

instance : (down F).Linear := inferInstanceAs F.map.Linear

theorem dim_down (y) : ((down F).pt y).dim = y.dim := Chevalley.dim_of_injOn (isMap (down F) isUpperSet_univ) F.map_bijective.1.injOn y

theorem core_iff {y} : y ∈ F.cone.B.zeros F.cone.core ↔ (down F).pt y ∈ Trace.hull (Word.Basis.LastChamberEq 0) := by
  have {y : F.cone.B.Point} (c : IsMax y) : y ∈ F.cone.B.zeros F.cone.core ↔ Word.Basis.LastChamberEq 0 ((down F).pt y) := by
    obtain ⟨v, rfl⟩ := Point.exists_coords c
    obtain ⟨m, rfl⟩ := F.model.coords_surjective v
    rw [show (down F).pt _ = Trace.pt G w _ from F.map_pt m, Word.Basis.LastChamberEq, Trace.chamber_point le_rfl, Trace.word_chamber_zero, eq_comm, QuotientGroup.eq, inv_one, one_mul]
    exact F.mem_core
  have m := isMap (down F) (S := F.cone.B.zeros F.cone.core) fun _ _ l h => mem_zeros_of_le h l
  refine ⟨fun h => Trace.mapsTo_hull m (fun _ h c => (this c).1 h) h, fun h => F.cone.B.le_of_forms fun s m => by_contra fun no => ?_⟩
  obtain ⟨x, le, c, no⟩ := y.exists_isMax_notMem no
  exact no ((this c).2 (h _ ((down F).pt_mono le) ((isMap (down F) isUpperSet_univ).isMax trivial c)) m)

theorem push_down (z : Chow.Cycle F.cone.B) (y) : push (down F).pt z ((down F).pt y) ≠ 0 ↔ z y ≠ 0 := by
  classical
  choose c ne e using fun y => (isMap (down F) isUpperSet_univ).push_single (y := y) trivial
  suffices push (down F).pt z ((down F).pt y) = c y * z y by simp [this, (ne y).2 (dim_down F y)]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => simp [a, b, mul_add]
  | single x a => simp +contextual [e, Finsupp.single_apply, (show (down F).pt.Injective from F.map_bijective.1).eq_iff]

theorem pure_down {d} : (∀ y ∈ (push (down F).pt z).support, y.dim = d) ↔ ∀ y ∈ z.support, y.dim = d := by
  simp only [(show (down F).pt.Surjective from F.map_bijective.2).forall, Finsupp.mem_support_iff, push_down, dim_down]

theorem exists_up : ∃ g, IsMap .univ g ∧ (∀ y, (down F).pt (g y) = y) ∧ (∀ z, push (down F).pt (push g z) = z) ∧ ∀ z, push g (push (down F).pt z) = z := by
  have m := isMap (down F) isUpperSet_univ
  have : Nonempty F.cone.B.Point := ⟨F.cone.B.generic⟩
  obtain ⟨g, n, -, e⟩ := m.exists_inverse isClosed_univ F.map_bijective.1.injOn isUpperSet_univ fun x _ _ => (F.map_bijective.2 x).imp fun _ e => ⟨trivial, e⟩
  refine ⟨g, n, fun _ => e trivial, fun z => ?_, fun z => ?_⟩
  · rw [← m.push_comp n (Set.mapsTo_univ ..) (by simp), (m.comp n (Set.mapsTo_univ ..)).push_congr (isMap_id n.1) (fun _ _ _ => e trivial) (by simp), push_id]
  · rw [← n.push_comp m (Set.mapsTo_univ ..) (by simp), (n.comp m (Set.mapsTo_univ ..)).push_congr (isMap_id m.1) (fun _ _ _ => F.map_bijective.1 (e trivial)) (by simp), push_id]

theorem rat_of_down {S T} (up : IsUpperSet S) (sub : ∀ y, (down F).pt y ∈ S → y ∈ T) (r : push (down F).pt z ∈ rat S) : z ∈ rat T := by
  obtain ⟨g, m, e, -, f⟩ := exists_up F
  simpa [f, SModEq.zero] using (m.mono up (Set.subset_univ _)).push_rat (T := T) (fun y h => sub _ (by rwa [e])) (SModEq.zero.2 r)

theorem degree_down (z P) : degree (push (down F).pt z) P = degree z (Chow.Sym.map (down F).deg P) := (isLift (down F) isUpperSet_univ).degree_push (by simp) P

theorem mem_rat_core : ∀ z ∈ on (F.cone.B.zeros F.cone.core), degree z = 0 → z ∈ rat (F.cone.B.zeros F.cone.core) := fun _ o e =>
  rat_of_down F (Trace.upper_hull _) (fun _ => (core_iff F).2) <| Word.Basis.mem_rat_core
    ((isMap (down F) fun _ _ l h => mem_zeros_of_le h l).push_on (fun _ => (core_iff F).1) o) (LinearMap.ext fun P => by rw [degree_down, e]; rfl)

theorem rat_of_class {v} (p : HasClass (push (down F).pt z) v) (q : HasClass (push (down F).pt z') v) : z ≡ z' [SMOD rat .univ] :=
  SModEq.sub_mem.2 (rat_of_down F isUpperSet_univ (by simp) (Word.Basis.mem_rat_univ (by simp [p.unique q])))

theorem exists_class {v d} (m : v ∈ (Satake.H w).L d) : ∃ z, HasClass (push (down F).pt z) v ∧ (∀ y ∈ z.support, y.dim + d = w.length) ∧
    ((∀ ε, v ε ≠ 0 → walk w ε.1 = 1) → z ∈ on (F.cone.B.zeros F.cone.core)) := by
  obtain ⟨z, h, dim, o⟩ : ∃ z : Chow.Cycle (G.B w k), HasClass z v ∧ (∀ y ∈ z.support, y.dim + d = w.length) ∧
      ((∀ ε, v ε ≠ 0 → walk w ε.1 = 1) → z ∈ Trace.OnHull (Word.Basis.LastChamberEq 0)) := by
    by_cases h : ∀ ε, v ε ≠ 0 → walk w ε.1 = 1
    · exact (Word.Basis.exists_core k G m h).imp fun _ p => ⟨p.2.1, p.2.2, fun _ => p.1⟩
    · exact ((Word.Basis.retraction w).exists_hasClass isUpperSet_univ (by simp) m (by simp)).imp fun _ p => ⟨p.2.1, p.2.2, (h · |>.elim)⟩
  obtain ⟨z, rfl⟩ : ∃ x, push (down F).pt x = z := ⟨_, (exists_up F).choose_spec.2.2.1 z⟩
  have mem {y} (h : y ∈ z.support) := Finsupp.mem_support_iff.2 ((push_down F z y).2 (Finsupp.mem_support_iff.1 h))
  exact ⟨z, h, fun y p => dim_down F y ▸ dim _ (mem p), fun s _ p => (core_iff F).2 (o s (mem p))⟩

theorem eq_zero_of_class (f : Chow.Cycle F.cone.B →ₗ[ℂ] ℂ) (h : ∀ d, ∀ v ∈ (Satake.H w).L d, ∀ z, HasClass (push (down F).pt z) v → f z = 0) (z) : f z = 0 := by
  obtain ⟨J, _, P, c, mem, e⟩ := exists_kernel w
  obtain ⟨μ, l, -⟩ := Word.Basis.exists_multiplicities (G := G) (k := k) (w := w) ⊥ (z := push (down F).pt z) (by simp)
  choose x hx using fun j => exists_class F (mem j).2.choose_spec
  choose Q r using fun j => exists_reduces (mem j).1.choose_spec
  have := l.unique <| (hasClass_sum (fun j => (r j).2 (e := id) (degree (push (down F).pt z)) l) fun j => (hx j).1).congr fun _ => by
    congr! 2 with ε
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp [← Finset.mul_sum, e, tangent]
  have := h 0 0 (zero_mem _) (z - ∑ j, degree (push (down F).pt z) (Q j) • x j) fun P => by
    rw [map_sub, map_sub, map_sum]; nth_rw 1 [this]; simp; exact cast (congrArg _ (sub_self _).symm) HasValue.zero
  simpa [fun j => h _ _ (mem j).2.choose_spec _ (hx j).1] using this

theorem Reduces.integral {d v P} (r : Reduces (w := w) d v P) (even : Even w.length) {z : Chow.Cycle (G.B w k)} {Y} (h : HasClass z Y) :
    Forgets (integral w (Y * v)) (degree z P) := by
  simpa [integral_apply, tangent, even.neg_one_pow, div_mul_eq_mul_div] using! r.2 (e := id) (degree z) h

end ArthurParameters.Limit
