import Gln.GaussianModel.ArthurParameters.Trace.RefinedIntersection
import Gln.GaussianModel.ArthurParameters.Trace.WordProperties
import Gln.GaussianModel.ArthurParameters.Satake.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] {u u' w : List C.Node}
open scoped Kronecker

def Frob.Over (F : Frob k) (u w : List C.Node) (x : (G.B (u ++ w) k).Point) : Prop := ch u.length x = F.act (ch (u.length + w.length) x)

def Tails (u u' w : List C.Node) (x : (G.B (u ++ w) k).Point) (x' : (G.B (u' ++ w) k).Point) : Prop :=
  ∀ j ≤ w.length, ch (u.length + j) x = ch (u'.length + j) x'

variable (G) in
structure Weight (F : Frob k) (N : ℕ) (w : List C.Node) (M : Type*) [AddCommGroup M] [Module ℂ M] where
  app (u : List C.Node) : Chow.Cycle (G.B (u ++ w) k) →ₗ[ℂ] M
  rat {u : List C.Node} {z z' : _} : u.length ≤ N → z ≡ z' [SMOD Rat (F.Over u w)] → app u z = app u z'
  same {u u' : List C.Node} {Y : Variety k} [Y.Projective] {p : Y.Point → Prop} {f f' z : _} : u.length ≤ N → u'.length ≤ N → IsMap (hull p) f → IsMap (hull p) f' →
    (∀ y, IsMax y → p y → F.Over u w (f y) ∧ Tails u u' w (f y) (f' y)) → z ∈ OnHull p → app u (push f z) = app u' (push f' z)

theorem line_append (a : Satake.Sub u) (l) :
    (∀ j < u.length, line (u ++ w) (a.1 ++ l) j = line u a.1 j) ∧ ∀ j, line (u ++ w) (a.1 ++ l) (j + u.length) = walk u a.1 • line w l j := by
  induction u, a using sub_induction with
  | nil => simp [walkOf]
  | cons s u b a h => exact ⟨by rintro (_ | j) <;> simp +contextual [line, h.1], by simp [← add_assoc, line, h.2, walkOf, mul_smul]⟩

theorem tangent_append (a : Satake.Sub u) (b : Satake.Sub w) : tangent (Sub.append (a, b)) = tangent a * walk u a.1 • tangent b := by
  induction u, a using sub_induction with
  | nil => simp [walkOf]; rfl
  | cons s u x a h => exact (tangent_cons s x (Sub.append (a, b))).trans (by simp [h, tangent_cons, walkOf, mul_smul, mul_assoc])

theorem Localises.pair {I : Type} [Fintype I] {z} {ev : I → Y.G →+ Frac ι} {μ} (a : Localises z ev μ) (f : Mor Y X) {p} {g : _ → X'.Point} (m : IsMap (hull p) g)
    {e : _ →+ _} (h : ∀ d, Pulls (hull p) g d (c₁ (e d))) (o : z ∈ OnHull p) :
    Localises (Chow.push (pair f g) z) (fun i => ((ev i).comp f.deg).coprod ((ev i).comp e)) μ := by
  have l := (f.isMap p).pair m
  have eq (y a c) := (f.isMap p).pair_eq (y := y) m a c
  refine (a.map (l.degree_push (Chow.Sym.map (f.deg.coprod e)) (fun d z o P => ?_) o)).congr fun F => by congr! 3; exact AddMonoidHom.comp_coprod ..
  conv_lhs => rw [show d = Mor.fst.deg d.1 + Mor.snd.deg d.2 from (Prod.fst_add_snd d).symm]
  rw [l.degree_gysin_add o, LinearMap.add_apply,
    (l.pulls_iff (f.isMap p) (mapsTo_univ ..) Mor.fst.isLift (by simp +contextual [eq])).1 ((f.lift m.upper).pulls _) z o,
    (l.pulls_iff m (mapsTo_univ ..) Mor.snd.isLift (by simp +contextual [eq])).1 (h _) z o, ← map_add, ← add_mul, ← map_add, Sym.map_c₁]
  rfl

theorem box_ends {a : Chow.Cycle X} {z : Chow.Cycle Y} {p p'} (o : a ∈ OnHull p) (o' : z ∈ OnHull p') : box a z ∈ OnHull fun y => p (Mor.fst.toFun y) ∧ p' (Mor.snd.toFun y) :=
  fun _ m _ l c => ⟨(box_on o o' m).1 _ (Map.pt_mono _ l) (Mor.fst.isMax c), (box_on o o' m).2 _ (Map.pt_mono _ l) (Mor.snd.isMax c)⟩

def Frob.slice (F : Frob k) (u w : List C.Node) : Chow.Cycle ((G.B u k).prod (G.B (u ++ w) k)) →ₗ[ℂ] Chow.Cycle (G.B (u ++ w) k) :=
  push Mor.snd.toFun ∘ₗ meet ((F.mor u).comp .fst) ((start u w).comp .snd)

namespace Weight
variable {F : Frob k} {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] (W : Weight G F N w M)

def trace (u) : Chow.Cycle ((G.B u k).prod (G.B (u ++ w) k)) →ₗ[ℂ] M := W.app u ∘ₗ F.slice u w

theorem _root_.ArthurParameters.Trace.Frob.over {y : ((G.B u k).prod (G.B (u ++ w) k)).Point} (c : IsMax y)
    (h : Along Ends ((F.mor u).comp .fst) ((start u w).comp .snd) u.length y) : F.Over u w (Mor.snd.toFun y) := by
  simpa [Frob.Over, F.chamber_mor_eq_act, chamber_prefix_map, c, meets_iff.1 h.1] using (h.2 _ le_rfl).symm

theorem trace_eq (l : u.length ≤ N) {z z' φ} (o : z ∈ OnHull Ends) (o' : z' ∈ OnHull Ends) (a : Represents z φ) (b : Represents z' φ) : W.trace u z = W.trace u z' :=
  W.rat l <| push_rat (Mor.isMap ..) (meet_rat _ _ (SModEq.sub_mem.2 (mem_rat_ends (sub_mem o o') (by rw [map_sub, Localises.unique a b, sub_self]))))
    fun _ => F.over

theorem trace_push (l : u.length ≤ N) (l' : u'.length ≤ N) {p : Y.Point → Prop} (a : Mor Y (G.B u k)) {b} (m : IsMap (hull p) b) (g : Mor Y (G.B u k))
    (f : Mor Y (G.B (u' ++ w) k)) {z} (o : z ∈ OnHull p)
    (e : ∀ y, IsMax y → p y → ch u.length (a y) = ch (u.length + w.length) (b y) ∧ (start u w).toFun (b y) = g y ∧ Tails u u' w (b y) (f y)) :
    W.trace u (push (pair a b) z) = W.app u' (push f (meet ((F.mor u).comp a) g z)) := by
  have h := (a.isMap p).pair m
  have eq (y) (c : IsMax y) (h : p y) := (a.isMap p).pair_eq m ((mem_hull c).2 h) c
  have key (y) (c : IsMax y) (h : p y) : Ends (pair a b y) ∧ ((F.mor u).comp .fst).toFun (pair a b y) = (F.mor u).comp a y ∧
    ((start u w).comp .snd).toFun (pair a b y) = g y := by simp [eq y c h, meets_iff, e y c h]
  refine (W.rat l (push_rat (Mor.snd.isMap _) (push_meet h key o) fun _ => F.over)).symm.trans ?_
  have h := h.mono (upper_hull (Along p ((F.mor u).comp a) g u.length)) (hull_mono fun _ _ => And.left)
  rw [← Mor.snd.isLift.1.push_comp h (mapsTo_univ ..) (meet_on _ _ o)]
  refine W.same l l' (Mor.snd.isLift.1.comp h (mapsTo_univ ..)) (f.isMap _) (fun y c t => ⟨F.over (h.isMax ((mem_hull c).2 t) c) ?_, ?_⟩) (meet_on _ _ o)
  · simp only [Along, key y c t.1, t.2, and_self]
  · simp [eq y c t.1, e y c t.1]

theorem exists_cyclic (l : u.length ≤ N) (l' : u'.length ≤ N) {i j ψ φ} (hψ : IsHom (Satake.H u) (Satake.H u') i ψ)
    (hφ : IsHom (Satake.H u') ((Satake.H u).tensor (Satake.H w)) j φ) :
    ∃ z ∈ OnHull Ends, ∃ z' ∈ OnHull Ends, Represents z ((φ * ψ).submatrix Sub.append.symm id) ∧
      Represents z' ((ψ ⊗ₖ (1 : Mat w w) * φ).submatrix Sub.append.symm id) ∧ W.trace u' z' = (F.q : ℂ) ^ i • W.trace u z := by
  have ne : (F.q : ℂ) ≠ 0 := mod_cast (F.one_lt.trans' one_pos).ne'
  obtain ⟨a, oa, ra, dim⟩ := exists_represents k G hψ
  obtain ⟨z, oz, rz, -⟩ := exists_represents k G (hφ.submatrix (.refl _) (Same.append _ u w).symm)
  have fr (u : List C.Node) : (F.mor (G := G) u).deg = nsmulAddMonoidHom F.q := (F.exists_mor G u).choose_spec.1
  have o := box_ends oa oz
  let Y := ((G.B u k).prod (G.B u' k)).prod ((G.B u' k).prod (G.B (u ++ w) k))
  let a₁ : Mor Y _ := Mor.fst.comp .fst
  let a₂ : Mor Y _ := Mor.snd.comp .fst
  let z₁ : Mor Y _ := Mor.fst.comp .snd
  let z₂ : Mor Y _ := Mor.snd.comp .snd
  let p (y : Y.Point) := ch u.length (a₁ y) = ch u'.length (a₂ y) ∧ ch u'.length (z₁ y) = ch (u ++ w).length (z₂ y)
  let p' := Along p ((F.mor u).comp a₁) ((start u w).comp z₂) u.length
  have joint (y) (c : IsMax y) (h : p' y) : ch u'.length ((F.mor u').comp a₂ y) = ch u.length (z₂ y) := by
    simpa [F.chamber_mor_eq_act, chamber_prefix_map, c, h.1.1] using h.2 _ le_rfl
  have cl : IsClosed (hull p') := isClosed_and (isClosed_and (isClosed_hull_chamber_eq le_rfl le_rfl ..) (isClosed_hull_chamber_eq le_rfl le_rfl ..)) <|
    isClosed_hull (Mor.isClosed ((F.mor u).comp a₁) ((start u w).comp z₂)) fun y c =>
      (mem_hull c).trans ⟨fun e _ _ => congrArg _ e, chamber_ext (Mor.isMax _ c) (Mor.isMax _ c)⟩
  let c (j y) := if j ≤ u'.length then ch j ((F.mor u').comp a₂ y) else ch (u.length + (j - u'.length)) (z₂ y)
  have tail (y) (cy : IsMax y) (h : p' y) (j) : c (u'.length + j) y = ch (u.length + j) (z₂ y) := by
    cases j
    exacts [by simpa [c] using joint y cy h, by simp [c]]
  obtain ⟨g, m, hg, pulls⟩ := exists_splice (u' ++ w) cl c
    (fun j => if j < u'.length then ((F.mor u').comp a₂).deg (unit j) else z₂.deg (unit (u.length + (j - u'.length)))) (by simp [c]) fun j h => by
      by_cases lt : j < u'.length
      · exact ⟨_, (F.mor u').comp a₂, j, false, lt, by simp [lt], by simp [lt], by simp [c, lt, lt.le]⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 lt)
      exact ⟨_, z₂, u.length + j, false, by simpa using h, by simp, by simp, fun y c h => ⟨tail y c h j, tail y c h (j + 1)⟩⟩
  have o₁ : meet z₁ a₂ (box a z) ∈ OnHull (Along p _ _ _) := meet_on _ _ o
  have o₂ : meet _ _ (box a z) ∈ OnHull p' := meet_on _ _ o
  replace o₂ := Submodule.smul_mem _ ((F.q : ℂ) ^ (u'.length - i))⁻¹ o₂
  have e₁ (y) (h : Along p z₁ a₂ u'.length y) := (h.1.1.trans (h.2 _ le_rfl).symm).trans h.1.2
  have t₂ (y) (c : IsMax y) (h : p' y) : Tails u' u w (g y) (z₂ y) := fun j l => (hg y c h _ (by simpa)).trans (tail y c h j)
  have e₂ (y) (c : IsMax y) (h : p' y) : ch u'.length (z₁ y) = ch (u'.length + w.length) (g y) := by simp [t₂ y c h _ le_rfl, h.1.2]
  refine ⟨_, push_on ((a₁.pair z₂).isMap _) o₁ fun y c h => by simp [meets_iff, c, e₁ y h], _, push_on ((z₁.isMap _).pair m) o₂ fun y c h => by
    simp [meets_iff, (z₁.isMap _).pair_eq m ((mem_hull c).2 h) c, e₂ y c h], ?_, ?_, ?_⟩
  · refine (((Localises.box ra rz).meet z₁ a₂ (·.2.1) (·.1.2) (by simp [z₁, prod_G, word_G]) (by simp [a₂, prod_G, word_G])).push (a₁.pair z₂)).congr fun f => ?_
    rw [Finset.sum_congr rfl fun x _ => congrArg (_ * f ·) (show _ = (bundle x.1.1).coprod (bundle x.2.2) from
      AddMonoidHom.ext fun ⟨_, _⟩ => by simp [a₁, z₂, prod_G, word_G])]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Matrix.mul_apply, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr! 3 with y _ t
    have := tangent_ne_zero t
    field_simp
  · have r := ((Localises.rescale ra (d := u'.length - i) (fun y m => by have := dim y m; omega) ne).box rz).meet ((F.mor u).comp a₁)
      ((start u w).comp z₂) (·.1.1) (fun x => (Sub.append.symm x.2.2).1) (by simp [a₁, fr, prod_G, word_G, -nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, ne]) fun ⟨x, y, t⟩ d => by
        obtain ⟨t, rfl⟩ := Sub.append.surjective t
        suffices (bundle (Sub.append t)).comp (start (G := G) (k := k) u w).deg = bundle t.1 by simpa [z₂, prod_G, word_G] using congr($this d)
        exact unit_ext fun j l => (congrArg (bundle _) (pre_deg _ l)).trans <| by simp [bundle, comb_unit, l, l.trans_le, (line_append t.1 _).1 j l]
    refine Localises.congr (Localises.pair (Localises.smul _ r) z₁ m pulls o₂) fun f => ?_
    simp only [Fintype.sum_prod_type, ← Sub.append.sum_comp]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => ?_)
    simp [Matrix.mul_apply, Finset.sum_div, Finset.sum_mul, Fintype.sum_prod_type, Matrix.one_apply, zpow_ne_zero _ ne, -Mor.comp_deg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases zero : ψ y s = 0
    · simp [zero]
    have ep : walk u' y.1 = walk u s.1 := by simpa [wordOf_endpoint] using hψ.ep _ _ zero
    congr 1
    · have := tangent_ne_zero s
      rw [tangent_append, tangent_append, ep]; field_simp
    refine congrArg f (congrArg₂ AddMonoidHom.coprod (AddMonoidHom.ext (by simp [z₁, prod_G, word_G])) (unit_ext fun j l => ?_))
    rw [AddMonoidHom.comp_apply, comb_unit _ l]
    split_ifs with lt
    · refine .trans (b := bundle y (unit j)) ?_ (by simp [bundle, comb_unit _ l, comb_unit _ lt, (line_append y _).1 j lt])
      rw [Mor.comp_deg, fr]
      change (F.q : ℂ)⁻¹ • (bundle s 0 + bundle y (F.q • unit j)) + (bundle x 0 + bundle _ 0) = _
      simp [-nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, ne]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 lt)
    have l' : j + u.length < (u ++ w).length := by simp at l ⊢; omega
    change (F.q : ℂ)⁻¹ • (bundle s 0 + bundle y 0) + (bundle x 0 + bundle (Sub.append (s, t)) (unit _)) = bundle _ _
    simp [add_comm u.length, bundle, comb_unit _ l, comb_unit _ l', (line_append ..).2, ep]
  rw [W.trace_push l' l z₁ m ((F.mor u').comp a₂) z₂ o₂ fun y cy h => ⟨e₂ y cy h, ?_, t₂ y cy h⟩,
    show W.trace u (push (a₁.pair z₂) _) = _ from W.trace_push l l a₁ (z₂.isMap _) ((start u w).comp z₂) z₂ o₁ fun y _ h => by simp [Tails, e₁ y h]]
  · have r := ((meet_frob z₁ a₂ F (meet_on ((F.mor u).comp a₁) ((start u w).comp z₂) (p := p) o le_rfl)).symm.trans
      (weaken (meet_comm z₁ a₂ _ _ (p := p) o).symm (hull_mono fun y c h => ⟨h.1, fun j l => by simp [F.chamber_mor_eq_act l, c, h.2 j l]⟩))).smul ((F.q : ℂ) ^ i)
    simpa only [map_smul, smul_smul, zpow_sub₀ ne, inv_div, div_eq_mul_inv _ (_ ^ u'.length), inv_pow, zpow_natCast] using
      W.rat l (push_rat (z₂.isMap _) r fun y c h => by simpa [Frob.Over, F.chamber_mor_eq_act, c, h.1.1.2] using ((h.2 _ le_rfl).trans (joint y c h.1)).symm)
  have := m.isMax ((mem_hull cy).2 h) cy
  exact chamber_ext (Mor.isMax _ this) (Mor.isMax _ cy) fun j l => by simp [chamber_prefix_map _ l this, hg y cy h j (by simp; omega), c, l]

end Weight
end ArthurParameters.Trace
