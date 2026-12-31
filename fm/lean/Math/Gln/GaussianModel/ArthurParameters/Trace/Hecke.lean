import Gln.GaussianModel.ArthurParameters.Trace.FrobeniusCyclicity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] {u w : List C.Node} (F : Frob k)

variable (G w) in
theorem exists_divisor (a : Gal k → k) (g) (same : ∀ m m', (G.tower w k).Same w.length m m' → a m = a m') (scale : ∀ χ m, a (sc w χ m) = χ g * a m)
    (reg : ∀ (R : Type) [CommRing R] [Algebra k R] (m : Gal R), ∃ r, ∀ φ : R →ₐ[k] k, a (m.map φ) = φ r) :
    ∃ D : Divisor (G.B w k), D.dom = .univ ∧ D.deg = g ∧ ∀ m, D.val (co G w m) = a m := by
  choose s hs using (G.model w k).coords_surjective (K := k)
  have h (m) : a (s (co G w m)) = a m := same _ _ (co_eq_iff.1 (hs _))
  refine ⟨⟨_, isUpperSet_univ, g, (a <| s ·), fun {v _} χ _ e => ?_, fun R _ _ _ _ l top _ => ?_⟩, rfl, rfl, h⟩
  · obtain ⟨m, rfl⟩ := (G.model w k).coords_surjective v
    rw [← co_sc.2 e, h, h, scale]; rfl
  obtain ⟨m, e⟩ := (G.model w k).lift l top
  exact (reg R m).imp fun r b φ v q => by rw [← co_map e q, h, b]

def toward : Option k → SL(2, k)
  | none => 1
  | some a => SL2.upper a * SL2.weyl

namespace Frob
open Polynomial

open Classical in
def line : Finset (Option k) := (Polynomial.X ^ F.q - Polynomial.X : k[X]).roots.toFinset.insertNone

theorem mem_line {c} : c ∈ F.line ↔ ∀ a ∈ c, F.σ a = a := by
  simp [line, Finset.mem_insertNone, FiniteField.X_pow_card_sub_X_ne_zero k F.one_lt, σ_apply]
  simp [sub_eq_zero]

theorem map_toward {c} (h : c ∈ F.line) : (toward c).map F.σ = toward c := by cases c <;> simp_all [toward, mem_line]

theorem prod_line : F.line.card = F.q + 1 ∧ ∀ x y, x ^ F.q * y - y ^ F.q * x = ∏ c ∈ F.line, (toward c 0 0 * y - toward c 1 0 * x) := by
  classical
  have := F.char
  have nd := nodup_roots (galois_poly_separable (K := k) F.p F.q (dvd_pow_self _ F.pos.ne'))
  refine ⟨by simp [line, Multiset.toFinset_card_of_nodup nd, IsAlgClosed.card_roots_eq_natDegree, FiniteField.X_pow_card_sub_X_natDegree_eq k F.one_lt], fun x y => ?_⟩
  obtain rfl | ne := eq_or_ne y 0
  · simp [line, Finset.prod_insertNone, toward, (F.one_lt.trans' one_pos).ne']
  obtain ⟨x, rfl⟩ := mul_right_surjective₀ ne x
  have e := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (monic_X_pow_sub (n := F.q) (p := Polynomial.X) (by simpa using F.one_lt)) x
  simp [line, Finset.prod_insertNone, toward, SL2.mul_apply, neg_add_eq_sub, ← sub_mul, Finset.prod_mul_distrib, Multiset.toFinset_card_of_nodup nd,
    IsAlgClosed.card_roots_eq_natDegree, FiniteField.X_pow_card_sub_X_natDegree_eq k F.one_lt]
  rw [Finset.prod, Multiset.toFinset_val, nd.dedup, ← e]
  simp; ring

end Frob

theorem first_cut (s : C.Node) {z : Chow.Cycle ((G.B u k).prod (G.B w k))} {z' φ} (o : z ∈ OnHull Ends) (r : Represents z φ) (o' : z' ∈ OnHull fun y => Ends y ∧ Meets 1 1 y)
    (r' : Represents z' ((whisker s.aff φ).submatrix (Sub.cons (s := s)).symm (Sub.cons (s := s)).symm)) (le : s :: u <+: s :: w) :
    cutAt ((F.mor _).comp .fst) ((pre le).comp .snd) 0 z' ≡ ∑ c ∈ F.line, push ((prepend s u (toward c)).prod (prepend s w (toward c))) z
      [SMOD Rat (Along Ends ((F.mor _).comp .fst) ((pre le).comp .snd) 1)] := by
  have rest₀ (u : List C.Node) : rest (s :: u) 0 = unit 0 := by ext; simp [rest, degrees_apply, unit]
  choose D dom deg val using fun c : SL(2, k) => exists_divisor G [s] (fun m => c 0 0 * m 0 1 0 - c 1 0 * m 0 0 0) (unit 0)
    (fun m m' h => by simp [h 0 one_pos, Tower.coef_eq_zero (j := 0) _ nofun])
    (fun χ m => by simp only [Word.scale_apply, plain_zero]; rw [← rest, rest₀]; ring) fun R _ _ m => ⟨c 0 0 • m 0 1 0 - c 1 0 • m 0 0 0, by simp⟩
  let p (y : ((G.B (s :: u) k).prod (G.B (s :: w) k)).Point) := Ends y ∧ Meets 1 1 y
  have one : [s] <+: s :: u := ⟨u, rfl⟩
  let t : Mor ((G.B (s :: u) k).prod (G.B (s :: w) k)) _ := (pre one).comp .fst
  set f : Mor ((G.B (s :: u) k).prod (G.B (s :: w) k)) _ := (F.mor _).comp .fst
  set g : Mor ((G.B (s :: u) k).prod (G.B (s :: w) k)) _ := (pre le).comp .snd
  have up {v} {x y : (G.B v k).Point} : Upto 1 x y ↔ ch 1 x = ch 1 y := by simp [Upto, Nat.le_one_iff_eq_zero_or_eq_one]
  have a := cutAt_comp (f := f) (g := g) (p := p) (j := 0) (j' := 0) (pre one) 1 (by simp) one_pos (pre_cone one) (by simp [rest₀, pre_deg one])
    ⟨1, one_ne_zero, fun h => by rw [one_mul, pow_one, h.unique .zero]; exact .zero⟩ (on_mono o' fun _ _ h => ⟨h, upto_zero _ _⟩)
  rw [Nat.cast_one, one_smul] at a
  refine (weaken a.symm (hull_mono fun y c h => ⟨h.1.1, by simpa [up, chamber_prefix_map one, c] using h.2⟩)).trans ?_
  let γ := (F.mor (G := G) [s]).pair (.of (.id _))
  have self (x) : (Mor.of (.id (G.B [s] k))).toFun x = x := Map.pt_id _
  have d : MapsTo γ .univ (diagonal [s] 0).dom := fun _ _ _ _ _ => by simp
  refine (weaken (p := Along Ends f g 1) ((gysin_congr ((γ.comp t).isMap p) (Mor.isMap ..) (fun y c h => ?_) (fun _ _ => d trivial) o').trans
    ((t.isMap p).gysin_prod (mapsTo_univ ..) γ.isLift d (fun c : F.line => D (toward c)) (fun _ => (dom _).ge) ?_ one_ne_zero (fun v _ => ?_) o'))
    ?_).trans ?_
  · simp only [Mor.comp_toFun, Mor.pair_apply _ _ c, γ, Mor.pair_apply _ _ (t.isMax c), self]
    congr 1 <;> refine chamber_ext (by simp [c]) (by simp [c]) (up.2 ?_) <;> simp (maxDischargeDepth := 5) [f, g, t, chamber_prefix_map, F.chamber_mor_eq_act, c, meets_iff.1 h.2]
  · refine (congrArg (· + rest [s] 0) (F.mor_deg (G := G) (w := [s]) (unit 0))).trans ?_
    simp [deg, rest₀, F.prod_line.1, add_smul, -nsmul_eq_mul]
  · obtain ⟨m, rfl⟩ := (G.model [s] k).coords_surjective v
    rw [diagonal_val, gap_eq (m := m.map F.σ) (m' := m) one_pos (by simp [γ, F.mor_cone]) (by simp only [γ, Mor.snd_cone]; rfl) .zero]
    simp only [val, one_mul]
    exact (F.prod_line.2 ..).trans (F.line.prod_coe_sort _).symm
  · refine fun _ h y l c => ⟨(h.1 y l c).1, ?_⟩
    have := diagonal_zeros one_pos h.2 _ (((γ.comp t).isMap p).le h.1 l) (Mor.isMax _ c)
    simpa (maxDischargeDepth := 5) [up, f, g, γ, t, self, chamber_prefix_map, F.chamber_mor_eq_act, c, meets_iff.1 (h.1 y l c).2] using this
  rw [← F.line.sum_coe_sort]
  refine .sum fun ⟨c, mem⟩ _ => ?_
  have fix := F.map_toward mem
  dsimp only
  generalize toward c = c at fix
  set h := (prepend (G := G) s u c).prod (prepend (G := G) s w c)
  have ends (y) (cy : IsMax y) : Ends (h y) ↔ Ends y := by simp [meets_iff, h, cy, chamber_succ_prepend]
  have start {v} {x : (G.B (s :: v) k).Point} (cx : IsMax x) (e : ch 1 x = G.loopSL s.aff c) : ∃ y, IsMax y ∧ (prepend s v c).toFun y = x := by
    refine (exists_point_with_chambers (w := v) (fun j => (G.loopSL s.aff c)⁻¹ • ch (j + 1) x) (by simp [e]) fun j l => ?_).imp fun y ⟨cy, e⟩ =>
      ⟨cy, chamber_ext (Mor.isMax _ cy) cx (by rintro (_ | j) <;> simp +contextual [chamber_succ_prepend, cy, e])⟩
    obtain ⟨g, h, a, b⟩ := adj_consecutive_chambers (j := j + 1) (by simpa) x
    exact ⟨(G.loopSL s.aff c)⁻¹ * g, h, by simp [a], by simp [b, mul_assoc]⟩
  have inj {v} {x y : (G.B v k).Point} (a : IsMax x) (b : IsMax y) (e : (prepend s v c).toFun x = (prepend s v c).toFun y) : x = y :=
    chamber_ext a b fun j l => by simpa [chamber_succ_prepend, l, a, b] using congr(ch (j + 1) $e)
  have into : MapsTo t (hull p) (D c).dom := dom c ▸ mapsTo_univ ..
  have oc : gysin (D c) t z' ∈ OnHull fun y => p y ∧ ch 1 (Mor.fst.toFun y) = G.loopSL s.aff c := by
    refine Finsupp.supported_mono (fun x a y l cy => ⟨a.1 y l cy, ?_⟩) ((t.isMap p).gysin_on into o')
    obtain ⟨m, e⟩ := exists_pt (t.isMax cy)
    have := (Gap.zero (G := G) (w := [s]) (m := fun _ => c) (m' := m)).eq_zero_iff one_pos |>.1
      ((val c m).symm.trans (a.2.2 _ (((t.isMap p).le a.1 l).trans e.ge))) 1 le_rfl
    rw [← chamber_prefix_map (j := 1) one le_rfl (Mor.isMax _ cy)]
    exact congr(ch 1 $e).symm.trans ((chamber_point le_rfl m).trans ((QuotientGroup.eq.2 this).symm.trans (by simp [Chevalley.chamber, Chevalley.step])))
  obtain ⟨i, m, back, inv⟩ := (h.isMap Ends).exists_inverse (isClosed_hull_chamber_eq le_rfl le_rfl .fst .snd) (fun x ⟨_, a⟩ y ⟨_, b⟩ e => by
      rw [← Mor.prod_self a, ← Mor.prod_self b]
      exact congrArg₂ _ (inj (by simp [a]) (by simp [b]) (by simpa [h, a, b] using congr(Mor.fst.toFun $e)))
        (inj (by simp [a]) (by simp [b]) (by simpa [h, a, b] using congr(Mor.snd.toFun $e))))
    (upper_hull fun y => p y ∧ ch 1 (Mor.fst.toFun y) = G.loopSL s.aff c) fun y a cy => by
      replace a := (mem_hull cy).1 a
      obtain ⟨x, cx, e⟩ := start (Mor.fst.isMax cy) a.2
      obtain ⟨x', cx', e'⟩ := start (Mor.snd.isMax cy) (a.1.2.symm.trans a.2)
      have cl := Point.isMax_prod.2 ⟨cx, cx'⟩
      have e : h (x.prod x') = y := by simp [h, cl, e, e', cy]
      exact ⟨_, (mem_hull cl).2 ((ends _ cl).1 (e ▸ a.1.1)), e⟩
  have e : push h (push i (gysin (D c) t z')) = gysin (D c) t z' := by
    rw [← h.isLift.1.push_comp m (mapsTo_univ ..) oc, (h.isLift.1.comp m (mapsTo_univ ..)).push_congr (isMap_id m.upper) (fun _ a _ => inv a) oc, push_id]
  rw [← e]
  refine push_rat (h.isMap Ends) (SModEq.sub_mem.2 (mem_rat_ends (sub_mem (m.push_on back oc) o) ?_)) fun y cy a => ⟨(ends y cy).2 a, up.2 ?_⟩
  · let ins (v : List C.Node) : (Fin v.length → ℤ) →+ Fin (s :: v).length → ℤ := .mk' (Fin.cons 0 ·) fun _ _ => funext (Fin.cases rfl fun _ => rfl)
    have tail (v d) : reindex (· + 1) (ins v d) = d := funext fun i => dite_eq_left (Nat.succ_lt_succ i.2)
    rw [map_sub, sub_eq_zero]
    refine Localises.unique (((Localises.gysin r' t into o' (hasValue_root s.aff)).map (e := (ins u).prodMap (ins w)) fun P => ?_).congr fun f => ?_) r
    · conv_rhs => rw [← e, h.degree_push, Chow.Sym.map_map]
      rw [show h.deg.comp _ = .id _ from AddMonoidHom.ext fun ⟨_, _⟩ => by simp [h, prepend_deg, tail, prod_G, word_G, -List.length_cons], Chow.Sym.map_id]
    have (v) (ε : Satake.Sub v) (d) : bundle (Sub.cons (s := s) (false, ε)) (ins v d) = bundle ε d := by simp only [bundle_cons, tail]; simp
    have un (b) (ε : Satake.Sub u) : bundle (Sub.cons (s := s) (b, ε)) (unit 0) = if b then root s.aff else 0 := comb_unit _ (by simp)
    simp only [Fintype.sum_prod_type, ← Sub.cons.sum_comp]
    have val (a : Satake.Sub (s :: u)) (b : Satake.Sub (s :: w)) :
        DFunLike.coe (F := ((G.B (s :: u) k).prod (G.B (s :: w) k)).G →+ _) ((bundle a).coprod (bundle b)) (t.deg (D c).deg) = bundle a (unit 0) := by
      change bundle a ((pre one).deg _) + bundle b 0 = _
      rw [deg, pre_deg one one_pos, map_zero, add_zero]
    simp only [val, un]
    simp [tangent_cons, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (neg_mul _ _).symm.trans (congrArg₂ _ ?_ ?_)
    · have := root_ne_zero s.aff; field_simp
    · exact congrArg f (AddMonoidHom.ext fun d => congr($(this _ a d.1) + $(this _ b d.2)))
  obtain ⟨m, e⟩ := exists_pt (Mor.fst.isMax cy)
  simp (maxDischargeDepth := 5) [f, g, h, cy, ← e, chamber_prefix_map, chamber_succ_prepend, chamber_point, Chevalley.chamber, Chevalley.step, Gal.map, cons, fix]

theorem meet_cons (s : C.Node) {z : Chow.Cycle ((G.B u k).prod (G.B w k))} {z' φ} (o : z ∈ OnHull Ends) (r : Represents z φ) (o' : z' ∈ OnHull fun y => Ends y ∧ Meets 1 1 y)
    (r' : Represents z' ((whisker s.aff φ).submatrix (Sub.cons (s := s)).symm (Sub.cons (s := s)).symm)) (le : s :: u <+: s :: w) (le' : u <+: w) {j} (l : j ≤ u.length) :
    meetTo ((F.mor _).comp .fst) ((pre le).comp .snd) (j + 1) z' ≡
      ∑ c ∈ F.line, push ((prepend s u (toward c)).prod (prepend s w (toward c))) (meetTo ((F.mor _).comp .fst) ((pre le').comp .snd) j z)
      [SMOD Rat (Along Ends ((F.mor _).comp .fst) ((pre le).comp .snd) (j + 1))] := by
  induction j with
  | zero => exact first_cut F s o r o' r' le
  | succ j ih =>
  refine (cutAt_rat (Nat.succ_lt_succ l) (ih (by omega))).trans ?_
  rw [map_sum]
  refine .sum fun c mem => ?_
  have fix := F.map_toward mem
  generalize toward c = c at fix
  set h := (prepend (G := G) s u c).prod (prepend (G := G) s w c)
  have key (y) (cy : IsMax y) (a : Ends y) : Ends (h y) ∧ ((F.mor _).comp .fst).toFun (h y) = ((prepend s u c).comp ((F.mor _).comp .fst)).toFun y ∧
      ((pre le).comp .snd).toFun (h y) = ((prepend s u c).comp ((pre le').comp .snd)).toFun y := by
    obtain ⟨m, e⟩ := exists_pt (Mor.fst.isMax cy)
    obtain ⟨m', e'⟩ := exists_pt (Mor.snd.isMax cy)
    have : (cons c m).map F.σ = cons c (m.map F.σ) := funext (Nat.rec fix fun _ _ => rfl)
    exact ⟨by simpa [meets_iff, h, cy, chamber_succ_prepend] using a, by simp [h, cy, ← e, ← e', this]⟩
  have t := meet_on (j := j) ((F.mor _).comp .fst) ((pre le').comp .snd) o
  refine (push_cutAt (p := Ends) (p' := Ends) (h.isMap _) key (Nat.succ_lt_succ l) (on_mono t fun y cy a => ⟨a.1, ?_⟩)).symm.trans ?_
  · rintro (_ | i) b
    · rfl
    exact (chamber_succ_prepend s c (by omega) (Mor.isMax _ cy)).trans (.trans (congrArg _ (a.2 i (by omega))) (chamber_succ_prepend s c (by omega) (Mor.isMax _ cy)).symm)
  have := cutAt_comp (j' := j + 1) (prepend s u c) 1 l (Nat.succ_lt_succ l) (prepend_cone s c)
    (by rw [prepend_deg, one_smul, one_smul]; constructor <;> funext i <;> refine (dite_eq_left (Nat.succ_lt_succ i.2)).trans ?_ <;> simp [rest, degrees_apply, unit]) ⟨1, one_ne_zero, fun h => by simpa using h.cons s c l⟩ t
  rw [Nat.cast_one, one_smul] at this
  exact push_rat (h.isMap _) this fun y cy a => by simp only [Along, key y cy a.1, a.2, and_self]

end ArthurParameters.Trace
