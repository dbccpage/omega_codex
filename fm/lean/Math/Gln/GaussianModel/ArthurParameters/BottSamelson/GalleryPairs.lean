import Gln.GaussianModel.ArthurParameters.BottSamelson.ClosedGalleryCycles

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word.Basis
open RamanujanBound Variety Chow Satake Trace Cartan Chevalley
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n} {u w : List C.Node} {v : List C.Node} {i j r : ℕ}
  {X Y : Variety k} [X.Projective] [Y.Projective]
open scoped LaurentSeries

theorem dim_push {S} {f : Y.Point → X.Point} (m : IsMap S f) {p : ℕ → Prop} {z} (o : z ∈ on S) (h : ∀ y ∈ z.support, p y.dim) : ∀ x ∈ (push f z).support, p x.dim :=
  show push f z ∈ on {x | p x.dim} from on_mem (S := {y ∈ S | p y.dim}) _ (fun y s => ⟨o s, h y s⟩) fun y s => by
    obtain ⟨n, d, e⟩ := m.push_single s.1
    by_cases z : n = 0
    exacts [by simp [e, z], e 1 ▸ single_on (show p _ from d.1 z ▸ s.2) _]

theorem degree_push {S} {f : Y.Point → X.Point} (m : IsMap S f) {e : X.G →+ Y.G} (h : ∀ g, Pulls S f g (c₁ (e g))) {z} (o : z ∈ on S) (P) :
    degree (push f z) P = degree z (Chow.Sym.map e P) := m.degree_push _ (by simpa) o P

def back (d r j : ℕ) : Fin d → ℤ := if j < r then unit j else -unit (d + r - 1 - j)

variable (G k) in
theorem exists_unbend (a : r ≤ u.length) (b : r ≤ w.length) (same : u.take r = w.take r) (e : v = w ++ (u.drop r).reverse) :
    ∃ f : (G.B v k).Point → ((G.B u k).prod (G.B w k)).Point, IsMap (hull (LastChamberEq r)) f ∧
      (∀ x, IsMax x → LastChamberEq r x → (∀ j ≤ u.length, ch j (Mor.fst.toFun (f x)) = ch (if j < r then j else v.length + r - j) x) ∧
        ∀ j ≤ w.length, ch j (Mor.snd.toFun (f x)) = ch j x) ∧
      ∀ z ∈ OnHull (LastChamberEq r), ∀ P, degree (push f z) P = degree z (Chow.Sym.map ((comb (back v.length r)).coprod (comb unit)) P) := by
  have len : v.length + r = w.length + u.length := by simp [e]; omega
  have pfx : w <+: v := e ▸ w.prefix_append _
  obtain ⟨f, m, val, pull⟩ := exists_splice (G := G) u (isClosed_hull_closedGalleries (G := G) (k := k) (w := v) (j := r) (by omega))
    (fun j => ch (if j < r then j else v.length + r - j)) (back v.length r)
    (fun x _ h => by obtain rfl | p := r.eq_zero_or_pos; exacts [by simpa using h.trans (word_chamber_zero x), by simp [p]]) fun j l => by
      by_cases p : j < r
      · refine ⟨v, self, j, false, by omega, ?_, by simp [back, p]; rfl, fun x _ h => ⟨by simp [p], ?_⟩⟩
        · simpa [e, p, l, p.trans_le b, List.getElem_append_left] using congr($same[j]?).symm
        · obtain rfl | q := (Nat.succ_le_of_lt p).eq_or_lt; exacts [by simpa using h, by simp [q]]
      · refine ⟨v, self, v.length + r - 1 - j, true, by omega, ?_, by simp [back, p]; rfl, fun x _ _ => ?_⟩
        · subst e; rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_drop]; congr 1; rw [List.length_drop]; omega
        · simp only [self_apply, p, show ¬j + 1 < r by omega, ↓reduceIte]; constructor <;> congr 1 <;> omega
  have m' := (pre (G := G) (k := k) pfx).isMap (LastChamberEq r)
  have eq (x) (s : x ∈ hull (LastChamberEq r)) (c) := m.pair_eq m' s c
  refine ⟨_, m.pair m', fun x c h => ?_, fun z o => (m.pair m').degree_push _ (fun g z o P => ?_) o⟩
  · rw [eq x ((mem_hull c).2 h) c, Mor.fst_prod, Mor.snd_prod]
    exact ⟨val x c h, fun j l => chamber_prefix_map pfx l c⟩
  have p := ((m.pair m').pulls_iff m (Set.mapsTo_univ ..) Mor.fst.isLift fun x s c => by rw [eq x s c, Mor.fst_prod]).1 (pull g.1) z o P
  have q := ((m.pair m').pulls_iff m' (Set.mapsTo_univ ..) Mor.snd.isLift fun x s c => by rw [eq x s c, Mor.snd_prod]).1 (((pre pfx).lift (upper_hull _)).pulls g.2) z o P
  rw [show (pre (G := G) (k := k) pfx).deg = comb unit from unit_ext fun j l => (pre_deg pfx l).trans (comb_unit _ l).symm] at q
  conv_lhs => rw [show g = Mor.fst.deg g.1 + Mor.snd.deg g.2 from (Prod.fst_add_snd g).symm]
  rw [(m.pair m').degree_gysin_add o, LinearMap.add_apply, p, q, ← map_add, ← add_mul, ← map_add]
  exact congrArg (fun Q => degree z (Q * P)) (Sym.map_c₁ ((comb (back v.length r)).coprod (comb unit)) g).symm

theorem line_append (a : Satake.Sub u) (l) : (∀ j < u.length, line (u ++ w) (a.1 ++ l) j = line u a.1 j) ∧ ∀ j, line (u ++ w) (a.1 ++ l) (j + u.length) = walk u a.1 • line w l j := by
  induction u, a using Sub.induction with
  | nil => simp
  | step s u b a ih => exact ⟨by rintro (_ | j) p; exacts [rfl, congrArg (_ • ·) (ih.1 j (by simpa using p))], fun j => by simp [line, ih.2, mul_smul]⟩

theorem line_rev (a : Satake.Sub u) : ∀ i j, i + j + 1 = u.length → walk u a.1 • line u.reverse a.1.reverse j = -line u a.1 i := by
  induction u, a using Sub.induction with
  | nil => simp
  | step s u b a ih =>
    have h := line_append (w := [s]) (Sub.reverse a) [b]
    simp only [Sub.moves_reverse, List.length_reverse] at h
    rintro (_ | i) j e <;> simp only [List.length_cons] at e
    · obtain rfl : j = 0 + u.length := by omega
      simp only [Sub.moves_cons, List.reverse_cons, h.2]; cases b <;> simp [line, mul_smul]
    · simp [h.1 j (by omega), line, mul_smul, ih i j (by omega)]

theorem line_back {x : Satake.Sub u} {y : Satake.Sub w} (e : walk w y.1 = walk u x.1) (l : i + j + 1 = u.length) :
    line (w ++ u.reverse) (y.1 ++ x.1.reverse) (j + w.length) = -line u x.1 i := by rw [(line_append y _).2, e, line_rev x i j l]

theorem bend_div_tangent {φ : Mat u w} (h : Keeps (H u) (H w) φ) (y x) :
    correspondenceCycle φ _ (Sub.append (y, Sub.reverse x)) / tangent (Sub.append (y, Sub.reverse x)) = (-1) ^ u.length * (φ y x / tangent y) := by
  by_cases z : φ y x = 0
  · simp [z]
  have e : walk w y.1 = walk u x.1 := by simpa only [wordOf_endpoint] using h y x z
  simp only [bend_apply_append_reverse, tangent, Sub.moves_append, Sub.moves_reverse, euler_append, euler_reverse, e, smul_inv_smul, List.length_append, List.length_reverse, pow_add]
  have := walls_ne_zero u x.1
  obtain s | s := neg_one_pow_eq_or (Frac ι) u.length <;> rw [s] <;> field_simp

theorem bundle_back {ε : Satake.Sub v} {x : Satake.Sub u} {y : Satake.Sub w} (a : ∀ j < u.length, bundle ε (back v.length r j) = line u x.1 j)
    (b : ∀ j < w.length, bundle ε (unit j) = line w y.1 j) : (bundle ε).comp ((comb (back v.length r)).coprod (comb unit)) = (bundle x).coprod (bundle y) := by
  rw [AddMonoidHom.comp_coprod]
  congr 1 <;> refine unit_ext fun j l => (congrArg (bundle ε) (comb_unit _ l)).trans (.trans ?_ (comb_unit _ l).symm)
  exacts [a j l, b j l]

variable (G k) in
theorem exists_represents {d φ} (h : IsHom (H u) (H w) d φ) : ∃ z ∈ on (hull (Ends (G := G) (k := k))), Represents z φ ∧ ∀ y ∈ z.support, y.dim + d = w.length := by
  obtain ⟨z, o, cl, dim⟩ := exists_core k G (Submodule.smul_mem _ ((-1 : ℂ) ^ u.length) ((bend_mem_iff_isHom h.keeps rfl).2 h)) fun ε ne => h.keeps.walk_eq_one_of_correspondenceCycle_ne_zero rfl ε fun z => ne (by simp [z])
  obtain ⟨f, m, val, deg⟩ := exists_unbend k G (v := w ++ u.reverse) u.length.zero_le w.length.zero_le rfl rfl
  refine ⟨push f z, Trace.push_on m o fun x c r => ?_, (Localises.map cl (deg z o)).congr fun F => ?_, dim_push m o (p := (· + d = w.length)) fun y s => ?_⟩
  · exact ((val x c r).1 _ le_rfl).trans (.trans (by simp) ((val x c r).2 _ le_rfl).symm)
  swap; have := dim y s; simp at this; omega
  refine (Fintype.sum_equiv ((Equiv.prodComm ..).trans (((Equiv.refl _).prodCongr Sub.reverse).trans Sub.append)) _ _ fun (x, y) => ?_).symm
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Pi.smul_apply, smul_div_assoc, bend_div_tangent h.keeps]
  by_cases z : φ y x = 0
  · simp [z]
  refine congrArg₂ (· * F ·) (by simp [Algebra.smul_def, ← mul_assoc, ← mul_pow]) (bundle_back (fun j l => ?_) fun j l => ?_).symm
  · rw [back, ite_eq_right j.not_lt_zero, map_neg, bundle, comb_unit _ (by simp; omega), neg_eq_iff_eq_neg,
      ← line_back (y := y) (j := u.length - 1 - j) (by simpa only [wordOf_endpoint] using h.keeps y x z) (by omega)]
    congr 1; simp; omega
  · exact (comb_unit _ (by simp; omega)).trans ((line_append y _).1 j l)

variable (G k) in
theorem exists_whisker {d φ} (h : IsHom (H u) (H w) d φ) (s : C.Node) : ∃ z ∈ on (hull fun y : ((G.B (s :: u) k).prod (G.B (s :: w) k)).Point => Ends y ∧ Meets 1 1 y),
    Represents z ((whisker s.aff φ).submatrix Sub.cons.symm Sub.cons.symm) := by
  obtain ⟨z, o, cl⟩ := exists_core_cons k G s ((bend_mem_iff_isHom h.keeps rfl).2 h) (h.keeps.walk_eq_one_of_correspondenceCycle_ne_zero rfl)
  obtain ⟨f, m, val, deg⟩ := exists_unbend k G (v := s :: (w ++ u.reverse)) (u := s :: u) (w := s :: w) (r := 1) (by simp) (by simp) rfl rfl
  refine ⟨_, Submodule.smul_mem _ _ (Trace.push_on m o fun x c r => ⟨?_, ?_⟩), ((Localises.map cl (deg z o)).smul ((-1) ^ u.length)).congr fun F => ?_⟩
  · exact ((val x c r).1 _ le_rfl).trans (.trans (by congr 1; simp; omega) ((val x c r).2 _ le_rfl).symm)
  · exact ((val x c r).1 _ (by simp)).trans (r.trans ((val x c r).2 _ (by simp)).symm)
  refine (Fintype.sum_of_injective (fun ε => let (b, ε) := Sub.cons.symm ε; let (y, x) := Sub.append.symm ε; (Sub.cons (b, Sub.reverse.symm x), Sub.cons (b, y))) ?_ _ _ ?_ fun ε => ?_)
  · refine Function.LeftInverse.injective (g := fun p => Sub.cons ((Sub.cons.symm p.1).1, Sub.append ((Sub.cons.symm p.2).2, Sub.reverse (Sub.cons.symm p.1).2))) fun ε => by simp
  · simp only [Prod.forall, Sub.cons.surjective.forall]
    intro a x b y no
    simp [show b ≠ a from fun e => no ⟨Sub.cons (a, Sub.append (y, Sub.reverse x)), by simp [e]⟩]
  obtain ⟨⟨b, ε⟩, rfl⟩ := Sub.cons.surjective ε
  obtain ⟨⟨y, x⟩, rfl⟩ := Sub.append.surjective ε
  obtain ⟨x, rfl⟩ := Sub.reverse.surjective x
  have tan {w} (ε : Satake.Sub w) : tangent (Sub.cons (s := s) (b, ε)) = Satake.step s.aff b • tangent ε * if b then root s.aff else -root s.aff := by
    cases b <;> simp [tangent, euler_cons, pow_succ] <;> ring
  simp only [Equiv.symm_apply_apply, Obj.up_apply, tan, ← div_div, ← Satake.smul_div, bend_div_tangent h.keeps]
  by_cases z : φ y x = 0
  · simp [z]
  refine congrArg₂ (· * F ·) (by simp [Algebra.smul_def, mul_div_assoc, ← mul_assoc, ← mul_pow]) (bundle_back ?_ fun j l => (comb_unit _ (by simp at l ⊢; omega)).trans ?_)
  · rintro (_ | j) l
    · exact comb_unit _ (Nat.succ_pos _)
    rw [List.length_cons] at l
    rw [back, ite_eq_right (by omega), map_neg, bundle, comb_unit _ (by simp), show (s :: (w ++ u.reverse)).length + 1 - 1 - (j + 1) = u.length - 1 - j + w.length + 1 by simp; omega]
    simp [line, line_back (y := y) (i := j) (j := u.length - 1 - j) (by simpa only [wordOf_endpoint] using h.keeps y x z) (by omega)]
  · obtain _ | j := j
    exacts [rfl, congrArg (Satake.step s.aff b • ·) ((line_append y _).1 j (by simpa using l))]

theorem mem_rat_ends {z : Chow.Cycle ((G.B u k).prod (G.B w k))} (o : z ∈ on (hull Ends)) (e : degree z = 0) : z ∈ rat (hull Ends) := by
  obtain ⟨f, m, val, -⟩ := exists_unbend k G (v := w ++ u.reverse) u.length.zero_le w.length.zero_le rfl rfl
  have len : (w ++ u.reverse).length = w.length + u.length := by simp
  let c (j) (y : ((G.B u k).prod (G.B w k)).Point) := if j ≤ w.length then ch j (Mor.snd.toFun y) else ch (w.length + u.length - j) (Mor.fst.toFun y)
  have late {i j y} (h : Ends y) (l : w.length ≤ j) (e : i + j = w.length + u.length) : c j y = ch i (Mor.fst.toFun y) := by
    obtain rfl | l := l.eq_or_lt
    exacts [(ite_eq_left le_rfl).trans (h.symm.trans (by congr 1; omega)), (ite_eq_right l.not_ge).trans (by congr 1; omega)]
  obtain ⟨g, m', val', pull⟩ := exists_splice (G := G) (w ++ u.reverse) (p := Ends) (isClosed_hull_chamber_eq le_rfl le_rfl Mor.fst Mor.snd) c
    (fun j => if j < w.length then Mor.snd.deg (unit j) else Mor.fst.deg (-unit (w.length + u.length - 1 - j))) (by simp [c]) fun j l => by
      by_cases p : j < w.length
      · exact ⟨w, Mor.snd, j, false, p, (List.getElem_append_left p).symm, ite_eq_left p, fun y _ _ => ⟨ite_eq_left p.le, ite_eq_left p⟩⟩
      · refine ⟨u, Mor.fst, w.length + u.length - 1 - j, true, by omega, ?_, ite_eq_right p, fun y _ h => ⟨late h (by omega) (by simp; omega), late h (by omega) (by simp; omega)⟩⟩
        rw [List.getElem_append_right (by omega), List.getElem_reverse]; congr 1; omega
  have core (y) (c : IsMax y) (h : Ends y) : LastChamberEq 0 (g y) := by rw [LastChamberEq, val' y c h _ le_rfl, late (i := 0) h (by omega) (by omega), word_chamber_zero, word_chamber_zero]
  have := mem_rat_core (Trace.push_on m' o core) (LinearMap.ext fun P => (degree_push m' pull o P).trans congr($e _))
  have := Trace.push_rat (p' := Ends) m (SModEq.zero.2 this) fun x c r => ((val x c r).1 _ le_rfl).trans (.trans (by simp) ((val x c r).2 _ le_rfl).symm)
  rwa [← m.push_comp m' (Trace.maps m' core) o, (m.comp m' (Trace.maps m' core)).push_congr (isMap_id (upper_hull _)) (fun y s c => ?_) o, push_id, map_zero, SModEq.zero] at this
  have h := (mem_hull c).1 s
  have c' := m.isMax (Trace.maps m' core s) (m'.isMax s c)
  obtain ⟨p, q⟩ := val _ (m'.isMax s c) (core y c h)
  refine (Mor.prod_self c').symm.trans (.trans (congrArg₂ _ ?_ ?_) (Mor.prod_self c)) <;> refine chamber_ext (Mor.isMax _ c') (Mor.isMax _ c) fun j l => ?_
  · rw [p j l, ite_eq_right j.not_lt_zero, val' y c h _ (by omega), late (i := j) h (by omega) (by omega), id]
  · rw [q j l, val' y c h _ (by omega)]; exact ite_eq_left l

end ArthurParameters.Word.Basis
