import Gln.GaussianModel.ArthurParameters.Chow.AffineSpace
import Gln.GaussianModel.ArthurParameters.BottSamelson.CoordinateSubspaceClasses

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word.Basis
open RamanujanBound Variety Chow Satake Trace Cartan Chevalley
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n} {u w : List C.Node} {j : ℕ} {ε : Satake.Sub w} {e e' : ℕ → Bool}
  {S : Set (G.B w k).Point}

theorem path_congr (h : ∀ i < j, e i = e' i) : path w e j = path w e' j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.forall_lt_succ_right] at h; simp only [path, ih h.1, h.2]

theorem isFree_iff (l : j < w.length) (h : ∀ i < j, e i = e' i) : e j = e' j ↔ (IsFree w e j ↔ IsFree w e' j) := by
  simp only [IsFree, l, exists_true_left, path_succ w _ l, path_congr h]
  cases e j <;> cases e' j <;> simp [mul_smul]

open Classical in
variable (w) in
def retraction : Order w := ⟨fun ε => {j ∈ .range w.length | IsFree w (bits ε) j}, by simp +contextual, fun l h => by simpa [l] using isFree_iff l h⟩

theorem mem_free : j ∈ (retraction w).free ε ↔ IsFree w (bits ε) j := by simpa [retraction] using fun h : IsFree w (bits ε) j => h.1

theorem value_general {f : StepCoordinateRing k} {J} {R : Type} [CommRing R] [Algebra k R] {c : ℕ → R} (z : ∀ j ∉ J, c j = 0) :
    (value (chart e (Tower.Model.general k J)) f).aeval c = value (chart e c) f := by
  rw [map_value, map_chart]; congr 3; funext j; by_cases m : j ∈ J <;> simp [Tower.Model.general, m, z]

theorem face_mem (cl : IsClosed S) {J} (h : ∀ c : ℕ → k, (∀ j ∉ J, c j = 0) → pt G w (chart e c) ∈ S) : (G.model w k).face e J ∈ S := by_contra fun no => by
  obtain ⟨s, -, p, q⟩ := Variety.exists_chart cl.isOpen_compl no
  refine p (((G.model w k).mem_face e J s.mem).2 (MvPolynomial.funext fun c => by_contra fun ne => ?_))
  refine q (mt (Coords.mem_pt _ s.mem).1 fun z => ne ?_) (h (fun j => (Tower.Model.general k J j).aeval c) (by simp +contextual [Tower.Model.general]))
  exact (map_value (MvPolynomial.aeval c) _ _).trans (by rw [map_chart, map_zero]; exact z)

theorem exists_retracts {K : Type} [Field K] (m : Gal K) : ∃ ε : Satake.Sub w, G.Retracts w (bits ε) m :=
  have ⟨e, r⟩ := G.exists_retracts w m
  (exists_bits w e).exists.imp fun _ p j l => (r j l).trans (path_congr fun i q => p i (q.trans_le l)).symm

variable (G k w) in
theorem exists_forms (M : (G.tower w k).Model w.length) : ∃ rank : Satake.Sub w → ℤ, ∀ ε, ∃ s : M.X.Form, ∀ {K : Type} [Field K] [Algebra k K] {m : Gal K} {x},
    G.Retracts w (bits x) m → rank x ≤ rank ε → (s.val ∉ (M.coords m).pt.ideal ↔ x = ε) := by
  obtain ⟨rank, h⟩ := G.exists_rank w k M
  refine ⟨(rank <| bits ·), fun ε => ?_⟩
  obtain ⟨f, ⟨g, hom⟩, h⟩ := h (bits ε)
  have mem := (M.action (.id _)).part_le _ (M.mem_part (.id _) hom)
  refine ⟨⟨_, f, mem⟩, ?_⟩
  intro K _ _ m x r le
  refine .trans ?_ ((h K m (bits x) r le).trans ⟨fun q => bits_ext fun j l => Retracts.unique (j := j) r q l, fun e => by rwa [← e]⟩)
  rw [(M.coords m).mem_pt mem]; rfl

variable (G k w) in
theorem exists_attractingCellPaving : ∃ (cell : (G.B w k).Point → Satake.Sub w) (rank : Satake.Sub w → ℤ) (s : Satake.Sub w → (G.B w k).Form),
    (∀ (K : Type) [Field K] [Algebra k K] (m : Gal K) ε, cell ((G.model w k).coords m).pt = ε ↔ G.Retracts w (bits ε) m) ∧
      ∀ ε y, rank (cell y) ≤ rank ε → ((s ε).val ∉ y.ideal ↔ cell y = ε) := by
  obtain ⟨rank, h⟩ := exists_forms k G w (G.model w k)
  choose s iff using h
  have (y : (G.B w k).Point) : ∃ x, ∀ ε, rank x ≤ rank ε → ((s ε).val ∉ y.ideal ↔ x = ε) := by
    obtain ⟨m, v⟩ := (G.model w k).coords_surjective y.coords
    exact (exists_retracts m).imp fun x r ε le => by simpa only [v, y.pt_coords] using iff ε r le
  choose cell all using this
  refine ⟨cell, rank, s, fun K _ _ m ε => ?_, fun ε y => all y ε⟩
  have key {ε} (q : G.Retracts w (bits ε) m) : cell ((G.model w k).coords m).pt = ε := (le_total _ _).elim
    (fun le => (all _ _ le).1 ((iff _ q le_rfl).2 rfl)) fun le => ((iff _ q le).1 ((all _ _ le_rfl).2 rfl)).symm
  obtain ⟨x, r⟩ := exists_retracts (G := G) (w := w) m
  exact ⟨fun e => by rwa [← e, key r], key⟩

theorem mem_rat (up : IsUpperSet S) (cl : ∀ ε m, G.Retracts w (bits ε) m → pt G w m ∈ S → (retraction w).cell k G ε ∈ S) {z} (o : z ∈ on S) (zero : degree z = 0) :
    z ∈ rat S := by
  suffices ∀ y ∈ S, .single y 1 ∈ on (.range ((retraction w).cell k G)) ⊔ rat S by
    obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (show z ∈ _ from on_mem .id o this)
    rwa [(retraction w).eq_zero p ((degree_rat (S := S) (SModEq.sub_mem.2 (by simpa))).trans zero), zero_add]
  obtain ⟨cell, rank, s, ret, iff⟩ := exists_attractingCellPaving k G w
  have normal {K : Type} [Field K] [Algebra k K] (v : (G.B w k).Coords K) : ∃ c : ℕ → K, (∀ j ∉ (retraction w).free (cell v.pt), c j = 0) ∧
      ∀ g, ∀ f ∈ (G.B w k).deg g, (f ∈ v.pt.ideal ↔ value (chart (bits (cell v.pt)) c) f.1 = 0) := by
    obtain ⟨m, rfl⟩ := (G.model w k).coords_surjective v
    obtain ⟨c, z, same⟩ := (G.retracts_iff w _).1 ((ret K m _).1 rfl)
    obtain ⟨χ, same⟩ := (G.sameChambers_iff (k := k) le_rfl).1 same
    refine ⟨fun j => if j < w.length then c j else 0, fun j no => ite_eq_right_iff.2 (z j · (mt mem_free.2 no)), fun g f h => (Coords.mem_pt _ h).trans ?_⟩
    refine (((G.model w k).le f.2 K _ _ same).symm.trans (h K χ _)).congr_left.trans ((χ.val_isUnit _).mul_right_eq_zero.trans (Eq.congr_left ?_))
    exact (G.model w k).le f.2 K _ _ (.of_eq fun j l => by simp [chart, l])
  have le (y) : (retraction w).cell k G (cell y) ≤ y := by
    obtain ⟨c, z, h⟩ := normal y.coords
    rw [y.pt_coords] at z h
    exact le_of_forms fun g f p m => (h g f p).2 (by rw [← value_general z, ((G.model w k).mem_face _ _ p).1 m, map_zero])
  have self (ε) : cell ((retraction w).cell k G ε) = ε := (ret _ _ _).2 (G.retracts_chart w _ fun j _ no => by simp [Tower.Model.general, mem_free, no])
  obtain ⟨b, low⟩ := Finite.exists_ge rank
  intro y mem
  induction n : (rank (cell y) - b).toNat using Nat.strong_induction_on generalizing y with | _ r ih
  obtain eq | lt := (le y).eq_or_lt
  · exact Submodule.mem_sup_left (single_on (S := .range ((retraction w).cell k G)) ⟨_, eq⟩ 1)
  have rank_le {x} (l : (retraction w).cell k G (cell y) ≤ x) (ne : cell x ≠ cell y) : rank (cell x) < rank (cell y) := not_le.1 fun p =>
    ne (((iff _ _ (by rwa [self])).1 (mt (l ·) ((iff _ x le_rfl).2 rfl))).symm.trans (self _))
  have inside {x} (l : (retraction w).cell k G (cell y) ≤ x) (no : (s (cell y)).val ∉ x.ideal) : cell x = cell y := by_contra fun ne => ne ((iff _ _ (rank_le l ne).le).1 no)
  have sub : Set.Ici ((retraction w).cell k G (cell y)) ⊆ S := by
    obtain ⟨x, l, c, no⟩ := Point.exists_isMax_notMem ((iff _ y le_rfl).2 rfl)
    obtain ⟨m, rfl⟩ := exists_pt c
    exact up.Ici_subset (cl _ m ((ret k m _).1 (inside ((le y).trans l) no)) (up l mem))
  set J := (retraction w).free (cell y)
  let c (j) : MvPolynomial J k := if h : j ∈ J then .X ⟨j, h⟩ else 0
  obtain ⟨z, o, r⟩ := exists_boundary (X := G.B w k) ((value (chart (bits (cell y)) c)).comp (G.model w k).A.val)
    ((G.model w k).eq_top (chart (bits (cell y)) c) fun _ m => Ideal.le_radical (Ideal.mem_map_of_mem _ m))
    (fun t => ((G.model w k).mem_face _ _ t.mem).trans ⟨fun z => (value_general (J := J) (c := c) (by simp +contextual [c])).symm.trans (congr(MvPolynomial.aeval c $z).trans (map_zero _)), fun z => by
      refine .trans ?_ (((map_value _ _ _).symm.trans congr(MvPolynomial.rename Subtype.val $z)).trans (map_zero _))
      rw [map_chart]; congr 3; funext j; change Tower.Model.general k J j = _; by_cases m : j ∈ J <;> simp [Tower.Model.general, c, m]⟩) (s (cell y)) (fun i x l no => by
      obtain ⟨v, l', no⟩ := Point.exists_coords_ne no
      obtain ⟨a, -, h⟩ := normal v
      rw [inside (l.trans l') (mt (v.mem_pt (s _).mem).1 no)] at h
      obtain ⟨g, f, t, p, q, ne, e⟩ := (G.model w k).exists_ratio_poly (bits (cell y)) a (.X i) 0
      refine ⟨1, one_ne_zero, ⟨_, f, p⟩, ⟨_, t, q⟩, zero_add g, fun m => ne ((h _ _ q).1 (l' m)), show value _ f.1 = _ * value _ t.1 from ?_⟩
      simpa [Tower.Model.aeval_onChart, (retraction w).lt _ i.2, show c i = .X i from dif_pos i.2, -MvPolynomial.aeval_eq_bind₁] using congr(MvPolynomial.aeval c $e)) lt
  refine (Submodule.sub_mem_iff_left _ (on_mem .id o fun x p => ih _ ?_ x (sub p.1) rfl)).1 (Submodule.mem_sup_right (rat_mono sub (SModEq.sub_mem.1 r)))
  have := rank_le p.1 fun e => (iff _ x (by rw [e])).2 e p.2
  have := low (cell x); omega

theorem mem_rat_univ {z : Chow.Cycle (G.B w k)} (zero : degree z = 0) : z ∈ rat .univ := mem_rat isUpperSet_univ (by simp) (on_univ z) zero

theorem line_mem (w : List C.Node) (j) : (fun ε : Satake.Sub w => line w ε.1 j) ∈ (H w).L 1 := by
  induction w generalizing j with
  | nil => exact zero_mem _
  | cons s w ih =>
    obtain _ | j := j
    · exact Obj.congr (i := 1) (sub_mem (const_mem_word (root_mem s.aff) _) (divisor_mem _ 0)) (Sub.cons.surjective.forall.2 (by simp [line, Satake.divisor]))
    · exact mem_cons.2 ⟨Obj.congr (ih j) (by simp [line]), Obj.congr (i := 0) (zero_mem _) (by simp [line])⟩

theorem sum_mem_forms {v d} (m : v ∈ (H w).L d) (l : List (Fin w.length → ℤ)) :
    ∑ ε, v ε / tangent ε * Sym.lift (bundle ε) (l.map c₁).prod ∈ Satake.forms ι (d + l.length - w.length) := by
  induction l generalizing v d with
  | nil =>
    convert mul_mem_forms (d := d + (0 : ℕ) - w.length) (int_mem ((-1) ^ w.length)) (integral_mem m) using 1
    rw [integral_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [tangent, div_eq_mul_inv, ← inv_pow]; ring
  | cons g l ih =>
    have : (fun ε : Satake.Sub w => bundle ε g) ∈ (H w).L 1 := Obj.congr (i := 1) (sum_mem (t := .univ) fun j _ => zsmul_mem (line_mem w j.1) (g j)) (by simp [bundle, comb])
    simpa [mul_div_right_comm, mul_assoc, add_assoc, add_comm (1 : ℤ)] using ih (mul_mem_word m this rfl)

theorem Order.exists_hasClass (O : Order w) (up : IsUpperSet S) (cl : ∀ ε, origin k G ε ∈ S → O.cell k G ε ∈ S) {v d} (m : v ∈ (H w).L d)
    (sub : ∀ ε, v ε ≠ 0 → origin k G ε ∈ S) : ∃ z ∈ on S, HasClass z v ∧ ∀ y ∈ z.support, y.dim + d = w.length := by
  classical
  have mono {p : Chow.Sym (Fin w.length → ℤ) → Prop} (add : ∀ P Q, p P → p Q → p (P + Q)) (smul : ∀ (c : ℂ) P, p P → p (c • P)) (h : ∀ l : List _, p (l.map c₁).prod) (P) : p P := by
    exact one_mul P ▸ Sym.induction (p := fun P => ∀ l : List _, p ((l.map c₁).prod * P)) P (by simpa) (fun _ _ a b l => mul_add (List.prod (l.map c₁)) _ _ ▸ add _ _ (a l) (b l))
      (fun c _ a l => by simpa using smul c _ (a l)) (fun g _ a l => by simpa [mul_comm (c₁ g) (List.prod _), mul_assoc] using a (g :: l)) []
  have (P : _) : ∃ c : ℂ, HasValue (MvPolynomial.aeval 0) (∑ ε, v ε / tangent ε * Sym.lift (bundle ε) P) c := by
    induction P using mono with
    | add _ _ p q => exact ⟨_, by simpa only [map_add, mul_add, Finset.sum_add_distrib] using p.choose_spec.add q.choose_spec⟩
    | smul c _ p => exact ⟨_, by simpa only [map_smul, mul_smul_comm, Finset.smul_sum] using p.choose_spec.smul c⟩
    | h l => exact ⟨_, hasValue_form _ (sum_mem_forms m l)⟩
  choose D val using this
  obtain ⟨z, o, loc⟩ := O.exists_cycle up cl (fun ε no => by simp [not_imp_comm.1 (sub ε) no]) val
  have part (z : Chow.Cycle (G.B w k)) (l : List (G.B w k).G) :
      degree (z.filter fun y => y.dim + d = w.length) (l.map c₁).prod = if l.length + d = w.length then degree z (l.map c₁).prod else 0 := by
    induction z using Finsupp.induction_linear with
    | zero => simp [Finsupp.filter_zero]
    | add a b p q => simp only [Finsupp.filter_add, map_add, LinearMap.add_apply, p, q, ite_add_ite, add_zero]
    | single y c =>
      have : degree (.single y c) (l.map c₁).prod = c * if l.length = y.dim then y.number l else 0 := by
        rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, degree_single]; rfl
      by_cases e : y.dim + d = w.length
      · rw [Finsupp.filter_single_of_pos (a := y) _ (by exact e), this]; split_ifs <;> first | rfl | omega | simp
      · rw [Finsupp.filter_single_of_neg (a := y) _ (by exact e), this, map_zero, LinearMap.zero_apply]; split_ifs <;> first | rfl | omega | simp
  refine ⟨z.filter fun y => y.dim + d = w.length, fun y p => o (Finset.mem_of_mem_filter _ p), fun P => ?_, fun y p => (Finset.mem_filter.1 p).2⟩
  convert loc P using 1
  induction P using mono with
  | add P Q p q => exact (map_add _ P Q).trans (congr($p + $q).trans (map_add _ P Q).symm)
  | smul c P p => exact (map_smul _ c P).trans (congr(c • $p).trans (map_smul _ c P).symm)
  | h l => exact (part z l).trans (ite_eq_left_iff.2 fun ne : l.length + d ≠ _ => (value_forms (sum_mem_forms m l) (by omega)).unique (loc _))

end ArthurParameters.Word.Basis
