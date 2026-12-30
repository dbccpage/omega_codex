import Gln.GaussianModel.ArthurParameters.Chow.DirectImage02

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open Divisor
variable {k : Type} [Field k] [IsAlgClosed k] {X X' Y W : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [W.Projective]
  {S : Set Y.Point} {T : Set X.Point} {U : Set W.Point} {f : Y.Point → X.Point} {f' : Y.Point → X'.Point} {h : W.Point → Y.Point}
  {z : Cycle Y} {y : Y.Point} {w : W.Point} {e : X.G →+ Y.G} {Φ : Y.Coords k → X.Coords k} {N : ℕ}

structure IsRootLift (S : Set Y.Point) (f : Y.Point → X.Point) (N : ℕ) (e : X.G →+ Y.G) (Φ : Y.Coords k → X.Coords k) : Prop extends IsMap S f where
  ne : N ≠ 0
  pt (v : Y.Coords k) : v.pt ∈ S → f v.pt = (Φ v).pt
  forms (s : X.Form) : IsRoot S (e s.deg) fun v => (Φ v).eval s.val ^ N

theorem IsLift.isRootLift (l : IsLift S f e Φ) : IsRootLift S f 1 e Φ := ⟨l.1, one_ne_zero, l.pt, fun s => by simpa using (l.forms s).isRoot⟩

theorem exists_isRootLift [Nonempty X.Point] (u : IsUpperSet S) (ne : N ≠ 0) (forms : ∀ s : X.Form, IsRoot S (e s.deg) fun v => (Φ v).eval s.val ^ N) :
    ∃ f, IsRootLift S f N e Φ := by
  have (y : Y.Point) : ∃ x, ∀ v : Y.Coords k, v.pt ∈ S → v.pt = y → x = (Φ v).pt := by
    by_cases h : ∃ v : Y.Coords k, v.pt = y
    swap; exact ⟨Classical.arbitrary _, fun v _ e => absurd ⟨v, e⟩ h⟩
    obtain ⟨w, rfl⟩ := h
    refine ⟨(Φ w).pt, fun v m e => Point.ext_forms fun s => ?_⟩
    obtain ⟨χ, h⟩ := Coords.pt_eq_iff.1 e.symm
    simpa [Coords.mem_pt _ s.mem, ne, (χ.val_isUnit _).ne_zero] using congr($((forms s).1 χ m h) = 0)
  choose f val using this
  have val (v m) := val _ v m rfl
  refine ⟨extend f, isMap_extend u fun y m => exists_onGraph (isClosed_zeros ((Y.prod X).vanishing ((fun y => y.prod (f y)) '' {y' | y ≤ y' ∧ IsMax y'})))
    (fun y' l c => le_vanishing.1 le_rfl ⟨y', ⟨l, c⟩, rfl⟩) fun y' l c x d g => ?_, ne, fun v m => (extend_of_isMax f v.isMax_pt).trans (val v m), forms⟩
  obtain ⟨v, rfl⟩ := Point.exists_coords c
  rw [val v (u l m)]
  refine (Φ v).isMax_pt.eq_of_ge (le_of_forms fun s z => ?_)
  obtain ⟨H, amp⟩ := X.exists_ample
  obtain ⟨j, ⟨t, dt, nt⟩, b, db, nb⟩ := ((amp x 0).and (amp (Φ v).pt s.deg)).exists
  refine (x.isPrime.mem_or_mem ?_).resolve_right nt
  obtain ⟨a, da, ea⟩ : ∃ a : X.Form, a.deg = s.deg + j • H ∧ a.val = s.val * t := ⟨s * ⟨_, t, dt⟩, by simp, rfl⟩
  obtain ⟨b, db, nb⟩ : ∃ b : X.Form, b.deg = a.deg ∧ b.val ∉ (Φ v).pt.ideal := ⟨⟨_, b, db⟩, da.symm, nb⟩
  obtain ⟨⟨n, n₀, r, p, np, dr, A⟩, n', n₁, r', p', np', dr', B⟩ := And.intro ((forms a).exists_ratio u m l) ((forms b).exists_ratio u m l)
  let F := (Y.fst X).form (r' ^ n * p ^ n') * (Y.snd X).form (a ^ (N * n * n'))
  let G := (Y.fst X).form (r ^ n' * p' ^ n) * (Y.snd X).form (b ^ (N * n * n'))
  have deg : G.deg = F.deg := congrArg₂ (fun g h => (Y.fst X).deg g + (Y.snd X).deg h) (by simp only [Form.deg_mul, Form.deg_pow, dr, dr', db]; module) (by simp [db])
  have : F.val - G.val ∈ (v.pt.prod x).ideal := g <| mem_vanishing.2 <| forall_mem_image.2 fun y' ⟨l, c⟩ => by
    obtain ⟨v, rfl⟩ := Point.exists_coords c
    obtain ⟨w, e⟩ := Point.exists_coords (Point.isMax_prod.2 ⟨c, (Φ v).isMax_pt⟩)
    have pt : (w.map (Y.fst X)).pt = v.pt := by simp [e]
    obtain ⟨χ, h⟩ := (Coords.pt_eq_iff (w := w.map (Y.snd X)) (v := Φ (w.map (Y.fst X)))).1 (by rw [← val _ (pt ▸ u l m), pt, val v (u l m)]; simp [e])
    rw [val v (u l m), ← e, w.mem_pt (sub_mem F.mem (deg ▸ G.mem)), map_sub]
    trans (w.map (Y.fst X)).eval (r'.val ^ n * p.val ^ n') * (w.map (Y.snd X)).eval (a.val ^ (N * n * n')) -
      (w.map (Y.fst X)).eval (r.val ^ n' * p'.val ^ n) * (w.map (Y.snd X)).eval (b.val ^ (N * n * n'))
    · exact congrArg₂ (· - ·) (map_mul w.eval _ _) (map_mul w.eval _ _)
    simp only [map_mul, map_pow, h _ _ a.mem, h _ _ b.mem, db, ← A _ (pt ▸ l), ← B _ (pt ▸ l)]; ring
  have z : (Φ v).eval a.val = 0 := by simp [ea, ((Φ v).mem_pt s.mem).1 z]
  have mem (s : Y.Form) (t : X.Form) : ((Y.fst X).form s * (Y.snd X).form t).val ∈ (v.pt.prod x).ideal ↔ v.eval s.val = 0 ∨ t.val ∈ x.ideal := by
    rw [Form.val_mul, (v.pt.prod x).isPrime.mul_mem_iff_mem_or_mem, Map.form_val, Map.form_val, ← Map.mem_pt _ s.mem, ← Map.mem_pt _ t.mem,
      Point.fst_prod, Point.snd_prod, v.mem_pt s.mem]
  refine ea ▸ x.isPrime.mem_of_pow_mem _ (((mem _ _).1 ((Submodule.sub_mem_iff_left _ ((mem _ _).2 (.inl ?_))).1 this)).resolve_left ?_)
  · simp [← A v l, z, ne, n₀, n₁]
  · simp [← B v l, mt (v.mem_pt p.mem).2 np, mt (v.mem_pt p'.mem).2 np', mt ((Φ v).mem_pt b.mem).2 nb]

theorem exists_isLift (u : IsUpperSet S) (forms : ∀ s : X.Form, IsSection S (e s.deg) fun v => (Φ v).eval s.val) : ∃ f, IsLift S f e Φ := by
  obtain _ | ⟨⟨y⟩⟩ := isEmpty_or_nonempty Y.Point
  · exact ⟨isEmptyElim, ⟨u, isEmptyElim⟩, fun v => isEmptyElim v.pt, forms⟩
  have : Nonempty X.Point := ⟨(Φ (Point.exists_coords_ne y.ideal.one_notMem).choose).pt⟩
  exact (exists_isRootLift (e := e) (Φ := Φ) u one_ne_zero fun s => by simpa using (forms s).isRoot).imp fun _ l => ⟨l.1, l.pt, forms⟩

theorem IsSection.comp {g a} (h : IsSection T g a) (l : IsLift S f e Φ) (t : MapsTo f S T) : IsSection S (e g) fun v => a (Φ v) := by
  refine ⟨fun χ m q => h.1 (χ.compAddMonoidHom e) (l.pt _ m ▸ t m) fun _ b d => (l.forms ⟨_, b, d⟩).1 χ m q, fun R _ _ _ _ u top ⟨y, m, kill⟩ => ?_⟩
  let c (φ : R →ₐ[k] k) : Y.Coords k := ⟨φ.comp u, fun le => RingHom.ker_ne_top φ (top_le_iff.1 (top ▸ Ideal.map_le_iff_le_comap.2 le))⟩
  have (b : X.A) : ∃ r, ∀ φ : R →ₐ[k] k, φ r = (Φ (c φ)).eval b := by
    induction b using X.O.induction with
    | mem g b d => exact ((l.forms ⟨g, b, d⟩).2 R u top ⟨y, m, kill⟩).imp fun r h φ => (h φ _ rfl).symm
    | add _ _ p q => obtain ⟨⟨r, p⟩, s, q⟩ := And.intro p q; exact ⟨r + s, by simp [p, q]⟩
  choose r val using this
  let v : X.A →ₐ[k] R := by refine ⟨⟨⟨⟨r, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩ <;> intros <;> exact eq_of_points (k := k) (by simp [val])
  refine (h.2 R v (by_contra fun ne => ?_) ⟨f y, t m, fun b mem => eq_of_points (k := k) fun φ => ?_⟩).imp fun r h φ w e => h φ _ ?_
  · obtain ⟨I, _, le⟩ := Ideal.exists_le_maximal _ ne
    let := Ideal.Quotient.field I
    have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ I)
    let i : R ⧸ I →ₐ[k] k := IsAlgClosed.lift
    exact (Φ (c (i.comp (Ideal.Quotient.mkₐ k I)))).relevant fun b m => (val b _).symm.trans
      ((congrArg i (Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.mem_map_of_mem v m)))).trans (map_zero i))
  · have le : y ≤ (c φ).pt := ((c φ).mem_zeros (I := y.ideal)).2 fun b m => by simp [c, kill b m]
    exact (val b φ).trans ((eval_eq_zero (l.pt _ (l.upper le m) ▸ l.le m le) mem).trans (map_zero φ).symm)
  · obtain rfl : w = c φ := Coords.ext e
    exact AlgHom.ext fun b => (val b φ).symm

theorem IsLift.comp {e' Ψ} (l : IsLift S f e Φ) (n : IsLift U h e' Ψ) (t : MapsTo h U S) : IsLift U (f ∘ h) (e'.comp e) (Φ ∘ Ψ) :=
  ⟨l.1.comp n.1 t, fun v m => (congrArg f (n.pt v m)).trans (l.pt _ (n.pt v m ▸ t m)), fun s => (l.forms s).comp n t⟩

theorem exists_coords_prod (v : X.Coords k) (v' : X'.Coords k) : ∃ w : (X.prod X').Coords k, w.map (X.fst X') = v ∧ w.map (X.snd X') = v' := by
  let φ : (X.prod X').A →ₐ[k] k := Algebra.TensorProduct.productMap v.eval v'.eval
  have a (b) : φ ((X.fst X').ring b) = v.eval b := Algebra.TensorProduct.productMap_left_apply ..
  have b (b) : φ ((X.snd X').ring b) = v'.eval b := Algebra.TensorProduct.productMap_right_apply ..
  exact ⟨⟨φ, fun le => ((RingHom.ker_isPrime φ).mul_le.1 le).elim (fun l => v.relevant fun c m => (a c).symm.trans (l (Ideal.mem_map_of_mem _ m)))
    fun l => v'.relevant fun c m => (b c).symm.trans (l (Ideal.mem_map_of_mem _ m))⟩, Coords.ext (AlgHom.ext a), Coords.ext (AlgHom.ext b)⟩

theorem IsLift.exists_pair {e' Φ'} (l : IsLift S f e Φ) (n : IsLift S f' e' Φ') :
    ∃ Ψ, IsLift S (pair f f') (e.coprod e') Ψ ∧ ∀ v, (Ψ v).map (X.fst X') = Φ v ∧ (Ψ v).map (X.snd X') = Φ' v := by
  choose Ψ a b using fun v => exists_coords_prod (Φ v) (Φ' v)
  refine ⟨Ψ, ⟨l.1.pair n.1, fun v m => ?_, fun s => ?_⟩, fun v => ⟨a v, b v⟩⟩
  · rw [l.1.pair_eq n.1 m v.isMax_pt, l.pt v m, n.pt v m, ← a, ← b, Coords.pt_map, Coords.pt_map, Point.prod_pt (Ψ v).isMax_pt]
  refine prod_induction (C := fun c => IsSection S (e s.deg.1 + e' s.deg.2) fun v => (Ψ v).eval c) s.mem (fun c p d q => ?_) fun _ _ p q => ?_
  · convert (l.forms ⟨_, c, p⟩).mul (n.forms ⟨_, d, q⟩) using 2 with v
    rw [← a, ← b]
    exact .trans (congrArg (Ψ v).eval (.trans (by rw [mul_one, one_mul]) (Algebra.TensorProduct.tmul_mul_tmul c 1 1 d).symm)) (map_mul (Ψ v).eval _ _)
  · convert p.add q using 2 with v; exact map_add (Ψ v).eval _ _

def chernAt (m : w ∈ U) : W.G →+ Cycle W ⧸ rat U := .mk' (fun g => (rat U).mkQ ((zero g).meet (.single w 1))) fun g h => by
  simpa [SModEq] using meet_prod (S := U) (x := w) (D := zero (g + h)) (E := ![zero g, zero h]) trivial (by simp) (by simp) one_ne_zero (absurd m)

theorem chernAt_meet (m : w ∈ U) {D : Divisor W} (d : w ∈ D.dom) : (rat U).mkQ (D.meet (.single w 1)) = chernAt m D.deg :=
  (meet_of_deg (S := {w}) (D := D) (E := zero D.deg) (by simpa) (by simp) rfl (single_on (mem_singleton w) 1)).mono (rat_mono (by simpa))

theorem chernAt_div (m : w ∈ U) {s : W.Form} (n : s.val ∉ w.ideal) : (rat U).mkQ (div w s) = chernAt m s.deg := meet_ofForm n ▸ chernAt_meet m trivial

def Scales (χ : AddChar X.G k) (v w : X.Coords k) : Prop := ∀ g, ∀ b ∈ X.deg g, w.eval b = χ g * v.eval b

theorem div_rel {a b c d : W.Form} {i j : ℕ} (na : a.val ∉ w.ideal) (nb : b.val ∉ w.ideal) (ne : j ≠ 0)
    (e : ∀ v : W.Coords k, w ≤ v.pt → v.eval a.val ^ i * v.eval b.val = v.eval c.val ^ j * v.eval d.val) :
    c.val ∉ w.ideal ∧ i • div w a + div w b = j • div w c + div w d := by
  have p := mt (w.isPrime.mem_of_pow_mem i) na
  obtain ⟨v, l, n⟩ := Point.exists_coords_ne (w.isPrime.mul_notMem p nb)
  rw [map_mul, map_pow, e v l, mul_ne_zero_iff, pow_ne_zero_iff ne] at n
  have nc := mt (eval_eq_zero l) n.1
  rw [← div_form_pow na, ← div_form_pow nc, ← div_form_mul p nb, ← div_form_mul (mt (w.isPrime.mem_of_pow_mem j) nc) (mt (eval_eq_zero l) n.2)]
  exact ⟨nc, div_congr one_ne_zero (by simpa using e)⟩

namespace IsRootLift
variable {p : Map W Y} {q : Map W X} [p.Linear] [q.Linear] (l : IsRootLift S f N e Φ) (r : Roof U p S f q) (m : w ∈ U)
include l r m

theorem exists_scales {v : W.Coords k} (le : w ≤ v.pt) : ∃ χ, Scales χ (Φ (v.map p)) (v.map q) :=
  Coords.pt_eq_iff.1 (by rw [← l.pt _ (by simpa using r.maps (r.upper le m))]; simpa using r.eq _ (r.upper le m))

theorem exists_ratio {u} (le : w ≤ u) (s : X.Form) : ∃ n ≠ 0, ∃ a b : W.Form, b.val ∉ u.ideal ∧ a.deg = b.deg + n • p.deg (e s.deg) ∧
    Ratio w (fun v => (Φ (v.map p)).eval s.val ^ (N * n)) a.val b.val := by
  obtain ⟨n, ne, a, b, no, d, h⟩ := (l.forms s).exists_ratio l.upper (r.maps m) (p.pt_mono le)
  exact ⟨n, ne, p.form a, p.form b, mt (p.mem_pt b.mem).2 no, by simp [d], by simpa [pow_mul] using h.comap⟩

theorem div_eq {s t : W.Form} {g} (ns : s.val ∉ w.ideal)
    (h : ∀ (v : W.Coords k) (χ), w ≤ v.pt → Scales χ (Φ (v.map p)) (v.map q) → v.eval s.val = χ g * v.eval t.val) : div w s = div w t := by
  have nt : t.val ∉ w.ideal := fun z => ns (mem_iff_eval.2 fun v le => have ⟨χ, c⟩ := l.exists_scales r m le; by simp [h v χ le c, eval_eq_zero le z])
  ext u
  by_cases le : w ≤ u
  swap; simp [div_apply ns, div_apply nt, mt CovBy.le le]
  have unit {s : X.Form} (no : s.val ∉ (q.pt u).ideal) : ∃ n ≠ 0, ∃ a b : W.Form, a.val ∉ u.ideal ∧ b.val ∉ u.ideal ∧
      ∀ (v : W.Coords k) (χ), w ≤ v.pt → Scales χ (Φ (v.map p)) (v.map q) → v.eval a.val = χ s.deg ^ n * v.eval b.val := by
    obtain ⟨n, ne, a, b, nb, -, h⟩ := l.exists_ratio r m le s
    have no := u.isPrime.mul_notMem (mt (u.isPrime.mem_of_pow_mem (N * n)) (mt (q.mem_pt s.mem).2 no)) nb
    have key (v : W.Coords k) (χ) (le : w ≤ v.pt) (c : Scales χ (Φ (v.map p)) (v.map q)) :
        v.eval (q.ring s.val ^ (N * n) * b.val) = χ s.deg ^ (N * n) * v.eval a.val := by
      rw [map_mul, map_pow, ← h v le, ← mul_assoc, ← mul_pow, ← c _ _ s.mem]; rfl
    refine ⟨_, mul_ne_zero l.ne ne, q.form s ^ (N * n) * b, a, no, fun z => no (mem_iff_eval.2 fun v i => ?_), key⟩
    obtain ⟨χ, c⟩ := l.exists_scales r m (le.trans i)
    rw [key v χ (le.trans i) c, eval_eq_zero i z, mul_zero]
  obtain ⟨x, y, nx, ny, d⟩ := exists_forms_deg (q.pt u) g
  obtain ⟨⟨i, ni, a, b, na, nb, A⟩, j, nj, c, d', nc, nd, B⟩ := And.intro (unit nx) (unit ny)
  have no {a b : W.Form} (p : a.val ∉ u.ideal) (q : b.val ∉ u.ideal) : (a ^ j * b ^ i).val ∉ u.ideal :=
    u.isPrime.mul_notMem (mt (u.isPrime.mem_of_pow_mem _) p) (mt (u.isPrime.mem_of_pow_mem _) q)
  have := (div_rel (c := t) (d := a ^ j * d' ^ i) (i := i * j) ns (mt (@le _) (no nb nc)) (mul_ne_zero ni nj) fun v le => by
    obtain ⟨χ, c⟩ := l.exists_scales r m le
    simp only [Form.val_mul, Form.val_pow, map_mul, map_pow, h v χ le c, A v χ le c, B v χ le c, d, χ.map_add_eq_mul]; ring).2
  simpa [div_apply_eq_zero le (no nb nc), div_apply_eq_zero le (no na nd), ni, nj] using congr($this u)

theorem chernAt_eq {V} (a : w ∈ V) (g) : N • chernAt a (q.deg g) = chernAt a (p.deg (e g)) := by
  suffices ∀ s : X.Form, s.val ∉ (q.pt w).ideal → N • chernAt a (q.deg s.deg) = chernAt a (p.deg (e s.deg)) by
    obtain ⟨x, y, nx, ny, d⟩ := exists_forms_deg (q.pt w) g
    simpa [d, this y ny] using this x nx
  intro s no
  have no : (q.form s).val ∉ w.ideal := mt (q.mem_pt s.mem).2 no
  obtain ⟨n, ne, x, y, ny, d, h⟩ := l.exists_ratio r m le_rfl s
  have np := mt (w.isPrime.mem_of_pow_mem (N * n)) no
  have key (v : W.Coords k) (χ) (le : w ≤ v.pt) (c : Scales χ (Φ (v.map p)) (v.map q)) :
      v.eval (q.form s ^ (N * n) * y).val = χ ((N * n) • s.deg) * v.eval x.val := by
    rw [Form.val_mul, Form.val_pow, map_mul, map_pow, ← h v le, χ.map_nsmul_eq_pow, ← mul_assoc, ← mul_pow, ← c _ _ s.mem]; rfl
  have nx : x.val ∉ w.ideal := fun z => w.isPrime.mul_notMem np ny <| mem_iff_eval.2 fun v le =>
    have ⟨χ, c⟩ := l.exists_scales r m le; (key v χ le c).trans (by simp [eval_eq_zero le z])
  have := congrArg (rat V).mkQ (l.div_eq r m (w.isPrime.mul_notMem np ny) key)
  rw [div_form_mul np ny, div_form_pow no, map_add, map_nsmul, chernAt_div a no, chernAt_div a nx, chernAt_div a ny, d, map_add, map_nsmul, add_comm,
    add_right_inj, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℂ n, ← Nat.cast_smul_eq_nsmul ℂ n] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 ne : (n : ℂ) ≠ 0) this

end IsRootLift

theorem Roof.comp {p : Map W Y} {q : Map W X} {q' : Map W X'} [p.Linear] [q.Linear] {h} (r : Roof U p S f q) (r' : Roof U p S f' q') (t : MapsTo f S T)
    (m : IsMap T h) (e : ∀ y ∈ S, IsMax y → f' y = h (f y)) : Roof U q T h q' :=
  ⟨m, r.upper, r.mapsTo t, fun w a => r.eq w a ▸ (r'.eq w a).trans (r'.isMap.eqOn (m.comp r.isMap t) e (r.maps a))⟩

theorem IsMap.gysin_zero (m : IsMap S f) (n : IsMap S f') (t : MapsTo f S T) {h : X.Point → X'.Point} {e Φ} (l : IsRootLift T h N e Φ)
    (eq : ∀ y ∈ S, IsMax y → f' y = h (f y)) (g) (o : z ∈ on S) : N • gysin (.zero g) f' z ≡ gysin (.zero (e g)) f z [SMOD rat S] :=
  m.smod n (N • gysin (.zero g) f') _ o fun _ _ p _ q _ q' _ V r r' a o => by
    refine (((r'.gysin (D := zero g) (mapsTo_univ _ _) o).mono (rat_mono inter_subset_left)).nsmul N).trans
      (.trans ?_ ((r.gysin (D := zero (e g)) (mapsTo_univ _ _) o).mono (rat_mono inter_subset_left)).symm)
    rw [← map_nsmul]
    exact direct_rat p r.maps (on_smod (N • ((zero g).comap q').meet) _ o fun w m => l.chernAt_eq (r.comp r' t l.1 eq) m m g)

theorem IsRootLift.push_chern (l : IsRootLift S f N e Φ) (t : MapsTo f S T) (u : IsUpperSet T) (g) (o : z ∈ on S) :
    push f (chern (e g) z) ≡ N • chern g (push f z) [SMOD rat T] := by
  refine (l.push_rat t ((isMap_id l.upper).gysin_zero l.1 (mapsTo_id S) l (fun _ _ _ => rfl) g o)).symm.trans ?_
  rw [map_nsmul]
  exact (((isMap_id u).push_gysin (D := zero g) (mapsTo_univ _ _) l.1 t l.1 (fun _ _ _ => rfl) o).mono (rat_mono inter_subset_left)).nsmul N

theorem IsMap.gysin_prod {D' : Divisor X'} (m : IsMap S f) (t : MapsTo f S T) {g : X.Point → X'.Point} {e Φ} (l : IsLift T g e Φ) (s : MapsTo g T D'.dom)
    {ι : Type} [Fintype ι] (D : ι → Divisor X) (dom : ∀ i, T ⊆ (D i).dom) (deg : e D'.deg = ∑ i, (D i).deg) {c : k} (ne : c ≠ 0)
    (val : ∀ v : X.Coords k, v.pt ∈ T → D'.val (Φ v) = c * ∏ i, (D i).val v) (o : z ∈ on S) :
    gysin D' (g ∘ f) z ≡ ∑ i, gysin (D i) f z [SMOD rat (S ∩ g ∘ f ⁻¹' D'.zeros)] := by
  rw [← LinearMap.sum_apply]
  refine m.smod (l.1.comp m t) _ _ o fun W _ p _ q _ q' _ V r r' a o => (r'.gysin (s.comp t) o).trans ?_
  have sub (i) : S ∩ f ⁻¹' (D i).zeros ⊆ S ∩ g ∘ f ⁻¹' D'.zeros := fun y ⟨a, z⟩ => ⟨a, s (t a), fun v le => by
    obtain ⟨x, le, c, e⟩ := l.exists_closed (t a) le v.isMax_pt
    obtain ⟨w, rfl⟩ := Point.exists_coords c
    have m := l.upper le (t a)
    obtain ⟨χ, h⟩ := Coords.pt_eq_iff.1 (e.symm.trans (l.pt w m))
    rw [D'.isSection.1 χ (l.pt w m ▸ s m) h, val w m, Finset.prod_eq_zero (Finset.mem_univ i) (z.2 w le)]; simp⟩
  rw [LinearMap.sum_apply]
  refine .trans ?_ (SModEq.sum fun i _ => (r.gysin (t.mono_right (dom i)) o).mono (rat_mono (sub i))).symm
  rw [← map_sum, ← LinearMap.sum_apply]
  refine direct_rat p (r'.mapsTo_inter _) (on_smod _ _ o fun w m => ?_)
  have R := r.comp r' t l.1 fun _ _ _ => rfl
  have mem {v : W.Coords k} (le : w ≤ v.pt) : (v.map q).pt ∈ T := by simpa using R.maps (R.upper le m)
  let E := Divisor.comap ⟨T, l.upper, _, _, D'.isSection.comp l s⟩ q
  have scales {v : W.Coords k} {χ} (le : w ≤ v.pt) (c : Scales χ (Φ (v.map q)) (v.map q')) : (D'.comap q').val v = χ D'.deg * E.val v :=
    D'.isSection.1 χ (l.pt _ (mem le) ▸ s (mem le)) c
  have d : w ∈ (D'.comap q').dom := R.mapsTo s m
  have zero (z : w ∈ E.zeros) : w ∈ (D'.comap q').zeros := ⟨d, fun v le =>
    have ⟨χ, c⟩ := l.isRootLift.exists_scales R m le; by rw [scales le c, z.2 v le, mul_zero]⟩
  rw [LinearMap.sum_apply, ← zeros_comap]
  refine .trans ?_ (meet_prod (D := E) (E := fun i => (D i).comap q) (R.maps m) (fun i => dom i (R.maps m)) (by simp [E, deg]) ne
    fun n => ⟨fun z => n ⟨m, zero z⟩, fun v le => val _ (mem le)⟩)
  by_cases z : w ∈ (D'.comap q').zeros
  · have a := mem_inter m z
    exact (chernAt_meet a d).trans (.trans ((one_nsmul _).symm.trans (l.isRootLift.chernAt_eq R m a D'.deg)) (chernAt_meet (D := E) a (R.maps m)).symm)
  obtain ⟨⟨a, b, F, e⟩, a', b', F', e'⟩ := And.intro (exists_meet d) (exists_meet (D := E) (x := w) (R.maps m))
  have := l.isRootLift.div_eq R m (s := a * b') (t := a' * b) (g := D'.deg) (w.isPrime.mul_notMem F.num F'.den) fun v χ le c => by
    simp only [Form.val_mul, map_mul, ← F.ratio z v le, ← F'.ratio (mt zero z) v le, scales le c]; ring
  rw [div_form_mul F.num F'.den, div_form_mul F'.num F.den] at this
  rw [e, e', sub_eq_sub_iff_add_eq_add.2 this]

end ArthurParameters.Chow
