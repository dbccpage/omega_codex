import Gln.GaussianModel.Arakelov.FlagBundles.Cones
import Gln.GaussianModel.Varieties.WeilCohomology.Pullback

noncomputable section
namespace Arakelov.Flag
open GaussianVarieties GaussianVarieties.Statement Statement Filter
open MvPolynomial hiding funext funext_iff X
open Module (finrank)
open Weil (LiesOnLine₂ segre space cell aeval_smul)
variable {σ τ I J : Type} [Fintype σ] [Fintype τ] [Fintype I] [Fintype J] {X : Factor} {S : Set (MvPolynomial σ ℤ)} {T : Set (MvPolynomial τ ℤ)} {r s : ℕ}
  (e : σ ≃ X.Var × J) (e' : τ ≃ X.Var × I) {E F : Family X J}

def Arrow.total (A : Arrow X J I) (l : J) (p : X.Var × I) : MvPolynomial σ ℤ := ∑ j, rename (e.symm ⟨·, l⟩) (A.val p.2 j) * .X (e.symm (p.1, j))

theorem Arrow.isHomogeneous_total (A : Arrow X J I) (l p) : (A.total e l p).IsHomogeneous (A.deg + 1) :=
  .sum _ _ _ fun _ _ => (A.homogeneous ..).rename_isHomogeneous.mul (isHomogeneous_X ..)

theorem Arrow.aeval_total {K : Type} [Field K] [Algebra ℤ K] (A : Arrow X J I) (l p) (x : X.Var → K) (w : J → K) :
    aeval (fun s => x (e s).1 * w (e s).2) (A.total e l p) = x p.1 * (w l ^ A.deg • valueAt x A.val w) p.2 := by
  simp only [total, map_sum, map_mul, aeval_rename, Function.comp_def, aeval_X, Equiv.apply_symm_apply, mul_comm _ (w l), aeval_smul (A.homogeneous ..), Pi.smul_apply,
    valueAt_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_cone (Q : Arrow X J I) : ∃ S, (∀ f ∈ S, ∃ n, IsHomogeneous f n) ∧ ∀ (K : Type) [Field K] [Algebra ℤ K], IsCone (K := K) S e fun x => (valueAt x.1.rep Q.val).ker := by
  let z (a j) : MvPolynomial σ ℤ := .X (e.symm (a, j))
  refine ⟨.range (fun (a, j, c, l) => z a j * z c l - z a l * z c j) ∪ .range (fun p : J × X.eqs => rename (e.symm ⟨·, p.1⟩) p.2.1) ∪ .range fun p : _ × _ => Q.total e p.1 p.2,
    ?_, fun K _ _ => ⟨fun x w m => ?_, fun v m n => ?_⟩⟩
  · rintro _ ((⟨_, rfl⟩ | ⟨p, rfl⟩) | ⟨_, rfl⟩)
    exacts [⟨_, ((isHomogeneous_X ..).mul (isHomogeneous_X ..)).sub ((isHomogeneous_X ..).mul (isHomogeneous_X ..))⟩, (X.homogeneous p.2.2).imp fun _ => (·.rename_isHomogeneous),
      ⟨_, Q.isHomogeneous_total ..⟩]
  · rintro _ ((⟨_, rfl⟩ | ⟨p, rfl⟩) | ⟨_, rfl⟩)
    · simp [z]; ring
    · simpa [aeval_rename, Function.comp_def, mul_comm] using rep_mem x (w p.1) _ p.2.2
    simp [Arrow.aeval_total, LinearMap.mem_ker.1 m]
  obtain ⟨⟨c, l⟩, n : _ ≠ (0 : K)⟩ := e.symm.surjective.exists.1 (Function.ne_iff.1 n)
  obtain ⟨x, t, k⟩ := exists_point (v := fun a => v (e.symm (a, l))) (fun f i => (aeval_rename ..).symm.trans (m _ (.inl (.inr ⟨(l, ⟨f, i⟩), rfl⟩)))) (Function.ne_iff.2 ⟨c, n⟩)
  replace k := congrFun k
  obtain ⟨w, rfl⟩ : ∃ w : J → K, v = fun s => x.1.rep (e s).1 * w (e s).2 := ⟨fun j => v (e.symm (c, j)) / x.1.rep c, funext <| e.symm.surjective.forall.2 fun (a, j) => by
    have := m _ (.inl (.inl ⟨(a, j, c, l), rfl⟩)); simp [z, k] at this n ⊢; grind⟩
  simp only [Equiv.apply_symm_apply, mul_ne_zero_iff] at n
  exact ⟨x, w, funext fun i => by simpa [Arrow.aeval_total, n] using m _ (.inr ⟨(l, c, i), rfl⟩), rfl⟩

theorem isCone_segre (r) : IsCone (K := Qbar) (segre X (space r)).eqs cell.symm ⊤ := by
  refine ⟨fun x w _ => ?_, fun z m n => ?_⟩
  · obtain ⟨y, t, rfl⟩ : ∃ (y : (space r).points Qbar) (t : _), w = (t * y.1.rep ·) := (ne_or_eq w 0).elim (exists_point (X := space r) (by simp [cone])) fun e =>
      (exists_point (X := space r) (v := (1 : (space r).Var → Qbar)) (by simp [cone]) one_ne_zero).imp fun _ _ => ⟨0, by simp [e]; rfl⟩
    obtain ⟨c, n, e⟩ := Weil.rep_pair x y
    convert rep_mem (Weil.pointsEquiv _ _ (x, y)) (t / c) using 1
    exact funext (cell.surjective.forall.2 fun (a, j) => by rw [e, Equiv.symm_apply_apply]; field_simp)
  obtain ⟨p, t, rfl⟩ := exists_point m n
  obtain ⟨⟨x, y⟩, rfl⟩ := (Weil.pointsEquiv _ _).surjective p
  obtain ⟨c, -, e⟩ := Weil.rep_pair x y
  exact ⟨x, (t * c * y.1.rep ·), trivial, funext (cell.surjective.forall.2 fun (a, j) => by rw [e, Equiv.symm_apply_apply]; ring)⟩

theorem Arrow.ev_total (A : Arrow X J I) (l) (x : X.points Qbar) (w) :
    ev (A.total e l <| e' ·) (fun s => x.1.rep (e s).1 * w (e s).2) = fun s => x.1.rep (e' s).1 * (w l ^ A.deg • A.at x w) (e' s).2 := funext fun _ => A.aeval_total ..

theorem Linear.ev_ne {c Φ Ψ v} (a : Linear S T c Φ Ψ) (b : Linear T S c Ψ Φ) (m : v ∈ cone Qbar S) (n : v ≠ 0) : ev Φ v ≠ 0 :=
  fun z => smul_ne_zero (Int.cast_ne_zero (α := Qbar).2 a.ne_zero) n (by rw [← (a.maps v m n).2, z, b.ev_zero])

variable {e} in
theorem IsCone.mem {T v} (h : IsCone S e E) (k : IsCone T e E) (m : v ∈ cone Qbar S) (n : v ≠ 0) : v ∈ cone Qbar T := have ⟨x, w, i, q⟩ := h.2 v m n; q ▸ k.1 x w i

variable {e e'} in
theorem IsCone.retract {F : Family X I} (h : IsCone S e E) (k : IsCone T e' F) {A : Arrow X J I} {B : Arrow X I J}
    (m : ∀ x, ∀ w ∈ E x, A.at x w ∈ F x ∧ ∃ t : Qbar, B.at x (A.at x w) = t • w) (l i) : Retract S T (A.deg + 1) (A.total e l <| e' ·) (B.total e' i <| e ·) := by
  refine ⟨by simp, fun _ => A.isHomogeneous_total .., fun z c n => ?_⟩
  obtain ⟨x, w, j, rfl⟩ := h.2 z c n
  obtain ⟨m, t, q⟩ := m x w j
  rw [A.ev_total, B.ev_total]
  exact ⟨k.1 _ _ (Submodule.smul_mem _ _ m), (w l ^ A.deg * A.at x w i) ^ B.deg * w l ^ A.deg * t, by ext; simp [q]; ring⟩

theorem IsSub.exists_frame (h : IsSub E r) (x) : ∃ (A : Arrow X J (Fin r)) (B : Arrow X (Fin r) J) (δ : _ → Qbar), δ x ≠ 0 ∧
    ∀ y, (∀ w, B.at y w ∈ E y ∧ A.at y (B.at y w) = δ y • w) ∧ ∀ w ∈ E y, B.at y (A.at y w) = δ y • w := by
  classical
  obtain ⟨I, _, M, e⟩ := h.2
  obtain ⟨p, q, z⟩ := exists_minor (M.val.map (aeval x.1.rep)) (r := r) (by rw [← h.1 x, ← e]; rfl)
  let N := M.val.submatrix p q
  have det {n} (p : Fin n → _) (q) : (M.val.submatrix p q).det.IsHomogeneous (n * M.deg) := by
    rw [Matrix.det_apply]
    exact .sum _ _ _ fun σ _ => zsmul_mem (K := homogeneousSubmodule ..) (by simpa using IsHomogeneous.prod .univ _ _ fun i _ => M.homogeneous (p (σ i)) (q i)) _
  obtain ⟨A, val⟩ : ∃ A : Arrow X J (Fin r), A.val = N.det • (N.adjugate * (1 : Matrix J J (MvPolynomial X.Var ℤ)).submatrix p id) := by
    refine ⟨⟨r * M.deg + (r - 1) * M.deg, _, fun i j => ?_⟩, rfl⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    refine (det p q).mul (sum_mem (S := homogeneousSubmodule ..) fun k _ => ite_mem.2 ⟨fun _ => ?_, fun _ => zero_mem _⟩)
    obtain _ | r := r; · exact i.elim0
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]; simpa [N] using ((isHomogeneous_one ..).neg.pow (k.1 + i)).mul (det (p ∘ k.succAbove) (q ∘ i.succAbove))
  let B : Arrow X (Fin r) J := ⟨_, M.val.submatrix id q, fun _ _ => M.homogeneous ..⟩
  have le (y) : (B.at y).range ≤ E y := e y ▸ (Matrix.range_mulVecLin _).trans_le (.trans (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨q i, rfl⟩)) (Matrix.range_mulVecLin _).ge)
  have inv (y : X.points Qbar) (w) : A.at y (B.at y w) = aeval y.1.rep (N.det * N.det) • w := by
    have : A.val * B.val = (N.det * N.det) • 1 := by
      rw [mul_smul, ← N.adjugate_mul]; simp only [val, Matrix.smul_mul, Matrix.mul_assoc]; congr; ext : 1; simp [Matrix.mul_apply, Matrix.one_apply, B, N]
    simpa only [valueAt_mul, valueAt_smul, valueAt_one] using! congr(valueAt y.1.rep $this w)
  refine ⟨A, B, (aeval ·.1.rep (N.det * N.det)), by simpa [AlgHom.map_det] using! z, fun y => ⟨fun w => ⟨le y ⟨w, rfl⟩, inv ..⟩, fun w m => ?_⟩⟩
  by_cases z : aeval y.1.rep N.det = 0; · simp [val, Arrow.at, z]
  obtain ⟨w, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (le y) (by
    rw [h.1, LinearMap.finrank_range_of_inj fun a b e => by simpa [inv, z] using congrArg (A.at y) e]; simp)).ge m
  rw [inv, map_smul]

variable {e} in
theorem IsCone.cellular {Y : Factor} {c Φ Ψ} (C : IsCone S e E) (h : IsSub E (r + 1)) (a : Linear S Y.eqs c Φ Ψ) (b : Linear Y.eqs S c Ψ Φ) : Cellular X → Cellular Y := by
  obtain ⟨I, _, Q, ker⟩ := h.exists_ker
  obtain ⟨T, -, all⟩ := exists_cone e Q
  have D : IsCone T e E := funext ker ▸ all Qbar
  have a' : Linear T Y.eqs c Φ Ψ := ⟨a.1, a.2, fun x m n => a.maps x (D.mem C m n) n⟩
  have b' : Linear Y.eqs T c Ψ Φ := ⟨b.1, b.2, fun x m n => (b.maps x m n).imp_left (C.mem D · (b.ev_ne a m n))⟩
  refine fun ⟨P, k⟩ => ⟨P * ∑ i ∈ .range (r + 1), .X ^ i, ?_⟩
  filter_upwards [k, a'.eventually b', b'.eventually a', eventually_nullity Q fun x => ker x ▸ h.1 x] with p k a b d K _ _ _
  refine Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (by simpa using Finite.one_lt_card (α := K))) ((ncard_cone Y).symm.trans ?_)
  rw [(b K).antisymm (a K), (all K).ncard (d K), k K, ← geom_sum_mul_of_one_le Nat.card_pos]; simp [mul_assoc]

theorem Cellular.segre (h : Cellular X) (r) : Cellular (segre X (space r)) :=
  have l {σ : Type} {S : Set (MvPolynomial σ ℤ)} : Linear S S 1 .X .X := ⟨one_ne_zero, isHomogeneous_X _, by unfold ev; simp +contextual⟩
  (isCone_segre r).cellular (r := r) (by simpa using IsSub.top (X := X) (J := (space r).Var)) l l h

theorem IsSub.exists_lines (h : IsSub E (r + 1)) : ∃ (Y : Factor) (π : Morphism Y X) (w : _), Function.Surjective π ∧ Free (ent w) ∧ (∀ y, w y ∈ E (π y)) ∧ (Cellular X → Cellular Y) ∧
    ∀ {W} (g : Morphism W X) v, Free (ent v) → (∀ t, v t ∈ E (g t)) → ∃ f : Morphism W Y, ∀ t, π (f t) = g t ∧ (Qbar ∙ w (f t)) = Qbar ∙ v t := by
  obtain ⟨I, _, Q, ker⟩ := h.exists_ker
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (X.Var × J)
  replace e := e.symm
  obtain ⟨S, hom, all⟩ := exists_cone e Q
  have C : IsCone S e E := funext ker ▸ all Qbar
  obtain ⟨Y, c, Φ, Ψ, -, a, b⟩ := exists_factor (d := X.d + r) hom fun z m n => by
    obtain ⟨x, w, i, rfl⟩ := C.2 z m n
    obtain ⟨A, B, δ, z, k⟩ := h.exists_frame x
    obtain ⟨s, n⟩ := Function.ne_iff.1 n
    obtain ⟨u, n⟩ := mul_ne_zero_iff.1 n
    obtain ⟨l, v : _ ≠ (0 : Qbar)⟩ := Function.ne_iff.1 fun q : A.at x w = 0 => by simpa [q, z, n] using congrFun ((k x).2 w i) (e s).2
    exact ⟨segre X (space r), _, _, _, _, rfl, C.retract (isCone_segre r) (fun y w m => ⟨trivial, _, (k y).2 w m⟩) (e s).2 l,
      (isCone_segre r).retract C (fun y w _ => ((k y).1 w).imp_right (⟨_, ·⟩)) _ _, Function.ne_iff.2 ⟨s, by rw [A.ev_total, B.ev_total]; simp [(k x).2 w i, z, u, n, v]⟩⟩
  choose π w mem val using fun y : Y.points Qbar => C.2 _ (b.maps _ y.2 y.1.rep_nonzero).1 (b.ev_ne a y.2 y.1.rep_nonzero)
  have nz (y) : w y ≠ 0 := fun z => b.ev_ne a y.2 y.1.rep_nonzero (by simp [val, z]; rfl)
  have lin (a j) : (fun y => (π y).1.rep a * w y j) ∈ linear Y ^ 1 :=
    Set.mem_of_eq_of_mem (funext fun y => by simpa using! (congrFun (val y) (e.symm (a, j))).symm) (aeval_mem_pow (b.homogeneous (e.symm (a, j))))
  obtain ⟨π', o⟩ := exists_morphism (v := (π · |>.1.rep)) (free_ent.2 ⟨.of_ent fun y => have ⟨j, n⟩ := Function.ne_iff.1 (nz y)
    ⟨_, (w · j), .pow (n := 1), n, fun a => by simpa only [mul_comm] using lin a j⟩, (π · |>.1.rep_nonzero)⟩) (π · |>.2)
  obtain rfl : π = π' := funext fun y => (Weil.on_rep _).unique (o y) (Weil.exists_rep _)
  have some (x : X.points Qbar) {v : J → Qbar} (n : v ≠ 0) : (fun s => x.1.rep (e s).1 * v (e s).2) ≠ 0 :=
    fun z => n (point_eq (x := x) (y := x) n fun a j => by simpa using congrFun z (e.symm (a, j))).2
  have key {x v y} (m : v ∈ E x) (n : v ≠ 0) (o : LiesOnLine₂ (ev Φ fun s => x.1.rep (e s).1 * v (e s).2) y) : π' y = x ∧ (Qbar ∙ w y) = Qbar ∙ v := by
    obtain ⟨t, o⟩ := o
    have := (a.maps _ (C.1 x v m) (some x n)).2
    rw [funext o, show ev Ψ (t * y.1.rep ·) = t ^ 1 • ev Ψ y.1.rep from funext fun j => aeval_smul (b.homogeneous j) t _, val] at this
    obtain ⟨rfl, rfl⟩ := point_eq (x := x) (y := π' y) (w := (t / c) • w y) n fun i j => by
      have := congrFun this (e.symm (i, j)); have z := Int.cast_ne_zero (α := Qbar).2 a.ne_zero; simp at this ⊢; field_simp; linear_combination -this
    exact ⟨rfl, (Submodule.span_singleton_smul_eq (left_ne_zero_of_smul n).isUnit _).symm⟩
  refine ⟨Y, π', w, fun x => ?_, free_ent.2 ⟨.of_ent fun y => have ⟨i, n⟩ := Weil.exists_rep (π' y); ⟨_, _, .pow, n, lin i⟩, nz⟩, mem, C.cellular h a b, fun g v f m => ?_⟩
  · obtain ⟨v, m, n⟩ := (E x).exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 (by simp [h.1]))
    exact (Weil.exists_on (Function.ne_iff.1 (a.ev_ne b (C.1 x v m) (some x n))) (a.maps _ (C.1 x v m) (some x n)).1).imp fun _ o => (key m n o).1
  have n := (free_ent.1 f).2
  obtain ⟨f, o⟩ := exists_morphism (v := fun t => ev Φ fun s => (g t).1.rep (e s).1 * v t (e s).2) (free_ent.2 ⟨((Free.linear.back g).1.mul f.1).mono <|
    (ent_le.2 fun j => aeval_mem_pow (a.homogeneous j)).trans <| (pow_one _).trans_le <| ent_le.2 fun s => Submodule.mul_mem_mul ⟨_, mem_ent (·.1.rep) (e s).1, rfl⟩ (mem_ent v _),
    fun t => a.ev_ne b (C.1 _ _ (m t)) (some _ (n t))⟩) fun t => (a.maps _ (C.1 _ _ (m t)) (some _ (n t))).1
  exact ⟨f, fun t => key (m t) (n t) (o t)⟩

theorem IsSub.exists_steps (h : IsSub E r) (k : IsSub F (r + (s + 1))) (le : E ≤ F) : ∃ (Y : Factor) (π : Morphism Y X) (G : _), Function.Surjective π ∧ IsSub G (r + 1) ∧
    (∀ y, E (π y) ≤ G y ∧ G y ≤ F (π y)) ∧ (Cellular X → Cellular Y) ∧
    ∀ {W} (g : Morphism W X) H, IsSub H (r + 1) → (∀ t, E (g t) ≤ H t ∧ H t ≤ F (g t)) → ∃ f : Morphism W Y, ∀ t, π (f t) = g t ∧ G (f t) = H t := by
  obtain ⟨I, _, Q, ker⟩ := h.exists_ker
  have inf {x H} (l : E x ≤ H) : finrank Qbar (H ⊓ (Q.at x).ker :) = r := by rw [ker, inf_eq_right.2 l, h.1]
  have dim {x H s} (l : E x ≤ H) (d : finrank Qbar H = r + s) : finrank Qbar (H.map (Q.at x)) = s := by linarith [finrank_parts H (Q.at x), inf l]
  obtain ⟨Y, π, w, onto, free, mem, cell, lift⟩ := (k.map Q.over .pow fun x => dim (le x) (k.1 x)).exists_lines
  refine ⟨Y, π, _, onto, (k.back π).comap (.line free) (Q.over.back π) ((Free.linear.pow _).back π) (fun y => (Submodule.span_singleton_le_iff_mem ..).2 (mem y)) fun _ => inf (le _),
    fun y => ⟨le_inf (le _) ((ker _).ge.trans (LinearMap.ker_le_comap _)), inf_le_left⟩, cell, fun g H b l => ?_⟩
  obtain ⟨v, free, e⟩ := (b.map (Q.over.back g) (Loc.pow.back g) fun t => dim (l t).1 (b.1 t)).exists_line
  refine (lift g v free fun t => Submodule.map_mono (l t).2 ((e t).ge (Submodule.mem_span_singleton_self _))).imp fun f q t => ⟨(q t).1, ?_⟩
  rw [(q t).1, (q t).2, ← e, Submodule.comap_map_eq_self ((ker _).trans_le (l t).1), inf_eq_right.2 (l t).2]

end Arakelov.Flag
