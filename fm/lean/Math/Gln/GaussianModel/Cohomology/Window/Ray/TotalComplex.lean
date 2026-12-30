import Gln.GaussianModel.Cohomology.Window.Ray.Exact

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter
open MvPolynomial (aeval)
variable {k : Type} [Field k] {X : Variety k} {Λ σ : Type} [Ring Λ] [Algebra k Λ] {S : X.System σ} {n : ℕ}

variable (S) in
structure RayCplx extends Cplx (X.prod X) where
  spans : Spans S
  a : ℕ → ℤ
  anti : StrictAnti a
  deg_eq (j) : deg j = (a j • S.deg, a j • S.deg)

namespace RayCplx
variable (C : RayCplx S) (V : WindowAlgebraModule k Λ (Ray.Alg S n))

theorem pos (j) : 0 < C.a j - C.a (j + 1) := sub_pos.2 (C.anti j.lt_succ_self)

theorem mem' (j p q) : C.mat j p q ∈ (X.prod X).deg ((C.a j - C.a (j + 1)) • S.deg, (C.a j - C.a (j + 1)) • S.deg) :=
  (X.prod X).O.mem_of_eq (C.mem j p q) (by rw [C.deg_eq, C.deg_eq]; product_degrees)

def op (n j) := (C.mat j).map (C.spans.op n (C.a j - C.a (j + 1)))

theorem op_op (j v) : (V.withForms X).mat (C.op n j) ((V.withForms X).mat (C.op n (j + 1)) v) = 0 := by
  rw [WindowAlgebraModule.mat_mat, op, op, C.spans.op_matrix rfl (C.pos _) (C.pos _) (C.mem' _) (C.mem' _), C.sq, Matrix.map_zero _ (map_zero _), WindowAlgebraModule.mat_zero]; rfl

variable (S) in
def weight (s : σ ⊕ₗ σ) : ℤ × ℤ × X.G := (ofLex s).elim (fun _ => (0, 1, 0)) fun _ => (0, 0, S.deg)

variable (S n) in
def var (s : σ ⊕ₗ σ) : X.A ⊗[k] Ray.Alg S n := (ofLex s).elim (fun _ => 1) S.val ⊗ₜ (Ray.univ S n).x ((ofLex s).elim .X fun _ => 1)

theorem swap {B : Type} [Ring B] [Algebra k B] (U : WindowAlgebraModule k k B) {a b : B} (e : a * b = b * a) (v) : U.act b (U.act a v) = U.act a (U.act b v) := by rw [← U.act_mul, e, U.act_mul]

abbrev total (t : ℤ) (g : X.G) : Cx (weight S) (-1, 0, 0) where
  C := ∀ j, Fin (C.rank j) → V.withForms X
  deg γ := .pi .univ fun j => .pi .univ fun _ => if (j : ℤ) = γ.1 then bidegreePart V (t + γ.2.1 + C.a j) (g + γ.2.2 + C.a j • S.deg) else ⊥
  d := .mk' (fun c j => (V.withForms X).mat (C.op n j) (c (j + 1))) fun _ _ => funext fun _ => map_add ..
  x s := .piMap fun _ => .piMap fun _ => ((V.withForms X).act (var S n s)).toAddMonoidHom
  d_mem {γ c} h j _ i _ := by
    have h (i) := h (j + 1) trivial i trivial
    simp only [Prod.fst_add, Prod.snd_add, add_zero, eq_add_neg_iff_add_eq, Nat.cast_succ, AddMonoidHom.mk'_apply] at h ⊢
    split_ifs at h ⊢
    · exact C.spans.mat_mem (add_sub_cancel ..) (C.pos j) (C.mem' j) h i
    · rw [show c (j + 1) = 0 from funext h, map_zero]; exact rfl
  x_mem s γ c h j _ i _ := by
    have h := h j trivial i trivial
    obtain ⟨s | s, rfl⟩ := toLex.surjective s <;> simp only [weight, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, Prod.fst_add, Prod.snd_add, add_zero] at h ⊢ <;> split_ifs at h ⊢
    · exact (congrArg₂ (_ ∈ bidegreePart V · ·) (by omega) (by abel)).mp (act_mem_bidegreePart X.one_mem (MvPolynomial.isHomogeneous_X k s) h)
    · exact (congrArg (actForms X V (var S n (toLex (.inl s)))) h).trans (map_zero _)
    · exact (congrArg₂ (_ ∈ bidegreePart V · ·) (by omega) (by abel)).mp (act_mem_bidegreePart (S.mem s) (MvPolynomial.isHomogeneous_one σ k) h)
    · exact (congrArg (actForms X V (var S n (toLex (.inr s)))) h).trans (map_zero _)
  d_d _ := funext fun _ => C.op_op ..
  d_x s c := funext₂ fun j i => by
    have comm (m) (z : X.A ⊗[k] X.A) : var S n s * C.spans.op n m z = C.spans.op n m z * var S n s :=
      z.inductionOn (fun a b => by rw [← outer, C.spans.op_outer]; simp only [var, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, mul_comm])
        fun (x y : (X.prod X).A) a b => by erw [map_add, mul_add, a, b, add_mul]
    refine ((V.withForms X).mat_apply (C.op n j) _ i).trans (.trans ?_ (congrArg ((V.withForms X).act (var S n s)) ((V.withForms X).mat_apply (C.op n j) (c (j + 1)) i)).symm)
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => swap (V.withForms X) (comm _ (C.mat j p i)) (c (j + 1) p)
  x_x s t c := funext₂ fun j i => swap (V.withForms X) (a := var S n t) (b := var S n s) (by simp only [var, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, mul_comm]) (c j i)

variable [Fintype σ] [LinearOrder σ]

omit [Fintype σ] in
theorem exists_kills (j : ℕ) (s s' : σ) : ∃ N, ∀ (n) (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (Ray.Alg S n)) (t g γ),
    (C.total V t g).Kills (.replicate N (toLex (.inl s)) ++ .replicate N (toLex (.inr s'))) ∅ (j + 1, γ) := by
  have hz := outer_mem (g := (S.deg, S.deg)) (S.mem s) (S.mem s')
  obtain ⟨r, h⟩ := Ideal.radical_le_radical_iff.2 (C.null j) ((C.spans.1.polarises.prod C.spans.1.polarises).irrelevant one_pos (by rwa [one_nsmul]))
  obtain ⟨N, l, l'⟩ := ((eventually_ge_atTop r).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (C.a j - C.a (j + 1 + 1)))).exists
  obtain ⟨u, v, e, hu, hv⟩ := exists_homotopy (C.mem _) (C.mem _) (Ideal.pow_mem_of_pow_mem _ h l) _
  rw [(X.prod X).O.proj_of_mem ((X.prod X).pow_mem hz N)] at e
  have p := C.pos j; have p' := C.pos (j + 1)
  have deg (j) {z} (h : z ∈ (X.prod X).deg (N • (show (X.prod X).G from (S.deg, S.deg)) - (C.deg j - C.deg (j + 1)))) :
      z ∈ (X.prod X).deg ((N - (C.a j - C.a (j + 1))) • S.deg, (N - (C.a j - C.a (j + 1))) • S.deg) := (X.prod X).O.mem_of_eq h (by rw [C.deg_eq, C.deg_eq]; product_degrees)
  refine ⟨N, fun n Λ _ _ V t g γ => Cx.kills_empty fun c hc z => ?_⟩
  have mono (s N c j i) : (C.total V t g).mono (.replicate N s) c j i = (V.withForms X).act (var S n s ^ N) (c j i) := by
    induction N with
    | zero => exact (WindowAlgebraModule.act_one ..).symm
    | succ N ih => rw [pow_succ, WindowAlgebraModule.act_mul, ← ih]; rfl
  have pow : C.spans.op n N (outer (S.val s) (S.val s') ^ N) = var S n (toLex (.inr s')) ^ N * var S n (toLex (.inl s)) ^ N := by
    rw [show outer (S.val s) (S.val s') ^ N = outer (aeval S.val (.X s ^ N : MvPolynomial σ k)) (S.val s' ^ N) from (Algebra.TensorProduct.tmul_pow ..).trans (by simp [outer]),
      C.spans.op_outer, C.spans.x_poly (by omega) (MvPolynomial.isHomogeneous_X_pow s N)]
    simp [var]
  refine ⟨Pi.single (j + 1 + 1) ((V.withForms X).mat (v.map (C.spans.op n (N - (C.a (j + 1) - C.a (j + 1 + 1))))) (c (j + 1))), fun j' _ i _ => ?_, funext₂ fun j' i => ?_⟩
  · obtain rfl | q := eq_or_ne j' (j + 1 + 1)
    · have := C.spans.mat_mem (a' := C.a (j + 1 + 1) + N) (a := C.a (j + 1)) (t := t + γ.1) (g := g + γ.2) (by ring) (by omega) (fun i j => deg _ (hv i j)) (v := c (j + 1))
        (fun i => by simpa using hc (j + 1) trivial i trivial) i
      rw [Pi.single_eq_same]
      refine (congrArg (_ ∈ ·) (ite_eq_left (by simp [weight])).symm).mp ((congrArg₂ (_ ∈ bidegreePart V · ·) ?_ ?_).mp this) <;> simp [weight, add_smul] <;> abel
    · rw [Pi.single_eq_of_ne q]; exact AddSubgroup.zero_mem _
  rw [Cx.mono_append, mono, mono, ← WindowAlgebraModule.act_mul, ← pow, AddMonoidHom.mk'_apply]
  obtain rfl | q := eq_or_ne j' (j + 1)
  · have o := congrArg ((V.withForms X).mat (u.map (C.spans.op n (N - (C.a j - C.a (j + 1))))) · i) (show (V.withForms X).mat (C.op n j) (c (j + 1)) = 0 from congrFun z j)
    rw [WindowAlgebraModule.mat_mat, op, C.spans.op_matrix (add_sub_cancel ..) p (by omega) (C.mem' _) fun i j => deg _ (hu i j), map_zero] at o
    rw [Pi.single_eq_same, WindowAlgebraModule.mat_mat, op, C.spans.op_matrix (sub_add_cancel ..) (by omega) p' (fun i j => deg _ (hv i j)) (C.mem' _), eq_sub_of_add_eq' e]
    simp only [WindowAlgebraModule.mat_apply, Matrix.map_apply, Matrix.sub_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib] at o ⊢
    rw [o, Fintype.sum_eq_single i] <;> simp +contextual
  · rw [Pi.single_eq_of_ne (by omega), show c j' i = 0 by simpa [show (j' : ℤ) ≠ j + 1 by omega] using hc j' trivial i trivial, map_zero, map_zero]; rfl

theorem exists_exact [X.Projective] (j : ℕ) : ∃ D : Set (ℤ × X.G), D.Finite ∧ ∀ (n) (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (Ray.Alg S n)) (t g),
    (∀ d ∈ D, Ray.Koszul V (t + d.1) ∧ X.O.Good (g + d.2)) → ∀ v : _ → _, (∀ i, v i ∈ bidegreePart V (t + C.a (j + 1)) (g + C.a (j + 1) • S.deg)) → (V.withForms X).mat (C.op n j) v = 0 →
      ∃ w : _ → _, (∀ i, w i ∈ bidegreePart V (t + C.a (j + 2)) (g + C.a (j + 2) • S.deg)) ∧ (V.withForms X).mat (C.op n (j + 1)) w = v := by
  let T := Σ' (n : ℕ) (Λ : Type) (_ : Ring Λ) (_ : Algebra k Λ), WindowAlgebraModule k Λ (Ray.Alg S n) × ℤ × X.G
  let P (d : ℤ × X.G) : Set T := {x | let ⟨_, _, _, _, V, t, g⟩ := x; Ray.Koszul V (t + d.1) ∧ X.O.Good (g + d.2)}
  let K : T → Cx (weight S) (-1, 0, 0) := fun ⟨_, _, _, _, V, t, g⟩ => C.total V t g
  have ev (d) : ∀ᶠ x in ⨅ d, 𝓟 (P d), x ∈ P d := mem_iInf_of_mem d (mem_principal_self _)
  let inl : σ ↪o σ ⊕ₗ σ := .ofStrictMono _ Sum.Lex.inl_strictMono
  let inr : σ ↪o σ ⊕ₗ σ := .ofStrictMono _ Sum.Lex.inr_strictMono
  have row (ι) (hι : ι = inl ∨ ι = inr) (γ) : ∀ᶠ x in ⨅ d, 𝓟 (P d), Strand (fun i => (K x).x (ι i)) fun U => (K x).deg (γ + ∑ i ∈ U, weight S (ι i)) := by
    filter_upwards [eventually_all.2 fun U : Finset σ => ev (γ.2.1 + C.a γ.1.toNat, γ.2.2 + C.a γ.1.toNat • S.deg + U.card • S.deg)] with ⟨n, Λ, _, _, V, t, g⟩ h
    refine Strand.pi (C := fun j => Fin (C.rank j) → V.withForms X) (x := fun _ s => .piMap fun _ => ((V.withForms X).act (var S n (ι s))).toAddMonoidHom) fun j => ?_
    refine Strand.pi (x := fun _ s => ((V.withForms X).act (var S n (ι s))).toAddMonoidHom) fun _ => ?_
    by_cases q : (j : ℤ) = γ.1; swap
    · convert Strand.bot; obtain rfl | rfl := hι <;> simp [inl, inr, weight, q]
    rw [← q, Int.toNat_natCast] at h
    obtain rfl | rfl := hι
    · refine (congrArg _ (funext fun U => ?_)).mp (strand_left (h ∅).1 (g + γ.2.2 + C.a j • S.deg))
      simp [inl, weight, q]; congr 1; abel
    · refine (congrArg _ (funext fun U => ?_)).mp (strand_right (V := V) (fun U => (add_assoc g ..).symm ▸ (h U).2) (t + γ.2.1 + C.a j))
      simp [inr, weight, q]; congr 1; abel
  have := Cx.eventually_exact (.map K (⨅ d, 𝓟 (P d))) {γ | 0 < γ.1} (by simp +contextual [weight]) (by simp; omega) (fun W => ?_) ∅ (j + 1, 0) (by simp)
  · obtain ⟨D, fin, h⟩ := (hasBasis_iInf_principal_finite P).mem_iff.1 this
    refine ⟨D, fin, fun n Λ _ _ V t g q v hv z => ?_⟩
    obtain ⟨b, m, e⟩ := Cx.Kills.exact (K := C.total V t g) (@h ⟨n, Λ, _, _, V, t, g⟩ (Set.mem_iInter₂.2 q)) (c := Pi.single (j + 1) v)
      (fun j' _ i _ => by obtain rfl | q := eq_or_ne j' (j + 1); simpa using hv i; rw [Pi.single_eq_of_ne q]; exact AddSubgroup.zero_mem _)
      (funext fun j' => by
        rw [AddMonoidHom.mk'_apply]
        obtain rfl | q := eq_or_ne j' j; rwa [Pi.single_eq_same]; rw [Pi.single_eq_of_ne (by omega)]; exact map_zero _)
    exact ⟨b (j + 2), fun i => by simpa [add_assoc] using m (j + 2) trivial i trivial, (congrFun e (j + 1)).trans (Pi.single_eq_same ..)⟩
  refine or_iff_not_imp_left.2 fun h => ?_
  have (ι) (hι : ι = inl ∨ ι = inr) : ∃ s, ι s ∉ W := not_forall.1 fun m => h ⟨Finset.univ.map ι.toEmbedding, by simpa [Finset.subset_iff, -Sum.forall, -Lex.forall] using m, fun γ =>
    ((Set.finite_Iic _).eventually_all.2 fun p _ => row ι hι _).mono fun _ => Cx.kills_of_strand ι⟩
  obtain ⟨s, hs⟩ := this _ (.inl rfl)
  obtain ⟨s', hs'⟩ := this _ (.inr rfl)
  rintro ⟨j, γ⟩ l
  obtain ⟨j, rfl⟩ := Int.eq_succ_of_zero_lt l
  obtain ⟨N, h⟩ := C.exists_kills j s s'
  exact ⟨_, List.forall_mem_append.2 ⟨fun _ m => List.eq_of_mem_replicate m ▸ hs, fun _ m => List.eq_of_mem_replicate m ▸ hs'⟩,
    eventually_map.2 (.of_forall fun ⟨n, Λ, _, _, V, t, g⟩ => h n Λ V t g γ)⟩

end RayCplx
end GaussianCohomology.Window
