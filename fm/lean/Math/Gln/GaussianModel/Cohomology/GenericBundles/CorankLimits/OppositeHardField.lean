import Gln.GaussianModel.Cohomology.Field.Hardness.Flags

noncomputable section

namespace GaussianCohomology

open Filter MeasureTheory MulOpposite GaussianFoundations GaussianFoundations.Laurent RamanujanBound Fields
open scoped Neumann

variable {R : Type} [OpField R]

theorem Mirror.lies_unop {S} {x : Rᵐᵒᵖ} : Lies S x.unop ↔ Lies S x := ⟨(·.of fun _ e => unop_injective e), (·.of fun _ e => congrArg unop e)⟩

variable (R) in
abbrev Mirror.field : OpField Rᵐᵒᵖ where
  norm x := ‖x.unop‖
  smul_one := smul_one
  smul_mul := smul_mul'
  dist_eq x y := OpField.dist_eq x.unop y.unop
  norm_one := OpField.norm_one (R := R)
  rank_mul_le_left _ _ := rank_mul_le_right (R := R) ..
  rank_mul_le_right _ _ := rank_mul_le_left (R := R) ..
  rank_add a b c d := rank_add (R := R) congr(unop $a) congr(unop $b) congr(unop $d) congr(unop $c)
  regular := RegularRing.regular
  complete := inferInstance
  lies _ := lies_unop.1 (OpField.lies _)
  tensor {x y} h :=
    have a : y.unop ⫫ x.unop := h.symm.imp fun _ => .imp lies_unop.2 lies_unop.2
    ⟨unop_injective a.commute, a.rank_mul.trans (mul_comm ..)⟩
  exists_fraction := let ⟨x, h⟩ := OpField.exists_fraction (R := R); ⟨op x, h⟩
  swaps g T x c f :=
    let ⟨θ, u, l, e⟩ := OpField.swaps g⁻¹ T (fun n => g • (x n).unop) c fun s h => g.symm_apply_eq.2 (f s h).symm
    ⟨op θ, u.op, lies_unop.1 l, fun n => unop_injective (by simpa using (e n).symm)⟩

def Mirror (R : Type) : Type := Rᵐᵒᵖ

namespace Mirror

instance : OpField (Mirror R) := field R

def of : R ≃+ Mirror R := opAddEquiv

@[simp] theorem of_one : of (1 : R) = 1 := rfl
@[simp] theorem of_mul (x y : R) : of (x * y) = of y * of x := rfl
@[simp] theorem symm_one : of.symm (1 : Mirror R) = 1 := rfl
@[simp] theorem symm_mul (x y : Mirror R) : of.symm (x * y) = of.symm y * of.symm x := rfl

theorem lies_symm {S} {x : Mirror R} (h : Lies S x) : Lies S (of.symm x) := h.of fun _ e => congrArg of.symm e

variable {α κ : Type} [Fintype α] [Fintype κ]

def tr (A : Matrix α κ R) : Matrix κ α (Mirror R) := A.transpose.map of

theorem tr_mul {μ : Type} (A : Matrix α κ R) (B : Matrix μ α R) : tr A * tr B = tr (B * A) := by ext; simp [tr, Matrix.mul_apply]

theorem mrank_tr (A : Matrix α κ R) : mrank (tr A) = mrank A := by
  have : IsMatrixRank (A := R) fun _ _ _ _ A => mrank (tr A) := ⟨fun _ _ _ => by grw [← tr_mul, ← tr_mul, mrank_mul_le_right, mrank_mul_le_left],
    fun _ _ => by simp [tr, Matrix.fromBlocks_transpose, Matrix.fromBlocks_map]⟩
  simpa [tr, mrank_unique] using this.eq A

theorem norm_tr (A : Matrix α α R) : ‖tr A‖ = ‖A‖ := congrArg (· / _) (mrank_tr A)

variable [DecidableEq α] [DecidableEq κ]

@[simp] theorem map_one : (1 : Matrix α α R).map of = 1 := Matrix.map_one _ rfl rfl

theorem one_sub_tr (A : Matrix α α R) : 1 - tr A = tr (1 - A) := by simp [tr, Matrix.map_sub]

def Dual (y : GaussianFoundations.Flag ((lin R).Sub α)) (y' : GaussianFoundations.Flag ((lin (Mirror R)).Sub α)) : Prop := ∃ p, Presents y p ∧ Presents y' fun t => tr (1 - p (-t))

variable {y z : GaussianFoundations.Flag ((lin R).Sub α)} {y' z' : GaussianFoundations.Flag ((lin (Mirror R)).Sub α)}

theorem exists_dual (h : IsBdd y) : ∃ y', IsBdd y' ∧ Dual y y' := by
  obtain ⟨p, f, h⟩ := exists_isFlag h
  refine (IsFlag.exists_presents ⟨fun l => ?_, f.bounded.imp fun b e => ?_⟩).imp fun _ => .imp_right fun k => ⟨p, h, k⟩
  · simp [tr_mul, mul_sub, sub_mul, f.le (neg_le_neg l)]
  · simp [e, tr]

theorem oppositeField_dual_obs (f : α → ℝ) : Dual (R := R) (obs (-f)) (obs f) := by
  have h := presents_obs_levels_fibre (R := R) id (-f)
  refine ⟨_, h, fun t => by simp [tr_mul, mul_sub, sub_mul, h.idem], ?_⟩
  filter_upwards [(presents_obs_levels_fibre (R := Mirror R) id f).eq, ae_all_iff.2 fun a => volume.ae_ne (f a)] with t e n
  refine e.trans (congrArg col ?_)
  ext a b
  obtain rfl | d := eq_or_ne a b
  · obtain l | l := (n a).lt_or_gt <;> simp [tr, levels, fibre, Matrix.sum_apply, l.le, l.not_ge]
  · simp [tr, levels, fibre, Matrix.sum_apply, d, d.symm]

namespace Dual

protected theorem rep : Dual y y' → Dual (rep κ y) (rep κ y') := fun ⟨p, h, k⟩ => ⟨_, h.rep, by
  convert k.rep (κ := κ) using 2
  ext ⟨a, i⟩ ⟨b, j⟩
  obtain rfl | d := eq_or_ne a b
  · simp [tr, Matrix.one_apply]
  · simp [tr, d, d.symm]⟩

protected theorem move (e : α ≃ κ) : Dual y y' → Dual (move e y) (move e y') := fun ⟨p, h, k⟩ => ⟨_, h.move e, by
  convert k.move e using 2
  ext; simp [tr, Matrix.one_apply]⟩

variable [Nonempty α]

protected theorem ndist_eq_of_dual : Dual y y' → Dual z z' → normalisedDist y' z' = normalisedDist y z := fun ⟨p, h, h'⟩ ⟨q, k, k'⟩ => by
  obtain ⟨i, e⟩ := h.excess k
  obtain ⟨i', e'⟩ := h'.excess k'
  rw [← sq_eq_sq₀ (normalisedDist_nonneg ..) (normalisedDist_nonneg ..), ← e, ← e', gap_eq i, gap_eq i', ← integral_neg_eq_self, Measure.volume_eq_prod, ← integral_prod_swap]
  simp only [excess, one_sub_tr, tr_mul, norm_tr]; simp [add_comm]

theorem ndist_zero (d : Dual y y') : normalisedDist y' 0 = normalisedDist y 0 := by
  have ⟨p, h, k⟩ := d
  rw [← sq_eq_sq₀ (normalisedDist_nonneg ..) (normalisedDist_nonneg ..), ← h.gap_zero id, ← k.gap_zero id, (h.excess (presents_obs_levels_fibre ..)).2, (k.excess (presents_obs_levels_fibre ..)).2,
    d.ndist_eq_of_dual (oppositeField_dual_obs _)]
  simp [Pi.neg_def]

protected theorem wid (d : Dual y y') (f) : wid y' f = wid y f := by
  have ⟨p, h, k⟩ := d
  have (a : α) : fibre (Mirror R) id a = tr (fibre R id a) := by simp [tr, fibre, apply_ite of]
  refine (k.width id f).symm.trans (.trans ?_ (h.width id f))
  simp only [width, fun f => (h.excess (presents_obs_levels_fibre id f)).2, fun f => (k.excess (presents_obs_levels_fibre id f)).2, d.ndist_eq_of_dual (oppositeField_dual_obs _), this, norm_tr]
  simp [Pi.neg_def, add_comm]

end Dual

open Classical in
instance [h : IsHard (lin R)] : IsHard (lin (Mirror R)) := ⟨h.out.imp fun _ => .imp_right fun h => h.mono fun _ ⟨H⟩ =>
  let ⟨ν, b, d⟩ := exists_dual (α := H.α) (R := R) (y := H.ν) H.bdd
  ⟨{ H with
    ν := ν, bdd := b, norm_le := d.ndist_zero.trans_le H.norm_le, still := (d.rep.ndist_eq_of_dual (d.rep.move _)).trans_le H.still
    wide := by simpa only [d.wid] using H.wide }⟩⟩

end Mirror

end GaussianCohomology
