import Gln.GaussianModel.ArthurParameters.Satake.InfinitesimalDeformation
import Gln.GaussianModel.ArthurParameters.Satake.Symbol

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι m n y y' : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype y] [DecidableEq y]
  [Fintype y'] [DecidableEq y'] {l : Level C} {V : Rep C m} {W : Rep C n} {Y : Rep C y} {Y' : Rep C y'} {i j : ℤ} {q k : ℕ} {g : ι → ℂˣ} {P : Matrix m m ℂ}

namespace Rep

variable (V P) in
def algebra : Submodule ℂ (Matrix m m ℂ) := V.lieAlgebra.toSubmodule.map (.mulRight ℂ P)

theorem gen_mem : ∀ i, V.gen i ∈ V.lieAlgebra := Sum.forall.2 ⟨fun i => LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩), fun i => LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)⟩

theorem short (h : V.Maps V P) (idem : P * P = P) (len : V.LengthLe P q g k) : Short (V.algebra P) (value g <| V.wt ·) q (k + 1) := by
  have stable (A) (p : A ∈ V.lieAlgebra.toSubmodule) : of (fun a b => value g (V.wt a) / value g (V.wt b) * A a b) ∈ V.lieAlgebra.toSubmodule := by
    induction p using LieSubalgebra.lieSpan_induction with
    | mem _ p =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := p
      · convert Submodule.smul_mem _ (g i : ℂ) (gen_mem (V := V) (.inl i)); ext a b
        by_cases z : V.e i a b = 0; simp [gen, z]; simp [gen, V.wt_e i a b z, value_add]
      · convert Submodule.smul_mem _ (g i : ℂ)⁻¹ (gen_mem (V := V) (.inr i)); ext a b
        by_cases z : V.f i a b = 0; simp [gen, z]; simp [gen, V.wt_f i a b z, value_sub, div_right_comm _ (g i : ℂ)]
    | zero => convert zero_mem V.lieAlgebra.toSubmodule; ext; simp
    | add _ _ _ _ p q => convert add_mem p q; ext; simp [mul_add]
    | smul c _ _ p => convert Submodule.smul_mem _ c p; ext; simp [mul_left_comm]
    | lie _ _ _ _ p q =>
      convert show _ ∈ V.lieAlgebra.toSubmodule from V.lieAlgebra.lie_mem p q; ext a b
      simp only [Ring.lie_def, Matrix.sub_apply, mul_apply, of_apply, mul_sub, Finset.mul_sum]; congr! 2 with c _ c <;> field_simp [value_ne_zero]
  have right (f : ℂ → ℂ) (A : Matrix m m ℂ) : of (fun a b => f (value g (V.wt a) / value g (V.wt b)) * A a b) * P = of fun a b => f (value g (V.wt a) / value g (V.wt b)) * (A * P) a b := by
    ext a b; simp only [mul_apply, of_apply, Finset.mul_sum]; congr! 1 with c
    by_cases z : P c b = 0; simp [z]; rw [h.wt z, mul_assoc]
  refine ⟨by simp, fun _ ⟨A, p, e⟩ => e ▸ ⟨_, stable A p, right id A⟩, ?_⟩
  rintro _ ⟨A, p, rfl⟩ z
  have mem := scale_mem stable (fun z => if z = q then 1 else 0) p
  have := len _ ⟨mem, by ext a b; by_cases e : value g (V.wt a) = q * value g (V.wt b) <;> simp [DualRep.torus, div_eq_iff, e]; ring⟩
  have e := (right (fun z => if z = q then 1 else 0) A).trans (show _ = A * P by ext a b; simpa [div_eq_iff, eq_comm (a := (0 : ℂ))] using z a b)
  rw [LinearMap.mulRight_apply, ← e, Commute.mul_pow, IsIdempotentElem.pow_succ_eq k idem, this]
  generalize of _ = A at mem
  induction mem using LieSubalgebra.lieSpan_induction with
  | mem _ p => obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := p; exacts [h (.inl i), h (.inr i)]
  | zero => simp
  | add _ _ _ _ p q => exact p.add_left q
  | smul c _ _ p => exact p.smul_left c
  | lie _ _ _ _ p q => exact (p.mul_left q).sub_left (q.mul_left p)

theorem op_mem : l.op V * cst ι P ∈ pointsOf _ (V.algebra P) := by
  obtain ⟨c, hc⟩ := (vecMul_surjective_iff_isUnit (A := C.A.map ((↑) : ℤ → Frac ι))).2 (by simp [isUnit_iff_isUnit_det, ← Int.cast_det, C.finite.det_pos.ne'])
    fun i => l.κ (Pi.single i 1)
  have mem {A} (h : A ∈ V.lieAlgebra) : cst ι A * cst ι P ∈ pointsOf _ (V.algebra P) := cst_mul (ι := ι) A P ▸ lift_mem (S := V.algebra P) ⟨A, h, rfl⟩
  rw [Level.op, show diagonal _ = ∑ i, c i • cst ι (V.e i * V.f i - V.f i * V.e i) from ?_, sub_mul, Finset.sum_mul]
  · exact sub_mem (mem (sum_mem fun i _ => gen_mem (.inl i))) (sum_mem fun i _ =>
      smul_mul_assoc (c i) _ (cst ι P) ▸ Submodule.smul_mem _ _ (mem (V.lieAlgebra.lie_mem (gen_mem (.inl i)) (gen_mem (.inr i)))))
  ext a b; obtain rfl | e := eq_or_ne a b <;> simp [V.lie, Matrix.sum_apply, -map_sub, *]
  have := congr($hc ⬝ᵥ fun i => (V.wt a i : Frac ι))
  rw [← dotProduct_mulVec] at this; nth_rw 1 [pi_eq_sum_univ' (V.wt a)]
  simp only [map_sum, map_zsmul]; simpa [dotProduct, mulVec, mul_comm] using this.symm

theorem square_gen (i) (v : m × m → ℂ) : of (V.square.gen i *ᵥ v).curry = V.gen i * of v.curry - of v.curry * V.gen i := by
  ext a b; rw [gen_tensor]; exact (sum_both (V.gen i) (V.dual.gen i) v (a, b)).trans (by simp [mul_apply, sub_eq_add_neg, mul_comm])

end Rep

variable (g) in
def Symbol.val (s : Symbol l Y) (k : y) : ℂ := ∑ a, value g (s.V.wt a) * origin (s.F k a a)

theorem Symbol.val_map (s : Symbol l Y) {A} (a : Y.Maps Y' A) (k) : (s.map a).val g k = mix A (s.val g) k := by
  simp [val, mix, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]; exact Finset.sum_comm

theorem Symbol.val_comp (s t : Symbol l V.square) : of ((s.comp t).val g).curry = of (s.val g).curry * of (t.val g).curry := by
  ext a b; rw [of_apply, Function.curry, val_map, mix_contract]
  simp [mul_apply, val, Finset.sum_mul_sum, Fintype.sum_prod_type, value_add, origin_mul (s.is.mem ..) (t.is.mem ..), mul_mul_mul_comm]

theorem Symbol.val_point (good : l.Good V) : of ((point good).val g).curry = V.torus g := by
  ext a b; by_cases e : a = b <;> simp [val, single_apply, ite_and, apply_ite origin, DualRep.torus, e]

namespace Model
variable (M : Model l q)

def mat (s : Symbol l V.square) : Matrix m m M.B := of fun a b => M.x ⟨s, a, b⟩

theorem mat_comp (s t : Symbol l V.square) : M.mat (s.comp t) = M.mat s * M.mat t := by
  ext a b; exact (M.dist.natural ..).trans ((mix_contract ..).trans (Finset.sum_congr rfl fun c _ => M.mul ⟨s, a, c⟩ ⟨t, c, b⟩))

theorem point_comm (p : l.Good V) (r : l.Good W) {A} (a : V.Maps W A) : M.mat (.point r) * A.map (algebraMap ℂ M.B) = A.map (algebraMap ℂ M.B) * M.mat (.point p) := by
  ext b c
  simpa [M.dist.natural, mix, Fintype.sum_prod_type, one_apply, mul_apply, mat, Algebra.smul_def, mul_comm, apply_ite (algebraMap ℂ M.B)] using
    M.dist.cyclic ((Symbol.point p).map (a.kron .one)) ((Symbol.point r).map (Rep.Maps.one.kron a.transpose)) (l.isMap_cst a) (isSymbol_single l V W) rfl rfl
      (fun k => by simp [mix, Fintype.sum_prod_type, one_apply]; ext; simp [mul_apply, Matrix.sum_apply, single_apply, ite_and, Algebra.algebraMap_eq_smul_one])
      (fun k => by simp [mix, Fintype.sum_prod_type, one_apply]; ext; simp [mul_apply, Matrix.sum_apply, single_apply, ite_and, Algebra.algebraMap_eq_smul_one]) (b, c)

theorem point_tensor (p : l.Good V) (r : l.Good W) : M.mat (.point (p.tensor r)) = M.mat (.point p) ⊗ₖ M.mat (.point r) := by
  ext a b
  exact (M.dist.reindex ((Symbol.point p).mul (.point r)) (.point (p.tensor r)) (.refl _) (.prodProdProdComm ..) rfl (by simp) (by simp [both_apply]; grind)
    (by simp [single_apply]; grind) ((a.1, b.1), a.2, b.2)).trans (M.mul ⟨_, _⟩ ⟨_, _⟩)

theorem point_unit : M.mat (.point l.good_unit) = 1 := by
  ext; exact (M.dist.reindex (.one l) (.point l.good_unit) (.refl _) (Equiv.prodPUnit _).symm rfl (by simp) (by simp [both_apply]) (by simp) ()).trans M.one

theorem ofMap_pow {ψ} (h : IsMap (l.Z V) (l.Z V) 1 ψ) : ∀ k : ℕ, M.mat (.ofMap (h.pow (k + 1))) = M.mat (.ofMap h) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ (M.mat _), ← ofMap_pow h k, ← mat_comp]; ext a b
    exact M.dist.reindex (.comp (.ofMap (h.pow (k + 1))) (.ofMap h)) (.ofMap (h.pow (k + 1 + 1))) (.prodPUnit _) (.refl _) (by simp) (by simp [both_apply]) (by simp)
      (by simp [mix_contract, Matrix.sum_apply, pow_succ _ (k + 1), mul_apply]) (a, b)

theorem point_mul (p : l.Good V) {ψ} (h : IsMap (l.Z V) (l.Z V) 1 ψ) : M.mat (.point p) * M.mat (.ofMap h) = (q : ℂ) • (M.mat (.ofMap h) * M.mat (.point p)) := by
  have f := isSymbol_single l V V
  have c : l.op V * ψ = ψ * l.op V := h.2
  let s : Symbol l V.square := ⟨V, p, _, _, f.comp h⟩
  let t : Symbol l V.square := ⟨V, p, 1, fun k => ψ * single k.2 k.1 1, fun k a b => sum_mem fun c _ => mul_mem_forms (isHom_free.1 h.1 a c) (f.mem k c b) (by dsimp [Rep.square]; ring), fun k => by
    simpa only [Finset.mul_sum, mul_smul_comm, mul_sub, ← mul_assoc, c] using congr(ψ * $(f.comm k))⟩
  rw [← mat_comp, ← mat_comp]; ext a b
  have := M.dist.cyclic s t h f rfl rfl (fun _ => rfl) (fun _ => rfl) (a, b)
  rwa [zpow_one, show M.x ⟨t, a, b⟩ = _ from M.dist.reindex (.comp (.point p) (.ofMap h)) t (.prodPUnit _) (.refl _) rfl (by simp [both_apply, t]) (by simp)
      (by simp [mix_contract, Matrix.sum_apply, mul_apply, t, single_apply, ite_and]) (a, b),
    show M.x ⟨s, a, b⟩ = _ from M.dist.reindex (.comp (.ofMap h) (.point p)) s (.punitProd _) (.refl _) rfl (by simp [both_apply, s]) (by simp)
      (by simp [mix_contract, Matrix.sum_apply, mul_apply, s, single_apply, ite_and]) (a, b)] at this

theorem solves (good : l.Good V) (h : V.Maps V P) (e : IsMap (l.Z V) (l.Z V) 1 (l.op V * cst ι P)) : Solves (V.algebra P) q (M.mat (.point good)) (M.mat (.ofMap e)) := by
  obtain ⟨π, p, -, mem, fix⟩ := V.square.exists_projector ((V.algebra P).comap ((LinearEquiv.curry ℂ ℂ m m).trans (ofLinearEquiv ℂ)).toLinearMap) fun i v ⟨A, a, k⟩ =>
    ⟨_, V.lieAlgebra.lie_mem (Rep.gen_mem i) a, .trans (by rw [← show A * P = of v.curry from k]; simp [Ring.lie_def, sub_mul, mul_assoc, h i]) (Rep.square_gen i v).symm⟩
  let f : Matrix m m M.B →ₗ[M.B] Matrix m m M.B := ⟨⟨fun Z => of fun a b => mix π (fun k => Z k.1 k.2) (a, b), fun _ _ => by ext; simp [mix, Finset.sum_add_distrib]⟩,
    fun _ _ => by ext; simp [mix, Finset.mul_sum]⟩
  have into (Z) : f Z ∈ pointsOf _ (V.algebra P) := fun l => by convert Submodule.mem_comap.1 (mem fun k => l (Z k.1 k.2)); ext; simp [f, mix, mulVec, dotProduct]
  refine ⟨fun A a => ?_, ?_, M.point_mul good e⟩
  · have c := M.point_comm (good.tensor good) (good.tensor good) (A := of fun a b => π (a.1, b.1) (b.2, a.2)) fun i => by
      ext a b; have := congr($(p i) (a.1, b.1) (b.2, a.2))
      simp [mul_apply, both_apply, add_mul, mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type, mul_comm (π _ _)] at this ⊢; linear_combination this
    rw [M.point_tensor good good] at c; generalize M.mat (.point good) = X at c
    have key (Z) : X * f (Z * X) = f (X * Z) * X := by
      induction Z using Matrix.induction_on' with
      | h_zero => simp
      | h_add _ _ p q => simp only [mul_add, add_mul, map_add, p, q]
      | h_std_basis d c' r =>
        rw [← mul_one r, ← smul_eq_mul r, ← smul_single]; simp only [mul_smul_comm, smul_mul_assoc, map_smul]; congr 1; ext a b
        simpa [f, mix, mul_apply, single_apply, ite_and, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, Algebra.smul_def, mul_comm, mul_left_comm, mul_assoc]
          using congr($c (a, c') (b, d))
    have k : f (lift _ A) = lift _ A := by ext b c; simpa [f, mix, mulVec, dotProduct, Algebra.smul_def] using congr(algebraMap ℂ M.B ($(fix (fun k => A k.1 k.2) a) (b, c)))
    clear_value f; generalize lift M.B A = Z at k
    constructor
    · convert Submodule.smul_mem _ X.det (into (X * (Z * X.adjugate))) using 1
      simpa [mul_assoc, mul_adjugate, adjugate_mul, k] using congr($(key (Z * X.adjugate)) * X.adjugate)
    · convert Submodule.smul_mem _ X.det (into (X.adjugate * Z * X)) using 1
      simpa [← mul_assoc, mul_adjugate, adjugate_mul, k] using congr(X.adjugate * $(key (X.adjugate * Z))).symm
  convert into (M.mat (.ofMap e)); ext a b
  refine (M.dist.reindex ((Symbol.ofMap e).map p) (.ofMap e) (.refl _) (.refl _) rfl (by simp) (by simp) (fun k _ _ => ?_) (a, b)).trans (M.dist.natural ..)
  refine Module.eval_apply_injective ℂ (LinearMap.ext fun r => ?_)
  simpa [mix, Matrix.sum_apply, mulVec, dotProduct] using (congrFun (fix (fun k => r ((l.op V * cst ι P) k.1 k.2)) (Rep.op_mem r)) k).symm

theorem exists_coefficient (good : l.Good V) (f : MvPolynomial (m × m) ℂ) : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (W : Rep C n) (p : l.Good W) (A : _),
    (lift _ A * M.mat (.point p)).trace = f.aeval (fun k => M.mat (.point good) k.1 k.2) ∧ (A * W.torus g).trace = f.aeval fun k => V.torus g k.1 k.2 := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨_, _, _, _, l.good_unit, of fun _ _ => c, by simp [point_unit, trace], by simp [trace, DualRep.torus]⟩
  | add _ _ p r =>
    obtain ⟨⟨n, _, _, W, p, A, a, b⟩, n', _, _, W', p', A', a', b'⟩ := And.intro p r
    have k (a b) := congr($(M.point_comm p (p.sum p') (A := fromRows 1 0) fun i => by simp [fromBlocks_mul_fromRows]) (.inl a) b)
    have k' (a b) := congr($(M.point_comm p' (p.sum p') (A := fromRows 0 1) fun i => by simp [fromBlocks_mul_fromRows]) (.inr a) b)
    simp [mul_apply, one_apply] at k k'
    exact ⟨_, _, _, _, p.sum p', fromBlocks A 0 0 A', by rw [map_add, ← a, ← a']; simp [trace, mul_apply, k, k'], by rw [map_add, ← b, ← b']; simp [trace, DualRep.torus]⟩
  | mul_X _ k p =>
    obtain ⟨n, _, _, W, p, A, a, b⟩ := p
    refine ⟨_, _, _, _, p.tensor good, A ⊗ₖ single k.2 k.1 1, ?_, ?_⟩
    · rw [map_mul, ← a, M.point_tensor p good]; simp [trace, mul_apply, Fintype.sum_prod_type, single_apply, ite_and, Finset.sum_mul, mul_assoc, apply_ite (algebraMap ℂ M.B)]
    · rw [map_mul, ← b, show (W.tensor V).torus g = W.torus g ⊗ₖ V.torus g by simp [DualRep.torus, diagonal_kronecker_diagonal, value_add]]
      simp [← mul_kronecker_mul, trace_kronecker, trace_single_mul]

theorem stable (s : Symbol l Y) (t : Symbol l Y') (i) {c : y → ℂ} (h : ∀ j, (∑ k, c k • M.x ⟨s, k⟩) * M.x ⟨t, j⟩ = 0) (j) :
    (∑ k, (c ᵥ* Y.gen i) k • M.x ⟨s, k⟩) * M.x ⟨t, j⟩ = 0 := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun r => by
  have d := M.dist.gen i
  obtain ⟨f, e⟩ := M.universal (T := fun x => r (mix (x.Y.gen i) (M.x ⟨x.s, ·⟩) x.k))
    ⟨fun a s k => congr(r $(d.natural a s k)).trans (by simp [mix]), fun s t _ _ _ _ a b c e f g k => congr(r $(d.cyclic s t a b c e f g k)).trans (by simp)⟩
  have mul (k j) : M.x ⟨s.mul t, k, j⟩ = M.x ⟨s, k⟩ * M.x ⟨t, j⟩ := M.mul ⟨s, k⟩ ⟨t, j⟩
  have := congr(f $(h j))
  simp only [Finset.sum_mul, smul_mul_assoc, ← mul, map_sum, map_smul, e, map_zero] at this
  simp only [← map_smul, ← map_sum, mix, Rep.gen_tensor, sum_both, mul, smul_add, Finset.sum_add_distrib, Finset.smul_sum] at this
  simp only [Finset.sum_mul, smul_mul_assoc] at h ⊢
  rw [← this, Finset.sum_comm (t := (.univ : Finset y')), Finset.sum_comm]
  simp only [smul_comm (c _) (Y'.gen i _ _), ← Finset.smul_sum, h, smul_zero, Finset.sum_const_zero, add_zero, vecMul, dotProduct, Finset.sum_smul, mul_smul]

theorem exists_invariant (good : l.Good V) (t : Symbol l Y) {A} (ne : (A * V.torus g).trace ≠ 0) (h : ∀ j, (lift _ A * M.mat (.point good)).trace * M.x ⟨t, j⟩ = 0) :
    ∃ s : Symbol l (.unit C), s.d = 0 ∧ s.val g () ≠ 0 ∧ ∀ j, M.x ⟨s, ()⟩ * M.x ⟨t, j⟩ = 0 := by
  let X := Symbol.point good
  let S : Submodule ℂ (m × m → ℂ) := ⨅ j, (LinearMap.mulRight ℂ (M.x ⟨t, j⟩) ∘ₗ Fintype.linearCombination ℂ (M.x ⟨X, ·⟩)).ker
  have hS (c) : c ∈ S ↔ ∀ j, (∑ k, c k • M.x ⟨X, k⟩) * M.x ⟨t, j⟩ = 0 := by simp [S, Fintype.linearCombination_apply, -map_sum]
  obtain ⟨π, p, adj, mem, fix⟩ := V.square.dual.exists_projector S fun i c k => by
    rw [Rep.gen_dual, neg_mulVec, mulVec_transpose]; exact neg_mem ((hS _).2 (M.stable X t i ((hS c).1 k)))
  have p : V.square.Maps V.square πᵀ := fun i => by simpa using p.transpose i
  have kill (k j) : M.x ⟨X.map p, k⟩ * M.x ⟨t, j⟩ = 0 := by simpa [M.dist.natural, mix] using (hS _).1 (mem (Pi.single k 1)) j
  have val (k) : X.val g k = V.torus g k.1 k.2 := congr($(Symbol.val_point good) k.1 k.2)
  have pos : star (X.val g) ⬝ᵥ (X.map p).val g ≠ 0 := fun z => ne <| by
    have idem : π * π = π := ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, fix _ (mem v)]
    rw [show (X.map p).val g = πᵀ *ᵥ X.val g from funext (X.val_map p), mulVec_transpose] at z
    have : X.val g ᵥ* π = 0 := dotProduct_self_star_eq_zero.1 (by rwa [star_vecMul, adj, dotProduct_mulVec, vecMul_vecMul, idem, dotProduct_comm])
    have := congr($this ⬝ᵥ fun k => A k.2 k.1)
    rw [← dotProduct_mulVec, fix _ ((hS _).2 (by simpa [trace, mul_apply, Fintype.sum_prod_type_right, Algebra.smul_def, mat] using h))] at this
    simpa [dotProduct, val, trace, mul_apply, Fintype.sum_prod_type_right, mul_comm] using this
  obtain ⟨k, ne⟩ : ∃ k, (V.torus g ^ k * of ((X.map p).val g).curry).trace ≠ 0 := by
    contrapose! pos; generalize (X.map p).val g = v at pos
    have := sum_eq_of_pow (n := Empty) (b := 0) (y := 0) (a := fun a => v (a, a)) (x := (value g <| V.wt ·))
      (by simpa [DualRep.torus, diagonal_pow, trace, mul_comm] using pos) star
    simpa [dotProduct, val, Fintype.sum_prod_type, DualRep.torus, diagonal_apply, apply_ite (starRingEnd ℂ), mul_comm] using this
  obtain ⟨s, d, v, x⟩ : ∃ s : Symbol l V.square, s.d = 0 ∧ of (s.val g).curry = V.torus g ^ k * of ((X.map p).val g).curry ∧ M.mat s = M.mat X ^ k * M.mat (X.map p) := by
    clear ne
    induction k with
    | zero => exact ⟨X.map p, rfl, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨s, d, v, x⟩ := ih
      exact ⟨X.comp s, by simp [d, X], by rw [Symbol.val_comp, v, Symbol.val_point, pow_succ', mul_assoc], by rw [mat_comp, x, pow_succ', mul_assoc]⟩
  have tr : V.square.Maps (.unit C) (of fun _ k => if k.1 = k.2 then 1 else 0) := fun i => by
    ext _ k; simp [mul_apply, Fintype.sum_prod_type]; simp [both_apply, Finset.sum_add_distrib]
  refine ⟨s.map tr, d, by simpa [← v, Symbol.val_map, mix, Fintype.sum_prod_type, trace] using ne, fun j => ?_⟩
  rw [show M.x ⟨s.map tr, ()⟩ = (M.mat s).trace by simp [M.dist.natural, mix, Fintype.sum_prod_type, trace, mat], x]
  simp [trace, mul_apply, Finset.sum_mul, mul_assoc, mat, kill]

end Model

theorem exists_killer (good : l.Good V) (h : V.Maps V P) (idem : P * P = P) (len : V.LengthLe P q g k) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (W : Rep C n) (A : _), l.Good W ∧ W.Maps W A ∧ (W.torus g * A).trace ≠ 0 ∧
      ∀ t : RepTrace l V.square q, t.tr W (k + 1) (fun j => (l.op V ^ (k + 1) * cst ι P) j.1 j.2 • cst ι A) = 0 := by
  obtain ⟨M⟩ := nonempty_model l q
  have e : IsMap _ _ 1 _ := (l.isMap_op V).mul (l.isMap_cst h)
  obtain ⟨f, ne, z⟩ := (Rep.short h idem len).exists_poly (M.solves good h e)
  obtain ⟨n, _, _, W, p, A, a, b⟩ := M.exists_coefficient (g := g) good f
  rw [← a, ← M.ofMap_pow] at z
  obtain ⟨s, d, ne, z⟩ := M.exists_invariant p (.ofMap (e.pow (k + 1))) (b.trans_ne ne) fun j => congr($z j.1 j.2)
  obtain ⟨A, a, eq, -⟩ := Level.exists_cst (l := l) (V := s.V) (A := s.F ()) ⟨isHom_free.2 (by simpa using s.is.mem ()), (sub_eq_zero.1 (by simpa using (s.is.comm ()).symm)).symm⟩ d.le
  refine ⟨_, _, _, s.V, A, s.good, a, by simpa [Symbol.val, eq, trace, DualRep.torus] using ne, fun t => ?_⟩
  have r := Rep.maps_equiv (V := s.V.tensor (.unit C)) (W := s.V) (.prodPUnit _) (by simp [both_apply])
  have pow : (l.op V * cst ι P) ^ (k + 1) = l.op V ^ (k + 1) * cst ι P := by
    rw [Commute.mul_pow (a := l.op V) (l.isMap_cst h).2, IsIdempotentElem.pow_succ_eq (a := cst ι P) k (by rw [IsIdempotentElem, ← cst_mul, idem])]
  let s' := (s.mul (.ofMap (e.pow (k + 1)))).map (Rep.maps_equiv (W := V.square) (.punitProd _) (by simp [both_apply]))
  have c := t.cyclic s'.good s.good (l.isMap_cst r) (s'.is.comp (l.isMap_cst r.adj))
  have z := t.eq_zero M s' fun j => (M.dist.natural ..).trans (Finset.sum_eq_zero fun j _ => smul_eq_zero_of_right _ ((M.mul ⟨s, j.1⟩ ⟨_, j.2⟩).trans (z _)))
  convert c.trans (mul_eq_zero_of_right _ (.trans ?_ z)) using 3
  · simp [d, s']
  · ext; simp [s', mix, mul_apply, one_apply, eq, pow, Fintype.sum_prod_type (α₁ := Unit), Fintype.sum_prod_type (α₂ := Unit), mul_comm]
  · rw [zero_add, add_zero]; congr 1; ext; simp [mul_apply, one_apply, Fintype.sum_prod_type, s']

end ArthurParameters.Satake
