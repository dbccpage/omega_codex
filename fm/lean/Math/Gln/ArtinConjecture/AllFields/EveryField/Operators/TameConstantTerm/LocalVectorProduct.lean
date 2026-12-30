import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.CocycleInBasis
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.ClassicalVector
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.BlockTriangular
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Local
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

namespace Tm
open ArtinSoluble.C.Rec (M)
open ArtinSoluble.L.Loc (Q2 e2 embIn ext0 IsCc linSubst subPole)
open ArtinSoluble.L.Op.ThetaComparison (det_blocks blocks_mulVec)
open scoped Kronecker
variable {J J' V V' R : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] [CommRing R]
  {m n : ℕ} (𝔰 : Stage Q K F) (s : Bool)

variable (F m n) in
abbrev LocalVectorIndex := Σ v, Fin (F v).a × Fin m × Fin n

def at' (u : LocalVectorIndex F m n → R) (v) (i : Fin (F v).a) : Matrix (Fin m) (Fin n) R := .of fun r c => u ⟨v, i, r, c⟩

section
variable (A : ∀ v, Fin (F v).a → SquareMatrix₁₃ m R) (B : ∀ v, Fin (F v).a → SquareMatrix₁₃ n R)

def km : Matrix (LocalVectorIndex F m n) (LocalVectorIndex F m n) R := blockDiagonal' fun v => (blockDiagonal fun i => A v i ⊗ₖ B v i).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

theorem det_blockKronecker : (km A B).det = ∏ v, ∏ i, (A v i).det ^ n * (B v i).det ^ m := by
  simp only [km, det_blocks, det_submatrix_equiv_self, det_blockDiagonal, det_kronecker, Fintype.card_fin]

theorem transpose_km : (km A B)ᵀ = km (fun v i => (A v i)ᵀ) fun v i => (B v i)ᵀ := by
  simp only [km, blockDiagonal'_transpose, transpose_submatrix, blockDiagonal_transpose, kroneckerMap_transpose]

theorem component_blockKronecker_mulVec (u v) : at' (km A B *ᵥ u) v = fun i => A v i * (at' u v i * (B v i)ᵀ) := by
  ext i r c
  refine (congrFun (blocks_mulVec _ u v) (i, r, c)).trans ?_
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Matrix.mul_apply, at', Finset.mul_sum, mul_assoc, mul_comm (u _)]
end

theorem at_ext {u u' : LocalVectorIndex F m n → R} (h : ∀ v i, at' u v i = at' u' v i) : u = u' := funext fun ⟨v, i, r, c⟩ => congrFun₂ (h v i) r c

def eb (v) (i : Fin (F v).a) : K →+* ℂ_[p] := (embIn ℂ_[p] ((F v).emb (s, i))).comp (lo 𝔰.X v)

variable (m n) in
def em : Matrix (Fin m) (Fin n) K →ₛₗ[sg Q s] LocalVectorIndex F m n → ℂ_[p] where
  toFun l i := eb 𝔰 s i.1 i.2.1 (l i.2.2.1 i.2.2.2)
  map_add' _ _ := funext fun _ => RingHom.map_add ..
  map_smul' x l := funext fun i => by
    have e : lo 𝔰.X i.1 (algebraMap k K x) = IntermediateField.inclusion (F i.1).le (Q.e x) := Subtype.ext ((𝔰.X.base _ x).trans (Q.coe_e x).symm)
    rw [Matrix.smul_apply, Algebra.smul_def, RingHom.map_mul]
    refine congrArg (· * _) ?_
    rw [eb, RingHom.comp_apply, e, ArtinSoluble.L.Loc.embIn_inclusion, Model.side_emb]; rfl

theorem at_em (l v) : at' (em m n 𝔰 s l) v = fun i => l.map (eb 𝔰 s v i) := rfl

theorem jacobian_mulVec_coordVector (l) : blockDiagonal' (fun v => (F v).jac s N) *ᵥ e2 s ∘ cv F 𝔰.X l = em N N 𝔰 s l := by
  ext ⟨v, i⟩
  refine (congrFun (blocks_mulVec (fun v => (F v).jac s N) _ v) i).trans (.trans ?_ ((F v).sum_embIn_repr ((F v).emb (s, i.1)) (lo 𝔰.X v (l i.2.1 i.2.2))))
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp [Model.jac, cv, Model.vec]

theorem isUnit_em (B : Module.Basis (Idx F N) k (SquareMatrix₁₃ N K)) : IsUnit (mx (em N N 𝔰 s) B) := by
  rw [show mx (em N N 𝔰 s) B = blockDiagonal' (fun v => (F v).jac s N) * (mx (cv F 𝔰.X) B).map (e2 s) from
    Matrix.ext fun i j => (congrFun (jacobian_mulVec_coordVector 𝔰 s (B j)) i).symm]
  refine .mul ?_ ((isUnit_matrixInBasis_coordVector F 𝔰.X B).map (e2 (p := p) s).mapMatrix)
  rw [isUnit_iff_isUnit_det, det_blocks]
  exact (Finset.prod_ne_zero_iff.2 fun v _ => (F v).det_jac_ne_zero s).isUnit

variable (F N) in
def localMatrixHomeomorph : (Idx F N → Q2 p) ≃ₜ ∀ v, SquareMatrix₁₃ N (𝒦 v) :=
  .trans (Y := ∀ v, (F v).Idx N → Q2 p) ⟨Equiv.piCurry fun _ _ => Q2 p, continuous_pi fun _ => continuous_pi fun _ => continuous_apply _,
    continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)⟩ (.piCongrRight fun v => (F v).vecHomeo.symm)

theorem unv_cv_eq_map_lo (l v) : localMatrixHomeomorph F N (cv F 𝔰.X l) v = l.map (lo 𝔰.X v) := (F v).vecHomeo.symm_apply_apply (l.map (lo 𝔰.X v))

theorem isCc_pi {X : Type} {Y : P → Type} [TopologicalSpace X] [∀ v, TopologicalSpace (Y v)] [∀ v, T2Space (Y v)] (e : X ≃ₜ ∀ v, Y v) {f : ∀ v, Y v → R}
    (h : ∀ v, IsCc (f v)) : IsCc fun x => ∏ v, f v (e x v) := by
  refine ⟨?_, HasCompactSupport.comp_homeomorph (f := fun y : ∀ v, Y v => ∏ v, f v (y v)) (.intro (isCompact_univ_pi fun i => (h i).compact) fun y =>
    not_imp_comm.1 fun n i _ => subset_closure fun z => n (Finset.prod_eq_zero (Finset.mem_univ i) z)) e⟩
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ IsLocallyConstant (fun _ _ a b => a.mul b) .one fun v _ => (h v).1.comp_continuous ((continuous_apply v).comp e.continuous)

def RepOn (c : V →ₛₗ[Q.e] J → Q2 p) (E : ∀ s, V →ₛₗ[sg Q s] J → ℂ_[p]) (t : M p J) (Ψ : V → ℂ_[p]) (P R : (J → ℂ_[p]) → ℂ_[p]) : Prop :=
  ∃ A Ψ₀, RepAt 𝔈 s A t Ψ₀ P R ∧ (∀ s l, A s *ᵥ e2 s ∘ c l = E s l) ∧ ∀ l, Ψ₀ (c l) = Ψ l

structure DatOn (E : ∀ s, V →ₛₗ[sg Q s] J → ℂ_[p]) (B : Module.Basis J k V) (x : Dat p J) (Ψ : V → ℂ_[p]) (P R : (J → ℂ_[p]) → ℂ_[p]) : Prop where
  Ψ : ∀ y, x.Ψ (Q.e ∘ y) = Ψ (B.equivFun.symm y)
  P : ∀ u, (mx (E s) B).det * x.P.eval (u ᵥ* mx (E s) B) = P u
  R : ∀ z, x.R.eval z = R (mx (E !s) B *ᵥ z)

section
variable {σ : k →+* R} (f : V →ₛₗ[σ] J → R) (g : V' →ₛₗ[σ] J' → R)

def two : V × V' →ₛₗ[σ] J ⊕ J' → R := ⟨⟨fun l => Sum.elim (f l.1) (g l.2), fun _ _ => by ext (_ | _) <;> simp⟩, fun _ _ => by ext (_ | _) <;> simp⟩

theorem matrixInBasis_prod_eq_fromBlocks (B : Module.Basis J k V) (B' : Module.Basis J' k V') : mx (two f g) (B.prod B') = fromBlocks (mx f B) 0 0 (mx g B') := by
  ext (_ | _) (_ | _) <;> simp [mx, two]

variable {f g} in
theorem isUnit_two {B : Module.Basis J k V} {B' : Module.Basis J' k V'} (u : IsUnit (mx f B)) (u' : IsUnit (mx g B')) (e : Module.Basis (J ⊕ J') k (V × V')) :
    IsUnit (mx (two f g) e) :=
  isUnit_of_mul_isUnit_left (y := (e.toMatrix (B.prod B')).map σ) (by simp [matrixInBasis_mul_toMatrix, matrixInBasis_prod_eq_fromBlocks, u, u'])

variable {s} {c : V →ₛₗ[Q.e] J → Q2 p} {E : ∀ s, V →ₛₗ[sg Q s] J → ℂ_[p]} {t : M p J} {Ψ : V → ℂ_[p]}

theorem RepOn.dat {P R} (h : RepOn s c E t Ψ P R) (B : Module.Basis J k V) (u : IsUnit (mx c B)) :
    ∃ x : Dat p J, x.vec 𝔈 s = 𝔈.pull (mx c B) t ∧ DatOn s E B x Ψ P R := by
  obtain ⟨A, Ψ₀, h, e, e'⟩ := h
  have := h.pull u
  rw [show (fun s => A s * (mx c B).map (e2 s)) = fun s => mx (E s) B from funext fun s => Matrix.ext fun i j => congrFun (e s (B j)) i] at this
  exact this.imp fun x ⟨a, b, c, d⟩ => ⟨a, fun y => by rw [b, Function.comp_apply, matrixInBasis_mulVec, e'], c, d⟩

theorem RepOn.sum {P R} (h : RepOn s c E t Ψ P R) {c' : V' →ₛₗ[Q.e] J' → Q2 p} {E' t' Ψ' P' R'} (h' : RepOn s c' E' t' Ψ' P' R') :
    ∃ T : M p (J ⊕ J'), (∀ α, T α = t (subPole .inl α) * t' (subPole .inr α)) ∧ RepOn s (two c c') (fun s => two (E s) (E' s)) T
      (fun l => Ψ l.1 * Ψ' l.2) (fun y => P (y ∘ .inl) * P' (y ∘ .inr)) fun y => R (y ∘ .inl) * R' (y ∘ .inr) := by
  obtain ⟨A, Ψ₀, h, e, f⟩ := h
  obtain ⟨A', Ψ₁, h', e', f'⟩ := h'
  exact (h.sum h').imp fun T k => ⟨k.1, _, _, k.2, fun s l => by simp [two, fromBlocks_mulVec, comp_assoc, e, e'], fun l => congrArg₂ _ (f _) (f' _)⟩
end

variable (T : ∀ v, DominantFunction (F v) N)

def tΨ (l : SquareMatrix₁₃ N K) : ℂ_[p] := ∏ v, ext0 (T v).Ψ (l.map (lo 𝔰.X v))
def tP (u : Idx F N → ℂ_[p]) : ℂ_[p] := ∏ v, evalAt (T v).P (at' u v)
def tR (u : Idx F N → ℂ_[p]) : ℂ_[p] := ∏ v, evalAt (T v).R (at' u v)

theorem repAt_cl {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] {F : Model 𝔈 L} (T : DominantFunction F N) :
    ∃ t : M p (F.Idx N), T.vec s = t ∧ RepAt 𝔈 s (F.jac · N) t (ext0 T.Ψ ∘ F.vecHomeo.symm) (T.P.eval ·) (T.R.eval ·) := by
  have c := ArtinSoluble.L.Loc.LocalModelProperties.isCc_extendByZeroFromUnits T.cc
  have cc : IsCc (ext0 T.Ψ ∘ F.vecHomeo.symm) := ⟨c.1.comp_continuous F.vecHomeo.symm.continuous, c.2.comp_homeomorph _⟩
  have d := F.det_jac_ne_zero (N := N) s
  refine ⟨_, ?_, ⟨_, cc, (F.jac s N).det⁻¹ • linSubst (F.jac s N)⁻¹ᵀ T.P, linSubst (F.jac (!s) N) T.R⟩, rfl, rfl,
    fun u => by simp [ArtinSoluble.L.Op.Ker.eval_linSubst, mulVec_transpose, d], ArtinSoluble.L.Op.Ker.eval_linSubst _ _⟩
  have e (z : F.Idx N → 𝔈.X) : (F.jac (!s) N *ᵥ fun i => 𝔈.coord s (!s) (z i)) = fun i => F.coord s (F.emb (!s, i.1)) z i.2.1 i.2.2 := funext fun i => by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]; simp [Model.jac, F.coord_eq_sum]
  rw [Dat.vec, map_smul, ← Model.cls_eq (ok 𝔈 s cc _), comp_assoc, show F.vecHomeo.symm ∘ F.vec (N := N) = id from F.vecHomeo.symm_comp_self]
  simp only [ArtinSoluble.L.Op.Ker.eval_linSubst, e, DominantFunction.vec, evalAt, comp_id]

theorem exists_tensor : ∃ t : M p (Idx F N), (∀ α, t α = ∏ v, (T v).vec s (poleAt v α)) ∧ RepOn s (cv F 𝔰.X) (em N N 𝔰) t (tΨ 𝔰 T) (tP T) (tR T) := by
  choose t e x hx hΨ hP hR using fun v => repAt_cl s (T v)
  let y : Dat p (Idx F N) := ⟨_, isCc_pi (localMatrixHomeomorph F N) fun v => ArtinSoluble.L.Loc.LocalModelProperties.isCc_extendByZeroFromUnits (T v).cc, ∏ v, (x v).P.rename (Sigma.mk v), ∏ v, (x v).R.rename (Sigma.mk v)⟩
  refine ⟨_, fun α => ?_, fun s => blockDiagonal' fun v => (F v).jac s N, _, ⟨y, rfl, rfl, fun u => ?_, fun z => ?_⟩, jacobian_mulVec_coordVector 𝔰, fun l => by simp only [y, unv_cv_eq_map_lo, tΨ]⟩
  · simp only [e, ← hx]
    refine .trans ?_ (Curve.cls_sigma (fun v => ok 𝔈 s (x v).cc (x v).R) (fun v => (x v).P) α)
    simp only [Dat.vec, y, MvPolynomial.eval_prod, MvPolynomial.eval_rename, hΨ]; rfl
  · simp only [y, MvPolynomial.eval_prod, MvPolynomial.eval_rename, det_blocks, ← Finset.prod_mul_distrib, ← mulVec_transpose, blockDiagonal'_transpose, blocks_mulVec]
    exact Fintype.prod_congr _ _ fun v => by rw [mulVec_transpose]; exact hP v _
  · simp only [y, MvPolynomial.eval_prod, MvPolynomial.eval_rename, hR, ← blocks_mulVec fun v => (F v).jac (!s) N]; rfl

variable {𝔰 s} in
theorem DatOn.inv {T : ∀ v, DominantFunction (F v) (a + b)} {B x Ψ} (h : DatOn s (em _ _ 𝔰) B x Ψ (tP T) (tR T)) (inv : ∀ v, (T v).Inv) {γ : Matrix _ _ k} {w}
    (e : ∀ l, γ *ᵥ B.equivFun l = B.equivFun (tri 1 w * l)) :
    γ.det = 1 ∧ (∀ u, x.P.eval (u ᵥ* γ.map (sg Q s)) = x.P.eval u) ∧ ∀ z, x.R.eval (γ.map (sg Q !s) *ᵥ z) = x.R.eval z := by
  have c (s) : mx (em _ _ 𝔰 s) B * γ.map (sg Q s) = km (n := a + b) (fun v i => tri 1 (w.map (eb 𝔰 s v i))) (fun _ _ => 1) * mx (em _ _ 𝔰 s) B :=
    ext_rat (sg Q s) (B.equivFun.surjective.forall.2 fun l => at_ext fun v i => by
      simp only [← mulVec_mulVec, map_mulVec', matrixInBasis_mulVec, e, LinearEquiv.symm_apply_apply, component_blockKronecker_mulVec, at_em, Matrix.map_mul, tri_map]
      simp [Prod.mk_one_one])
  have d := (isUnit_iff_isUnit_det _).1 (isUnit_em 𝔰 s B)
  refine ⟨(sg Q s).injective (d.mul_left_cancel ?_), (vecMul_surjective_iff_isUnit.2 (isUnit_em 𝔰 s B)).forall.2 fun u => d.mul_left_cancel ?_, fun z => ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, ← det_mul, c, det_mul, det_blockKronecker]; simp [det_tri]
  · rw [vecMul_vecMul, c, ← vecMul_vecMul, h.P, h.P, ← mulVec_transpose, transpose_km]
    simp only [tP, component_blockKronecker_mulVec, transpose_one, Matrix.mul_one, (inv _).P]
  · rw [h.R, h.R, mulVec_mulVec, c, ← mulVec_mulVec]
    simp only [tR, component_blockKronecker_mulVec, transpose_one, Matrix.mul_one, (inv _).R]

theorem tΨ_inv {T : ∀ v, DominantFunction (F v) (a + b)} (inv : ∀ v, (T v).Inv) {w : Matrix (Fin a) (Fin b) K} (h : ∀ v, w.map (lo 𝔰.X v) ∈ radInt (𝒦 v) a b) (l) :
    tΨ 𝔰 T (tri 1 w * l) = tΨ 𝔰 T l := Fintype.prod_congr _ _ fun v => by
  rw [Matrix.map_mul, show (tri 1 w).map (lo 𝔰.X v) = (rad (w.map (lo 𝔰.X v))).val by rw [tri_map]; simp [rad, Prod.mk_one_one]]
  refine (congrFun (ArtinSoluble.L.Loc.LocalModelProperties.extendByZeroFromUnits_eq (Ψ := fun l => ext0 (T v).Ψ ((rad (w.map (lo 𝔰.X v))).val * l)) (fun g => ?_) fun l n => ?_) _).symm
  · rw [← Units.val_mul, ArtinSoluble.L.Loc.LocalModelProperties.extendByZeroFromUnits_val, (inv v).Ψ _ (h v)]
  · exact ArtinSoluble.L.Loc.LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ (by rwa [Units.isUnit_units_mul])

variable {𝔰 s} in
theorem RepOn.pull_rad {T : ∀ v, DominantFunction (F v) (a + b)} {t} (r : RepOn s (cv F 𝔰.X) (em _ _ 𝔰) t (tΨ 𝔰 T) (tP T) (tR T)) (inv : ∀ v, (T v).Inv)
    {w : Matrix (Fin a) (Fin b) K} (h : ∀ v, w.map (lo 𝔰.X v) ∈ radInt (𝒦 v) a b) : 𝔈.pull (𝔰.X.mulMat F (rat (rad w)) (rat 1)) t = t := by
  have e := 𝔰.ρ_eq (a + b) (1, rad w)
  generalize 𝔰.ρ _ _ = γ, 𝔰.basis _ = B at e
  simp only [inv_one, Units.val_one, mul_one] at e
  have u := isUnit_matrixInBasis_coordVector F 𝔰.X B
  obtain ⟨x, hx, d⟩ := r.dat B u
  obtain ⟨one, iP, iR⟩ := d.inv inv e
  have c : 𝔰.X.mulMat F (rat (rad w)) (rat 1) * mx (cv F 𝔰.X) B = mx (cv F 𝔰.X) B * γ.val.map Q.e := ext_rat Q.e (B.equivFun.surjective.forall.2 fun l => by
    simp only [← mulVec_mulVec, map_mulVec', matrixInBasis_mulVec, e, LinearEquiv.symm_apply_apply, mulMat_mulVec_coordVector, Units.val_one, mul_one])
  have uγ := ArtinSoluble.L.Op.Ker.isUnit_map Q.e γ
  obtain ⟨y, hy, hΨ, hP, hR⟩ := RepAt.pull (𝔈 := 𝔈) (s := s) (A := fun _ => 1) (P := (x.P.eval ·)) (R := (x.R.eval ·)) ⟨x, rfl, rfl, by simp, by simp⟩ uγ
  have mm (s) : (γ.val.map Q.e).map (e2 s) = γ.val.map (sg Q s) := rfl
  simp only [one_mul, mm, show (γ.val.map (sg Q s)).det = 1 from ((sg Q s).map_det _).symm.trans (by simp [one])] at hP hR
  replace hP : ∀ u, y.P.eval u = x.P.eval u :=
    (vecMul_surjective_iff_isUnit.2 (ArtinSoluble.L.Op.Ker.isUnit_map (sg Q s) γ)).forall.2 fun u => (hP u).trans (iP u).symm
  refine LeftInverse.injective (f := 𝔈.pull (mx (cv F 𝔰.X) B)) (g := 𝔈.pull u.unit⁻¹.val) (fun t => ?_) ?_
  · rw [← ContinuousLinearMap.mul_apply, ← 𝔈.pull_mul u (Units.isUnit _), u.mul_val_inv, 𝔈.pull_one]; rfl
  rw [← ContinuousLinearMap.mul_apply, ← 𝔈.pull_mul (𝔰.X.isUnit_mulMat ..) u, c, 𝔈.pull_mul u uγ, ContinuousLinearMap.mul_apply, ← hx, ← hy, ← vecOf_fn Q, ← vecOf_fn Q]
  refine congrArg _ (funext (B.equivFun.surjective.forall.2 fun l => funext₂ fun u z => ?_))
  simp only [Dat.fn, hΨ, hP, hR, iR]
  simp only [Function.comp_apply, map_mulVec', e, d.Ψ, LinearEquiv.symm_apply_apply]
  exact congrArg (· * _) (tΨ_inv 𝔰 inv h l)

end ArtinAllFields.EF.Op.Tm
