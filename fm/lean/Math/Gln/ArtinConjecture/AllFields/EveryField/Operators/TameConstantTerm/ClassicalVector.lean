import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KroneckerSeries.QuadraticLattices
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Function MvPolynomial
namespace ArtinAllFields.EF.Op.Tm
open ArtinSoluble.L.Op ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k J J' : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) (s : Bool) [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']

def sg : k →+* ℂ_[p] := (e2 (p := p) s).toRingHom.comp Q.e

theorem ι_emb (x) : Q.ι (Q.emb s x) = sg Q s x := ArtinSoluble.L.Op.Kron.ι_eq Q s x

theorem poly_ext {R : Type} [Field R] (σ : k →+* R) {P P' : MvPolynomial J R} (h : ∀ u : J → k, P.eval (σ ∘ u) = P'.eval (σ ∘ u)) : P = P' :=
  funext_set (fun _ => Set.range σ) (fun _ => Set.infinite_range_of_injective σ.injective) fun x m => by
    choose u e using fun i => m i trivial
    exact _root_.funext e ▸ h u

variable (p J) in
structure Dat where
  Ψ : (J → Q2 p) → ℂ_[p]
  cc : IsCc Ψ
  (P R : MvPolynomial J ℂ_[p])

variable (p k J) in
abbrev Fn := (J → k) → (J → k) → (J → k) → ℂ_[p]

def Dat.fn (x : Dat p J) : Fn p k J := fun y u z => x.Ψ (Q.e ∘ y) * (x.P.eval (sg Q s ∘ u) * x.R.eval (sg Q (!s) ∘ z))

variable (𝔈) in
def Dat.vec (x : Dat p J) : M p J := 𝔈.cls s x.Ψ (fun z => x.R.eval fun i => 𝔈.coord s (!s) (z i)) x.P

variable (𝔈) in
theorem ok {Ψ : (J → Q2 p) → ℂ_[p]} (h : IsCc Ψ) (R : MvPolynomial J ℂ_[p]) : 𝔈.Ok s Ψ fun z => R.eval fun i => 𝔈.coord s (!s) (z i) := by
  refine Curve.ok_of_mem_hol h ?_
  induction R using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact ArtinSoluble.C.Rec.Disc.const_mem trivial
  | add _ _ a b => simp only [map_add]; exact add_mem a b
  | mul_X _ i a => simp only [map_mul, eval_X]; exact mul_mem a (𝔈.coord_mem s (!s) i)

open TensorProduct in
theorem exists_fac {F X V W W' N : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W'] [AddCommGroup N] [Module F N]
    (f : V →ₗ[F] X → F) (g : W →ₗ[F] X → F) (h : W' →ₗ[F] X → F) (hf : Injective f) (hg : Injective g) (hh : Injective h) (B : V →ₗ[F] W' →ₗ[F] W →ₗ[F] N) :
    ∃ L : (X → X → X → F) →ₗ[F] N, ∀ a b c, (L fun x y z => f a x * (g b y * h c z)) = B a c b := by
  have key {V W E : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup E] [Module F E] (f : V →ₗ[F] X → F) (g : W →ₗ[F] E)
      (hf : Injective f) (hg : Injective g) : ∃ T : V ⊗[F] W →ₗ[F] X → E, Injective T ∧ ∀ a b x, T (a ⊗ₜ b) x = f a x • g b := by
    refine ⟨.pi fun x => lift ((LinearMap.proj x ∘ₗ f).smulRight g), (injective_iff_map_eq_zero _).2 fun t z => ?_, fun _ _ _ => rfl⟩
    let e := Module.Free.chooseBasis F W
    obtain ⟨c, rfl⟩ := eq_repr_basis_right e t
    refine Finset.sum_eq_zero fun i m => ?_
    have : c i = 0 := hf (_root_.funext fun x => by
      simpa using linearIndependent_iff'.1 e.linearIndependent c.support (fun i => f (c i) x) (hg (by simpa [Finsupp.sum] using congrFun z x)) i m)
    simp [this]
  obtain ⟨T, i, e⟩ := key g h hg hh
  obtain ⟨T', i', e'⟩ := key f T hf i
  obtain ⟨r, hr⟩ := T'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i')
  refine ⟨lift (lift B) ∘ₗ (TensorProduct.assoc F V W' W).symm.toLinearMap ∘ₗ (TensorProduct.comm F W W').toLinearMap.lTensor V ∘ₗ r, fun a b c => ?_⟩
  have : (fun x y z => f a x * (g b y * h c z)) = T' (a ⊗ₜ (b ⊗ₜ c)) := by ext; simp [e, e']
  simp [this, show ∀ x, r (T' x) = x from LinearMap.congr_fun hr]

theorem cc_ext {A : Type} {Ψ Ψ' : (J → Q2 p) → A} (a : IsLocallyConstant Ψ) (b : IsLocallyConstant Ψ') (h : ∀ y : J → k, Ψ (Q.e ∘ y) = Ψ' (Q.e ∘ y)) : Ψ = Ψ' :=
  _root_.funext fun x => by
    obtain ⟨y, c, d⟩ := (DenseRange.piMap fun _ : J => Q.dense).mem_nhds ((a.eventually_eq x).and (b.eventually_eq x))
    exact c.symm.trans ((h y).trans d)

variable (J) in
theorem exists_vecOf : ∃ L : Fn p k J →ₗ[ℂ_[p]] M p J, ∀ x : Dat p J, L (x.fn Q s) = x.vec 𝔈 s := by
  let V : Submodule ℂ_[p] ((J → Q2 p) → ℂ_[p]) :=
    { carrier := {Ψ | IsCc Ψ}, zero_mem' := ⟨.const 0, .zero⟩, add_mem' := fun a b => ⟨a.1.add b.1, a.2.add b.2⟩,
      smul_mem' := fun c _ a => ⟨a.1.comp (c * ·), a.2.mono (support_const_smul_subset c _)⟩ }
  let E (s) : MvPolynomial J ℂ_[p] →ₗ[ℂ_[p]] (J → k) → ℂ_[p] := LinearMap.funLeft _ _ (sg Q s ∘ ·) ∘ₗ evalₗ _ J
  have hE (s) : Injective (E s) := fun _ _ h => poly_ext (sg Q s) (congrFun h)
  refine (exists_fac (LinearMap.funLeft _ _ (Q.e ∘ ·) ∘ₗ V.subtype) (E s) (E !s) (fun a b h => Subtype.ext (cc_ext Q a.2.1 b.2.1 (congrFun h))) (hE _) (hE _)
    (LinearMap.mk₂ _ (fun Ψ R => 𝔈.cls s Ψ.1 fun z => R.eval fun i => 𝔈.coord s (!s) (z i)) (fun a b R => ?_) (fun c a R => ?_) (fun a R R' => ?_)
      fun c a R => ?_)).imp fun L h x => h ⟨x.Ψ, x.cc⟩ x.P x.R
  · exact (ok 𝔈 s a.2 R).add_left (ok 𝔈 s b.2 R)
  · exact (ok 𝔈 s a.2 R).smul_left c
  · simp only [map_add]; exact (ok 𝔈 s a.2 R).add_right (ok 𝔈 s a.2 R')
  · simp only [smul_eval]; exact (ok 𝔈 s a.2 R).smul_right c

def vecOf : Fn p k J →ₗ[ℂ_[p]] M p J := (exists_vecOf J Q s).choose

theorem vecOf_fn (x : Dat p J) : vecOf Q s (x.fn Q s) = x.vec 𝔈 s := (exists_vecOf J Q s).choose_spec x

theorem ι_eval (P : MvPolynomial J ℂ) (u : J → k) : Q.ι (P.eval (Q.emb s ∘ u)) = (P.map Q.ι).eval (sg Q s ∘ u) := by
  rw [MvPolynomial.map_eval]; simp only [comp_def, ι_emb]

theorem vecOf_complex_eq_vec {Ψ : (J → Q2 p) → ℂ} (h : IsCc Ψ) (P R : MvPolynomial J ℂ) :
    vecOf Q s (fun y u z => Q.ι (Ψ (Q.e ∘ y)) * (Q.ι (P.eval (Q.emb s ∘ u)) * Q.ι (R.eval (Q.emb (!s) ∘ z)))) = Q.vec s Ψ P R := by
  simp only [ι_eval, Quad.vec, ← eval_map]
  exact vecOf_fn Q s ⟨Q.ι ∘ Ψ, ⟨h.1.comp _, h.2.comp_left (map_zero _)⟩, _, _⟩

variable (𝔈) in
def RepAt (A : Bool → Matrix J J ℂ_[p]) (t : M p J) (Ψ : (J → Q2 p) → ℂ_[p]) (P R : (J → ℂ_[p]) → ℂ_[p]) : Prop :=
  ∃ x : Dat p J, x.vec 𝔈 s = t ∧ x.Ψ = Ψ ∧ (∀ u, (A s).det * x.P.eval (u ᵥ* A s) = P u) ∧ ∀ z, x.R.eval z = R (A (!s) *ᵥ z)

variable {s} {A : Bool → Matrix J J ℂ_[p]} {t : M p J} {Ψ : (J → Q2 p) → ℂ_[p]} {P R : (J → ℂ_[p]) → ℂ_[p]}

theorem RepAt.pull (h : RepAt 𝔈 s A t Ψ P R) {C : Matrix J J (Q2 p)} (hC : IsUnit C) :
    RepAt 𝔈 s (fun s => A s * C.map (e2 s)) (𝔈.pull C t) (Ψ ∘ C.mulVec) P R := by
  obtain ⟨x, rfl, rfl, hP, hR⟩ := h
  have d := (isUnit_iff_isUnit_det _).1 hC
  let e (g : GL J (Q2 p)) : (J → Q2 p) ≃ₜ (J → Q2 p) := ⟨⟨g.val.mulVec, g⁻¹.val.mulVec, fun _ => by simp, fun _ => by simp⟩,
    continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  refine ⟨⟨x.Ψ ∘ C.mulVec, ⟨x.cc.1.comp_continuous (e hC.unit).continuous, x.cc.2.comp_homeomorph (e hC.unit)⟩,
    (e2 s C.det)⁻¹ • linSubst (C⁻¹ᵀ.map (e2 s)) x.P, linSubst (C.map (e2 !s)) x.R⟩, ?_, rfl, fun u => ?_, fun z => by simp [Ker.eval_linSubst, hR]⟩
  · rw [Dat.vec, Dat.vec, Curve.pull_cls (ok 𝔈 s x.cc _) hC, map_smul]
    have (z : J → 𝔈.X) : (C.map (e2 !s) *ᵥ fun i => 𝔈.coord s (!s) (z i)) = fun i => 𝔈.coord s (!s) (𝔈.lin C z i) := by
      ext; simp [Curve.coord, Curve.lin, 𝔈.q_smul, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    simp only [Ker.eval_linSubst, comp_def, this]
  · have n := (d.map (e2 s)).ne_zero
    rw [smul_eval, Ker.eval_linSubst, transpose_map, mulVec_transpose, vecMul_vecMul, Matrix.mul_assoc, ← Matrix.map_mul, mul_nonsing_inv _ d,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, ← hP, det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    field_simp

theorem RepAt.sum (h : RepAt 𝔈 s A t Ψ P R) {A' : Bool → Matrix J' J' ℂ_[p]} {t' Ψ' P' R'} (h' : RepAt 𝔈 s A' t' Ψ' P' R') :
    ∃ T : M p (J ⊕ J'), (∀ α, T α = t (subPole .inl α) * t' (subPole .inr α)) ∧ RepAt 𝔈 s (fun s => fromBlocks (A s) 0 0 (A' s)) T
      (fun y => Ψ (y ∘ .inl) * Ψ' (y ∘ .inr)) (fun y => P (y ∘ .inl) * P' (y ∘ .inr)) fun y => R (y ∘ .inl) * R' (y ∘ .inr) := by
  obtain ⟨x, rfl, rfl, hP, hR⟩ := h
  obtain ⟨x', rfl, rfl, hP', hR'⟩ := h'
  let y : Dat p (J ⊕ J') := ⟨fun y => x.Ψ (y ∘ .inl) * x'.Ψ (y ∘ .inr),
    ⟨(x.cc.1.comp_continuous (by fun_prop)).mul (x'.cc.1.comp_continuous (by fun_prop)),
      .intro (Homeomorph.sumArrowHomeomorphProdArrow.isCompact_preimage.2 (x.cc.2.prod x'.cc.2)) fun y => not_imp_comm.1 fun n =>
        ⟨subset_closure (left_ne_zero_of_mul n), subset_closure (right_ne_zero_of_mul n)⟩⟩,
    rename .inl x.P * rename .inr x'.P, rename .inl x.R * rename .inr x'.R⟩
  refine ⟨_, fun α => ?_, y, rfl, rfl, fun u => ?_, fun z => by simp [y, eval_rename, hR, hR', fromBlocks_mulVec]⟩
  · simp only [Dat.vec, y, eval_mul, eval_rename]
    exact (ClassicalVectors.cls_sum (ok 𝔈 s x.cc x.R) (ok 𝔈 s x'.cc x'.R) (i := Sum.inl) (j := Sum.inr) (by simpa using bijective_id)).2 _ _ α
  · simp [y, eval_rename, ← hP, ← hP', vecMul_fromBlocks]; ring

end ArtinAllFields.EF.Op.Tm
