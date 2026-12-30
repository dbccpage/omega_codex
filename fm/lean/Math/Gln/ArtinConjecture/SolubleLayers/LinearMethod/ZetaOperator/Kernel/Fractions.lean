import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Factorisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Dual
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.SeriesRepresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ClassicalVectors
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Op.Ker
set_option linter.unusedSectionVars false
open C.Rec Loc
open Z.K (cob herm Frac gauss push)
variable {p : ℕ} [hp : Fact p.Prime] {k J I : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J]
  {𝔈 : Curve p} (Q : Quad p k 𝔈) (s : Bool) {d d' : ℕ}

theorem emb_not (x : k) : Q.emb (!s) x = star (Q.emb s x) := by cases s <;> simp [Quad.emb]

theorem not_real : ¬ NumberField.ComplexEmbedding.IsReal (Q.emb s) := by
  cases s
  exacts [mt NumberField.ComplexEmbedding.isReal_conjugate_iff.1 Q.imag, Q.imag]

theorem eval₂_linSubst {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix J J R) (P) (u : J → S) :
    (linSubst A P).eval₂ f u = P.eval₂ f (A.map f *ᵥ u) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q h k => simp [h, k]
  | mul_X P i h => rw [map_mul, MvPolynomial.eval₂_mul, h]; simp [linSubst, mulVec, dotProduct, MvPolynomial.smul_eq_C_mul]

theorem eval_linSubst {R : Type} [CommRing R] (A : Matrix J J R) (P) (u : J → R) : (linSubst A P).eval u = P.eval (A *ᵥ u) :=
  eval₂_linSubst (.id R) A P u

theorem homog_linSubst (A : Matrix J J ℂ) {P : MvPolynomial J ℂ} (h : P.IsHomogeneous d) : (linSubst A P).IsHomogeneous d := by
  rw [← one_mul d]
  exact h.aeval _ fun i => .sum _ _ _ fun j _ => by simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.isHomogeneous_C_mul_X]

theorem ok {Ψ : (J → Q2 p) → ℂ} (h : IsCc Ψ) (R : MvPolynomial J ℂ) :
    𝔈.Ok s (Q.ι ∘ Ψ) fun x => R.eval₂ Q.ι fun i => 𝔈.coord s (!s) (x i) := by
  refine Curve.ok_of_mem_hol ⟨h.smooth.comp _, h.compact.comp_left (map_zero _)⟩ ?_
  induction R using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C]; exact Disc.const_mem trivial
  | add P Q h k => simp only [MvPolynomial.eval₂_add]; exact add_mem h k
  | mul_X P i h => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact mul_mem h (𝔈.coord_mem _ _ i)

variable (p J d d') in
@[ext] structure Data where
  Ψ : (J → Q2 p) → ℂ
  (P R : MvPolynomial J ℂ)
  cc : IsCc Ψ
  hP : P.IsHomogeneous d
  hR : R.IsHomogeneous d'

namespace Data
variable (x : Data p J d d')

def fn (y : J → Q2 p) (u w : J → ℂ) : ℂ := x.Ψ y * (x.P.eval u * x.R.eval w)
def vec : M p J := Q.vec s x.Ψ x.P x.R
def fr (φ : (J → k) → ℤ) (x : Data p J d d') : Frac J := frac (Q.emb s) (fun l => (φ l : ℤ) * x.Ψ (Q.e ∘ l)) x.P x.R

def act (γ : GL J k) (x : Data p J d d') : Data p J d d' where
  Ψ := (Q.emb s γ.val.det)⁻¹ • x.Ψ ∘ (γ.val.map Q.e).mulVec
  P := linSubst (γ⁻¹.val.map (Q.emb s))ᵀ x.P
  R := linSubst (γ.val.map (Q.emb !s)) x.R
  cc := by
    let e (g : GL J (Q2 p)) : (J → Q2 p) ≃ₜ (J → Q2 p) :=
      ⟨⟨g.val.mulVec, g⁻¹.val.mulVec, fun _ => by simp, fun _ => by simp⟩, continuous_const.matrix_mulVec continuous_id,
        continuous_const.matrix_mulVec continuous_id⟩
    exact (Ker.cc _).smul_mem _ ⟨x.cc.smooth.comp_continuous (e (γ.map Q.e)).continuous, x.cc.compact.comp_homeomorph (e (γ.map Q.e))⟩
  hP := homog_linSubst _ x.hP
  hR := homog_linSubst _ x.hR

theorem act_one : act Q s 1 x = x := by
  refine Data.ext (funext fun _ => ?_) (MvPolynomial.funext fun _ => ?_) (MvPolynomial.funext fun _ => ?_) <;> simp [act, eval_linSubst]

theorem act_mul (γ δ : GL J k) : act Q s (γ * δ) x = act Q s δ (act Q s γ x) := by
  refine Data.ext (funext fun _ => ?_) (MvPolynomial.funext fun _ => ?_) (MvPolynomial.funext fun _ => ?_) <;>
    simp [act, eval_linSubst, mul_assoc]

theorem vec_smul {Ψ : (J → Q2 p) → ℂ} (h : IsCc Ψ) (c : ℂ) (P R) : Q.vec s (c • Ψ) P R = Q.ι c • Q.vec s Ψ P R := by
  rw [Quad.vec, show Q.ι ∘ (c • Ψ) = Q.ι c • Q.ι ∘ Ψ from funext fun _ => map_mul _ _ _, Curve.cls, (ok Q s h R).smul_left]
  rfl

theorem pull_vec (γ : GL J k) : 𝔈.pull (γ.val.map Q.e) (x.vec Q s) = (act Q s γ x).vec Q s := by
  have n : Q.emb s γ.val.det ≠ 0 := (map_ne_zero _).2 γ.det_ne_zero
  have i : (γ.val.map Q.e)⁻¹ = γ⁻¹.val.map Q.e := (coe_units_inv (γ.map Q.e)).symm
  rw [vec, Quad.vec, Curve.pull_cls (ok Q s x.cc x.R) (isUnit_map _ γ), show (γ.val.map Q.e).det = _ from (Q.e.map_det _).symm,
    ← EllipticFunctions.ι_emb, inv_smul_eq_iff₀ ((map_ne_zero _).2 n), vec, ← vec_smul Q s (act Q s γ x).cc, i]
  simp only [act, smul_inv_smul₀ n, Quad.vec]
  refine congrArg₂ (𝔈.cls s _ · ·) (funext fun z => ?_) (MvPolynomial.funext fun u => ?_)
  · rw [eval₂_linSubst]
    refine congrArg (x.R.eval₂ Q.ι) (funext fun i => ?_)
    simp [Curve.coord, Curve.lin, 𝔈.q_smul, mulVec, dotProduct, EllipticFunctions.ι_emb, Finset.mul_sum, mul_left_comm]
  · simp only [eval_linSubst, MvPolynomial.eval_map, eval₂_linSubst, transpose_map, Matrix.map_map, Function.comp_def, EllipticFunctions.ι_emb]

theorem fr_apply (φ l u) : fr Q s φ x (Q.emb s ∘ l) u = φ l * x.fn (Q.e ∘ l) u (star (Q.emb s ∘ l)) := by
  simp only [fr, frac, (Q.emb s).injective.comp_left.extend_apply, fn, mul_assoc]

theorem fr_eq_zero (φ) {z : J → ℂ} (h : ¬ ∃ l, Q.emb s ∘ l = z) (u) : fr Q s φ x z u = 0 := by
  simp [fr, frac, Function.extend_apply' _ _ _ h]

theorem push_fr (γ : GL J k) (φ) : push (γ.map (Q.emb s)) (fr Q s (φ ∘ γ.val.mulVec) (act Q s γ x)) = fr Q s φ x := by
  have m {R : Type} [CommRing R] (f : k →+* R) (A : Matrix J J k) (l) : A.map f *ᵥ f ∘ l = f ∘ (A *ᵥ l) :=
    (funext (f.map_mulVec A l)).symm
  have i : γ.val.map (Q.emb s) * γ⁻¹.val.map (Q.emb s) = 1 := (γ.map (Q.emb s)).mul_inv
  have c (l : J → k) : star (Q.emb s ∘ l) = Q.emb (!s) ∘ l := funext fun _ => (emb_not Q s _).symm
  ext z u
  show ((Q.emb s).mapMatrix γ.val).det * fr Q s _ _ (γ⁻¹.val.map (Q.emb s) *ᵥ z) (u ᵥ* γ.val.map (Q.emb s)) = _
  by_cases h : ∃ l, Q.emb s ∘ l = z
  · obtain ⟨l, rfl⟩ := h
    have n : Q.emb s γ.val.det ≠ 0 := (map_ne_zero _).2 γ.det_ne_zero
    simp only [m, fr_apply, fn, act, eval_linSubst, Pi.smul_apply, Function.comp_apply, c, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mulVec_transpose, vecMul_vecMul, i, vecMul_one, ← RingHom.map_det, smul_eq_mul]
    field_simp
  · rw [fr_eq_zero Q s _ _ h, fr_eq_zero, mul_zero]
    exact fun ⟨l, e⟩ => h ⟨γ.val *ᵥ l, by rw [← m, e, mulVec_mulVec, i, one_mulVec]⟩

variable {a : Data p J d d' → ℂ_[p]}

theorem fac_act (h : a ∈ fac Q.ι fn) (γ : GL J k) : a ∘ act Q s γ ∈ fac Q.ι fn := fac_of_rel fun t c e => by
  refine fac_rel h (x := act Q s γ) (funext₃ fun y u w => ?_)
  have := mul_eq_zero_of_right (Q.emb s γ.val.det)⁻¹
    (congrFun₃ e (γ.val.map Q.e *ᵥ y) ((γ⁻¹.val.map (Q.emb s))ᵀ *ᵥ u) (γ.val.map (Q.emb !s) *ᵥ w))
  simpa [fn, act, eval_linSubst, Finset.mul_sum, mul_assoc, mul_left_comm (Q.emb s γ.val.det)⁻¹] using this

theorem fac_of_fr {φ} (h : a ∈ fac Q.ι (fr Q s φ)) : a ∈ fac Q.ι fn := fac_of_rel fun t c e => by
  refine fac_rel h (x := id) (funext₂ fun z u => ?_)
  by_cases h : ∃ l, Q.emb s ∘ l = z
  · obtain ⟨l, rfl⟩ := h
    simpa [fr_apply, Finset.mul_sum, mul_left_comm] using mul_eq_zero_of_right (φ l : ℂ) (congrFun₃ e (Q.e ∘ l) u (star (Q.emb s ∘ l)))
  · simp [fr_eq_zero Q s _ _ h]

theorem fac_vec (L : Dual Q J) : (fun x : Data p J d d' => Dual.ev (x.vec Q s) L) ∈ fac Q.ι fn := by
  obtain ⟨F, hF⟩ := L.exists_clm
  let E := MvPolynomial.evalₗ ℂ J
  have hE : Function.Injective E := fun _ _ h => MvPolynomial.funext (congrFun h)
  have h1 (Ψ : Ker.cc (J → Q2 p)) := fac_prod (ι := Q.ι) E E (fun P R => F (Q.vec s Ψ P R))
    (fun R => fac_linear E hE (by simp [Quad.vec]) fun c P => by
      rw [Quad.vec, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.C_mul', map_smul, map_smul]; rfl)
    fun P => fac_linear E hE (fun R R' => by
      simp only [Quad.vec, MvPolynomial.eval₂_add, ← map_add]
      exact congrArg F (LinearMap.congr_fun ((ok Q s Ψ.2 R).add_right (ok Q s Ψ.2 R')) _)) fun c R => by
      simp only [Quad.vec, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      exact (congrArg F (LinearMap.congr_fun ((ok Q s Ψ.2 R).smul_right (Q.ι c)) _)).trans (F.map_smul _ _)
  refine (fac_prod (Ker.cc (J → Q2 p)).subtype _ _ (fun z => fac_linear _ Subtype.val_injective (fun Ψ Ψ' => ?_) fun c Ψ => ?_) h1).imp
    fun _ h x => (h (⟨x.Ψ, x.cc⟩, x.P, x.R)).trans (hF _).symm
  · rw [← map_add, Quad.vec, show Q.ι ∘ (Ψ + Ψ').1 = Q.ι ∘ Ψ.1 + Q.ι ∘ Ψ'.1 from funext fun _ => map_add _ _ _, Curve.cls,
      (ok Q s Ψ.2 z.2).add_left (ok Q s Ψ'.2 z.2)]
    rfl
  · exact (congrArg F (vec_smul Q s Ψ.2 c _ _)).trans (F.map_smul _ _)

theorem isCc_prod {Ψ : J → Q2 p → ℂ} (h : ∀ i, IsCc (Ψ i)) : IsCc fun y : J → Q2 p => ∏ i, Ψ i (y i) := by
  refine ⟨?_, .intro (isCompact_univ_pi fun i => (h i).compact) fun y => not_imp_comm.1 fun n i _ =>
    subset_closure (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))⟩
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ IsLocallyConstant (fun _ _ h k => h.mul k) .one fun i _ => (h i).smooth.comp_continuous (continuous_apply i)

theorem homog_prod (r : J → ℕ) : (∏ i, .X i ^ r i : MvPolynomial J ℂ).IsHomogeneous (∑ i, r i) :=
  .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i _

def prod {Ψ : J → Q2 p → ℂ} (h : ∀ i, IsCc (Ψ i)) (r j : J → ℕ) (hr : ∑ i, r i = d) (hj : ∑ i, j i = d') : Data p J d d' :=
  ⟨_, ∏ i, .X i ^ r i, ∏ i, .X i ^ j i, isCc_prod h, hr ▸ homog_prod r, hj ▸ homog_prod j⟩

theorem isCc_ball {r : ℝ} (hr : 0 < r) (a : Q2 p) : IsCc (ind r a) := have := FiniteDimensional.proper ℚ_[p] (Q2 p); isCc_ind hr a

theorem eq_zero (h : a ∈ fac Q.ι fn) (H : ∀ Ψ h r j hr hj, a (prod (Ψ := Ψ) h r j hr hj) = 0) : a x = 0 := by
  obtain ⟨L, hL⟩ := h
  have deg {d} {P : MvPolynomial J ℂ} (h : P.IsHomogeneous d) {m} (hm : m ∈ P.support) : ∑ i, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (MvPolynomial.mem_support_iff.1 hm)
  let T (r j : J → ℕ) : ((J → Q2 p) → ℂ) →ₗ[ℂ] (J → Q2 p) → (J → ℂ) → (J → ℂ) → ℂ :=
    .pi fun y => (LinearMap.proj y : ((J → Q2 p) → ℂ) →ₗ[ℂ] ℂ).smulRight fun u w => (∏ i, u i ^ r i) * ∏ i, w i ^ j i
  have : x.fn = ∑ m ∈ x.P.support, ∑ n ∈ x.R.support, (x.P.coeff m * x.R.coeff n) • T m n x.Ψ := by
    ext y u w
    rw [fn, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [T]; ring
  simp only [← hL, this, map_sum, map_smulₛₗ]
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => smul_eq_zero_of_right _ ?_
  obtain ⟨r, hr, sp⟩ := mem_span_ind x.cc
  refine (Submodule.span_le (p := (LinearMap.ker L).comap (T m n))).2 ?_ sp
  rintro _ ⟨b, rfl⟩
  refine (congrArg L ?_).trans ((hL _).trans (H _ (fun i => isCc_ball hr (b i)) m n (deg x.hP hm) (deg x.hR hn)))
  ext y u w
  simp [T, fn, prod, ind, Finset.prod_boole, dist_pi_le_iff hr.le, ite_apply]

end Data

end ArtinSoluble.L.Op.Ker
