import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.PerelomovPopov
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Dual
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Mathlib.Analysis.LocallyConvex.Barrelled
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanLocalInduction
open UnitaryWhittaker UnitaryWhittaker.Hs
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def CentralActionSubalgebra (ν : I n → ℤ) (A : GlEnvelopingAlgebra n →ₐ[ℂ] Module.End ℂ V) (W : Set V) : Subalgebra ℂ (R n) where
  carrier := {P | ∃ z m, ∃ c : ℂ, z ∈ Subalgebra.center ℂ (GlEnvelopingAlgebra n) ∧ (∀ v ∈ W, A z v = c • v) ∧ CommutesWithLevi₂ ν m ∧
    z - m ∈ MatrixUnitRightIdeal (fun a b => ν a < ν b) ∧ m - ev P ∈ MatrixUnitRightIdeal fun a b => ν a = ν b ∧ wt a < wt b}
  algebraMap_mem' c := ⟨algebraMap ℂ _ c, algebraMap ℂ _ c, c, Subalgebra.algebraMap_mem _ c, by simp,
    fun _ _ _ => (Algebra.commutes _ _).symm, by simp, by rw [AlgHom.commutes]; simp⟩
  add_mem' := by
    rintro P P' ⟨z, m, c, a1, a2, a3, a4, a5⟩ ⟨z', m', c', b1, b2, b3, b4, b5⟩
    exact ⟨z + z', m + m', c + c', add_mem a1 b1, fun v hv => by simp [a2 v hv, b2 v hv, add_smul],
      fun x y h => by rw [mul_add, add_mul, a3 x y h, b3 x y h],
      by convert add_mem a4 b4 using 1; abel, by convert add_mem a5 b5 using 1; rw [map_add]; abel⟩
  mul_mem' := by
    rintro P P' ⟨z, m, d, a1, a2, a3, a4, a5⟩ ⟨z', m', d', b1, b2, b3, b4, b5⟩
    have c := Subalgebra.mem_center_iff.1 b1
    refine ⟨z * z', m' * m, d' * d, mul_mem a1 b1, fun v hv => by simp [a2 v hv, b2 v hv, mul_smul],
      fun x y h => by rw [← mul_assoc, b3 x y h, mul_assoc, a3 x y h, mul_assoc], ?_, ?_⟩
    · convert add_mem (matrixUnitRightIdeal_mul_mem a4 z') (matrixUnitRightIdeal_mul_mem b4 m) using 1; rw [sub_mul, sub_mul, c m]; abel
    · convert add_mem (mul_mem_matrixUnitRightIdeal_of_comm (fun x y s => b3 x y s.1) a5) (matrixUnitRightIdeal_mul_mem b5 (ev P)) using 1
      rw [mul_comm P, map_mul]; noncomm_ring
theorem sum_sp_mem_SW {ν : I n → ℤ} (mono : ∀ a b, ν a < ν b → wt a < wt b) (A : GlEnvelopingAlgebra n →ₐ[ℂ] Module.End ℂ V) (W : Set V)
    (hA : ∀ k, ∃ c : ℂ, ∀ v ∈ W, A (trace (ElementaryImageMatrix io ^ k)) v = c • v) (k) : ∑ a, sp k a ∈ CentralActionSubalgebra ν A W := by
  obtain ⟨c, hc⟩ := hA k
  refine ⟨trace (EnvelopingMatrixSequence₂ 0 k), trace (EnvelopingMatrixSequence₂ ν k), c, Subalgebra.mem_center_iff.2 fun u => ?_, by rw [Sq_zero]; exact hc,
    cm_trace k, ?_, ?_⟩
  · induction u using U_ind with
    | h1 c => exact Algebra.commutes _ _
    | h2 X =>
      rw [io_eq_sum_smul_matrixUnit]
      exact Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
        Commute.smul_left (cm_trace (ν := 0) k a b rfl) _
    | h3 x y a b => rw [mul_assoc, b, ← mul_assoc, a, mul_assoc]
    | h4 x y a b => rw [add_mul, mul_add, a, b]
  · rw [← trace_sub]
    exact Submodule.sum_mem _ fun a _ => by simpa using red (τ := 0) (ν := ν) (by simp) k a a le_rfl
  · rw [map_sum, ← trace_diagonal, ← Sq_diag, ← trace_sub]
    exact Submodule.sum_mem _ fun a _ => red mono k a a le_rfl
def lq (μ : I n → ℂ) : R n := ∑ a, MvPolynomial.C (μ a) * MvPolynomial.X a
theorem ev_lq (μ : I n → ℂ) : ev (lq μ) = io (diagonal μ) + algebraMap ℂ _ (∑ a, μ a * (a : ℕ)) := by
  rw [io_eq_sum_smul_matrixUnit]
  simp only [lq, map_sum, map_mul, ev_X, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, mul_add, Finset.sum_add_distrib,
    diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Algebra.smul_def]
theorem cm_lq {ν : I n → ℤ} {μ : I n → ℂ} (hμ : ∀ a b, ν a = ν b → μ a = μ b) : CommutesWithLevi₂ ν (ev (lq μ)) := fun a d h => by
  rw [ev_lq, mul_add, add_mul, Algebra.commutes, add_left_inj, ← sub_eq_zero, envelopingInclusion_commutator, ← map_zero io]
  congr 1; ext x y
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, single_apply]
  split_ifs with q
  · obtain ⟨rfl, rfl⟩ := q; simp [hμ _ _ h]
  · simp
open Polynomial in
theorem key {ν : I n → ℤ} (mono : ∀ a b, ν a < ν b → a < b) {μ : I n → ℂ} (hμ : ∀ a b, ν a = ν b → μ a = μ b)
    (A : GlEnvelopingAlgebra n →ₐ[ℂ] Module.End ℂ V) (W : Set V) (hA : ∀ k, ∃ c : ℂ, ∀ v ∈ W, A (trace (ElementaryImageMatrix io ^ k)) v = c • v) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∃ u ∈ MatrixUnitRightIdeal fun a b => ν a < ν b, ∀ v ∈ W, aeval (A (io (diagonal μ))) p v = A u v := by
  have hl := cm_lq hμ
  set Q : (R n)[X] := ∏ w : Equiv.Perm (I n), (X - C (MvPolynomial.rename w (lq μ))) with hQ
  have mon : Q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have inv : ∀ k, (Q.coeff k).IsSymmetric := fun k w => by
    have : Q.map (MvPolynomial.rename w : R n →ₐ[ℂ] R n).toRingHom = Q := by
      simp only [hQ, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_rename]
      exact Fintype.prod_equiv (Equiv.mulLeft w) _ _ fun _ => rfl
    conv_rhs => rw [← this, coeff_map]
    rfl
  have ex : ∀ k, ∃ z m, ∃ c : ℂ, (z ∈ Subalgebra.center ℂ (GlEnvelopingAlgebra n) ∧ (∀ v ∈ W, A z v = c • v) ∧ CommutesWithLevi₂ ν m ∧
      z - m ∈ MatrixUnitRightIdeal (fun a b => ν a < ν b) ∧ m - ev (Q.coeff k) ∈ MatrixUnitRightIdeal fun a b => ν a = ν b ∧ wt a < wt b) ∧
      (k = Q.natDegree → c = 1) := fun k => by
    by_cases e : k = Q.natDegree
    · exact ⟨1, 1, 1, ⟨one_mem _, by simp, fun _ _ _ => by simp, by simp, by simp [e, mon.coeff_natDegree]⟩, fun _ => rfl⟩
    · obtain ⟨z, m, c, h⟩ := inv_mem _ (sum_sp_mem_SW (fun a b h => wt_lt.2 (mono a b h)) A W hA) _ (inv k)
      exact ⟨z, m, c, h, fun h => absurd h e⟩
  choose z m c hh h6 using ex
  have h1 := fun k => (hh k).1
  have h2 := fun k => (hh k).2.1
  have h3 := fun k => (hh k).2.2.1
  have h4 := fun k => (hh k).2.2.2.1
  have h5 := fun k => (hh k).2.2.2.2
  have Q0 : Q.eval (lq μ) = 0 := by
    rw [hQ, eval_prod]; refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    simp
  have m0 : ∑ k ∈ Finset.range (Q.natDegree + 1), m k * ev (lq μ) ^ k = 0 := by
    refine hc_inj (p := fun a b => ν a = ν b ∧ wt a < wt b) (fun _ _ h => wt_lt.1 h.2) ?_ fun a b t => ?_
    · rw [← sub_zero (∑ k ∈ _, _), ← map_zero ev, ← Q0, eval_eq_sum_range, map_sum, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun k _ => by simpa [sub_mul] using matrixUnitRightIdeal_mul_mem (h5 k) (ev (lq μ) ^ k)
    · exact Commute.sum_right _ _ _ fun k _ => Commute.mul_right (h3 k _ _ t.1.symm) (Commute.pow_right (hl _ _ t.1.symm) k)
  let p : ℂ[X] := ∑ k ∈ Finset.range (Q.natDegree + 1), monomial k (c k)
  have p0 : p ≠ 0 := fun e => by
    have := congrArg (coeff · Q.natDegree) e
    simp [p, coeff_monomial, h6 _ rfl] at this
  refine ⟨p.comp (X + C (∑ a, μ a * (a : ℕ))), comp_X_add_C_ne_zero_iff.2 p0,
    ∑ k ∈ Finset.range (Q.natDegree + 1), (z k - m k) * ev (lq μ) ^ k,
    Submodule.sum_mem _ fun k _ => matrixUnitRightIdeal_mul_mem (h4 k) _, fun v hv => ?_⟩
  have e : aeval (A (io (diagonal μ))) (X + C (∑ a, μ a * (a : ℕ))) = A (ev (lq μ)) := by
    rw [ev_lq, map_add, map_add, aeval_X, aeval_C, AlgHom.commutes]
  rw [aeval_comp, e]
  simp only [sub_mul, Finset.sum_sub_distrib, m0, sub_zero, p, map_sum, aeval_monomial, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Subalgebra.mem_center_iff.1 (h1 k), map_mul, map_pow, Module.End.mul_apply, Module.End.mul_apply, h2 k v hv,
    map_smul, Module.algebraMap_end_apply]
open Polynomial in
theorem alg {ν : I n → ℤ} (mono : ∀ a b, ν a < ν b → a < b) {μ : I n → ℂ} (hμ : ∀ a b, ν a = ν b → μ a = μ b)
    (L : M n →ₗ[ℂ] Module.End ℂ V) (br : ∀ X Y, L (X * Y - Y * X) = L X * L Y - L Y * L X) (N K : Submodule ℂ V)
    (hN : ∀ X, ∀ v ∈ N, L X v ∈ N) (hK : ∀ a b, ν a < ν b → ∀ v ∈ N, L (single a b 1) v ∈ K) (W : Set V)
    (WN : W ⊆ N) (hA : ∀ k, ∃ c : ℂ, ∀ v ∈ W, (ElementaryImageMatrix L ^ k).trace v = c • v) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ v ∈ W, aeval (L (diagonal μ)) p v ∈ K := by
  let A : GlEnvelopingAlgebra n →ₐ[ℂ] Module.End ℂ V := UniversalEnvelopingAlgebra.lift ℂ
    { toLinearMap := L, map_lie' := fun {X Y} => br X Y }
  have hio : ∀ X, A (io X) = L X := fun X => lift_envelopingInclusion _ _
  have tr : ∀ k, A (trace (ElementaryImageMatrix io ^ k)) = (ElementaryImageMatrix L ^ k).trace := fun k => by
    have e : A.mapMatrix (ElementaryImageMatrix io) = ElementaryImageMatrix L := by ext1 a b; exact hio _
    rw [← e, ← map_pow]; simp [trace]
  have st : ∀ u, ∀ v ∈ N, A u v ∈ N := fun u => by
    induction u using U_ind with
    | h1 c => intro v hv; rw [AlgHom.commutes]; exact N.smul_mem c hv
    | h2 X => rw [hio]; exact hN X
    | h3 x y a b => intro v hv; rw [map_mul]; exact a _ (b v hv)
    | h4 x y a b => intro v hv; rw [map_add]; exact N.add_mem (a v hv) (b v hv)
  obtain ⟨p, p0, u, hu, h⟩ := key mono hμ A W (fun k => by rw [tr]; exact hA k)
  refine ⟨p, p0, fun v hv => ?_⟩
  rw [← hio, h v hv]
  clear h
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, b, x, s, rfl⟩ := hu
    rw [map_mul, Module.End.mul_apply, hio]; exact hK a b s _ (st x v (WN hv))
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact K.add_mem ha hb
  | smul a b _ hb => rw [map_smul]; exact K.smul_mem _ hb
end TwistedTraceFormula.S.ArchimedeanLocalInduction
end
end
section
open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanLocalInduction
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem quot {B : Type} [CommRing B] [Algebra ℂ B] (J : Ideal B) (x1 x2 : B) {p1 p2 : ℂ[X]} (n1 : p1 ≠ 0) (n2 : p2 ≠ 0)
    (e1 : aeval x1 p1 ∈ J) (e2 : aeval x2 p2 ∈ J) : ∃ p : ℂ[X], p.Monic ∧ aeval (x1 + x2) p ∈ J := by
  have mem : ∀ (x : B) (p : ℂ[X]), aeval (Ideal.Quotient.mkₐ ℂ J x) p = 0 ↔ aeval x p ∈ J := fun x p => by
    rw [aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have i1 : IsIntegral ℂ (Ideal.Quotient.mkₐ ℂ J x1) := IsAlgebraic.isIntegral ⟨p1, n1, (mem x1 p1).2 e1⟩
  have i2 : IsIntegral ℂ (Ideal.Quotient.mkₐ ℂ J x2) := IsAlgebraic.isIntegral ⟨p2, n2, (mem x2 p2).2 e2⟩
  obtain ⟨p, m, hp⟩ := i1.add i2
  rw [← map_add] at hp
  exact ⟨p, m, (mem (x1 + x2) p).1 hp⟩
open scoped IsMulCommutative in
theorem sum_commute_algebraic (h1 h2 : Module.End ℂ V) (c : Commute h1 h2) (K : Submodule ℂ V) (k1 : ∀ v ∈ K, h1 v ∈ K)
    (k2 : ∀ v ∈ K, h2 v ∈ K) (W : Set V) {p1 p2 : ℂ[X]} (n1 : p1 ≠ 0) (n2 : p2 ≠ 0)
    (e1 : ∀ v ∈ W, aeval h1 p1 v ∈ K) (e2 : ∀ v ∈ W, aeval h2 p2 v ∈ K) :
    ∃ L : List ℂ, ∀ v ∈ W, aeval (h1 + h2) (L.map fun x => X - C x).prod v ∈ K := by
  let B := Algebra.adjoin ℂ {h1, h2}
  have : IsMulCommutative B := CompatibilityTheory.Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ (rfl | rfl) _ (rfl | rfl) <;> first | rfl | exact c.eq | exact c.symm.eq)
  have st : ∀ T ∈ B, ∀ v ∈ K, T v ∈ K := fun T hT => by
    induction hT using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [k1, k2]
    | algebraMap r => exact fun v hv => K.smul_mem r hv
    | add x y _ _ a b => exact fun v hv => K.add_mem (a v hv) (b v hv)
    | mul x y _ _ a b => exact fun v hv => a _ (b v hv)
  let J : Ideal B :=
    { carrier := {T | ∀ v ∈ W, T.1 v ∈ K}
      add_mem' := fun a b v hv => K.add_mem (a v hv) (b v hv)
      zero_mem' := fun v hv => K.zero_mem
      smul_mem' := fun T x h v hv => st T.1 T.2 _ (h v hv) }
  have mem : ∀ (x : B) (p : ℂ[X]), aeval x p ∈ J ↔ ∀ v ∈ W, aeval x.1 p v ∈ K := fun x p => by
    rw [show aeval x.1 p = (aeval x p).1 from aeval_algHom_apply B.val x p]
    rfl
  let x1 : B := ⟨h1, Algebra.subset_adjoin (by simp)⟩
  let x2 : B := ⟨h2, Algebra.subset_adjoin (by simp)⟩
  obtain ⟨p, m, hp⟩ := quot J x1 x2 n1 n2 ((mem x1 p1).2 e1) ((mem x2 p2).2 e2)
  refine ⟨p.roots.toList, ?_⟩
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    ← (IsAlgClosed.splits p).eq_prod_roots_of_monic m]
  exact (mem (x1 + x2) p).1 hp
def KilledByDifferences₂ : List ℂ → (ℝ → ℂ) → Prop
  | [], φ => φ = 0
  | x :: L, φ => ∀ s : ℝ, KilledByDifferences₂ L fun t => φ (t + s) - Complex.exp (x * s) * φ t
theorem ode {φ : ℝ → ℂ} {c : ℂ} (hd : ∀ t, HasDerivAt φ (c * φ t) t) (t s : ℝ) :
    φ (t + s) = Complex.exp (c * s) * φ t := by
  let ψ : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * -c) * φ s
  have hψ : ∀ s, HasDerivAt ψ 0 s := fun s => by
    have he := (hasDerivAt_id s).ofReal_comp.mul_const (-c)
    convert he.cexp.mul (hd s) using 1 <;>
      first | rfl | (simp only [id]; push_cast; ring)
  have k := is_const_of_deriv_eq_zero (fun s => (hψ s).differentiableAt) (fun s => (hψ s).deriv) (t + s) t
  simp only [ψ] at k
  apply mul_left_cancel₀ (Complex.exp_ne_zero (((t + s : ℝ) : ℂ) * -c))
  rw [k, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
theorem killedByDifferences_of_aeval_eq_zero (h : Module.End ℂ V) (R : ℝ → Module.End ℂ V) (e : V →ₗ[ℂ] ℝ → ℂ) (c : ∀ s, Commute h (R s))
    (d : ∀ v t, HasDerivAt (e v) (e (h v) t) t) (r : ∀ s v t, e (R s v) t = e v (t + s)) (L : List ℂ) (v : V)
    (z : e (aeval h (L.map fun x => X - C x).prod v) = 0) : KilledByDifferences₂ L (e v) := by
  induction L generalizing v with
  | nil => simpa [KilledByDifferences₂] using z
  | cons x L ih =>
    intro s
    set P := aeval h (L.map fun x => X - C x).prod with hP
    have cP : Commute P (R s) := by
      rw [hP]; generalize (L.map fun x => X - C x).prod = q
      induction q using Polynomial.induction_on' with
      | add p q a b => rw [map_add]; exact a.add_left b
      | monomial k a => rw [aeval_monomial]; exact (Algebra.commute_algebraMap_left _ _).mul_left ((c s).pow_left k)
    rw [List.map_cons, List.prod_cons, map_mul, ← hP, map_sub, aeval_X, aeval_C, Module.End.mul_apply,
      LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul, sub_eq_zero] at z
    have o := ode (φ := e (P v)) (c := x) (fun t => by have := d (P v) t; rwa [z] at this)
    have := ih (R s v - Complex.exp (x * s) • v) (by
      rw [map_sub, map_smul, ← Module.End.mul_apply, cP.eq, Module.End.mul_apply, map_sub, map_smul]
      funext t; simp [r, o])
    convert this using 1
    funext t; simp [r]
variable {H E : Type} [Group H] [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem eig (γ : ℝ → H) (hγ : ∀ s t, γ (t + s) = γ s * γ t) (h0 : γ 0 = 1) (P : Submodule ℂ (H → E))
    (hP : ∀ s, ∀ Φ ∈ P, (fun x => Φ (γ s * x)) ∈ P) (L : List ℂ) : ∀ Φ ∈ P, Φ ≠ 0 →
    (∀ (ℓ : E →L[ℂ] ℂ) x, KilledByDifferences₂ L fun t => ℓ (Φ (γ t * x))) →
    ∃ Ψ ∈ P, Ψ ≠ 0 ∧ ∃ κ : ℂ, ∀ (s : ℝ) x, Ψ (γ s * x) = Complex.exp (κ * s) • Ψ x := by
  induction L with
  | nil =>
    intro Φ _ ne k
    refine absurd (_root_.funext fun x => SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun ℓ => ?_) ne
    simpa [h0] using congrFun (k ℓ x) 0
  | cons y L ih =>
    intro Φ hΦ ne k
    by_cases q : ∀ (s : ℝ) x, Φ (γ s * x) = Complex.exp (y * s) • Φ x
    · exact ⟨Φ, hΦ, ne, y, q⟩
    push Not at q
    obtain ⟨s, x, q⟩ := q
    refine ih _ (P.sub_mem (hP s Φ hΦ) (P.smul_mem (Complex.exp (y * s)) hΦ))
      (fun e => q (sub_eq_zero.1 (congrFun e x))) fun ℓ x => ?_
    convert k ℓ x s using 2 with t
    simp [hγ, mul_assoc]
theorem torus {ι : Type} [Fintype ι] [DecidableEq ι] (a : (ι → ℝ) → H) (ha : ∀ s t, a (s + t) = a s * a t)
    (P : Submodule ℂ (H → E)) (hP : ∀ s, ∀ Φ ∈ P, (fun x => Φ (a s * x)) ∈ P)
    (hk : ∀ i, ∀ Φ ∈ P, ∃ L, ∀ (ℓ : E →L[ℂ] ℂ) x, KilledByDifferences₂ L fun t => ℓ (Φ (a (Pi.single i t) * x))) (Φ) (hΦ : Φ ∈ P)
    (ne : Φ ≠ 0) : ∃ Ψ ∈ P, Ψ ≠ 0 ∧ ∃ κ : ι → ℂ, ∀ (t : ι → ℝ) x, Ψ (a t * x) = Complex.exp (∑ i, κ i * t i) • Ψ x := by
  have a0 : a 0 = 1 := by simpa using ha 0 0
  have main : ∀ S : Finset ι, ∃ Ψ ∈ P, Ψ ≠ 0 ∧ ∃ κ : ι → ℂ, ∀ i ∈ S, ∀ (s : ℝ) x,
      Ψ (a (Pi.single i s) * x) = Complex.exp (κ i * s) • Ψ x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨Φ, hΦ, ne, 0, by simp⟩
    | insert j S hj ih =>
      obtain ⟨Ψ, h1, h2, κ, h3⟩ := ih
      let P' : Submodule ℂ (H → E) :=
        { carrier := {Ψ | Ψ ∈ P ∧ ∀ i ∈ S, ∀ (s : ℝ) x, Ψ (a (Pi.single i s) * x) = Complex.exp (κ i * s) • Ψ x}
          add_mem' := fun u v => ⟨P.add_mem u.1 v.1, fun i hi s x => by simp [u.2 i hi, v.2 i hi]⟩
          zero_mem' := ⟨P.zero_mem, by simp⟩
          smul_mem' := fun c x u => ⟨P.smul_mem c u.1, fun i hi s y => by
            simp only [Pi.smul_apply, u.2 i hi]; exact smul_comm _ _ _⟩ }
      obtain ⟨L, hL⟩ := hk j Ψ h1
      obtain ⟨Θ, t1, t2, k, t3⟩ := eig (fun s => a (Pi.single j s)) (fun s t => by rw [← ha, ← Pi.single_add, add_comm])
        (by simp [a0]) P' (fun s Φ u => ⟨hP _ Φ u.1, fun i hi r x => by
          show Φ _ = _ • Φ _
          rw [← u.2 i hi, ← mul_assoc, ← mul_assoc, ← ha, ← ha, add_comm]⟩) L Ψ ⟨h1, h3⟩ h2 hL
      refine ⟨Θ, t1.1, t2, Function.update κ j k, fun i hi => ?_⟩
      by_cases e : i = j
      · subst e; simpa using t3
      · rw [Function.update_of_ne e]; exact t1.2 i ((Finset.mem_insert.1 hi).resolve_left e)
  obtain ⟨Ψ, h1, h2, κ, h3⟩ := main Finset.univ
  refine ⟨Ψ, h1, h2, κ, fun t x => ?_⟩
  have : ∀ (S : Finset ι) x, Ψ (a (∑ i ∈ S, Pi.single i (t i)) * x) = Complex.exp (∑ i ∈ S, κ i * t i) • Ψ x := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [a0]
    | insert j S hj ih =>
      intro x
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ha, mul_assoc, h3 j (Finset.mem_univ _), ih, smul_smul,
        Complex.exp_add]
  simpa [Finset.univ_sum_single] using this Finset.univ x
theorem one_ev {D : Type} [AddCommGroup D] [Module ℂ D] (T : Module.End ℂ V) (φ : D →ₗ[ℂ] V)
    (h : ∀ d, ∃ c : ℂ, T (φ d) = c • φ d) : ∃ c : ℂ, ∀ d, T (φ d) = c • φ d := by
  by_cases z : ∀ d, φ d = 0
  · exact ⟨0, fun d => by simp [z]⟩
  push Not at z
  obtain ⟨d0, z⟩ := z
  obtain ⟨c0, h0⟩ := h d0
  refine ⟨c0, fun d => ?_⟩
  obtain ⟨c, hc⟩ := h d
  obtain ⟨c', h'⟩ := h (d + d0)
  rw [map_add, map_add, hc, h0] at h'
  by_cases q : c0 = c'
  · subst q; rw [hc]; linear_combination (norm := module) h'
  have e : φ d0 = ((c0 - c')⁻¹ * (c' - c)) • φ d := by
    rw [mul_smul, eq_inv_smul_iff₀ (sub_ne_zero.2 q)]; linear_combination (norm := module) h'
  have : c • φ d0 = c0 • φ d0 := by rw [← h0, e, map_smul, hc, smul_comm]
  rw [hc, smul_left_injective ℂ z this]
end TwistedTraceFormula.S.ArchimedeanLocalInduction
end
end
section
open Matrix
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.LeviCentralExponent
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.ArchimedeanBaseChange
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
def cn (s : ℂ) : 𝕜 →* ℂ where
  toFun x := (‖x‖ : ℂ) ^ s
  map_one' := by simp
  map_mul' a b := by
    rw [norm_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) s
theorem cn_apply₂ (s : ℂ) (x : 𝕜) : cn s x = (‖x‖ : ℂ) ^ s := rfl
theorem contDiffOn_cn (s : ℂ) : ContDiffOn ℝ ∞ (cn (𝕜 := 𝕜) s) {x | x ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun x : 𝕜 => ‖x‖) {x | x ≠ 0} := contDiffOn_id.norm 𝕜 fun _ h => h
  have h : ContDiffOn ℝ ∞ (fun x : 𝕜 => Complex.exp (((Real.log ‖x‖ : ℝ) : ℂ) * s)) {x | x ≠ 0} :=
    (ContDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hn.log fun (x : 𝕜) (h : x ≠ 0) => norm_ne_zero_iff.2 h)) contDiffOn_const).cexp
  exact h.congr fun x hx => ofReal_cpow_eq_exp_log (norm_pos_iff.2 hx) s
theorem mem_prin_congr₂ {χ χ' : Fin n → 𝕜 → ℂ} (h : ∀ a x, x ≠ 0 → χ a x = χ' a x) {f : GL (Fin n) 𝕜 → ℂ}
    (hf : f ∈ principalSeriesKFinite χ) : f ∈ principalSeriesKFinite χ' :=
  ⟨hf.1, hf.2.1, fun b g hb => by
    rw [hf.2.2 b g hb]; congr 1; exact Finset.prod_congr rfl fun a _ => by rw [h a _ (tri_ne hb a)]⟩
theorem norm_cpow_mul_realCharacter (e : ℕ) (u σ : ℂ) {x : ℝ} (hx : x ≠ 0) : cn σ x * chR e u x = chR e (u + σ) x := by
  have : ((|x| : ℝ) : ℂ) ≠ 0 := by simpa using hx
  simp only [chR, cn_apply₂, Real.norm_eq_abs]
  rw [Complex.cpow_add _ _ this]; ring
theorem norm_cpow_mul_complexCharacter (k : ℤ) (u σ : ℂ) {x : ℂ} (hx : x ≠ 0) : cn (2 * σ) x * chC k u x = chC k (u + σ) x := by
  have : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by simpa using hx
  simp only [chC, cn_apply₂]
  rw [mul_add, Complex.cpow_add _ _ this]; ring
theorem detPower_real (σ : ℂ) (g : GL (Fin n) ℝ) : nuCpow σ g = ((|g.val.det| : ℝ) : ℂ) ^ σ := by
  simp [nuCpow, nu]
theorem detPower_complex (σ : ℂ) (g : GL (Fin n) ℂ) : nuCpow σ g = ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * σ) := by
  have p : 0 < ‖g.val.det‖ := norm_pos_iff.2 g.det_ne_zero
  simp only [nuCpow, MonoidHom.coe_mk, OneHom.coe_mk, ofReal_cpow_eq_exp_log (nu_pos g), ofReal_cpow_eq_exp_log p]
  rw [nu, Real.log_pow, Complex.finrank_real_complex]; congr 1; push_cast; ring
theorem smooth_mul_detTwist {j : GL (Fin n) 𝕜 →* H} {φ f : H → ℂ} {s : ℂ} (hφ : ∀ x g, φ (x * j g) = φ x * nuCpow s g)
    (hf : SmJ j f) : SmJ j fun x => φ x * f x := fun a => by
  obtain ⟨F, hF, e⟩ := hf a
  obtain ⟨G, hG, e'⟩ := smoothG_nuCpow (𝕜 := 𝕜) (n := n) s
  exact ⟨fun x => φ a * G x * F x, (contDiffOn_const.mul hG).mul hF, fun g => by
    have h1 : f (a * j g) = _ := e g
    show φ (a * j g) * f (a * j g) = φ a * G _ * F _
    rw [hφ, h1, e']⟩
theorem hasDerivAt_lieD {j : GL (Fin n) 𝕜 →* H} {f : H → ℂ} (hf : SmJ j f) (X : Matrix (Fin n) (Fin n) 𝕜) (x : H) :
    HasDerivAt (fun t : ℝ => f (x * j (matrixExpGL X t))) (lieDerivativeAlong j X f x) 0 := by
  have h : DifferentiableAt ℝ (fun t : ℝ => f (x * j (matrixExpGL X t))) 0 := by
    simpa only [one_mul] using (hasDerivAt_lD_of_smoothG (hf x) X 1).differentiableAt
  exact h.hasDerivAt
theorem tw_lie {j : GL (Fin n) 𝕜 →* H} {φ f : H → ℂ} {s : ℂ} (hφ : ∀ x g, φ (x * j g) = φ x * nuCpow s g)
    (hf : SmJ j f) (X : Matrix (Fin n) (Fin n) 𝕜) (w : ℂ)
    (hw : ∀ t : ℝ, nuCpow s (matrixExpGL X t) = Complex.exp (t * w)) (x : H) :
    lieDerivativeAlong j X (fun x => φ x * f x) x = φ x * (lieDerivativeAlong j X f x + w * f x) := by
  have e (t : ℝ) : φ (x * j (matrixExpGL X t)) * f (x * j (matrixExpGL X t)) =
      φ x * Complex.exp (t * w) * f (x * j (matrixExpGL X t)) := by rw [hφ, hw]
  show deriv (fun t : ℝ => φ (x * j (matrixExpGL X t)) * f (x * j (matrixExpGL X t))) 0 = _
  simp only [e]
  refine HasDerivAt.deriv ((((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).cexp).const_mul (φ x)).fun_mul
    (hasDerivAt_lieD hf X x)).congr_deriv ?_)
  simp [expG_zero]; ring
theorem normPow_exp_single (s : ℂ) (a b : Fin n) (t : ℝ) : nuCpow s (matrixExpGL (single a b (1 : 𝕜)) t) =
    Complex.exp (t * (if a = b then (Module.finrank ℝ 𝕜 : ℂ) * s else 0)) := by
  split_ifs with h
  · subst h; exact detNormPow_exp_single_one s a t
  · simpa using nuCpow_expG_single_of_ne s h 1 t
theorem nus_expG_I_smul_single (s : ℂ) (a b : Fin n) (t : ℝ) :
    nuCpow s (matrixExpGL (Complex.I • single a b (1 : ℂ)) t) = Complex.exp (t * 0) := by
  rw [smul_single, smul_eq_mul, mul_one]
  by_cases h : a = b
  · subst h; simpa using detNormPow_exp_single_I (𝕜 := ℂ) s a t
  · simpa using nuCpow_expG_single_of_ne s h Complex.I t
end TwistedTraceFormula.S.LeviCentralExponent
namespace TwistedTraceFormula.S
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LeviCentralExponent
theorem twR : RealTwistIdentity := fun n H _ j φ f σ a b hφ hf => by
  have hφ' : ∀ x g, φ (x * j g) = φ x * nuCpow σ g := fun x g => by rw [hφ, detPower_real]
  refine ⟨smooth_mul_detTwist hφ' hf, funext fun x => ?_⟩
  have h := tw_lie hφ' hf _ _ (normPow_exp_single σ a b) x
  simp only [eR, h, Module.finrank_self, Nat.cast_one, one_mul]
theorem twC : ComplexTwistIdentity := fun n H _ j φ f σ s a b hs hφ hf => by
  have hφ' : ∀ x g, φ (x * j g) = φ x * nuCpow σ g := fun x g => by rw [hφ, detPower_complex]
  refine ⟨smooth_mul_detTwist hφ' hf, funext fun x => ?_⟩
  have h1 := tw_lie hφ' hf _ _ (normPow_exp_single σ a b) x
  have h2 := tw_lie hφ' hf _ _ (nus_expG_I_smul_single σ a b) x
  simp only [eH, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h1, h2, Complex.finrank_real_complex]
  split_ifs <;> push_cast <;> ring
theorem twP : TwP := fun n σ => ⟨fun e u f hf => by
    have h := cdet_mul_mem_prin (contDiffOn_cn σ) hf
    have q : (fun g : GL (Fin n) ℝ => ((|g.val.det| : ℝ) : ℂ) ^ σ * f g) = ⇑(charCompDet (cn σ)) * f :=
      funext fun g => by simp [cdet_apply_eq_det, cn_apply₂]
    rw [q]
    exact mem_prin_congr₂ (fun a x hx => norm_cpow_mul_realCharacter _ _ _ hx) h,
  fun p f hf => by
    have h := cdet_mul_mem_prin (contDiffOn_cn (2 * σ)) hf
    have q : (fun g : GL (Fin n) ℂ => ((‖g.val.det‖ : ℝ) : ℂ) ^ (2 * σ) * f g) = ⇑(charCompDet (cn (2 * σ))) * f :=
      funext fun g => by simp [cdet_apply_eq_det, cn_apply₂]
    rw [q]
    exact mem_prin_congr₂ (fun a x hx => norm_cpow_mul_complexCharacter _ _ _ hx) h⟩
section bin
open MatrixPowerCommutators
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem LeviCentralExponent.pwL_eq_matrix_pow (E : ι → ι → Module.End ℂ V) (m : ℕ) (a b : ι) : pwL E m a b = ((Matrix.of E) ^ m) a b := by
  induction m generalizing a b with
  | zero => simp [pwL, one_apply]
  | succ m ih => simp only [pwL, pow_succ', mul_apply, of_apply, ih]
theorem binPw (E : ι → ι → Module.End ℂ V) (σ : ℂ) (t : ℕ) (a b : ι) :
    pwL (fun a b => E a b + if a = b then σ • (1 : Module.End ℂ V) else 0) t a b =
      ∑ j ∈ Finset.range (t + 1), ((t.choose j : ℂ) * σ ^ (t - j)) • pwL E j a b := by
  have e : (Matrix.of fun a b => E a b + if a = b then σ • (1 : Module.End ℂ V) else 0) =
      Matrix.of E + σ • (1 : Matrix ι ι (Module.End ℂ V)) := by
    ext1 x y
    by_cases h : x = y <;> simp [h, one_apply]
  have c : Commute (Matrix.of E) (σ • (1 : Matrix ι ι (Module.End ℂ V))) := (Commute.one_right _).smul_right σ
  rw [LeviCentralExponent.pwL_eq_matrix_pow, e, c.add_pow, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, one_pow, LeviCentralExponent.pwL_eq_matrix_pow, mul_smul_comm, mul_one, ← nsmul_eq_mul', Matrix.smul_apply,
    Matrix.smul_apply, mul_smul, Nat.cast_smul_eq_nsmul]
end bin
end TwistedTraceFormula.S
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.LeviLieAction
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
def pa (j : GL (Fin n) 𝕜 →* H) (a : H) (f : H → ℂ) : GL (Fin n) 𝕜 → ℂ := fun g => f (a * j g)
theorem pa_lieD (j : GL (Fin n) 𝕜 →* H) (a : H) (X : Matrix (Fin n) (Fin n) 𝕜) (f : H → ℂ) :
    pa j a (AutomorphicRepresentationsGL.lieDerivativeAlong j X f) = AutomorphicRepresentationsGL.Loc.lD X (pa j a f) := by
  funext g
  simp only [pa, AutomorphicRepresentationsGL.lieDerivativeAlong, MonoidHom.id_apply, map_mul, mul_assoc]
theorem lie_one (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (f : H → ℂ) (a : H) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X f a = AutomorphicRepresentationsGL.Loc.lD X (pa j a f) 1 := by
  rw [← pa_lieD]; simp [pa]
variable {j : GL (Fin n) 𝕜 →* H} {f f' : H → ℂ}
theorem smooth_lieDerivative₂ (hf : SmJ j f) (X : Matrix (Fin n) (Fin n) 𝕜) : SmJ j (AutomorphicRepresentationsGL.lieDerivativeAlong j X f) := fun a => by
  have := AutomorphicRepresentationsGL.Loc.smoothG_lieDerivative (hf a) X
  rwa [show (fun g : GL (Fin n) 𝕜 => AutomorphicRepresentationsGL.lieDerivativeAlong j X f (a * j g)) = AutomorphicRepresentationsGL.Loc.lD X (pa j a f) from pa_lieD j a X f]
theorem lie_add (hf : SmJ j f) (hf' : SmJ j f') (X : Matrix (Fin n) (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X (f + f') = AutomorphicRepresentationsGL.lieDerivativeAlong j X f + AutomorphicRepresentationsGL.lieDerivativeAlong j X f' := funext fun a => by
  rw [Pi.add_apply, lie_one, lie_one, lie_one]
  exact congrFun ((AutomorphicRepresentationsGL.Loc.lL X).map_add ⟨pa j a f, hf a⟩ ⟨pa j a f', hf' a⟩) 1
theorem lie_smul (c : ℂ) (hf : SmJ j f) (X : Matrix (Fin n) (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X (c • f) = c • AutomorphicRepresentationsGL.lieDerivativeAlong j X f := funext fun a => by
  rw [Pi.smul_apply, lie_one, lie_one]
  exact congrFun ((AutomorphicRepresentationsGL.Loc.lL X).map_smul c ⟨pa j a f, hf a⟩) 1
theorem lie_addX (hf : SmJ j f) (X Y : Matrix (Fin n) (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j (X + Y) f = AutomorphicRepresentationsGL.lieDerivativeAlong j X f + AutomorphicRepresentationsGL.lieDerivativeAlong j Y f := funext fun a => by
  rw [Pi.add_apply, lie_one, lie_one, lie_one]
  exact congrFun ((AutomorphicRepresentationsGL.Loc.lX (hf a)).map_add X Y) 1
theorem lieDerivative_real_smul_left (r : ℝ) (hf : SmJ j f) (X : Matrix (Fin n) (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j ((r : 𝕜) • X) f = (r : ℂ) • AutomorphicRepresentationsGL.lieDerivativeAlong j X f := funext fun a => by
  rw [Pi.smul_apply, lie_one, lie_one]
  have e : (r : 𝕜) • X = r • X := by ext; simp [RCLike.real_smul_eq_coe_mul]
  rw [e]
  have := congrFun ((AutomorphicRepresentationsGL.Loc.lX (hf a)).map_smul r X) 1
  refine this.trans ?_
  change r • AutomorphicRepresentationsGL.Loc.lD X (pa j a f) 1 = _
  rw [Complex.real_smul]; rfl
theorem lieDerivative_bracket (hf : SmJ j f) (X Y : Matrix (Fin n) (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X (AutomorphicRepresentationsGL.lieDerivativeAlong j Y f) - AutomorphicRepresentationsGL.lieDerivativeAlong j Y (AutomorphicRepresentationsGL.lieDerivativeAlong j X f) = AutomorphicRepresentationsGL.lieDerivativeAlong j (X * Y - Y * X) f := funext fun a => by
  have h := congrFun (AutomorphicRepresentationsGL.ArchimedeanBaseChange.lieDerivative_lieDerivative_bracket (hf a) Y X) 1
  rw [Pi.sub_apply, lie_one, lie_one, lie_one j (X * Y - Y * X), pa_lieD, pa_lieD]
  change AutomorphicRepresentationsGL.Loc.lD X (AutomorphicRepresentationsGL.Loc.lD Y (pa j a f)) 1 = _ + AutomorphicRepresentationsGL.Loc.lD Y (AutomorphicRepresentationsGL.Loc.lD X (pa j a f)) 1 at h
  exact sub_eq_of_eq_add h
def SmoothAlongSubmodule (j : GL (Fin n) 𝕜 →* H) : Submodule ℂ (H → ℂ) where
  carrier := {f | SmJ j f}
  add_mem' := fun ha hb a => AutomorphicRepresentationsGL.Loc.smoothG_add₂ (ha a) (hb a)
  zero_mem' := fun a => AutomorphicRepresentationsGL.Loc.smoothG_const 0
  smul_mem' := fun c f h a => AutomorphicRepresentationsGL.Loc.smoothG_smul c (h a)
def dO (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) : Module.End ℂ (SmoothAlongSubmodule j) where
  toFun f := ⟨AutomorphicRepresentationsGL.lieDerivativeAlong j X f.1, smooth_lieDerivative₂ f.2 X⟩
  map_add' a b := Subtype.ext (lie_add a.2 b.2 X)
  map_smul' c a := Subtype.ext (lie_smul c a.2 X)
theorem dO_map_add (X Y : Matrix (Fin n) (Fin n) 𝕜) : dO j (X + Y) = dO j X + dO j Y :=
  LinearMap.ext fun v => Subtype.ext (lie_addX v.2 X Y)
theorem dO_map_real_smul (r : ℝ) (X : Matrix (Fin n) (Fin n) 𝕜) : dO j ((r : 𝕜) • X) = (r : ℂ) • dO j X :=
  LinearMap.ext fun v => Subtype.ext (lieDerivative_real_smul_left r v.2 X)
def rO (j : GL (Fin n) 𝕜 →* H) (k : GL (Fin n) 𝕜) : Module.End ℂ (SmoothAlongSubmodule j) where
  toFun f := ⟨fun x => f.1 (x * j k), fun a => by
    have e : (fun g : GL (Fin n) 𝕜 => f.1 (a * j g * j k)) = SymplecticTransfer.rt k fun g => f.1 (a * j g) := funext fun g => by
      simp only [SymplecticTransfer.rt, map_mul, mul_assoc]
    change AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) 𝕜 => f.1 (a * j g * j k)
    rw [e]; exact AutomorphicRepresentationsGL.Loc.smoothG_rightTranslate (f.2 a) k⟩
  map_add' a b := rfl
  map_smul' c a := rfl
theorem dO_rO_eq_rO_dO_conj (k : GL (Fin n) 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) (v : SmoothAlongSubmodule j) :
    dO j X (rO j k v) = rO j k (dO j ((k⁻¹).val * X * k.val) v) := Subtype.ext <| funext fun x => by
  change AutomorphicRepresentationsGL.lieDerivativeAlong j X (fun x => v.1 (x * j k)) x = AutomorphicRepresentationsGL.lieDerivativeAlong j ((k⁻¹).val * X * k.val) v.1 (x * j k)
  have e : ∀ t, AutomorphicRepresentationsGL.matrixExpGL ((k⁻¹).val * X * k.val) t = k⁻¹ * AutomorphicRepresentationsGL.matrixExpGL X t * k := fun t => by
    simpa using AutomorphicRepresentationsGL.Loc.expG_conj X k⁻¹ t
  change deriv (fun t : ℝ => v.1 (x * j (AutomorphicRepresentationsGL.matrixExpGL X t) * j k)) 0 =
    deriv (fun t : ℝ => v.1 (x * j k * j (AutomorphicRepresentationsGL.matrixExpGL ((k⁻¹).val * X * k.val) t))) 0
  congr 1; funext t
  rw [e, map_mul, map_mul, map_inv]
  simp only [mul_assoc, mul_inv_cancel_left]
theorem coe_matrix_pow_apply {V : Submodule ℂ (H → ℂ)} (E : Fin n → Fin n → (H → ℂ) → (H → ℂ))
    (A : Matrix (Fin n) (Fin n) (Module.End ℂ V)) (hA : ∀ a b (v : V), (A a b v).1 = E a b v.1) (m : ℕ) (a b : Fin n)
    (v : V) : ((A ^ m) a b v).1 = pw E m a b v.1 := by
  induction m generalizing a b v with
  | zero => by_cases e : a = b <;> simp [pw, one_apply, e]
  | succ m ih =>
    simp only [pow_succ', mul_apply, LinearMap.sum_apply, Module.End.mul_apply, pw, Submodule.coe_sum, hA, ih]
theorem coe_trace_matrix_pow_apply {V : Submodule ℂ (H → ℂ)} (E : Fin n → Fin n → (H → ℂ) → (H → ℂ))
    (A : Matrix (Fin n) (Fin n) (Module.End ℂ V)) (hA : ∀ a b (v : V), (A a b v).1 = E a b v.1) (m : ℕ) (v : V) :
    ((A ^ m).trace v).1 = gelfandInvariantTrace E m v.1 := by
  simp only [Matrix.trace, Matrix.diag, LinearMap.sum_apply, Submodule.coe_sum, coe_matrix_pow_apply E A hA, gelfandInvariantTrace]
theorem conj_single (k k' : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) :
    k' * single a b 1 * k = ∑ c, ∑ d, (k' c a * k b d) • single c d (1 : 𝕜) := by
  ext x y
  have r : (∑ c, ∑ d, (k' c a * k b d) • single c d (1 : 𝕜)) x y = k' x a * k b y := by
    simp [Matrix.sum_apply, Matrix.smul_apply, single_apply, ite_and]
  rw [r]; simp [Matrix.mul_assoc, mul_apply, single_apply, ite_and]
theorem trace_pow_comm_of_conj_intertwining {V : Type} [AddCommGroup V] [Module ℂ V] (h : Matrix (Fin n) (Fin n) 𝕜 →+ Module.End ℂ V) (τ : 𝕜 →+* ℂ)
    (hs : ∀ (c : 𝕜) X, h (c • X) = τ c • h X) (T : Module.End ℂ V) (k : GL (Fin n) 𝕜)
    (hT : ∀ X v, h X (T v) = T (h ((k⁻¹).val * X * k.val) v)) (m : ℕ) (v : V) :
    T (((Matrix.of fun a b => h (single a b 1)) ^ m).trace v) = ((Matrix.of fun a b => h (single a b 1)) ^ m).trace (T v) := by
  set E : Matrix (Fin n) (Fin n) (Module.End ℂ V) := Matrix.of fun a b => h (single a b 1) with hE
  let P : Matrix (Fin n) (Fin n) ℂ := ((k⁻¹).val.map τ)ᵀ
  let Q : Matrix (Fin n) (Fin n) ℂ := (k.val.map τ)ᵀ
  have hQP : Q * P = 1 := by
    simp only [P, Q]
    rw [← transpose_mul, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero τ) (map_one τ), transpose_one]
  have key := AutomorphicRepresentationsGL.ArchimedeanBaseChange.map_trace_pow_of_intertwining (A := (algebraMap ℂ _).mapMatrix P * E * (algebraMap ℂ _).mapMatrix Q) (B := E) T ?_ m v
  · rwa [AutomorphicRepresentationsGL.ArchimedeanBaseChange.tr_conj E P Q hQP] at key
  · intro a b w
    have e : ((algebraMap ℂ (Module.End ℂ V)).mapMatrix P * E * (algebraMap ℂ (Module.End ℂ V)).mapMatrix Q) a b =
        h ((k⁻¹).val * single a b 1 * k.val) := by
      rw [conj_single, map_sum]
      simp only [map_sum, hs, map_mul]
      simp only [mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Finset.sum_mul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, P, Q, transpose_apply, hE, of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul, mul_comm]
    rw [e, ← hT]; rfl
theorem gelfandTrace_mul_right {j : GL (Fin n) 𝕜 →* H} (k : GL (Fin n) 𝕜) (E : Fin n → Fin n → (H → ℂ) → (H → ℂ))
    (h : Matrix (Fin n) (Fin n) 𝕜 →+ Module.End ℂ (SmoothAlongSubmodule j)) (τ : 𝕜 →+* ℂ) (hs : ∀ (c : 𝕜) X, h (c • X) = τ c • h X)
    (hA : ∀ a b (v : SmoothAlongSubmodule j), (h (single a b 1) v).1 = E a b v.1)
    (hT : ∀ X v, h X (rO j k v) = rO j k (h ((k⁻¹).val * X * k.val) v)) (m : ℕ) {f : H → ℂ} (hf : SmJ j f) :
    gelfandInvariantTrace E m (fun x => f (x * j k)) = fun x => gelfandInvariantTrace E m f (x * j k) := by
  have hA' : ∀ a b (v : SmoothAlongSubmodule j), ((Matrix.of fun a b => h (single a b 1)) a b v).1 = E a b v.1 := hA
  have t := trace_pow_comm_of_conj_intertwining h τ hs (rO j k) k hT m ⟨f, hf⟩
  calc gelfandInvariantTrace E m (fun x => f (x * j k))
      = (((Matrix.of fun a b => h (single a b 1)) ^ m).trace (rO j k ⟨f, hf⟩)).1 := (coe_trace_matrix_pow_apply E _ hA' m (rO j k ⟨f, hf⟩)).symm
    _ = (rO j k (((Matrix.of fun a b => h (single a b 1)) ^ m).trace ⟨f, hf⟩)).1 := by rw [t]
    _ = fun x => (((Matrix.of fun a b => h (single a b 1)) ^ m).trace ⟨f, hf⟩).1 (x * j k) := rfl
    _ = _ := by rw [coe_trace_matrix_pow_apply E _ hA' m]
section cx
open Complex (I)
variable {j : GL (Fin n) ℂ →* H} {s : ℂ}
theorem derivOperator_real_smul (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : dO j ((r : ℂ) • X) = (r : ℂ) • dO j X := dO_map_real_smul (𝕜 := ℂ) r X
def hF (s : ℂ) (j : GL (Fin n) ℂ →* H) (X : Matrix (Fin n) (Fin n) ℂ) : Module.End ℂ (SmoothAlongSubmodule j) :=
  (1 / 2 : ℂ) • (dO j X + s • dO j (I • X))
theorem hF_add (X Y : Matrix (Fin n) (Fin n) ℂ) : hF s j (X + Y) = hF s j X + hF s j Y := by
  simp only [hF, smul_add, dO_map_add]; module
theorem hF_r (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : hF s j ((r : ℂ) • X) = (r : ℂ) • hF s j X := by
  have c : I • (r : ℂ) • X = (r : ℂ) • I • X := smul_comm _ _ _
  simp only [hF, c, derivOperator_real_smul]; module
theorem hF_I (hs : s * s = -1) (X : Matrix (Fin n) (Fin n) ℂ) : hF s j (I • X) = (-s) • hF s j X := by
  have c : I • I • X = ((-1 : ℝ) : ℂ) • X := by
    rw [smul_smul, Complex.I_mul_I]; simp
  simp only [hF, c, derivOperator_real_smul]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * hs
theorem hF_smul (τ : ℂ →+* ℂ) (h1 : ∀ r : ℝ, τ r = r) (h2 : τ I = -s) (hs : s * s = -1) (c : ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : hF s j (c • X) = τ c • hF s j X := by
  have e : c • X = (c.re : ℂ) • X + (c.im : ℂ) • I • X := by
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  have tc : τ c = c.re + c.im * (-s) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [map_add, map_mul, h1, h1, h2]
  rw [e, hF_add, hF_r, hF_r, hF_I hs, tc]
  module
theorem hF_right_translate (k : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (v : SmoothAlongSubmodule j) :
    hF s j X (rO j k v) = rO j k (hF s j ((k⁻¹).val * X * k.val) v) := by
  have e : (k⁻¹).val * (I • X) * k.val = I • ((k⁻¹).val * X * k.val) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp only [hF, LinearMap.smul_apply, LinearMap.add_apply, dO_rO_eq_rO_dO_conj, e, map_smul, map_add]
end cx
end TwistedTraceFormula.S.LeviLieAction
namespace TwistedTraceFormula.S
theorem lieG : LieG := fun 𝕜 _ n H _ j f f' X Y r c hf hf' =>
  ⟨LeviLieAction.smooth_lieDerivative₂ hf X, LeviLieAction.lie_add hf hf' X, LeviLieAction.lie_smul c hf X, LeviLieAction.lie_addX hf X Y,
    LeviLieAction.lieDerivative_real_smul_left r hf X, LeviLieAction.lieDerivative_bracket hf X Y⟩
theorem gtrRt : GelfandTraceRightTranslate := fun n H _ m f =>
  ⟨fun j k hf => LeviLieAction.gelfandTrace_mul_right k (eR j) (AddMonoidHom.mk' (LeviLieAction.dO j) LeviLieAction.dO_map_add) Complex.ofRealHom
      (fun c X => LeviLieAction.dO_map_real_smul c X) (fun a b v => rfl) (LeviLieAction.dO_rO_eq_rO_dO_conj k) m hf,
    fun s j k hs hf => by
      have h2 : s * s = -1 := by rcases hs with rfl | rfl <;> simp
      have gen : ∀ τ : ℂ →+* ℂ, (∀ r : ℝ, τ r = r) → τ Complex.I = -s →
          gelfandInvariantTrace (eH s j) m (fun x => f (x * j k)) = fun x => gelfandInvariantTrace (eH s j) m f (x * j k) := fun τ t1 t2 =>
        LeviLieAction.gelfandTrace_mul_right k (eH s j) (AddMonoidHom.mk' (LeviLieAction.hF s j) LeviLieAction.hF_add) τ (LeviLieAction.hF_smul τ t1 t2 h2)
          (fun a b v => rfl) (LeviLieAction.hF_right_translate k) m hf
      rcases hs with rfl | rfl
      · exact gen (starRingEnd ℂ) (fun r => Complex.conj_ofReal r) (by simp)
      · exact gen (RingHom.id ℂ) (fun r => rfl) (by simp)⟩
end TwistedTraceFormula.S
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.SmoothLieOperators
open Complex (I)
open LeviLieAction
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
theorem smoothAlong_zero (j : GL (Fin n) 𝕜 →* H) : SmJ j (0 : H → ℂ) := fun a =>
  ⟨fun _ => 0, contDiffOn_const, fun g => rfl⟩
theorem smoothAlong_add {j : GL (Fin n) 𝕜 →* H} {f g : H → ℂ} (hf : SmJ j f) (hg : SmJ j g) : SmJ j (f + g) := fun a => by
  obtain ⟨F, hF, eF⟩ := hf a
  obtain ⟨G, hG, eG⟩ := hg a
  exact ⟨fun x => F x + G x, hF.add hG, fun x => congrArg₂ (· + ·) (eF x) (eG x)⟩
theorem smoothAlong_smul {j : GL (Fin n) 𝕜 →* H} {f : H → ℂ} (c : ℂ) (hf : SmJ j f) : SmJ j (c • f) := fun a => by
  obtain ⟨F, hF, eF⟩ := hf a
  exact ⟨fun x => c * F x, contDiffOn_const.mul hF, fun x => congrArg (c * ·) (eF x)⟩
variable {j : GL (Fin n) 𝕜 →* H} {f f' : H → ℂ}
theorem lie_zeroX (hf : SmJ j f) : AutomorphicRepresentationsGL.lieDerivativeAlong j (0 : Matrix (Fin n) (Fin n) 𝕜) f = 0 := by
  have := lieDerivative_real_smul_left 0 hf (0 : Matrix (Fin n) (Fin n) 𝕜)
  simpa using this
theorem lieDerivative_neg_left (hf : SmJ j f) (X : Matrix (Fin n) (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j (-X) f = -AutomorphicRepresentationsGL.lieDerivativeAlong j X f := by
  have := lieDerivative_real_smul_left (-1) hf X
  simpa using this
theorem lieDerivative_sub_left (hf : SmJ j f) (X Y : Matrix (Fin n) (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j (X - Y) f = AutomorphicRepresentationsGL.lieDerivativeAlong j X f - AutomorphicRepresentationsGL.lieDerivativeAlong j Y f := by
  rw [sub_eq_add_neg, lie_addX hf, lieDerivative_neg_left hf, sub_eq_add_neg]
theorem single_commutator_single (a b c d : Fin n) :
    (single a b (1 : 𝕜)) * single c d 1 - single c d 1 * single a b 1 =
      (if b = c then single a d 1 else 0) - (if d = a then single c b 1 else 0) := by
  by_cases h : b = c <;> by_cases h' : d = a
  · subst h h'; simp
  · subst h; simp [single_mul_single_of_ne _ _ _ _ h', h']
  · subst h'; simp [single_mul_single_of_ne _ _ _ _ h, h]
  · simp [single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h', h, h']
theorem lie_ite (hf : SmJ j f) (p : Prop) [Decidable p] (X : Matrix (Fin n) (Fin n) 𝕜) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j (if p then X else 0) f = if p then AutomorphicRepresentationsGL.lieDerivativeAlong j X f else 0 := by
  split_ifs
  · rfl
  · exact lie_zeroX hf
def hm (s : ℂ) (j : GL (Fin n) ℂ →* H) (X : Matrix (Fin n) (Fin n) ℂ) (f : H → ℂ) : H → ℂ :=
  (1 / 2 : ℂ) • (AutomorphicRepresentationsGL.lieDerivativeAlong j X f + s • AutomorphicRepresentationsGL.lieDerivativeAlong j (I • X) f)
variable {s : ℂ} {i : GL (Fin n) ℂ →* H}
theorem smJ_hm (hf : SmJ i f) (X : Matrix (Fin n) (Fin n) ℂ) : SmJ i (hm s i X f) :=
  smoothAlong_smul _ (smoothAlong_add (smooth_lieDerivative₂ hf X) (smoothAlong_smul _ (smooth_lieDerivative₂ hf _)))
theorem hm_add_right (hf : SmJ i f) (hf' : SmJ i f') (X : Matrix (Fin n) (Fin n) ℂ) :
    hm s i X (f + f') = hm s i X f + hm s i X f' := by
  simp only [hm, lie_add hf hf', smul_add]
  abel
theorem hm_smul_right (c : ℂ) (hf : SmJ i f) (X : Matrix (Fin n) (Fin n) ℂ) :
    hm s i X (c • f) = c • hm s i X f := by
  simp only [hm, lie_smul c hf]
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring
theorem hm_sub_left (hf : SmJ i f) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    hm s i (X - Y) f = hm s i X f - hm s i Y f := by
  simp only [hm, smul_sub, lieDerivative_sub_left hf]
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring
theorem hm_zero_left (hf : SmJ i f) : hm s i (0 : Matrix (Fin n) (Fin n) ℂ) f = 0 := by
  simp [hm, lie_zeroX hf]
theorem hm_apply_ite (hf : SmJ i f) (p : Prop) [Decidable p] (X : Matrix (Fin n) (Fin n) ℂ) :
    hm s i (if p then X else 0) f = if p then hm s i X f else 0 := by
  split_ifs
  · rfl
  · exact hm_zero_left hf
theorem hm_commutator (hs : s ^ 2 = -1) (hf : SmJ i f) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    hm s i X (hm s i Y f) - hm s i Y (hm s i X f) = hm s i (X * Y - Y * X) f := by
  have e2 : X * (I • Y) - (I • Y) * X = I • (X * Y - Y * X) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  have e3 : (I • X) * Y - Y * (I • X) = I • (X * Y - Y * X) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  have e4 : (I • X) * (I • Y) - (I • Y) * (I • X) = -(X * Y - Y * X) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    abel
  have h1 := lieDerivative_bracket hf X Y
  have h2 := lieDerivative_bracket hf X (I • Y)
  have h3 := lieDerivative_bracket hf (I • X) Y
  have h4 := lieDerivative_bracket hf (I • X) (I • Y)
  rw [e2] at h2
  rw [e3] at h3
  rw [e4, lieDerivative_neg_left hf] at h4
  have sX := smooth_lieDerivative₂ hf X
  have sY := smooth_lieDerivative₂ hf Y
  have sIX := smooth_lieDerivative₂ hf (I • X)
  have sIY := smooth_lieDerivative₂ hf (I • Y)
  simp only [hm, lie_smul _ (smoothAlong_add sY (smoothAlong_smul s sIY)), lie_smul _ (smoothAlong_add sX (smoothAlong_smul s sIX)),
    lie_add sY (smoothAlong_smul s sIY), lie_add sX (smoothAlong_smul s sIX), lie_smul s sIY, lie_smul s sIX]
  funext x
  have g1 := congrFun h1 x
  have g2 := congrFun h2 x
  have g3 := congrFun h3 x
  have g4 := congrFun h4 x
  simp only [Pi.sub_apply, Pi.neg_apply] at g1 g2 g3 g4
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (1 / 4 : ℂ) * g1 + (s / 4) * g2 + (s / 4) * g3 + (s ^ 2 / 4) * g4 -
    (1 / 4 : ℂ) * AutomorphicRepresentationsGL.lieDerivativeAlong i (X * Y - Y * X) f x * hs
theorem lieOperators_real (j : GL (Fin n) ℝ →* H) : IsGeneralLinearLieAction (eR j) (SmJ j) where
  zero := smoothAlong_zero j
  add _ _ hf hg := smoothAlong_add hf hg
  smul c _ hf := smoothAlong_smul c hf
  cl a b _ hf := smooth_lieDerivative₂ hf _
  op_add₂ a b _ _ hf hg := lie_add hf hg _
  lsmul a b c _ hf := lie_smul c hf _
  comm a b c d f hf := by
    simp only [eR]
    rw [lieDerivative_bracket hf, single_commutator_single, lieDerivative_sub_left hf, lie_ite hf, lie_ite hf]
theorem lieOperators_complex (hs : s ^ 2 = -1) (i : GL (Fin n) ℂ →* H) : IsGeneralLinearLieAction (eH s i) (SmJ i) where
  zero := smoothAlong_zero i
  add _ _ hf hg := smoothAlong_add hf hg
  smul c _ hf := smoothAlong_smul c hf
  cl a b _ hf := smJ_hm hf _
  op_add₂ a b _ _ hf hg := hm_add_right hf hg _
  lsmul a b c _ hf := hm_smul_right c hf _
  comm a b c d f hf := by
    change hm s i _ (hm s i _ f) - hm s i _ (hm s i _ f) = (if b = c then hm s i _ f else 0) -
      (if d = a then hm s i _ f else 0)
    rw [hm_commutator hs hf, single_commutator_single, hm_sub_left hf, hm_apply_ite hf, hm_apply_ite hf]
end TwistedTraceFormula.S.SmoothLieOperators
namespace TwistedTraceFormula.S
open Complex (I)
theorem opsRC : RealComplexGeneralLinearLieAction := fun n H _ => ⟨SmoothLieOperators.lieOperators_real, fun s j hs => SmoothLieOperators.lieOperators_complex (by
  rcases hs with rfl | rfl <;> simp) j⟩
end TwistedTraceFormula.S
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CharacterLieDerivative
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem parabolicEquivariant_lieDerivative {χ : Fin n → 𝕜 → ℂ} {f : GL (Fin n) 𝕜 → ℂ} (h : PEq χ f) (X : Matrix (Fin n) (Fin n) 𝕜) :
    PEq χ (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f) := by
  intro b g hb
  unfold AutomorphicRepresentationsGL.lieDerivativeAlong
  have e : (fun t : ℝ => f (b * g * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL X t))) = fun t : ℝ =>
      (∏ a, χ a (b.val a a) * (‖b.val a a‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * AutomorphicRepresentationsGL.rhoB n a)) *
        f (g * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL X t)) := by
    funext t; rw [mul_assoc, h b _ hb]
  rw [e, deriv_const_mul_field]
theorem pEq_eH_id {χ : Fin n → ℂ → ℂ} {f : GL (Fin n) ℂ → ℂ} (h : PEq χ f) (s : ℂ) (a b : Fin n) :
    PEq χ (eH s (MonoidHom.id _) a b f) := by
  intro c g hc
  simp only [eH, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [parabolicEquivariant_lieDerivative h _ c g hc, parabolicEquivariant_lieDerivative h _ c g hc]; ring
theorem lie_up {χ : Fin n → 𝕜 → ℂ} {f : GL (Fin n) 𝕜 → ℂ} (h1 : ∀ i, χ i 1 = 1) (h : PEq χ f) {a b : Fin n}
    (hab : a < b) (z : 𝕜) : AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (single a b z) f 1 = 0 := by
  have hne : a ≠ b := hab.ne
  have key : ∀ t : ℝ, f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL (single a b z) t)) = f 1 := by
    intro t
    have e := AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s a b z t
    rw [if_neg hne] at e
    have hb : (AutomorphicRepresentationsGL.matrixExpGL (single a b z) t).val.BlockTriangular id := by
      intro i j hij
      have hij' : j < i := hij
      rw [e, Matrix.add_apply, one_apply_ne hij'.ne', single_apply, if_neg, add_zero]
      rintro ⟨rfl, rfl⟩
      exact absurd hij' (not_lt.2 hab.le)
    have hd : ∀ i, (AutomorphicRepresentationsGL.matrixExpGL (single a b z) t).val i i = 1 := by
      intro i
      rw [e, Matrix.add_apply, one_apply_eq, single_apply, if_neg, add_zero]
      rintro ⟨rfl, h2⟩
      exact hne h2.symm
    have := h (AutomorphicRepresentationsGL.matrixExpGL _ t) 1 hb
    rw [mul_one] at this
    rw [one_mul, MonoidHom.id_apply, this, Finset.prod_eq_one, one_mul]
    intro i _
    rw [hd, h1]; simp
  unfold AutomorphicRepresentationsGL.lieDerivativeAlong
  rw [funext key]; simp
theorem exp_diag {χ : Fin n → 𝕜 → ℂ} {f : GL (Fin n) 𝕜 → ℂ} (h1 : ∀ i, χ i 1 = 1) (h : PEq χ f) (a : Fin n)
    (z : 𝕜) (t : ℝ) : f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL (single a a z) t)) =
      χ a (NormedSpace.exp ((t : 𝕜) * z)) * (‖NormedSpace.exp ((t : 𝕜) * z)‖ : ℂ) ^
        ((Module.finrank ℝ 𝕜 : ℂ) * AutomorphicRepresentationsGL.rhoB n a) * f 1 := by
  have e := AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s a a z t
  rw [if_pos rfl] at e
  have hb : (AutomorphicRepresentationsGL.matrixExpGL (single a a z) t).val.BlockTriangular id := by
    intro i j hij
    have hij' : j < i := hij
    rw [e, Matrix.add_apply, one_apply_ne hij'.ne', single_apply, if_neg, add_zero]
    rintro ⟨rfl, h2⟩
    exact hij'.ne h2.symm
  have hd : ∀ i, i ≠ a → (AutomorphicRepresentationsGL.matrixExpGL (single a a z) t).val i i = 1 := by
    intro i hi
    rw [e, Matrix.add_apply, one_apply_eq, single_apply, if_neg, add_zero]
    rintro ⟨rfl, -⟩
    exact hi rfl
  have ha : (AutomorphicRepresentationsGL.matrixExpGL (single a a z) t).val a a = NormedSpace.exp ((t : 𝕜) * z) := by
    rw [e, Matrix.add_apply, one_apply_eq, single_apply, if_pos ⟨rfl, rfl⟩]; ring
  have := h (AutomorphicRepresentationsGL.matrixExpGL _ t) 1 hb
  rw [mul_one] at this
  rw [one_mul, MonoidHom.id_apply, this, Finset.prod_eq_single a, ha]
  · intro i _ hi
    rw [hd i hi, h1]; simp
  · simp
theorem deriv_exp_mul_at_zero (c w : ℂ) : deriv (fun t : ℝ => Complex.exp ((t : ℂ) * c) * w) 0 = c * w := by
  have h : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).cexp
    simpa using this
  exact (h.mul_const w).deriv
theorem rp (t : ℝ) (u : ℂ) : ((Real.exp t : ℝ) : ℂ) ^ u = Complex.exp ((t : ℂ) * u) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_ne_zero t)), ← Complex.ofReal_log (Real.exp_pos t).le,
    Real.log_exp]
theorem realCharacter_exp₂ (e : ℕ) (u : ℂ) (t : ℝ) : AutomorphicRepresentationsGL.chR e u (Real.exp t) = Complex.exp ((t : ℂ) * u) := by
  simp only [AutomorphicRepresentationsGL.chR, sign_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos t), rp]
  simp
theorem complexCharacter_exp₂ (k : ℤ) (u : ℂ) (t : ℝ) : AutomorphicRepresentationsGL.chC k u ((Real.exp t : ℝ) : ℂ) = Complex.exp ((t : ℂ) * (2 * u)) := by
  have hn : ‖((Real.exp t : ℝ) : ℂ)‖ = Real.exp t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
  have h0 : ((Real.exp t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_ne_zero t)
  simp only [AutomorphicRepresentationsGL.chC, hn, div_self h0, _root_.one_zpow, one_mul, rp]
theorem complexCharacter_exp_mul_I (k : ℤ) (u : ℂ) (t : ℝ) : AutomorphicRepresentationsGL.chC k u (Complex.exp ((t : ℂ) * Complex.I)) =
    Complex.exp ((t : ℂ) * (k * Complex.I)) := by
  simp only [AutomorphicRepresentationsGL.chC, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
  rw [← Complex.exp_int_mul]; congr 1; ring
end TwistedTraceFormula.S.CharacterLieDerivative
namespace TwistedTraceFormula.S
open Complex (I)
open CharacterLieDerivative
theorem principalSeriesRealAction_holds : PrincipalSeriesRealAction := by
  intro n e u f a b hs hP
  have h1 : ∀ i, AutomorphicRepresentationsGL.chR (e i) (u i) 1 = 1 := fun i => by simp [AutomorphicRepresentationsGL.chR]
  refine ⟨parabolicEquivariant_lieDerivative hP _, fun hab => lie_up h1 hP hab 1, ?_⟩
  have key : (fun t : ℝ => f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL (single a a (1 : ℝ)) t))) = fun t : ℝ =>
      Complex.exp ((t : ℂ) * (u a + AutomorphicRepresentationsGL.rhoB n a)) * f 1 := by
    funext t
    rw [exp_diag h1 hP a 1 t]
    have ex : NormedSpace.exp (((t : ℝ) : ℝ) * 1) = Real.exp t := by
      rw [mul_one, Real.exp_eq_exp_ℝ]
    have ex' : NormedSpace.exp (RCLike.ofReal t * (1 : ℝ)) = Real.exp t := ex
    rw [ex', realCharacter_exp₂, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), rp, Module.finrank_self]
    rw [mul_add, Complex.exp_add]; simp
  show deriv (fun t : ℝ => f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL (single a a (1 : ℝ)) t))) 0 = _
  rw [key, deriv_exp_mul_at_zero]
theorem principalSeriesComplexAction_holds : PrincipalSeriesComplexAction := by
  intro n p s f a b hsI hs hP
  have h1 : ∀ i, AutomorphicRepresentationsGL.chC (p i).1 (p i).2 1 = 1 := fun i => by simp [AutomorphicRepresentationsGL.chC]
  refine ⟨pEq_eH_id hP s a b, fun hab => ?_, ?_⟩
  · have e2 : Complex.I • (single a b (1 : ℂ)) = single a b Complex.I := by simp [smul_single]
    simp only [eH, e2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [lie_up h1 hP hab 1, lie_up h1 hP hab I]; simp
  · have e2 : Complex.I • (single a a (1 : ℂ)) = single a a Complex.I := by simp [smul_single]
    have k1 : (fun t : ℝ => f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL (single a a (1 : ℂ)) t))) = fun t : ℝ =>
        Complex.exp ((t : ℂ) * (2 * ((p a).2 + AutomorphicRepresentationsGL.rhoB n a))) * f 1 := by
      funext t
      rw [exp_diag h1 hP a 1 t]
      have ex : NormedSpace.exp ((RCLike.ofReal t : ℂ) * (1 : ℂ)) = ((Real.exp t : ℝ) : ℂ) := by
        rw [mul_one, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]; rfl
      have hn : ‖((Real.exp t : ℝ) : ℂ)‖ = Real.exp t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      rw [ex, complexCharacter_exp₂, hn, rp, Complex.finrank_real_complex, mul_add 2, mul_add, Complex.exp_add]
      simp
    have k2 : (fun t : ℝ => f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL (single a a I) t))) = fun t : ℝ =>
        Complex.exp ((t : ℂ) * (((p a).1 : ℂ) * I)) * f 1 := by
      funext t
      rw [exp_diag h1 hP a I t]
      have ex : NormedSpace.exp ((RCLike.ofReal t : ℂ) * I) = Complex.exp ((t : ℂ) * I) := by
        rw [Complex.exp_eq_exp_ℂ]; rfl
      rw [ex, complexCharacter_exp_mul_I, Complex.norm_exp_ofReal_mul_I]
      simp
    have d1 : AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (single a a (1 : ℂ)) f 1 = 2 * ((p a).2 + AutomorphicRepresentationsGL.rhoB n a) * f 1 := by
      show deriv (fun t : ℝ => f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL (single a a (1 : ℂ)) t))) 0 = _
      rw [k1, deriv_exp_mul_at_zero]
    have d2 : AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (single a a I) f 1 = ((p a).1 : ℂ) * I * f 1 := by
      show deriv (fun t : ℝ => f (1 * (MonoidHom.id _) (AutomorphicRepresentationsGL.matrixExpGL (single a a I) t))) 0 = _
      rw [k2, deriv_exp_mul_at_zero]
    simp only [eH, e2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [d1, d2]
    rcases hsI with rfl | rfl
    · have hne : (I : ℂ) ≠ -I := by
        intro h; have := congrArg Complex.im h; norm_num at this
      rw [if_neg hne]
      have : I * (((p a).1 : ℂ) * I * f 1) = - (((p a).1 : ℂ) * f 1) := by
        linear_combination (((p a).1 : ℂ) * f 1) * Complex.I_mul_I
      rw [this]; ring
    · rw [if_pos rfl]
      have : -I * (((p a).1 : ℂ) * I * f 1) = ((p a).1 : ℂ) * f 1 := by
        linear_combination (-((p a).1 : ℂ) * f 1) * Complex.I_mul_I
      rw [this]; ring
end TwistedTraceFormula.S
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ConstantTermDegree
open Complex (I)
open MatrixPowerCommutators
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev SquareMatrix₈ (𝕜 : Type) (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜
def eG (α s : ℂ) (ι : 𝕜) (j : GL (Fin n) 𝕜 →* H) (a b : Fin n) (f : H → ℂ) : H → ℂ :=
  α • (AutomorphicRepresentationsGL.lieDerivativeAlong j (single a b 1) f + s • AutomorphicRepresentationsGL.lieDerivativeAlong j (ι • single a b 1) f)
theorem eR_eq_eG (j : GL (Fin n) ℝ →* H) : eR j = eG 1 0 0 j := by
  funext a b f; simp [eR, eG]
theorem eH_eq_eG (s : ℂ) (j : GL (Fin n) ℂ →* H) : eH s j = eG (1 / 2) s I j := rfl
def hG (α s : ℂ) (ι : 𝕜) (d : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V) : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V :=
  AddMonoidHom.mk' (fun X => α • (d X + s • d (ι • X))) fun X Y => by simp only [smul_add, map_add]; module
theorem hG_ap (α s : ℂ) (ι : 𝕜) (d : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V) (X) : hG α s ι d X = α • (d X + s • d (ι • X)) := rfl
def tracePowerOperator (α s : ℂ) (ι : 𝕜) (d : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V) (m : ℕ) : Module.End ℂ V :=
  ∑ a, pwL (fun a b => hG α s ι d (single a b 1)) m a a
variable {α s : ℂ} {ι : 𝕜} {d : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V}
theorem gelfandTrace_map {j : GL (Fin n) 𝕜 →* H} (Φ : V →ₗ[ℂ] (H → ℂ)) (hΦ : ∀ X v, AutomorphicRepresentationsGL.lieDerivativeAlong j X (Φ v) = Φ (d X v)) (m : ℕ)
    (v : V) : gelfandInvariantTrace (eG α s ι j) m (Φ v) = Φ (tracePowerOperator α s ι d m v) := by
  have : ∀ a b v, pw (eG α s ι j) m a b (Φ v) = Φ (pwL (fun a b => hG α s ι d (single a b 1)) m a b v) := by
    induction m with
    | zero => intro a b v; by_cases e : a = b <;> simp [pw, pwL, e]
    | succ m ih => intro a b v; simp [pw, pwL, ih, eG, hΦ, hG_ap]
  simp [gelfandInvariantTrace, tracePowerOperator, this]
def IsRealHomogeneousMap (d : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V) : Prop := ∀ (r : ℝ) X, d ((r : 𝕜) • X) = (r : ℂ) • d X
def Br (d : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V) : Prop := ∀ X Y, d X * d Y - d Y * d X = d (X * Y - Y * X)
def Ok (n : ℕ) (α s : ℂ) (ι : 𝕜) : Prop := ∃ τ : 𝕜 →+* ℂ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
  (d : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V), IsRealHomogeneousMap d → (∀ (c : 𝕜) X, hG α s ι d (c • X) = τ c • hG α s ι d X) ∧
    (Br d → Br (hG α s ι d))
theorem okR : Ok n 1 0 (0 : ℝ) := ⟨Complex.ofRealHom, fun V _ _ d h => by
  have e : hG 1 0 (0 : ℝ) d = d := AddMonoidHom.ext fun X => by simp [hG_ap]
  rw [e]; exact ⟨fun c X => h c X, id⟩⟩
theorem okC (hs : s = I ∨ s = -I) : Ok n (1 / 2) s I := by
  have h2 : s * s = -1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨τ, t1, t2⟩ : ∃ τ : ℂ →+* ℂ, (∀ r : ℝ, τ r = r) ∧ τ I = -s := by
    rcases hs with rfl | rfl
    · exact ⟨starRingEnd ℂ, fun r => Complex.conj_ofReal r, by simp⟩
    · exact ⟨RingHom.id ℂ, fun r => rfl, by simp⟩
  refine ⟨τ, fun V _ _ d h => ⟨fun c X => ?_, fun b X Y => ?_⟩⟩
  · have dR : ∀ (r : ℝ) (X : SquareMatrix₈ ℂ n), d ((r : ℂ) • X) = (r : ℂ) • d X := h
    have e : c • X = (c.re : ℂ) • X + (c.im : ℂ) • I • X := by rw [smul_smul, ← add_smul, Complex.re_add_im]
    have e2 : I • c • X = (c.re : ℂ) • I • X + ((-c.im : ℝ) : ℂ) • X := by
      rw [smul_smul, smul_smul, ← add_smul]; congr 1; apply Complex.ext <;> simp
    have tc : τ c = c.re + c.im * (-s) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [map_add, map_mul, t1, t1, t2]
    rw [hG_ap, hG_ap, e2, tc]
    conv_lhs => rw [e]
    simp only [map_add, dR]
    push_cast
    match_scalars
    · ring
    · linear_combination (c.im / 2 : ℂ) * h2
  · have a1 := b X Y
    have a2 := b X (I • Y)
    have a3 := b (I • X) Y
    have a4 := b (I • X) (I • Y)
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul] at a2 a3 a4
    simp only [hG_ap, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
    rw [neg_sub_neg, ← neg_sub (X * Y), map_neg] at a4
    rw [sub_eq_iff_eq_add] at a1 a2 a3 a4
    rw [a1, a2, a3, a4]
    match_scalars <;> first | ring1 | linear_combination (-1 / 4 : ℂ) * h2
theorem matrix_pow_apply_eq_pwL (E : Fin n → Fin n → Module.End ℂ V) (m : ℕ) (a b) : (Matrix.of E ^ m) a b = pwL E m a b := by
  induction m generalizing a b with
  | zero => simp [pwL, one_apply]
  | succ m ih => simp [pwL, pow_succ', mul_apply, ih]
theorem gelfandElement_comm_of_conj (ok : Ok n α s ι) (hd : IsRealHomogeneousMap d) (T : Module.End ℂ V) (k : GL (Fin n) 𝕜)
    (hT : ∀ X v, d X (T v) = T (d ((k⁻¹).val * X * k.val) v)) (m v) : T (tracePowerOperator α s ι d m v) = tracePowerOperator α s ι d m (T v) := by
  obtain ⟨τ, h⟩ := ok
  have := LeviLieAction.trace_pow_comm_of_conj_intertwining (hG α s ι d) τ (h V d hd).1 T k (fun X v => by
    simp [hG_ap, hT, Matrix.mul_smul, Matrix.smul_mul]) m v
  simpa only [tracePowerOperator, Matrix.trace, Matrix.diag, matrix_pow_apply_eq_pwL] using this
theorem comm_of {h : SquareMatrix₈ 𝕜 n →+ Module.End ℂ V} (b : Br h) : Comm fun a b => h (single a b 1) := fun a b' c e => by
  rw [b, map_sub]
  congr 1
  · split_ifs with q
    · subst q; simp
    · simp [q]
  · split_ifs with q
    · subst q; simp
    · simp [q]
theorem hc_sc {E : Fin n → Fin n → Module.End ℂ V} (hc : Comm E) (L : V →ₗ[ℂ] ℂ) (μ : Fin n → ℂ)
    (h1 : ∀ a b v, a < b → L (E a b v) = 0) (h2 : ∀ a v, L (E a a v) = μ a * L v) (m : ℕ) :
    ∃ c : Fin n → ℂ, ∀ a v, L (pwL E m a a v) = c a * L v := by
  induction m with
  | zero => exact ⟨1, by simp [pwL]⟩
  | succ m ih =>
    obtain ⟨c, hc'⟩ := ih
    refine ⟨fun a => μ a * c a + ((Finset.univ.filter fun x => x < a).card : ℂ) * c a -
      ∑ x ∈ Finset.univ.filter (fun x => x < a), c x, fun a v => ?_⟩
    have := congrArg ((LinearMap.ker L).liftQ L le_rfl) (diag_rec (blk := id) (K := LinearMap.ker L) hc
      (fun a b e v hv => by obtain rfl : a = b := e; rw [LinearMap.mem_ker] at *; rw [h2, hv, mul_zero])
      (fun a b e v => h1 a b v e) m a a rfl v)
    simp only [id, if_true, map_sub, map_add, map_sum, map_smul, Submodule.mkQ_apply, Submodule.liftQ_apply,
      Finset.filter_eq', Finset.mem_univ, Finset.sum_singleton, h2, hc', smul_eq_mul] at this
    rw [this, ← Finset.sum_mul]; ring
theorem smJ {f : GL (Fin n) 𝕜 → ℂ} (h : AutomorphicRepresentationsGL.SmoothG f) : SmJ (MonoidHom.id _) f := fun k =>
  AutomorphicRepresentationsGL.Loc.smoothG_comp h (θ := (k * ·)) fun a b => ⟨fun x => ∑ c, k.val a c * x c b, by fun_prop, fun _ => rfl⟩
def SmoothEquivariantFunctions (χ : Fin n → 𝕜 → ℂ) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := {f | AutomorphicRepresentationsGL.SmoothG f ∧ PEq χ f}
  add_mem' := fun a b => ⟨AutomorphicRepresentationsGL.Loc.smoothG_add₂ a.1 b.1, fun x g hx => by simp only [Pi.add_apply, a.2 x g hx, b.2 x g hx]; ring⟩
  zero_mem' := ⟨AutomorphicRepresentationsGL.Loc.smoothG_const 0, fun _ _ _ => by simp⟩
  smul_mem' := fun c f a => ⟨AutomorphicRepresentationsGL.Loc.smoothG_smul c a.1, fun x g hx => by
    simp only [Pi.smul_apply, a.2 x g hx, smul_eq_mul]; ring⟩
def dP (P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (h1 : ∀ f ∈ P, AutomorphicRepresentationsGL.SmoothG f)
    (h2 : ∀ f ∈ P, ∀ X, AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f ∈ P) : SquareMatrix₈ 𝕜 n →+ Module.End ℂ P :=
  AddMonoidHom.mk' (fun X => (
    { toFun := fun f => ⟨_, h2 f.1 f.2 X⟩
      map_add' := fun a b => Subtype.ext (LeviLieAction.lie_add (smJ (h1 _ a.2)) (smJ (h1 _ b.2)) X)
      map_smul' := fun c a => Subtype.ext (LeviLieAction.lie_smul c (smJ (h1 _ a.2)) X) } : P →ₗ[ℂ] P))
    fun X Y => LinearMap.ext fun v => Subtype.ext (LeviLieAction.lie_addX (smJ (h1 _ v.2)) X Y)
theorem ps (ok : Ok n α s ι) (χ : Fin n → 𝕜 → ℂ) (μ : Fin n → ℂ) (h : ∀ f a b, SmJ (MonoidHom.id _) f → PEq χ f →
    (a < b → eG α s ι (MonoidHom.id _) a b f 1 = 0) ∧ eG α s ι (MonoidHom.id _) a a f 1 = μ a * f 1) (m : ℕ) :
    ∃ c : ℂ, ∀ f ∈ SmoothEquivariantFunctions χ, gelfandInvariantTrace (eG α s ι (MonoidHom.id _)) m f = c • f := by
  let d := dP (SmoothEquivariantFunctions χ) (fun f hf => hf.1) fun f hf X => ⟨AutomorphicRepresentationsGL.Loc.smoothG_lieDerivative hf.1 X, fun b g hb => by
    simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, mul_assoc b, hf.2 b _ hb, deriv_const_mul_field']⟩
  have rl : IsRealHomogeneousMap d := fun r X => LinearMap.ext fun v => Subtype.ext (LeviLieAction.lieDerivative_real_smul_left r (smJ v.2.1) X)
  have br : Br d := fun X Y => LinearMap.ext fun v => Subtype.ext (LeviLieAction.lieDerivative_bracket (smJ v.2.1) X Y)
  obtain ⟨c, hc⟩ := hc_sc (comm_of ((ok.choose_spec _ d rl).2 br)) (LinearMap.proj 1 ∘ₗ (SmoothEquivariantFunctions χ).subtype) μ
    (fun a b v e => (h v.1 a b (smJ v.2.1) v.2.2).1 e) (fun a v => (h v.1 a a (smJ v.2.1) v.2.2).2) m
  refine ⟨∑ a, c a, fun f hf => funext fun g => ?_⟩
  let T : Module.End ℂ (SmoothEquivariantFunctions χ) :=
    { toFun := fun f => ⟨SymplecticTransfer.rt g f.1, AutomorphicRepresentationsGL.Loc.smoothG_rightTranslate f.2.1 g, fun b x hb => by
        simp only [SymplecticTransfer.rightTranslate_apply₂, mul_assoc b, f.2.2 b _ hb]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have z := gelfandElement_comm_of_conj ok rl T g (fun X v => Subtype.ext (by
    have := congrArg Subtype.val (LeviLieAction.dO_rO_eq_rO_dO_conj (j := MonoidHom.id _) g X ⟨v.1, smJ v.2.1⟩)
    exact this)) m ⟨f, hf⟩
  have e := gelfandTrace_map (α := α) (s := s) (ι := ι) (d := d) (j := MonoidHom.id _) (SmoothEquivariantFunctions χ).subtype (fun _ _ => rfl) m ⟨f, hf⟩
  have z1 := congrArg (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) 1 ∘ₗ (SmoothEquivariantFunctions χ).subtype) z
  conv_rhs at z1 => rw [tracePowerOperator, LinearMap.sum_apply, map_sum]
  simp only [hc, ← Finset.sum_mul] at z1
  refine (congrFun e g).trans ?_
  have z2 : (tracePowerOperator α s ι d m ⟨f, hf⟩).1 (1 * g) = (∑ a, c a) * f (1 * g) := z1
  simpa using z2
end TwistedTraceFormula.S.ConstantTermDegree
end
end
section
open Matrix Filter Topology
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.S.ConstantTermDegree
open MatrixPowerCommutators AutomorphicRepresentationsGL
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {L : Type} [Group L] [TopologicalSpace L] (B : SymplecticTransfer.URep L)
  (j : GL (Fin n) 𝕜 →* L)
theorem rmul (g h : L) (x : B.E) : B.ρ (g * h) x = B.ρ g (B.ρ h x) := by rw [map_mul]; rfl
theorem in_inv (g : L) (y x : B.E) : ⟪y, B.ρ g x⟫_ℂ = ⟪B.ρ g⁻¹ y, x⟫_ℂ := by
  rw [← (B.ρ g).inner_map_map (B.ρ g⁻¹ y) x, ← rmul]; simp
theorem orth (Z : Set B.E) (inv : ∀ g, ∀ z ∈ Z, B.ρ g z ∈ Z) {w : B.E} (h0 : w ≠ 0) (hw : ∀ z ∈ Z, ⟪z, w⟫_ℂ = 0) :
    ∀ z ∈ Z, z = 0 := by
  have m : ∀ x, x ∈ (Submodule.span ℂ Z)ᗮ ↔ ∀ z ∈ Z, ⟪z, x⟫_ℂ = 0 := fun x =>
    ⟨fun h z hz => h z (Submodule.subset_span hz), fun h z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz => exact h z hz
      | zero => simp
      | add a b _ _ p q => rw [inner_add_left, p, q, add_zero]
      | smul c a _ p => rw [inner_smul_left, p, mul_zero]⟩
  rcases B.irr _ (Submodule.isClosed_orthogonal (Submodule.span ℂ Z)) fun g x hx => (m _).2 fun z hz => by
    rw [in_inv]; exact (m x).1 hx _ (inv _ _ hz) with e | e
  · exact absurd ((Submodule.mem_bot ℂ).1 (e.le ((m w).2 hw))) h0
  · exact fun z hz => inner_self_eq_zero.1 ((m z).1 (e ▸ trivial) z hz)
def HasWeakDerivative (X : SquareMatrix₈ 𝕜 n) (x x' : B.E) : Prop :=
  ∀ y, HasDerivAt (fun t : ℝ => ⟪y, B.ρ (j (matrixExpGL X t)) x⟫_ℂ) ⟪y, x'⟫_ℂ 0
variable {B j}
theorem HasWeakDerivative.uniq {X x a b} (h : HasWeakDerivative B j X x a) (h' : HasWeakDerivative B j X x b) : a = b :=
  ext_inner_left ℂ fun y => (h y).unique (h' y)
theorem HasWeakDerivative.add {X x a y b} (h : HasWeakDerivative B j X x a) (h' : HasWeakDerivative B j X y b) : HasWeakDerivative B j X (x + y) (a + b) := fun z => by
  simp only [map_add, inner_add_right]; exact (h z).add (h' z)
theorem HasWeakDerivative.smul {X x a} (c : ℂ) (h : HasWeakDerivative B j X x a) : HasWeakDerivative B j X (c • x) (c • a) := fun z => by
  simp only [map_smul, inner_smul_right]; exact (h z).const_mul c
theorem HasWeakDerivative.adj {X x a y b} (h : HasWeakDerivative B j X x a) (h' : HasWeakDerivative B j X y b) : ⟪y, a⟫_ℂ = -⟪b, x⟫_ℂ := by
  have := (HasDerivAt.comp_const_sub (0 : ℝ) 0 ((sub_zero (0 : ℝ)).symm ▸ h' x)).star
  refine (h y).unique ((this.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp))
  simp [in_inv B _ y, Loc.expG_neg]
theorem HasWeakDerivative.conj {X x a} {h : L} {k : GL (Fin n) 𝕜} (hk : ∀ g, j g * h = h * j (k⁻¹ * g * k))
    (w : HasWeakDerivative B j ((k⁻¹).val * X * k.val) x a) : HasWeakDerivative B j X (B.ρ h x) (B.ρ h a) := fun y => by
  have e : ∀ t, matrixExpGL ((k⁻¹).val * X * k.val) t = k⁻¹ * matrixExpGL X t * k := fun t => by
    simpa using Loc.expG_conj X k⁻¹ t
  have := w (B.ρ h⁻¹ y)
  simp only [e, ← in_inv, ← rmul, ← hk] at this
  simpa only [← rmul] using this
def Dif (B : SymplecticTransfer.URep L) (j : GL (Fin n) 𝕜 →* L) (U : Set B.E) (u : B.E) : Prop := ∃ d : SquareMatrix₈ 𝕜 n →+ B.E,
  (∀ (r : ℝ) X, d ((r : 𝕜) • X) = (r : ℂ) • d X) ∧ ∀ X, d X ∈ U ∧ HasWeakDerivative B j X u (d X)
def WeaklySmoothVectors (B : SymplecticTransfer.URep L) (j : GL (Fin n) 𝕜 →* L) : Submodule ℂ B.E where
  carrier := {x | ∃ U : Set B.E, (∀ u ∈ U, Dif B j U u) ∧ x ∈ U}
  zero_mem' := ⟨{0}, fun u hu => ⟨0, by simp, fun X => ⟨rfl, fun y => by
    obtain rfl : u = 0 := hu
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)⟩⟩, rfl⟩
  add_mem' := fun {a b} ⟨U, h, p⟩ ⟨U', h', p'⟩ => ⟨{z | ∃ x ∈ U, ∃ y ∈ U', z = x + y}, by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨d, d1, d2⟩ := h x hx
    obtain ⟨e, e1, e2⟩ := h' y hy
    exact ⟨d + e, fun r X => by simp only [AddMonoidHom.add_apply, d1, e1, smul_add], fun X => ⟨⟨_, (d2 X).1, _, (e2 X).1, rfl⟩, (d2 X).2.add (e2 X).2⟩⟩,
    a, p, b, p', rfl⟩
  smul_mem' := fun c a ⟨U, h, p⟩ => ⟨{z | ∃ x ∈ U, z = c • x}, by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, d1, d2⟩ := h x hx
    exact ⟨c • d, fun r X => by simp only [AddMonoidHom.smul_apply, d1, smul_comm c], fun X => ⟨⟨_, (d2 X).1, rfl⟩, (d2 X).2.smul c⟩⟩, a, p, rfl⟩
theorem dif (x : WeaklySmoothVectors B j) : Dif B j (WeaklySmoothVectors B j) x.1 := by
  obtain ⟨U, h, p⟩ := x.2
  obtain ⟨d, d1, d2⟩ := h _ p
  exact ⟨d, d1, fun X => ⟨⟨U, h, (d2 X).1⟩, (d2 X).2⟩⟩
theorem dw (x : WeaklySmoothVectors B j) (X) : HasWeakDerivative B j X x.1 ((dif x).choose X) := ((dif x).choose_spec.2 X).2
def dS (B : SymplecticTransfer.URep L) (j : GL (Fin n) 𝕜 →* L) : SquareMatrix₈ 𝕜 n →+ Module.End ℂ (WeaklySmoothVectors B j) :=
  AddMonoidHom.mk' (fun X => (
    { toFun := fun x => ⟨(dif x).choose X, ((dif x).choose_spec.2 X).1⟩
      map_add' := fun a b => Subtype.ext ((dw _ X).uniq ((dw a X).add (dw b X)))
      map_smul' := fun c a => Subtype.ext ((dw _ X).uniq ((dw a X).smul c)) } : WeaklySmoothVectors B j →ₗ[ℂ] WeaklySmoothVectors B j))
    fun X Y => LinearMap.ext fun v => Subtype.ext (map_add (dif v).choose X Y)
theorem dSw (x : WeaklySmoothVectors B j) (X) : HasWeakDerivative B j X x.1 (dS B j X x).1 := dw x X
theorem RL_dS : IsRealHomogeneousMap (dS B j) := fun r X => LinearMap.ext fun v => Subtype.ext ((dif v).choose_spec.1 r X)
theorem rho_mem_SW_of_conj {h : L} {k : GL (Fin n) 𝕜} (hk : ∀ g, j g * h = h * j (k⁻¹ * g * k)) (x : WeaklySmoothVectors B j) : B.ρ h x ∈ WeaklySmoothVectors B j :=
  ⟨{z | ∃ x : WeaklySmoothVectors B j, z = B.ρ h x}, by
    rintro _ ⟨x, rfl⟩
    exact ⟨AddMonoidHom.mk' (fun X => B.ρ h (dS B j ((k⁻¹).val * X * k.val) x)) fun X Y => by
      simp [mul_add, add_mul], fun r X => by
      simp only [AddMonoidHom.mk'_apply, Matrix.mul_smul, Matrix.smul_mul, RL_dS r, LinearMap.smul_apply,
        Submodule.coe_smul, map_smul], fun X => ⟨⟨_, rfl⟩, (dSw x _).conj hk⟩⟩, x, rfl⟩
def AdjointableOperators (B : SymplecticTransfer.URep L) (j : GL (Fin n) 𝕜 →* L) : Subalgebra ℂ (Module.End ℂ (WeaklySmoothVectors B j)) where
  carrier := {A | ∀ y : WeaklySmoothVectors B j, ∃ y' : WeaklySmoothVectors B j, ∀ x, ⟪y.1, (A x).1⟫_ℂ = ⟪y'.1, x.1⟫_ℂ}
  mul_mem' := fun {A C} a c y => by
    obtain ⟨y1, h1⟩ := a y
    obtain ⟨y2, h2⟩ := c y1
    exact ⟨y2, fun x => (h1 _).trans (h2 _)⟩
  add_mem' := fun {A C} a c y => by
    obtain ⟨y1, h1⟩ := a y
    obtain ⟨y2, h2⟩ := c y
    exact ⟨y1 + y2, fun x => by simp [inner_add_left, inner_add_right, h1, h2]⟩
  algebraMap_mem' := fun c y => ⟨conj c • y, fun x => by simp [inner_smul_left, inner_smul_right, mul_comm]⟩
variable {α s : ℂ} {ι : 𝕜}
theorem zG_mem_AD (m : ℕ) : tracePowerOperator α s ι (dS B j) m ∈ AdjointableOperators B j := by
  have d : ∀ X, dS B j X ∈ AdjointableOperators B j := fun X y => ⟨-dS B j X y, fun x => by simpa using (dSw x X).adj (dSw y X)⟩
  have : ∀ a b, pwL (fun a b => hG α s ι (dS B j) (single a b 1)) m a b ∈ AdjointableOperators B j := by
    induction m with
    | zero => intro a b; rw [pwL]; split_ifs; exacts [one_mem _, zero_mem _]
    | succ m ih =>
      exact fun a b => sum_mem fun c _ => mul_mem ((AdjointableOperators B j).smul_mem (add_mem (d _) ((AdjointableOperators B j).smul_mem (d _) _)) _) (ih _ _)
  exact sum_mem fun a _ => this a a
theorem schur (ok : Ok n α s ι) (hN : ∀ h, ∃ k : GL (Fin n) 𝕜, ∀ g, j g * h = h * j (k⁻¹ * g * k)) (m : ℕ) {c : ℂ}
    {v : WeaklySmoothVectors B j} (v0 : v.1 ≠ 0) (hv : tracePowerOperator α s ι (dS B j) m v = c • v) (x) : tracePowerOperator α s ι (dS B j) m x = c • x := by
  choose k hk using hN
  let T : L → Module.End ℂ (WeaklySmoothVectors B j) := fun h => (B.ρ h).toLinearEquiv.toLinearMap.restrict fun x hx => rho_mem_SW_of_conj (hk h) ⟨x, hx⟩
  have cm := fun h => gelfandElement_comm_of_conj ok RL_dS (T h) (k h)
    (fun X v => Subtype.ext ((dSw _ X).uniq ((dSw v _).conj (hk h)))) m
  have ad := zG_mem_AD (B := B) (j := j) (α := α) (s := s) (ι := ι) m
  generalize tracePowerOperator α s ι (dS B j) m = A at *
  have o := orth B {z | ∃ y y' : WeaklySmoothVectors B j, (∀ x, ⟪y.1, (A x).1⟫_ℂ = ⟪y'.1, x.1⟫_ℂ) ∧ z = y'.1 - conj c • y.1} (by
    rintro g _ ⟨y, y', h, rfl⟩
    refine ⟨T g y, T g y', fun x => ?_, by simp [T]⟩
    have := h (T g⁻¹ x)
    rw [← cm] at this
    simpa only [T, LinearMap.coe_restrict_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      in_inv, inv_inv] using this) v0 (by
    rintro _ ⟨y, y', h, rfl⟩
    simp [inner_sub_left, ← h, hv, inner_smul_left, inner_smul_right, mul_comm])
  by_contra z
  refine v0 (orth B (WeaklySmoothVectors B j) (fun g y hy => rho_mem_SW_of_conj (hk g) ⟨y, hy⟩) (w := (A x - c • x).1)
    (fun e => z (sub_eq_zero.1 (Subtype.ext e))) (fun y hy => ?_) _ v.2)
  obtain ⟨y', h⟩ := ad ⟨y, hy⟩
  have := sub_eq_zero.1 (o _ ⟨_, y', h, rfl⟩)
  have h2 := h x
  rw [this] at h2
  simpa [inner_sub_right, inner_smul_left, inner_smul_right, sub_eq_zero, mul_comm] using h2
theorem mem_weaklySmoothVectors {x : B.E} (hx : ∀ ℓ : B.E →L[ℂ] ℂ, SmoothG fun g => ℓ (B.ρ (j g) x)) : x ∈ WeaklySmoothVectors B j := by
  refine ⟨{x | ∀ y, SmoothG fun g => ⟪y, B.ρ (j g) x⟫_ℂ}, fun u hu => ?_, fun y => hx (innerSL ℂ y)⟩
  have hd := fun y X => Loc.hasDerivAt_lD_of_smoothG (hu y) X 1
  simp only [one_mul] at hd
  have ex : ∀ X, ∃ a, HasWeakDerivative B j X u a := fun X => by
    let Λ := continuousLinearMapOfTendsto (l := 𝓝[≠] (0 : ℝ))
      (fun t => innerSL ℂ ((t⁻¹ : ℂ) • (B.ρ (j (matrixExpGL X t)) u - u)))
      (f := fun y => conj (Loc.lD X (fun g => ⟪y, B.ρ (j g) u⟫_ℂ) 1)) (tendsto_pi_nhds.2 fun y => by
        refine ((Complex.continuous_conj.tendsto _).comp (hd y X).tendsto_slope_zero).congr fun t => ?_
        simp [Loc.expG_zero, inner_smul_left, inner_sub_left])
    refine ⟨(InnerProductSpace.toDual ℂ _).symm Λ, fun y => (hd y X).congr_deriv ?_⟩
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    exact (Complex.conj_conj _).symm
  choose a ha using ex
  have e : ∀ y X, ⟪y, a X⟫_ℂ = Loc.lX (hu y) X 1 := fun y X => (ha X y).unique (hd y X)
  refine ⟨AddMonoidHom.mk' a fun X Y => ext_inner_left ℂ fun y => by simp [inner_add_right, e],
    fun r X => ext_inner_left ℂ fun y => ?_, fun X => ⟨fun y => ?_, ha X⟩⟩
  · have q : (r : 𝕜) • X = r • X := by ext; simp [RCLike.real_smul_eq_coe_mul]
    rw [inner_smul_right]; simp [e, q]
  · have := Loc.smoothG_lieDerivative (hu y) X
    rwa [show Loc.lD X _ = fun g => ⟪y, B.ρ (j g) (a X)⟫_ℂ from funext fun g => Loc.lD_eq_of_hasDerivAt (by
      simpa only [map_mul j, rmul, in_inv B (j g)] using ha X (B.ρ (j g)⁻¹ y))] at this
variable {H : Type} [Group H]
def co (B : SymplecticTransfer.URep L) (J : H →* L) (y : B.E) : B.E →ₗ[ℂ] (H → ℂ) where
  toFun x g := ⟪y, B.ρ (J g) x⟫_ℂ
  map_add' a b := by funext g; simp [inner_add_right]
  map_smul' a b := by funext g; simp [inner_smul_right]
theorem co_lie {J : H →* L} {j0 : GL (Fin n) 𝕜 →* H} {X x a} (h : HasWeakDerivative B (J.comp j0) X x a) (y) :
    lieDerivativeAlong j0 X (co B J y x) = co B J y a := funext fun g => HasDerivAt.deriv (by
  simp only [co, LinearMap.coe_mk, AddHom.coe_mk, map_mul J, rmul, in_inv B (J g)]
  exact h (B.ρ (J g)⁻¹ y))
theorem core (ok : Ok n α s ι) {J : H →* L} {j0 : GL (Fin n) 𝕜 →* H}
    (hN : ∀ h, ∃ k : GL (Fin n) 𝕜, ∀ g, (J.comp j0) g * h = h * (J.comp j0) (k⁻¹ * g * k))
    {P : Type} [AddCommGroup P] [Module ℂ P] {d : SquareMatrix₈ 𝕜 n →+ Module.End ℂ P} (rl : IsRealHomogeneousMap d) (Ψ : P →ₗ[ℂ] B.E)
    (hΨ : ∀ X f, HasWeakDerivative B (J.comp j0) X (Ψ f) (Ψ (d X f))) {f : P} (f0 : Ψ f ≠ 0) {m : ℕ} {c : ℂ}
    (hf : tracePowerOperator α s ι d m f = c • f) {x : B.E} (hx : ∀ ℓ : B.E →L[ℂ] ℂ, SmoothG fun g => ℓ (B.ρ (J (j0 g)) x))
    (ℓ : B.E →L[ℂ] ℂ) : gelfandInvariantTrace (eG α s ι j0) m (fun g => ℓ (B.ρ (J g) x)) = c • fun g => ℓ (B.ρ (J g) x) := by
  have k := fun y => gelfandTrace_map (α := α) (s := s) (ι := ι) (j := j0) (d := dS B (J.comp j0)) (co B J y ∘ₗ (WeaklySmoothVectors B (J.comp j0)).subtype)
    (fun X v => co_lie (dSw v X) y) m
  have mv : Ψ f ∈ WeaklySmoothVectors B (J.comp j0) := ⟨Set.range Ψ, by
    rintro _ ⟨u, rfl⟩
    exact ⟨AddMonoidHom.mk' (fun X => Ψ (d X u)) fun X Y => by simp, fun r X => by simp only [AddMonoidHom.mk'_apply, rl r, LinearMap.smul_apply, map_smul],
      fun X => ⟨⟨_, rfl⟩, hΨ X u⟩⟩, f, rfl⟩
  have := schur ok hN m (c := c) (v := ⟨_, mv⟩) f0 (Subtype.ext (ext_inner_left ℂ fun y => by
    have a := (k y ⟨_, mv⟩).symm.trans (gelfandTrace_map (d := d) (co B J y ∘ₗ Ψ) (fun X v => co_lie (hΨ X v) y) m f)
    rw [hf] at a
    simpa [co, inner_smul_right] using congrFun a 1)) ⟨x, mem_weaklySmoothVectors (j := J.comp j0) hx⟩
  have a := k ((InnerProductSpace.toDual ℂ _).symm ℓ) ⟨x, mem_weaklySmoothVectors (j := J.comp j0) hx⟩
  rw [this, map_smul] at a
  simpa [co, InnerProductSpace.toDual_symm_apply] using a
end TwistedTraceFormula.S.ConstantTermDegree
end
end
section
open Matrix Filter Topology MeasureTheory Set NumberField
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula.S.ConstantTermDegree
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath EisensteinContinuation.N ContinuousLinearMap
theorem pack' {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
    (h : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    (hf : μ D < ⊤) (hs : Smoother Γ 𝒩 μ D) {E : URep H} (e : hsURep h hD hΓ = E) : ∃ i : σ →ₗ[ℂ] E.E,
    Function.Injective i ∧ DenseRange i ∧
    (∀ g (φ ψ : σ), ψ.1 = rt g φ.1 → i ψ = E.ρ g (i φ)) ∧ CompactApproximateIdentity (ur E) μ ∧
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν] (p : X → H), Continuous p →
      ∀ α : X → ℂ, Continuous α → ∀ φ : σ, ∃ ψ : σ, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
        i ψ = ∫ x, α x • E.ρ (p x) (i φ) ∂ν := by
  subst e
  refine ⟨jH h.1, hilbertEmbedding_injective h.1 hD, denseRange_jH h.1, fun g φ ψ e => ?_,
    compactApproximateIdentity_of_smoother h.1 hD hΓ hf hs, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩
  · exact (congrArg _ (Subtype.ext e)).trans (π0_j h.1 hD g φ).symm
  · obtain ⟨m, e⟩ := integral_smul_rep_jH_eq_jH_conv h.1 hD ν hp hα (.of_compactSpace _) φ
    exact ⟨_, rfl, e.symm⟩
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem exists_datum_equiv_normOne (hs : Cen π.1 0) {μ : Measure (G1 K (Fin n))} [hμ : μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D}
    (hD : IsFundamentalDomain (Γ1 K (Fin n)) D μ) {σ} (e : π.1.map res1 = σ) (h : CuspRep (Γ1 K _) (𝒩 K _) μ D σ)
    {E} (eE : hsURep h hD Γ1_fin = E) :
    ∃ A : Dat π, A.s = 0 ∧ ∃ S : A.E.E ≃L[ℂ] E.E, ∀ g u, S (A.E.ρ g u) = E.ρ (pj g) (S u) := by
  subst e
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  obtain ⟨i, i1, i2, i3, i4, i5⟩ := pack' h hD Γ1_fin hf sm eE
  clear eE
  let r := (res1 (K := K) (ι := Fin n)).submoduleMap π.1
  have rs := (res1 (K := K) (ι := Fin n)).submoduleMap_surjective π.1
  have q : ∀ φ ∈ π.1, ∀ g, φ g = φ (pj g).1 := fun φ hφ g => by simpa using hs.eq hφ g
  have ri : Function.Injective r := fun a b e => Subtype.ext (funext fun g => by
    rw [q _ a.2, q _ b.2]; exact congrFun (congrArg Subtype.val e) (AutomorphicRepresentationsGL.pj g))
  refine ⟨⟨0, unitaryPullback E pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, i ∘ₗ r, i1.comp ri,
    (congrArg Dense (rs.range_comp i)).mpr i2, fun g φ => ?_, ⟨μ.map Subtype.val, ⟨fun C hC => ?_⟩, compactApproximateIdentity_ucomp_map_val _ μ i4⟩,
    fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩, rfl, .refl _ _, fun _ _ => rfl⟩
  · rw [zero_mul, Complex.exp_zero, one_smul]
    refine i3 (pj g) (r φ) _ (funext fun x => ?_)
    show φ.1 (x.1 * g) = φ.1 (x * pj g).1
    rw [q _ φ.2, normOneProj_mul, normOneProj_coe]
  · rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top
  · obtain ⟨ψ, e1, e2⟩ := i5 X ν _ (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) α hα (r φ)
    obtain ⟨ψ, rfl⟩ := rs ψ
    refine ⟨ψ, funext fun g => ?_, ?_⟩
    · rw [q _ ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = _ from congrFun e1 (AutomorphicRepresentationsGL.pj g)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      show _ * φ.1 (pj g * pj (p x)).1 = _ * φ.1 (g * p x)
      rw [q _ φ.2 (g * p x), normOneProj_mul]
    · simp only [zero_mul, Complex.exp_zero, mul_one]
      exact e2
theorem strong (D : Dat π) (hs : D.s = 0) {γ : ℝ → GA K (Fin n)} (hc : Continuous γ) (h0 : γ 0 = 1)
    (ha : ∀ s t, γ (s + t) = γ s * γ t) {φ ψ : π.1} (h : ∀ g, HasDerivAt (fun t => φ.1 (g * γ t)) (ψ.1 g) 0) :
    HasDerivAt (fun t => D.E.ρ (γ t) (D.i φ)) (D.i ψ) 0 := by
  have cy : Continuous fun s => D.E.ρ (γ s) (D.i ψ) := (D.E.cont _).comp hc
  have e : ∀ t : ℝ, D.E.ρ (γ t) (D.i φ) = D.i φ + ∫ s in (0 : ℝ)..t, D.E.ρ (γ s) (D.i ψ) := fun t => by
    obtain ⟨θ, e1, e2⟩ := D.conv (Icc (0 : ℝ) 1) volume (fun s => γ (t * s.1)) (by fun_prop) (fun _ => (t : ℂ))
      continuous_const ψ
    have k : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (f : ℝ → X),
        ∫ s : Icc (0 : ℝ) 1, (t : ℂ) • f (t * s.1) = ∫ s in (0 : ℝ)..t, f s := fun f => by
      rw [integral_subtype measurableSet_Icc fun s => (t : ℂ) • f (t * s), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_smul, Complex.coe_smul,
        intervalIntegral.smul_integral_comp_mul_left]; simp
    have e3 : θ = ⟨_, π.rinv (γ t) _ φ.2⟩ - φ := Subtype.ext (e1.trans (funext fun g => by
      refine (k fun s => ψ.1 (g * γ s)).trans ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => φ.1 (g * γ s)) (f' := fun s => ψ.1 (g * γ s)) (fun s _ => by
        have := HasDerivAt.comp_sub_const s s ((sub_self s).symm ▸ h (g * γ s))
        simpa only [mul_assoc, ← ha, add_sub_cancel] using this)
        (((π.cont ψ.2).comp (continuous_const.mul hc)).intervalIntegrable _ _), h0, mul_one]; rfl))
    rw [e3, map_sub, D.eqv, hs] at e2
    simp only [zero_mul, Complex.exp_zero, mul_one, one_smul] at e2
    rw [← k fun s => D.E.ρ (γ s) (D.i ψ), ← e2]; abel
  simp only [e]
  simpa [h0] using ((cy.integral_hasStrictDerivAt 0 0).hasDerivAt).const_add (D.i φ)
theorem place {𝕜 : Type} [RCLike 𝕜] {α s : ℂ} {ι : 𝕜} (ok : Ok n α s ι) (D : Dat π) (hs : D.s = 0) {L : Type} [Group L]
    [TopologicalSpace L] {B : URep L} {J : GA K (Fin n) →* L} (T : D.E.E →L[ℂ] B.E) (T0 : T ≠ 0)
    (hT : ∀ g u, T (D.E.ρ g u) = B.ρ (J g) (T u)) {j0 : GL (Fin n) 𝕜 →* GA K (Fin n)} (cj : Continuous j0)
    (hN : ∀ h, ∃ k : GL (Fin n) 𝕜, ∀ g, (J.comp j0) g * h = h * (J.comp j0) (k⁻¹ * g * k))
    {P} (gk : IsGK P) (mp : Maps j0 P π.1) {m : ℕ} {c : ℂ} (hc : ∀ f ∈ P, gelfandInvariantTrace (eG α s ι (MonoidHom.id _)) m f = c • f)
    {x : B.E} (hx : ∀ ℓ : B.E →L[ℂ] ℂ, SmoothG fun g => ℓ (B.ρ (J (j0 g)) x)) (ℓ : B.E →L[ℂ] ℂ) :
    ∃ f ∈ P, f ≠ 0 ∧ ∃ c : ℂ, gelfandInvariantTrace (eG α s ι (MonoidHom.id _)) m f = c • f ∧
      gelfandInvariantTrace (eG α s ι j0) m (fun g => ℓ (B.ρ (J g) x)) = c • fun g => ℓ (B.ρ (J g) x) := by
  obtain ⟨S, hS, f, hf, f0⟩ := mp
  have ti : LinearMap.ker T.toLinearMap = ⊥ := (D.E.irr _ T.isClosed_ker fun g u hu => by
    show T _ = 0
    rw [hT, show T u = 0 from hu, map_zero]).resolve_right fun e => T0 (ContinuousLinearMap.ext fun u => e.ge trivial)
  let S' : P →ₗ[ℂ] π.1 := (S ∘ₗ P.subtype).codRestrict _ fun u => (hS _ u.2).1
  let d := dP P (fun f hf => (gk f hf).1) fun f hf => (gk f hf).2.2.2
  refine ⟨f, hf, fun e => f0 (by rw [e, map_zero]), c, hc f hf, core ok hN (d := d)
    (fun r X => LinearMap.ext fun v => Subtype.ext (LeviLieAction.lieDerivative_real_smul_left r (smJ (gk _ v.2).1) X))
    (T.toLinearMap ∘ₗ D.i ∘ₗ S') (fun X u y => ?_) (f := ⟨f, hf⟩) (fun e => f0 ?_) (Subtype.ext ?_) hx ℓ⟩
  · have := (((innerSL ℂ y).comp T).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (strong D hs (cj.comp (Loc.continuous_expG X)) (by simp [Loc.expG_zero]) (fun s t => by simp [Loc.expG_add])
        (φ := S' u) (ψ := S' (d X u)) ((hS _ u.2).2.2 X))
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [hT]
  · exact congrArg Subtype.val (D.inj ((ti.le e).trans (map_zero _).symm))
  · exact (gelfandTrace_map (d := d) (j := MonoidHom.id _) P.subtype (fun _ _ => rfl) m ⟨f, hf⟩).symm.trans (hc f hf)
end
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem seed (D : Dat π) {u : D.E.E} (u0 : u ≠ 0) {d : ℕ} (hu : ∀ ℓ : D.E.E →L[ℂ] ℂ, ∃ P : MvPolynomial (KX K n) ℂ,
    P.totalDegree ≤ d ∧ ∀ k ∈ TwistedTraceFormula.S.ArchimedeanMaximalCompactSet K n, ℓ (D.E.ρ k u) = MvPolynomial.eval (fun x => (kx k x : ℂ)) P) :
    ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ KTd d ψ := by
  obtain ⟨y, y0, hy⟩ := (WhittakerFunctionals.dense_kFinite_vectors D.E _ (Loc.isCompact_adelicMaximalCompact₄ (K := K) (n := n))).inter_open_nonempty
    {y | ⟪y, u⟫_ℂ ≠ 0} (isOpen_ne_fun (by fun_prop) continuous_const) ⟨u, inner_self_ne_zero.2 u0⟩
  set W := Submodule.span ℂ ((fun k => D.E.ρ k y) '' StandardMaximalCompactAdelic K n)
  have : FiniteDimensional ℂ W := hy
  have iw : ∀ k ∈ StandardMaximalCompactAdelic K n, ∀ x ∈ W, D.E.ρ k x ∈ W := fun k hk =>
    (Submodule.span_le (p := W.comap (D.E.ρ k).toLinearEquiv.toLinearMap)).2 (by
      rintro _ ⟨a, ha, rfl⟩; exact Submodule.subset_span ⟨k * a, mul_mem hk ha, rmul _ _ _ _⟩)
  have cm : ∀ k ∈ StandardMaximalCompactAdelic K n, W.starProjection (D.E.ρ k u) = D.E.ρ k (W.starProjection u) := fun k hk =>
    proj_comm W (D.E.ρ k).toContinuousLinearEquiv.toContinuousLinearMap (iw k hk)
      (fun x hx z hz => (in_inv _ _ _ _).trans (hx _ (iw _ (inv_mem hk) _ hz))) u
  have kf : LocalHarmonicAnalysis.GlobalFlathSymplectic.IsKFiniteVector₂ (ur D.E) (StandardMaximalCompactAdelic K n) (W.starProjection u) := Submodule.finiteDimensional_of_le (S₂ := W)
    (Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact iw k hk _ (W.starProjection_apply_mem u)))
  obtain ⟨ψ, e⟩ := D.range tp kf
  refine ⟨ψ.1, (D.fin_iff ψ).2 (e ▸ kf), fun z => y0 ?_, fun a => ?_⟩
  · have yW : y ∈ W := Submodule.subset_span ⟨1, one_mem _, by simp⟩
    rw [← Submodule.starProjection_eq_self_iff.2 yW, Submodule.inner_starProjection_left_eq_right, ← e,
      show ψ = 0 from Subtype.ext z]; simp
  · obtain ⟨P, p1, p2⟩ := hu ((LinearMap.toContinuousLinearMap
      (LinearMap.proj a ∘ₗ π.1.subtype ∘ₗ D.rp ∘ₗ W.subtype)).comp W.orthogonalProjectionOnto)
    refine ⟨P, p1, fun k hk => .trans ?_ (p2 k hk)⟩
    have m : k ∈ StandardMaximalCompactAdelic K n := Loc.mem_adelicMaximalCompact.2 ⟨hk.1, hk.2.1, hk.2.2 ▸ one_mem _⟩
    show _ = (D.rp (W.starProjection (D.E.ρ k u))).1 a
    rw [cm k m, ← e, ← D.i_K m, D.rp_i_eq_self]; rfl
end TwistedTraceFormula.S.ConstantTermDegree
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanLocalInduction
open LeviLieAction
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
def dX (𝕜 : Type) [RCLike 𝕜] (μ : Fin n → ℝ) : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun a => (μ a : 𝕜)
def dG (𝕜 : Type) [RCLike 𝕜] (μ : Fin n → ℝ) : GL (Fin n) 𝕜 := AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) 1
theorem expG_dX_val_eq_diagonal_exp (μ : Fin n → ℝ) (t : ℝ) :
    (AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) t).val = diagonal fun a => NormedSpace.exp ((t * μ a : ℝ) : 𝕜) := by
  rw [AutomorphicRepresentationsGL.Loc.expG_val, dX, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1; funext a; simp [Pi.coe_exp]
theorem dG_val_eq_diagonal_exp (μ : Fin n → ℝ) : (dG 𝕜 μ).val = diagonal fun a => NormedSpace.exp ((μ a : ℝ) : 𝕜) := by
  rw [dG, expG_dX_val_eq_diagonal_exp]; simp
theorem expG_dX_eq_dG_mul (μ : Fin n → ℝ) (t : ℝ) : AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) t = dG 𝕜 fun a => t * μ a :=
  Units.ext (by rw [expG_dX_val_eq_diagonal_exp, dG_val_eq_diagonal_exp])
theorem dG_add_eq_mul₂ (μ ν : Fin n → ℝ) : dG 𝕜 (fun a => μ a + ν a) = dG 𝕜 μ * dG 𝕜 ν := Units.ext (by
  rw [Units.val_mul, dG_val_eq_diagonal_exp, dG_val_eq_diagonal_exp, dG_val_eq_diagonal_exp, diagonal_mul_diagonal]
  congr 1; funext a; rw [RCLike.ofReal_add, NormedSpace.exp_add])
theorem dG_zero_eq_one₂ : dG 𝕜 (fun _ : Fin n => (0 : ℝ)) = 1 := Units.ext (by rw [dG_val_eq_diagonal_exp]; simp)
def NN (β : SymplecticTransfer.Blocks n) (j : GL (Fin n) 𝕜 →* H) : Submodule ℂ (SmoothAlongSubmodule j) where
  carrier := {f | ∀ u ∈ BlockUnipotentMatrices₂ β, ∀ x, f.1 (j u * x) = f.1 x}
  add_mem' := fun a b u hu x => by simp [a u hu x, b u hu x]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c f a u hu x => by simp [a u hu x]
def VanishingOnLevi (β : SymplecticTransfer.Blocks n) (j : GL (Fin n) 𝕜 →* H) : Submodule ℂ (SmoothAlongSubmodule j) where
  carrier := {f | ∀ x ∈ BlockDiagonalCommutingPoints β j, f.1 x = 0}
  add_mem' := fun a b x hx => by simp [a x hx, b x hx]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f a x hx => by simp [a x hx]
variable {β : SymplecticTransfer.Blocks n} {j : GL (Fin n) 𝕜 →* H}
theorem dO_mem_NN (X) {v : SmoothAlongSubmodule j} (h : v ∈ NN β j) : dO j X v ∈ NN β j := fun u hu x => by
  show AutomorphicRepresentationsGL.lieDerivativeAlong j X v.1 _ = AutomorphicRepresentationsGL.lieDerivativeAlong j X v.1 _
  simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, mul_assoc, h u hu]
theorem rO_mem_NN (k) {v : SmoothAlongSubmodule j} (h : v ∈ NN β j) : rO j k v ∈ NN β j := fun u hu x => by
  show v.1 _ = v.1 _
  rw [mul_assoc, h u hu]
theorem dO_commutator (X Y : Matrix (Fin n) (Fin n) 𝕜) : dO j X * dO j Y - dO j Y * dO j X = dO j (X * Y - Y * X) :=
  LinearMap.ext fun v => Subtype.ext (lieDerivative_bracket v.2 X Y)
open Polynomial in
theorem sys {V : Type} [AddCommGroup V] [Module ℂ V] (g : Matrix (Fin n) (Fin n) 𝕜 →+ Module.End ℂ V)
    (gb : ∀ X Y, g X * g Y - g Y * g X = g (X * Y - Y * X)) (N K : Submodule ℂ V)
    (hN : ∀ a b, ∀ v ∈ N, g (single a b 1) v ∈ N) (hK : ∀ a b, β.blk a < β.blk b → ∀ v ∈ N, g (single a b 1) v ∈ K)
    (W : Set V) (WN : W ⊆ N) (hA : ∀ k, ∃ c : ℂ, ∀ v ∈ W, ((of fun a b => g (single a b 1)) ^ k).trace v = c • v)
    (μ : Fin n → ℝ) (hμ : ∀ a b, β.blk a = β.blk b → μ a = μ b) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ v ∈ W, aeval (∑ a, (μ a : ℂ) • g (single a a 1)) p v ∈ K := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V :=
    { toFun := fun X => ∑ a, ∑ b, X a b • g (single a b 1)
      map_add' := fun X Y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c X => by simp [Finset.smul_sum, mul_smul] }
  have hL : ∀ a b, L (single a b 1) = g (single a b 1) := fun a b => by
    show ∑ c, ∑ d, single a b (1 : ℂ) c d • g (single c d 1) = _
    simp [single_apply, ite_and]
  have hM : UnitaryWhittaker.ElementaryImageMatrix L = of fun a b => g (single a b 1) := by ext1; simp [UnitaryWhittaker.ElementaryImageMatrix, hL]
  have hb : ∀ X Y, L (X * Y - Y * X) = L X * L Y - L Y * L X := fun X Y => by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X X' h1 h2 => simp only [add_mul, mul_add, map_add, map_sub] at *; grind
    | h_std_basis a b x =>
      induction Y using Matrix.induction_on' with
      | h_zero => simp
      | h_add X X' h1 h2 => simp only [add_mul, mul_add, map_add, map_sub] at *; grind
      | h_std_basis c d y =>
        have e : ∀ (a b : Fin n) (x : ℂ), single a b x = x • single a b 1 := fun a b x => by simp
        rw [e a b x, e c d y]
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, map_sub, hL, smul_comm y x, ← smul_sub, gb]
        congr 2
        by_cases h1 : b = c <;> by_cases h2 : d = a <;> simp [h1, h2, hL, single_mul_single_of_ne]
  have hd : L (diagonal fun a => (μ a : ℂ)) = ∑ a, (μ a : ℂ) • g (single a a 1) := by
    show ∑ c, ∑ d, (diagonal fun a => (μ a : ℂ)) c d • g (single c d 1) = _
    simp [diagonal_apply]
  rw [← hd]
  refine alg (ν := fun a => ((β.blk a : ℕ) : ℤ)) (fun a b h => β.mono.reflect_lt (by simpa using h))
    (fun a b h => by rw [hμ a b (Fin.ext (by simpa using h))]) L hb N K (fun X v hv => ?_)
    (fun a b h => by rw [hL]; exact hK a b (by simpa using h)) W WN (by rw [hM]; exact hA)
  show (∑ c, ∑ d, X c d • g (single c d 1)) v ∈ N
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact N.sum_mem fun a _ => N.sum_mem fun b _ => N.smul_mem _ (hN a b v hv)
theorem dO_dX_eq_sum (μ : Fin n → ℝ) : dO j (dX 𝕜 μ) = ∑ a, (μ a : ℂ) • dO j (single a a 1) := by
  have e : dX 𝕜 μ = ∑ a, (μ a : 𝕜) • single a a (1 : 𝕜) := by
    ext x y; simp [dX, Matrix.sum_apply, single_apply, diagonal_apply, ite_and, RCLike.real_smul_eq_coe_mul]
  rw [e]; simp only [← dO_map_real_smul]
  exact map_sum (AddMonoidHom.mk' (dO j) dO_map_add) _ _
open Polynomial in
theorem kil_expG_dX_of_commute (μ : Fin n → ℝ) (L : List ℂ) (v : SmoothAlongSubmodule j)
    (h : aeval (dO j (dX 𝕜 μ)) (L.map fun x => X - C x).prod v ∈ VanishingOnLevi β j) (o : H) (ho : ∀ g, o * j g = j g * o) :
    KilledByDifferences₂ L fun t => v.1 (o * j (AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) t)) := by
  let e : SmoothAlongSubmodule j →ₗ[ℂ] ℝ → ℂ :=
    { toFun := fun v t => v.1 (o * j (AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) t)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine killedByDifferences_of_aeval_eq_zero (dO j (dX 𝕜 μ)) (fun s => rO j (AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) s)) e (fun s => LinearMap.ext fun v => ?_)
    (fun v t => ?_) (fun s v t => ?_) L v (_root_.funext fun t => h _ ⟨o, _, fun a b q => ?_, rfl, ho⟩)
  · rw [Module.End.mul_apply, Module.End.mul_apply, dO_rO_eq_rO_dO_conj]
    congr 3
    rw [Matrix.mul_assoc, show dX 𝕜 μ * (AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) s).val = (AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) s).val * dX 𝕜 μ by
      rw [expG_dX_val_eq_diagonal_exp, dX, diagonal_mul_diagonal, diagonal_mul_diagonal]; simp [mul_comm], ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  · have h1 := AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG (v.2 (o * j (AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) t))) (dX 𝕜 μ) 1
    have h2 : HasDerivAt (fun s => v.1 (o * j (AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) t) * j (1 * AutomorphicRepresentationsGL.matrixExpGL (dX 𝕜 μ) s)))
        (e (dO j (dX 𝕜 μ) v) t) (t - t) := by
      rw [sub_self]; convert h1 using 1; exact lie_one _ _ _ _
    refine (h2.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    show v.1 _ = v.1 _
    rw [one_mul, mul_assoc, ← map_mul, ← AutomorphicRepresentationsGL.Loc.expG_add, add_sub_cancel]
  · show v.1 _ = v.1 _
    rw [mul_assoc, ← map_mul, ← AutomorphicRepresentationsGL.Loc.expG_add]
  · rw [expG_dX_val_eq_diagonal_exp, diagonal_apply_ne _ fun e => q (congrArg _ e)]
variable {D : Type} [AddCommGroup D] [Module ℂ D]
theorem ev_W (φ : D →ₗ[ℂ] SmoothAlongSubmodule j) (T : Module.End ℂ (SmoothAlongSubmodule j)) (hT : ∀ k v, rO j k (T v) = T (rO j k v))
    (h : ∀ d, ∃ c : ℂ, T (φ d) = c • φ d) : ∃ c : ℂ, ∀ v ∈ {v | ∃ k d, v = rO j k (φ d)}, T v = c • v := by
  obtain ⟨c, hc⟩ := one_ev T φ h
  exact ⟨c, by rintro _ ⟨k, d, rfl⟩; rw [← hT, hc, map_smul]⟩
theorem fin_W (φ : D →ₗ[ℂ] SmoothAlongSubmodule j) (μ : Fin n → ℝ) (dec : ∀ x, ∃ o k, x = o * j k ∧ ∀ g, o * j g = j g * o)
    (L : List ℂ) (h : ∀ v ∈ {v | ∃ k d, v = rO j k (φ d)},
      Polynomial.aeval (dO j (dX 𝕜 μ)) (L.map fun x => Polynomial.X - Polynomial.C x).prod v ∈ VanishingOnLevi β j) (d x) :
    KilledByDifferences₂ L fun t => (φ d).1 (j (dG 𝕜 fun a => t * μ a) * x) := by
  obtain ⟨o, k, rfl, ho⟩ := dec x
  convert kil_expG_dX_of_commute μ L _ (h _ ⟨k, d, rfl⟩) o ho using 2 with t
  show _ = (φ d).1 _
  rw [expG_dX_eq_dG_mul, ← mul_assoc, ← ho]
theorem locR (rv : RaiseVan) {j : GL (Fin n) ℝ →* H} (φ : D →ₗ[ℂ] SmoothAlongSubmodule j) (hN : ∀ d, φ d ∈ NN β j)
    (hE : ∀ m d, ∃ c : ℂ, gelfandInvariantTrace (eR j) m (φ d).1 = c • (φ d).1) (μ : Fin n → ℝ)
    (hμ : ∀ a b, β.blk a = β.blk b → μ a = μ b) (dec : ∀ x, ∃ o k, x = o * j k ∧ ∀ g, o * j g = j g * o) :
    ∃ L, ∀ d x, KilledByDifferences₂ L fun t => (φ d).1 (j (dG ℝ fun a => t * μ a) * x) := by
  let g := AddMonoidHom.mk' (dO j) dO_map_add
  obtain ⟨p, p0, hp⟩ := sys (β := β) g dO_commutator (NN β j) (VanishingOnLevi β j) (fun a b v => dO_mem_NN _)
    (fun a b h v hv => (rv n β H).1 j v.1 hv a b h) {v | ∃ k d, v = rO j k (φ d)}
    (by rintro _ ⟨k, d, rfl⟩; exact rO_mem_NN k (hN d))
    (fun m => ev_W φ _ (fun k v => trace_pow_comm_of_conj_intertwining g Complex.ofRealHom (fun c X => dO_map_real_smul c X) _ k (dO_rO_eq_rO_dO_conj k) m v) fun d =>
      (hE m d).imp fun c hc => Subtype.ext ((coe_trace_matrix_pow_apply (eR j) _ (fun _ _ _ => rfl) m _).trans hc)) μ hμ
  obtain ⟨L, hL⟩ := sum_commute_algebraic _ 0 (Commute.zero_right _) (VanishingOnLevi β j) (fun v hv => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((rv n β H).2.2.1 j v.1 hv a a rfl))
    (fun v hv => by simp) _ p0 Polynomial.X_ne_zero hp (fun v hv => by simp)
  exact ⟨L, fin_W (β := β) φ μ dec L (by rw [dO_dX_eq_sum]; rw [add_zero] at hL; exact hL)⟩
section cx
open Complex (I)
variable {j : GL (Fin n) ℂ →* H}
theorem commutator_half_smul_add_smul {A : Type} [Ring A] [Algebra ℂ A] (s s' : ℂ) {x x' y y' z z' : A} (a : x * y - y * x = z)
    (b : x' * y - y * x' = z') (c : x * y' - y' * x = z') (d : x' * y' - y' * x' = ((-1 : ℝ) : ℂ) • z) :
    ((1 / 2 : ℂ) • (x + s • x')) * ((1 / 2 : ℂ) • (y + s' • y')) - ((1 / 2 : ℂ) • (y + s' • y')) * ((1 / 2 : ℂ) • (x + s • x')) =
    (1 / 4 : ℂ) • ((1 - s * s') • z + (s + s') • z') := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  push_cast at d
  linear_combination (norm := module) (1 / 4 : ℂ) • a + (s / 4) • b + (s' / 4) • c + (s * s' / 4) • d
theorem hF_commutator (s s' : ℂ) (X Y : Matrix (Fin n) (Fin n) ℂ) : hF s j X * hF s' j Y - hF s' j Y * hF s j X =
    (1 / 4 : ℂ) • ((1 - s * s') • dO j (X * Y - Y * X) + (s + s') • dO j (I • (X * Y - Y * X))) := by
  have a := dO_commutator (j := j) X Y
  have b := dO_commutator (j := j) (I • X) Y
  have c := dO_commutator (j := j) X (I • Y)
  have d := dO_commutator (j := j) (I • X) (I • Y)
  rw [show I • X * Y - Y * I • X = I • (X * Y - Y * X) by simp [smul_sub]] at b
  rw [show X * I • Y - I • Y * X = I • (X * Y - Y * X) by simp [smul_sub]] at c
  rw [show I • X * I • Y - I • Y * I • X = ((-1 : ℝ) : ℂ) • (X * Y - Y * X) by simp [smul_sub, smul_smul], derivOperator_real_smul] at d
  exact commutator_half_smul_add_smul (A := Module.End ℂ (SmoothAlongSubmodule j)) s s' a b c d
theorem exists_polynomial_aeval_mem_vanishingOnLevi (rv : RaiseVan) (s : ℂ) (hs : s = I ∨ s = -I) (φ : D →ₗ[ℂ] SmoothAlongSubmodule j) (hN : ∀ d, φ d ∈ NN β j)
    (hE : ∀ m d, ∃ c : ℂ, gelfandInvariantTrace (eH s j) m (φ d).1 = c • (φ d).1) (μ : Fin n → ℝ)
    (hμ : ∀ a b, β.blk a = β.blk b → μ a = μ b) : ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ v ∈ {v | ∃ k d, v = rO j k (φ d)},
      Polynomial.aeval (∑ a, (μ a : ℂ) • hF s j (single a a 1)) p v ∈ VanishingOnLevi β j := by
  have h2 : s * s = -1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨τ, t1, t2⟩ : ∃ τ : ℂ →+* ℂ, (∀ r : ℝ, τ r = r) ∧ τ I = -s := by
    rcases hs with rfl | rfl
    · exact ⟨starRingEnd ℂ, fun r => Complex.conj_ofReal r, by simp⟩
    · exact ⟨RingHom.id ℂ, fun r => rfl, by simp⟩
  let g := AddMonoidHom.mk' (hF s j) hF_add
  exact sys (β := β) g (fun X Y => (hF_commutator s s X Y).trans (by
      show _ = hF s j _
      rw [h2, hF]; module)) (NN β j) (VanishingOnLevi β j)
    (fun a b v hv => Submodule.smul_mem _ _ (Submodule.add_mem _ (dO_mem_NN _ hv) (Submodule.smul_mem _ _ (dO_mem_NN _ hv))))
    (fun a b h v hv => (rv n β H).2.1 s j v.1 hv a b h) {v | ∃ k d, v = rO j k (φ d)}
    (by rintro _ ⟨k, d, rfl⟩; exact rO_mem_NN k (hN d))
    (fun m => ev_W φ _ (fun k v => trace_pow_comm_of_conj_intertwining g τ (hF_smul τ t1 t2 h2) _ k (hF_right_translate k) m v) fun d =>
      (hE m d).imp fun c hc => Subtype.ext ((coe_trace_matrix_pow_apply (eH s j) _ (fun _ _ _ => rfl) m _).trans hc)) μ hμ
theorem exists_killedByDifferences_diagonal_complex (rv : RaiseVan) (φ : D →ₗ[ℂ] SmoothAlongSubmodule j) (hN : ∀ d, φ d ∈ NN β j)
    (hE : ∀ s, s = I ∨ s = -I → ∀ m d, ∃ c : ℂ, gelfandInvariantTrace (eH s j) m (φ d).1 = c • (φ d).1) (μ : Fin n → ℝ)
    (hμ : ∀ a b, β.blk a = β.blk b → μ a = μ b) (dec : ∀ x, ∃ o k, x = o * j k ∧ ∀ g, o * j g = j g * o) :
    ∃ L, ∀ d x, KilledByDifferences₂ L fun t => (φ d).1 (j (dG ℂ fun a => t * μ a) * x) := by
  obtain ⟨p, p0, hp⟩ := exists_polynomial_aeval_mem_vanishingOnLevi rv I (.inl rfl) φ hN (hE _ (.inl rfl)) μ hμ
  obtain ⟨q, q0, hq⟩ := exists_polynomial_aeval_mem_vanishingOnLevi rv (-I) (.inr rfl) φ hN (hE _ (.inr rfl)) μ hμ
  have st : ∀ s, ∀ v ∈ VanishingOnLevi β j, (∑ a, (μ a : ℂ) • hF s j (single a a 1)) v ∈ VanishingOnLevi β j := fun s v hv => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((rv n β H).2.2.2 s j v.1 hv a a rfl)
  have cm : ∀ X Y, Commute (hF I j X) (hF (-I) j Y) := fun X Y => by
    have := hF_commutator (j := j) I (-I) X Y
    rw [show 1 - I * -I = 0 by simp, add_neg_cancel, zero_smul, zero_smul, add_zero, smul_zero] at this
    exact LinearMap.ext fun v => sub_eq_zero.1 (LinearMap.congr_fun this v)
  have cm' : Commute (∑ a, (μ a : ℂ) • hF I j (single a a 1)) (∑ a, (μ a : ℂ) • hF (-I) j (single a a 1)) :=
    Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ((cm _ _).smul_right _).smul_left _
  obtain ⟨L, hL⟩ := sum_commute_algebraic _ _ cm' (VanishingOnLevi β j) (st I) (st (-I)) _ p0 q0 hp hq
  refine ⟨L, fin_W (β := β) φ μ dec L ?_⟩
  have e : dO j (dX ℂ μ) = (∑ a, (μ a : ℂ) • hF I j (single a a 1)) + ∑ a, (μ a : ℂ) • hF (-I) j (single a a 1) := by
    rw [dO_dX_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [hF]; module
  rw [e]; exact hL
end cx
end TwistedTraceFormula.S.ArchimedeanLocalInduction
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.ArchimedeanLocalInduction
open LeviLieAction
section gen
variable {n : ℕ} {H : Type} [Group H]
theorem gtr_eigen_left_translate (E : Fin n → Fin n → (H → ℂ) → (H → ℂ)) (p : H)
    (hE : ∀ a b f, E a b (fun x => f (p * x)) = fun x => E a b f (p * x)) (m : ℕ) (f : H → ℂ) {c : ℂ}
    (h : gelfandInvariantTrace E m f = c • f) : gelfandInvariantTrace E m (fun x => f (p * x)) = c • fun x => f (p * x) := by
  have k : ∀ m a b, pw E m a b (fun x => f (p * x)) = fun x => pw E m a b f (p * x) := fun m => by
    induction m with
    | zero => intro a b; simp only [pw]; split_ifs <;> rfl
    | succ m ih => intro a b; funext x; simp only [pw, ih, hE, Finset.sum_apply]
  funext x
  have := congrFun h (p * x)
  simp only [gelfandInvariantTrace, k, Finset.sum_apply] at this ⊢
  exact this
theorem gtr_eigen_smul_add {V : Submodule ℂ (H → ℂ)} (E : Fin n → Fin n → (H → ℂ) → (H → ℂ))
    (A : Matrix (Fin n) (Fin n) (Module.End ℂ V)) (hA : ∀ a b (v : V), (A a b v).1 = E a b v.1) (m : ℕ) {c : ℂ}
    (r : ℂ) {u v : H → ℂ} (hu : u ∈ V) (hv : v ∈ V) (h : gelfandInvariantTrace E m u = c • u) (h' : gelfandInvariantTrace E m v = c • v) :
    gelfandInvariantTrace E m (r • u + v) = c • (r • u + v) := by
  have := coe_trace_matrix_pow_apply E A hA m (r • ⟨u, hu⟩ + ⟨v, hv⟩)
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, coe_trace_matrix_pow_apply E A hA, coe_trace_matrix_pow_apply E A hA, h, h'] at this
  refine this.symm.trans ?_
  module
theorem lie_left {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* H) (X) (p : H) (f : H → ℂ) :
    AutomorphicRepresentationsGL.lieDerivativeAlong j X (fun x => f (p * x)) = fun x => AutomorphicRepresentationsGL.lieDerivativeAlong j X f (p * x) := by
  funext x; simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, mul_assoc]
end gen
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}
variable (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)) (V : Finset (Pl K)) (c : Pl K → ℕ → ℂ) (d : ℕ) {l : UnitaryConverseTheorem.Lev n}
  {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
structure Gd (Φ₀ Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) : Prop where
  cont : Continuous Φ
  eqv : ∀ y p a, UnitaryConverseTheorem.HasLeviComponent₂ l y p → Φ (p * a) = R.B.ρ y (Φ a)
  jinv : ∀ h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K), (∀ v, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) h ∈ J v) →
    ∀ a, Φ (a * ((1, h) : AutomorphicRepresentationsGL.GA K (Fin n))) = Φ a
  hk : ∀ ℓ : R.B.E →L[ℂ] ℂ, HkE V c fun a => ℓ (Φ a)
  finiteDimensionalSpanTranslates : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n))
  smR : ∀ w a (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℝ => ℓ (Φ (a * AutomorphicRepresentationsGL.jR w g))
  smC : ∀ w a (ℓ : R.B.E →L[ℂ] ℂ), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin n) ℂ => ℓ (Φ (a * AutomorphicRepresentationsGL.jC w g))
  kt : ∀ ℓ : R.B.E →L[ℂ] ℂ, KTd d fun a => ℓ (Φ a)
  arR : ∀ w (ℓ : R.B.E →L[ℂ] ℂ) m (e : ℂ), (gelfandInvariantTrace (eR (AutomorphicRepresentationsGL.jR w)) m (fun a => ℓ (Φ₀ a)) = e • fun a => ℓ (Φ₀ a)) →
    gelfandInvariantTrace (eR (AutomorphicRepresentationsGL.jR w)) m (fun a => ℓ (Φ a)) = e • fun a => ℓ (Φ a)
  arC : ∀ s w (ℓ : R.B.E →L[ℂ] ℂ) m (e : ℂ), (gelfandInvariantTrace (eH s (AutomorphicRepresentationsGL.jC w)) m (fun a => ℓ (Φ₀ a)) = e • fun a => ℓ (Φ₀ a)) →
    gelfandInvariantTrace (eH s (AutomorphicRepresentationsGL.jC w)) m (fun a => ℓ (Φ a)) = e • fun a => ℓ (Φ a)
variable {J V c d R} {Φ₀ Φ Ψ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E} {lam : (K →+* ℂ) → Multiset ℂ}
theorem Gd.trans (h : Gd J V c d R Φ₀ Φ) (h0 : TransK J V lam c d Φ₀) : TransK J V lam c d Φ := by
  refine ⟨⟨h.jinv, h.hk, fun τ ℓ => ?_, h.finiteDimensionalSpanTranslates, h.smR, h.smC⟩, h.kt⟩
  have := h0.1.arch τ ℓ
  unfold HasGelfandEigenvalues at this ⊢
  split_ifs at this ⊢ with q
  · intro m
    obtain ⟨e, u, a, f, b, c, x, y, z⟩ := this m
    exact ⟨e, u, a, f, b, c, x, y, h.arR _ _ _ _ z⟩
  all_goals
    intro m
    obtain ⟨u, a, f, b, c, x, y, z⟩ := this m
    exact ⟨u, a, f, b, c, x, y, h.arC _ _ _ _ _ z⟩
theorem Gd.lc (r : ℂ) (h : Gd J V c d R Φ₀ Φ) (h' : Gd J V c d R Φ₀ Ψ) : Gd J V c d R Φ₀ (r • Φ + Ψ) := by
  have e : ∀ ℓ : R.B.E →L[ℂ] ℂ, (fun a => ℓ ((r • Φ + Ψ) a)) = r • (fun a => ℓ (Φ a)) + fun a => ℓ (Ψ a) := fun ℓ => by
    funext a; simp
  refine ⟨(h.cont.const_smul r).add h'.cont, fun y p a q => by simp [h.eqv y p a q, h'.eqv y p a q],
    fun x q a => by simp [h.jinv x q, h'.jinv x q], fun ℓ v hv k hk a => ?_, ?_, fun w a ℓ => ?_, fun w a ℓ => ?_,
    fun ℓ a => ?_, fun w ℓ m x q => ?_, fun s w ℓ m x q => ?_⟩
  · have f := UnitaryTraceComparison.Gl.finite_doubleCoset_of_compact_open (SymplecticTransfer.integralGLSubgroup_open (v := v) (ι := Fin n)) SymplecticTransfer.integralGLSubgroup_compact (UnitaryTraceFormula.tk v n k)
    have a1 := h.hk ℓ v hv k hk a
    have a2 := h'.hk ℓ v hv k hk a
    simp only [hR, finsum_mem_eq_finite_toFinset_sum _ f] at a1 a2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      a1, a2]
    ring
  · have := h.finiteDimensionalSpanTranslates
    have := h'.finiteDimensionalSpanTranslates
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n) ⊔
      Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Ψ) '' ArchimedeanMaximalCompactSet K n)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.add_mem_sup (Submodule.smul_mem _ r (Submodule.subset_span ⟨k, hk, rfl⟩))
      (Submodule.subset_span ⟨k, hk, rfl⟩)
  · convert AutomorphicRepresentationsGL.Loc.smoothG_add₂ (AutomorphicRepresentationsGL.Loc.smoothG_smul r (h.smR w a ℓ)) (h'.smR w a ℓ) using 1; funext g; simp
  · convert AutomorphicRepresentationsGL.Loc.smoothG_add₂ (AutomorphicRepresentationsGL.Loc.smoothG_smul r (h.smC w a ℓ)) (h'.smC w a ℓ) using 1; funext g; simp
  · obtain ⟨P, p1, p2⟩ := h.kt ℓ a
    obtain ⟨Q, q1, q2⟩ := h'.kt ℓ a
    refine ⟨r • P + Q, (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_smul_le _ _).trans p1) q1), fun k hk => ?_⟩
    have a1 := p2 k hk
    have a2 := q2 k hk
    simp only at a1 a2
    simp [a1, a2]
  · rw [e]
    exact gtr_eigen_smul_add (V := SmoothAlongSubmodule (AutomorphicRepresentationsGL.jR w)) _ (of fun a b => dO _ (single a b 1)) (fun _ _ _ => rfl) m r
      (fun a => h.smR w a ℓ) (fun a => h'.smR w a ℓ) (h.arR w ℓ m x q) (h'.arR w ℓ m x q)
  · rw [e]
    exact gtr_eigen_smul_add (V := SmoothAlongSubmodule (AutomorphicRepresentationsGL.jC w)) _ (of fun a b => hF s _ (single a b 1)) (fun _ _ _ => rfl) m r
      (fun a => h.smC w a ℓ) (fun a => h'.smC w a ℓ) (h.arC s w ℓ m x q) (h'.arC s w ℓ m x q)
theorem Gd.left (h : Gd J V c d R Φ₀ Φ) (p : AutomorphicRepresentationsGL.GA K (Fin n)) (p2 : p.2 = 1)
    (hp : ∀ y q, UnitaryConverseTheorem.HasLeviComponent₂ l y q → UnitaryConverseTheorem.HasLeviComponent₂ l y (p * q * p⁻¹)) : Gd J V c d R Φ₀ fun x => Φ (p * x) := by
  refine ⟨h.cont.comp (continuous_const_mul p), fun y q a hq => ?_, fun x q a => by rw [← mul_assoc, h.jinv x q],
    fun ℓ v hv k hk a => ?_, ?_, fun w a ℓ => by simpa only [mul_assoc] using h.smR w (p * a) ℓ,
    fun w a ℓ => by simpa only [mul_assoc] using h.smC w (p * a) ℓ,
    fun ℓ a => by simpa only [mul_assoc] using h.kt ℓ (p * a), fun w ℓ m x q => ?_, fun s w ℓ m x q => ?_⟩
  · rw [← h.eqv y _ _ (hp y q hq)]; congr 1; group
  · have := h.hk ℓ v hv k hk (p * a)
    simp only [Prod.snd_mul, p2, one_mul] at this
    refine Eq.trans ?_ this
    congr 1; funext x
    exact congrArg (fun z => ℓ (Φ z)) (Prod.ext rfl (by simp [p2]))
  · have := h.finiteDimensionalSpanTranslates
    let T : (AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) := LinearMap.funLeft ℂ _ (p * ·)
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k Φ) '' ArchimedeanMaximalCompactSet K n)).map T)
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, funext fun x => congrArg Φ (mul_assoc _ _ _)⟩
  · exact gtr_eigen_left_translate _ p (fun a b f => lie_left _ _ p f) m _ (h.arR w ℓ m x q)
  · exact gtr_eigen_left_translate _ p (fun a b f => by simp only [eH, lie_left]; rfl) m _ (h.arC s w ℓ m x q)
def RegularFunctionSubmodule (h : Gd J V c d R Φ₀ Φ₀) : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) where
  carrier := {Φ | Gd J V c d R Φ₀ Φ}
  add_mem' := fun a b => by simpa using a.lc 1 b
  zero_mem' := by simpa using h.lc (-1) h
  smul_mem' := fun r x a => by simpa using a.lc r (h.lc (-1) h)
def aT (l : UnitaryConverseTheorem.Lev n) (T : (AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K) × Fin l.β.r → ℝ) : AutomorphicRepresentationsGL.GA K (Fin n) :=
  ((fun w => dG ℝ fun a => T (.inl w, l.β.blk a), fun w => dG ℂ fun a => T (.inr w, l.β.blk a)), 1)
theorem aT_add (S T) : aT (K := K) l (S + T) = aT l S * aT l T :=
  Prod.ext (Prod.ext (funext fun w => dG_add_eq_mul₂ _ _) (funext fun w => dG_add_eq_mul₂ _ _)) (one_mul _).symm
theorem aT_zero : aT (K := K) l 0 = 1 := by simpa using aT_add (K := K) (l := l) 0 0
theorem aT_diag (T) : ∃ δ : Fin l.β.r → LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K, (LocalHarmonicAnalysis.FlathNumberField.jG (aT (K := K) l T)).val = diagonal fun a => δ (l.β.blk a) := by
  refine ⟨fun i => ((fun w => NormedSpace.exp (T (.inl w, i)), fun w => NormedSpace.exp ((T (.inr w, i) : ℝ) : ℂ)), 1), ?_⟩
  ext1 a b
  show (((fun w => (dG ℝ fun a => T (.inl w, l.β.blk a)).val a b, fun w => (dG ℂ fun a => T (.inr w, l.β.blk a)).val a b),
    (1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) a b) : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) = _
  simp only [dG_val_eq_diagonal_exp, diagonal_apply, one_apply]
  split_ifs <;> rfl
theorem aT_conj (T) (y q) (h : UnitaryConverseTheorem.HasLeviComponent₂ l y q) : UnitaryConverseTheorem.HasLeviComponent₂ l y (aT (K := K) l T * q * (aT l T)⁻¹) := by
  have i : (aT (K := K) l T)⁻¹ = aT l (-T) := inv_eq_of_mul_eq_one_right (by rw [← aT_add, add_neg_cancel, aT_zero])
  obtain ⟨δ, e⟩ := aT_diag (K := K) (l := l) T
  obtain ⟨δ', e'⟩ := aT_diag (K := K) (l := l) (-T)
  have o : ∀ a, δ (l.β.blk a) * δ' (l.β.blk a) = 1 := fun a => by
    have := congrArg (fun g => (LocalHarmonicAnalysis.FlathNumberField.jG g).val a a) (mul_inv_cancel (aT (K := K) l T))
    simpa [i, e, e'] using this
  have v : ∀ a b, (LocalHarmonicAnalysis.FlathNumberField.jG (aT (K := K) l T * q * (aT l T)⁻¹)).val a b =
      δ (l.β.blk a) * (LocalHarmonicAnalysis.FlathNumberField.jG q).val a b * δ' (l.β.blk b) := fun a b => by
    rw [i, map_mul, map_mul, Units.val_mul, Units.val_mul, e, e', mul_diagonal, diagonal_mul]
  refine ⟨fun a b hab => by rw [v, h.1 a b hab, mul_zero, zero_mul], fun i a b => ?_⟩
  rw [v, ← h.2 i a b, b.2.trans a.2.symm, mul_right_comm, o, one_mul]
end TwistedTraceFormula.S.ArchimedeanLocalInduction
end
end
