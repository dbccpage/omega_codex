import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HighestWeightMinors
noncomputable section
open Matrix Finset MvPolynomial
namespace ArtinSoluble.L.Loc
namespace Highest
variable {N n : ℕ} {R S : Type} [CommRing R] [CommRing S]

local notation "Pol" => MvPolynomial (Fin N × Fin N) ℤ
local notation "Mat" => Matrix (Fin N) (Fin N) ℤ

theorem map_evalMat (f : R →+* S) (g : Matrix (Fin N) (Fin N) R) (Q : Pol) : f (evalMat g Q) = evalMat (g.map f) Q := by
  induction Q using MvPolynomial.induction_on <;> simp_all [evalMat, -coe_eval₂Hom]

@[simp] theorem evalMat_X (g : Matrix (Fin N) (Fin N) R) (e) : evalMat g (X e) = g e.1 e.2 := by simp [evalMat]

theorem evalMat_ext {Q Q' : Pol} (h : ∀ x : Mat, evalMat x Q = evalMat x Q') : Q = Q' :=
  MvPolynomial.funext fun x => h (.of fun i j => x (i, j))

irreducible_def tr (g : Mat) : Pol →+* Pol := evalMat (mvPolynomialX (Fin N) (Fin N) ℤ * g.map C)

theorem evalMat_tr (x g : Mat) (Q : Pol) : evalMat x (tr g Q) = evalMat (x * g) Q := by
  rw [tr_def, map_evalMat]; congr 2; ext i j; simp [mul_apply]

theorem homog_evalMat {σ : Type} {g : Matrix (Fin N) (Fin N) (MvPolynomial σ R)} (hg : ∀ i j, (g i j).IsHomogeneous 1) {Q : Pol}
    (h : Q.IsHomogeneous n) : (evalMat g Q).IsHomogeneous n := by
  simpa [evalMat] using h.eval₂ (Int.castRingHom _) (fun e => g e.1 e.2) (fun r => by simpa using isHomogeneous_C σ (r : R)) fun e => hg _ _

theorem homog_tr (g : Mat) {Q : Pol} (h : Q.IsHomogeneous n) : (tr g Q).IsHomogeneous n := by
  rw [tr_def]
  refine homog_evalMat (fun i j => ?_) h
  simp only [mul_apply, map_apply, mvPolynomialX_apply, mul_comm (X _)]
  exact IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ _

theorem exists_coeff (φ : Pol →ₗ[ℤ] ℤ) {f : Pol} (h : f.IsHomogeneous n) :
    ∃ Q : Pol, Q.IsHomogeneous n ∧ ∀ g : Mat, evalMat g Q = φ (tr g f) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : MvPolynomial (Fin N × Fin N) Pol, μ = evalMat (.of fun i j => ∑ k, C (X (i, k)) * X (k, j)) f := ⟨_, rfl⟩
  have h1 : μ.IsHomogeneous n := by
    rw [hμ]
    refine homog_evalMat (fun i j => ?_) h
    rw [of_apply]
    exact IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ _
  refine ⟨∑ m ∈ μ.support, monomial m (φ (μ.coeff m)), IsHomogeneous.sum _ _ _ fun m hm => ?_, fun g => ?_⟩
  · exact isWeightedHomogeneous_monomial _ _ _ (h1 (mem_support_iff.1 hm))
  · have h2 : tr g f = eval (fun e => C (g e.1 e.2)) μ := by
      rw [hμ, map_evalMat, tr_def]; congr 2; refine Matrix.ext fun i j => ?_; simp [mul_apply]
    rw [h2, eval_eq, map_sum, map_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [← map_pow, ← map_prod]
    rw [mul_comm, ← smul_eq_C_mul, map_smul]
    simp [evalMat, Finsupp.prod, mul_comm]

theorem exists_saturation (L : Submodule ℤ Pol) (hL : L ≤ homogeneousSubmodule _ ℤ n) :
    ∃ (r : ℕ) (f : Fin r → Pol) (φ : Fin r → Pol →ₗ[ℤ] ℤ), (∀ u, (f u).IsHomogeneous n) ∧
      (∀ u v, φ u (f v) = if v = u then 1 else 0) ∧ (∀ x ∈ L, ∑ u, φ u x • f u = x) ∧ ∀ u, ∃ a : ℤ, a ≠ 0 ∧ a • f u ∈ L := by
  set H := homogeneousSubmodule (Fin N × Fin N) ℤ n
  have : Module.Finite ℤ H := Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ _)
  obtain ⟨r, s⟩ := (L.comap H.subtype).smithNormalForm (Module.finBasis ℤ H)
  let π : Pol →ₗ[ℤ] H := (homogeneousComponent n).codRestrict H (homogeneousComponent_mem n)
  have hπ : ∀ x : H, π x = x := fun x => Subtype.ext ((homogeneousComponent_of_mem x.2).trans (if_pos rfl))
  have hδ : ∀ u v, (s.bM.coord (s.f u) ∘ₗ π) (s.bM (s.f v)) = if v = u then 1 else 0 := fun u v => by
    simp [hπ, Finsupp.single_apply]
  refine ⟨r, fun u => s.bM (s.f u), fun u => s.bM.coord (s.f u) ∘ₗ π, fun u => (s.bM _).2, hδ, fun x hx => ?_, fun u => ⟨s.a u, ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ : ∃ c : Fin r → ℤ, ∑ u, c u • (s.bM (s.f u) : Pol) = x := by
      have := congrArg (fun y => y.1.1) (s.bN.sum_repr ⟨⟨x, hL hx⟩, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, s.snf, smul_smul] at this
      exact ⟨_, this⟩
    simp only [map_sum, map_smul, hδ]
    simp
  · exact fun h => s.bN.ne_zero u (Subtype.ext (by simp [s.snf, h]))
  · have := (s.bN u).2
    rwa [s.snf] at this

structure IsRep {r : ℕ} (D : Mat → ℤ) (F : Mat → Fin r → ℤ) (ρ : Mat → Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℤ) : Prop where
  mul : ∀ x g, F x ᵥ* ρ g = F (x * g)
  inj : ∀ c c', (∀ x, F x ⬝ᵥ c = F x ⬝ᵥ c') → c = c'
  vec : ∀ x, F x ⬝ᵥ v = D x
  gen : ∀ a, (∀ g, a ⬝ᵥ ρ g *ᵥ v = 0) → a = 0

theorem exists_isRep {D : Pol} (hD : D.IsHomogeneous n) : ∃ (r : ℕ) (F : _) (P : Matrix (Fin r) (Fin r) Pol) (v : _),
    (∀ u v, (P u v).IsHomogeneous n) ∧ IsRep (fun x => evalMat x D) F (fun g => P.map (evalMat g)) v := by
  set L := Submodule.span ℤ (Set.range fun g : Mat => tr g D)
  have hL : ∀ g, L ≤ L.comap (tr g).toAddMonoidHom.toIntLinearMap := fun g => Submodule.span_le.2 <| by
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, evalMat_ext fun x => by simp [evalMat_tr, mul_assoc]⟩
  have hDL : D ∈ L := Submodule.subset_span ⟨1, evalMat_ext fun x => by simp [evalMat_tr]⟩
  obtain ⟨r, f, φ, hf, hδ, hsum, hsat⟩ := exists_saturation (n := n) L <| Submodule.span_le.2 <| by
    rintro _ ⟨g, rfl⟩
    exact homog_tr g hD
  choose P hP hPe using fun u v => exists_coeff (φ u) (hf v)
  have htr : ∀ g v, ∑ u, φ u (tr g (f v)) • f u = tr g (f v) := fun g v => by
    obtain ⟨a, ha, h⟩ := hsat v
    have := hsum (tr g (a • f v)) (hL g h)
    simp only [map_zsmul, smul_assoc, ← smul_sum] at this
    exact smul_right_injective _ ha this
  refine ⟨r, fun x u => evalMat x (f u), .of P, fun u => φ u D, hP, fun x g => ?_, fun c c' h => ?_, fun x => ?_, fun a h => ?_⟩
  · ext v
    rw [← evalMat_tr, ← htr]
    simp [vecMul, dotProduct, hPe, mul_comm]
  · have : ∑ u, c u • f u = ∑ u, c' u • f u := evalMat_ext fun x => by simpa [dotProduct, mul_comm] using h x
    ext u
    simpa [-zsmul_eq_mul, hδ] using congrArg (φ u) this
  · conv_rhs => rw [← hsum D hDL]
    simp [dotProduct, mul_comm]
  · have : L ≤ LinearMap.ker (∑ u, a u • φ u) := Submodule.span_le.2 <| by
      rintro _ ⟨g, rfl⟩
      refine Eq.trans ?_ (h g)
      conv_lhs => rw [← hsum D hDL]
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
      simp [-zsmul_eq_mul, dotProduct, mulVec, hPe, mul_comm]
    ext u
    obtain ⟨b, hb, h⟩ := hsat u
    simpa [-zsmul_eq_mul, hδ, hb] using this h

namespace IsRep
variable {r : ℕ} {D : Matrix (Fin N) (Fin N) ℤ → ℤ} {F : Matrix (Fin N) (Fin N) ℤ → Fin r → ℤ}
  {ρ : Matrix (Fin N) (Fin N) ℤ → Matrix (Fin r) (Fin r) ℤ} {v : Fin r → ℤ} (h : IsRep D F ρ v)
include h

theorem ext {A B : Matrix (Fin r) (Fin r) ℤ} (e : ∀ x, F x ᵥ* A = F x ᵥ* B) : A = B :=
  ext_iff_mulVec.2 fun c => h.inj _ _ fun x => by rw [dotProduct_mulVec, dotProduct_mulVec, e]

theorem eq_zero {A : Matrix (Fin r) (Fin r) ℤ} (e : ∀ g, A *ᵥ ρ g *ᵥ v = 0) : A = 0 :=
  funext fun u => h.gen _ fun g => congrFun (e g) u

theorem map_one : ρ 1 = 1 := h.ext fun x => by simp [h.mul]

theorem map_mul (g g') : ρ (g * g') = ρ g * ρ g' := h.ext fun x => by simp only [← vecMul_vecMul, h.mul, mul_assoc]

theorem dot (x g) : F x ⬝ᵥ ρ g *ᵥ v = D (x * g) := by rw [dotProduct_mulVec, h.mul, h.vec]

theorem indep {P : Matrix (Fin r) (Fin r) Pol} (hP : ∀ g, ρ g = P.map (evalMat g)) {e : ℕ}
    (key : ∀ x g : Mat, ∃ q : Polynomial ℤ, (∀ s, q.eval s = D (x * cochar N s * g)) ∧ q.coeff e = D x * D g) :
    LinearIndependent ℤ fun i : Fin r × Fin r => P i.1 i.2 := by
  let T := P.map (evalMat (cochar N (Polynomial.X : Polynomial ℤ)))
  have hT : ∀ s u w, (T u w).eval s = ρ (cochar N s) u w := fun s u w => by
    rw [hP, ← Polynomial.coe_evalRingHom]
    refine (map_evalMat _ _ _).trans ?_
    simp [cochar]
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin r) (Fin r) ℤ, ∀ (A : Matrix (Fin r) (Fin r) ℤ) (q : Polynomial ℤ),
      (∀ s, q.eval s = trace (A * ρ (cochar N s))) → q.coeff e = trace (A * E) := by
    refine ⟨T.map (·.coeff e), fun A q hq => ?_⟩
    rw [show q = ∑ u, ∑ w, A u w • T w u from Polynomial.funext fun s => by
      simp [hq, Polynomial.eval_finset_sum, hT, trace, mul_apply]]
    simp [trace, mul_apply]
  have tv : ∀ (a b : Fin r → ℤ) (A : Matrix (Fin r) (Fin r) ℤ), trace (vecMulVec b a * A) = a ⬝ᵥ A *ᵥ b := fun a b A => by
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have h1 : E = vecMulVec v (F 1) := sub_eq_zero.1 <| h.eq_zero fun g => by
    rw [sub_mulVec, sub_eq_zero]
    refine h.inj _ _ fun x => ?_
    obtain ⟨q, hq, hc⟩ := key x g
    rw [← tv, ← hE _ q fun s => by rw [hq, tv, dotProduct_mulVec, h.mul, h.dot], hc, vecMulVec_mulVec, dotProduct_smul, h.vec, h.dot]
    simp
  refine Fintype.linearIndependent_iff.2 fun a ha => ?_
  let A : Matrix (Fin r) (Fin r) ℤ := .of fun u w => a (w, u)
  have hA : ∀ g, trace (A * ρ g) = 0 := fun g => by
    simpa [trace, mul_apply, hP, A, Fintype.sum_prod_type_right] using congrArg (evalMat g) ha
  have : A = 0 := h.eq_zero fun g => h.inj _ _ fun x => by
    have := hE (ρ x * (A * ρ g)) 0 fun s => by
      rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, ← h.map_mul, ← h.map_mul, hA, Polynomial.eval_zero]
    rw [trace_mul_comm, h1, tv, ← mulVec_mulVec, dotProduct_mulVec, h.mul] at this
    simpa using this.symm
  exact fun i => congrFun (congrFun this i.2) i.1

end IsRep

variable {d : Type} [Fintype d] [DecidableEq d]

omit [Fintype d] [DecidableEq d] in
theorem map_map_evalMat (P : Matrix d d Pol) (f : R →+* S) (g : Matrix (Fin N) (Fin N) R) :
    (P.map (evalMat g)).map f = P.map (evalMat (g.map f)) := Matrix.ext fun _ _ => map_evalMat _ _ _

omit [DecidableEq d] in
theorem mul_of_int {P : Matrix d d Pol} (H : ∀ g h : Mat, P.map (evalMat (g * h)) = P.map (evalMat g) * P.map (evalMat h))
    (g h : Matrix (Fin N) (Fin N) R) : P.map (evalMat (g * h)) = P.map (evalMat g) * P.map (evalMat h) := by
  let U (b : Bool) : Matrix (Fin N) (Fin N) (MvPolynomial (Bool × Fin N × Fin N) ℤ) := .of fun i j => X (b, i, j)
  have : P.map (evalMat (U true * U false)) = P.map (evalMat (U true)) * P.map (evalMat (U false)) :=
    Matrix.ext fun u v => MvPolynomial.funext fun x => by
      have := H ((U true).map (eval x)) ((U false).map (eval x))
      simp only [← Matrix.map_mul, ← map_map_evalMat] at this
      exact congrFun (congrFun this u) v
  let f := eval₂Hom (Int.castRingHom R) fun e : Bool × Fin N × Fin N => (bif e.1 then g else h) e.2.1 e.2.2
  have hU : ∀ b, (U b).map f = bif b then g else h := fun b => by ext; simp [U, f]
  simpa only [Matrix.map_mul, map_map_evalMat, hU, cond_true, cond_false] using congrArg (·.map f) this

omit [DecidableEq d] in
theorem vec_of_int {P : Matrix d d Pol} {v : d → ℤ} {w : Fin N → ℕ}
    (H : ∀ g : Mat, g.BlockTriangular id → P.map (evalMat g) *ᵥ v = (∏ i, g i i ^ w i) • v)
    (g : Matrix (Fin N) (Fin N) R) (hg : g.BlockTriangular id) :
    P.map (evalMat g) *ᵥ (fun u => (v u : R)) = (∏ i, g i i ^ w i) • fun u => (v u : R) := by
  let U : Matrix (Fin N) (Fin N) Pol := .of fun i j => if j < i then 0 else X (i, j)
  have hU : U.BlockTriangular id := fun i j h => if_pos h
  have hUg : U.map (evalMat g) = g := by
    ext i j
    by_cases h : j < i
    · simp [U, h, hg h]
    · simp [U, h]
  ext u
  have : ∑ k, evalMat U (P u k) * (v k : Pol) = (∏ i, U i i ^ w i) * (v u : Pol) := evalMat_ext fun x => by
    simpa [map_evalMat, mulVec, dotProduct] using congrFun (H _ (hU.map (evalMat x))) u
  rw [← hUg]
  simpa [map_evalMat, mulVec, dotProduct] using congrArg (evalMat g) this

theorem exists_diffs (w : Fin (n + 1) → ℕ) (h : ∀ i : Fin n, w i.succ ≤ w i.castSucc) :
    ∃ m : Fin (n + 1) → ℕ, ∀ i, ∑ k ∈ Ici i, m k = w i := by
  refine ⟨Fin.lastCases (w (.last n)) fun i => w i.castSucc - w i.succ, Fin.reverseInduction ?_ fun i ih => ?_⟩
  · rw [show Ici (Fin.last n) = {Fin.last n} by ext; simp]; simp
  · rw [Ici_eq_cons_Ioi, sum_cons, show Ioi i.castSucc = Ici i.succ by ext; simp [Fin.castSucc_lt_iff_succ_le], ih]
    simp [h]

end Highest

open Highest in
theorem Weight.exists_wt {N : ℕ} (hN : 0 < N) (wt : Fin N → ℤ) (anti : StrictAnti wt) : ∃ 𝒱 : Weight N, 𝒱.wt = wt := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN.ne'
  have ha : Antitone fun i => wt i + (i : ℕ) := Fin.antitone_iff_succ_le.2 fun i => by
    have := anti (Fin.castSucc_lt_succ (i := i)); simp; omega
  obtain ⟨m, hm⟩ := exists_diffs (fun i => (wt i + (i : ℕ) - (wt (.last n) + n)).toNat) fun i =>
    Int.toNat_le_toNat (sub_le_sub_right (ha (Fin.castSucc_le_succ i)) _)
  obtain ⟨r, F, P, v, hP, h⟩ := exists_isRep (top_homog m)
  have e : ∀ x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, evalMat x (top m (mvPolynomialX _ _ ℤ)) = top m x := fun x => by
    rw [Highest.map_top]; congr 1; ext; simp
  simp only [e] at h
  obtain ⟨c, hc⟩ := top_cochar (R := ℤ) m
  refine ⟨{ wt, anti, low := wt (.last n), d := Fin r, poly := P, hw := fun i => ∑ k ∈ Ici i, m k, homog := hP, vec := v
            isLeast := ⟨⟨_, rfl⟩, Set.forall_mem_range.2 fun i => anti.antitone i.le_last⟩
            poly_one := fun R _ => ?_, poly_mul := fun R _ => mul_of_int h.map_mul, indep := h.indep (fun _ => rfl) hc
            highestWeightEq := fun i => ?_, vec_ne := ?_, poly_vec := fun R _ => vec_of_int fun g hg => ?_ }, rfl⟩
  · have := congrArg (·.map (Int.castRingHom R)) h.map_one
    simp only [map_map_evalMat] at this
    simpa using this
  · have := ha i.le_last
    rw [hm]; simp only [Fin.val_last] at this; omega
  · rintro rfl
    simpa [top_upper m blockTriangular_one] using h.vec 1
  · refine h.inj _ _ fun x => ?_
    rw [h.dot, dotProduct_smul, h.vec, top_mul_upper m x hg, top_upper m hg, smul_eq_mul, mul_comm]

end ArtinSoluble.L.Loc
