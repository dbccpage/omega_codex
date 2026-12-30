module
public import Gln.AbcConjecture.NumberFields.Preliminaries.Analysis.HolomorphicRing
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.Preliminaries₃

open TopologicalSpace

variable {ι : Type}

private theorem derivation_aeval [Fintype ι] {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (f : ι → A)
    (P : MvPolynomial ι ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem totalDegree_pderiv_lt {P : MvPolynomial ι ℂ} {s : ι} (h : MvPolynomial.pderiv s P ≠ 0) :
    (MvPolynomial.pderiv s P).totalDegree < P.totalDegree := by
  have key : ∀ m ∈ (MvPolynomial.pderiv s P).support, (m.sum fun _ e => e) < P.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single s 1 ∈ P.support := MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
    have hle := MvPolynomial.le_totalDegree hm'
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h)
  rw [MvPolynomial.totalDegree]
  exact (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (key m hm))).2 key

private theorem exists_pderiv_ne_zero {P : MvPolynomial ι ℂ} (h : P.totalDegree ≠ 0) :
    ∃ s, MvPolynomial.pderiv s P ≠ 0 := by
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ P.support, m ≠ 0 := by
    by_contra! H
    refine h (Nat.eq_zero_of_le_zero ?_)
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm => by simp [H m hm]
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra! H
    exact hm0 (Finsupp.ext H)
  refine ⟨s, fun h0 => ?_⟩
  have hle : Finsupp.single s 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs)
  have hc := congrArg (fun q : MvPolynomial ι ℂ => q.coeff (m - Finsupp.single s 1)) h0
  rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le hle, AddMonoidAlgebra.coeff_zero] at hc
  exact mul_ne_zero (MvPolynomial.mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) hc

private theorem eq_zero_of_mul_eq_zero [Fintype ι] {U : Opens (ι → ℂ)} (hU : IsPreconnected (U : Set (ι → ℂ)))
    {a b : smoothRing U} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : U, a.1 x ≠ 0 := by
    by_contra! H
    exact ha (Subtype.ext (funext H))
  set S : Set (ι → ℂ) := {y | ∀ᶠ z in nhds y, smoothRing.extend b z = 0} with hS
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hxS : (x : ι → ℂ) ∈ S := by
    have hc : ContinuousAt (smoothRing.extend a) x := (smoothRing.differentiableAt_extend a x.2).continuousAt
    have hax : smoothRing.extend a x ≠ 0 := by rwa [smoothRing.extend_coe]
    filter_upwards [hc.eventually_ne hax, U.isOpen.mem_nhds x.2] with z hz hzU
    have h1 : a.1 ⟨z, hzU⟩ * b.1 ⟨z, hzU⟩ = 0 := congrArg (fun k : smoothRing U => k.1 ⟨z, hzU⟩) h
    have e1 := smoothRing.extend_coe a ⟨z, hzU⟩
    have e2 := smoothRing.extend_coe b ⟨z, hzU⟩
    change smoothRing.extend a z = _ at e1
    change smoothRing.extend b z = _ at e2
    rw [← e1, ← e2] at h1
    exact (mul_eq_zero.1 h1).resolve_left hz
  set T : Set (ι → ℂ) := {y | y ∈ U ∧ y ∉ S} with hT
  have hTo : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hyS⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.isOpen y hyU
    refine ⟨r, hr, fun z hz => ⟨hrU hz, fun hzS => hyS ?_⟩⟩
    let B : Opens (ι → ℂ) := ⟨Metric.ball y r, Metric.isOpen_ball⟩
    have hBU : Set.MapsTo id (B : Set (ι → ℂ)) U := fun w hw => hrU hw
    have hev : ∀ᶠ w in nhds (⟨z, hz⟩ : B), smoothRing.extend b w.1 = 0 :=
      (continuous_subtype_val.continuousAt (x := (⟨z, hz⟩ : B))).eventually hzS
    have hg0 : smoothRing.pullback id contDiffOn_id hBU b = 0 :=
      smoothRing.eq_zero_of_eventually_eq_zero (convex_ball y r) _ ⟨z, hz⟩ (by
        filter_upwards [hev] with w hw
        exact (smoothRing.extend_coe b ⟨w.1, hBU w.2⟩).symm.trans hw)
    filter_upwards [Metric.ball_mem_nhds y hr] with w hw
    have hw0 : b.1 ⟨w, hrU hw⟩ = 0 :=
      congrArg (fun k : smoothRing B => k.1 ⟨w, hw⟩) hg0
    exact (smoothRing.extend_coe b ⟨w, hrU hw⟩).trans hw0
  have hall : ∀ y ∈ (U : Set (ι → ℂ)), y ∈ S := by
    by_contra! H
    obtain ⟨y, hyU, hyS⟩ := H
    obtain ⟨z, -, hzS, hzT⟩ := hU S T hSo hTo
      (fun w hw => by
        by_cases hwS : w ∈ S
        exacts [Or.inl hwS, Or.inr ⟨hw, hwS⟩])
      ⟨x, x.2, hxS⟩ ⟨y, hyU, hyU, hyS⟩
    exact hzT.2 hzS
  apply Subtype.ext
  funext y
  change b.1 y = 0
  rw [← smoothRing.extend_coe]
  exact (hall y y.2).self_of_nhds

theorem smoothRing.algebraicIndependent_of_jacobian_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : TopologicalSpace.Opens (ι → ℂ)} (hU : IsPreconnected (U : Set (ι → ℂ))) {f : ι → smoothRing U}
    (hf : smoothRing.jacobian f ≠ 0) : AlgebraicIndependent ℂ f := by
  classical
  rw [algebraicIndependent_iff]
  by_contra! H
  obtain ⟨P₀, hP₀f, hP₀⟩ := H
  have hex : ∃ n, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ MvPolynomial.aeval f P = 0 ∧ P.totalDegree = n :=
    ⟨_, P₀, hP₀, hP₀f, rfl⟩
  obtain ⟨P, hP, hPf, hPn⟩ := Nat.find_spec hex
  have hmin : ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → MvPolynomial.aeval f Q = 0 → Nat.find hex ≤ Q.totalDegree :=
    fun Q hQ hQf => Nat.find_min' hex ⟨Q, hQ, hQf, rfl⟩
  have hdeg : P.totalDegree ≠ 0 := by
    intro h0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0
    have hc : P.coeff 0 ≠ 0 := fun hc => hP (by rw [hC, hc, map_zero])
    rw [hC, MvPolynomial.aeval_C] at hPf
    have h1 : (1 : smoothRing U) = 0 := by
      rw [← map_one (algebraMap ℂ (smoothRing U)), ← inv_mul_cancel₀ hc, map_mul, hPf, mul_zero]
    exact hf (by rw [← mul_one (smoothRing.jacobian f), h1, mul_zero])
  obtain ⟨s, hs⟩ := exists_pderiv_ne_zero hdeg
  have hv : MvPolynomial.aeval f (MvPolynomial.pderiv s P) ≠ 0 := fun h0 => by
    have h1 := hmin _ hs h0
    have h2 := totalDegree_pderiv_lt hs
    omega
  let J : Matrix ι ι (smoothRing U) := Matrix.of fun s t : ι => smoothRing.derivation U (Pi.single t 1) (f s)
  have hker : J.transpose.mulVec (fun s => MvPolynomial.aeval f (MvPolynomial.pderiv s P)) = 0 := by
    funext t
    rw [Matrix.mulVec_transpose]
    simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, Pi.zero_apply]
    rw [← derivation_aeval, hPf, map_zero]
  have hdet := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker (i := s)
    (mem_nonZeroDivisors_iff_right.2 fun a ha => eq_zero_of_mul_eq_zero hU (by rw [mul_comm]; exact ha) hv)
  rw [Matrix.det_transpose] at hdet
  exact hf hdet

end AbcNumberFields.Preliminaries₃
