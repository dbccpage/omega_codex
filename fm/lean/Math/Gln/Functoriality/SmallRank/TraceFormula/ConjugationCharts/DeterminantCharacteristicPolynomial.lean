import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.NormedAlgebra
section
open scoped TensorProduct
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] [FiniteDimensional K A] {n : ℕ}
theorem Alg.good {L : Type} [CommRing L] [Algebra K L] {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} (h : Alg j y π) :
    Good (j.toLinearMap ∘ₗ π) (ConjugationCharts.ad K (j y)) := by
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, h.inj⟩
  · simp [h.pj]
  · simp [ConjugationCharts.ad, h.ad x]
  · show j y * j (π x) - j (π x) * j y = 0
    rw [sub_eq_zero, ← map_mul, ← map_mul, mul_comm]
def conjugation₂ {F M : Type} [Field F] [Ring M] [Algebra F M] (u : Mˣ) : M ≃ₗ[F] M where
  toFun x := u⁻¹.val * x * u.val
  invFun x := u.val * x * u⁻¹.val
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c x := by simp
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
theorem conj_ad {F M : Type} [Field F] [Ring M] [Algebra F M] (u : Mˣ) (G : M) :
    (conjugation₂ (F := F) u).conj (ad F G) = ad F (u⁻¹.val * G * u.val) := by
  ext x
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    show (conjugation₂ (F := F) u).symm x = u.val * x * u⁻¹.val from rfl]
  show u⁻¹.val * (G * (u.val * x * u⁻¹.val) - (u.val * x * u⁻¹.val) * G) * u.val = _
  simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  simp [mul_sub, sub_mul, mul_assoc]
theorem chartDet_eq_det_companion (hn : 0 < n) (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) {L : Type} [CommRing L] [Algebra K L]
    {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} (h : Alg j y π) {q : K[X]} (hp : DefiniteUnitaryGroup.IsPrd n K (j y) q) (hq : q.Separable) :
    ∃ P, Good P (ad (AlgebraicClosure K) (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a)) ∧
      ∀ P, Good P (ad (AlgebraicClosure K) (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a)) →
      algebraMap K (AlgebraicClosure K) (LinearMap.det (TT j y π)) = LinearMap.det (P + ad (AlgebraicClosure K)
        (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a)) := by
  set G := ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] j y)
  have hG : G.charpoly = q.map (algebraMap K (AlgebraicClosure K)) := charpoly_psi_one_tmul hn ψ hp
  obtain ⟨w, hw⟩ := SupercuspidalOrbitalVanishing.ex_cyc hn (hG ▸ hq.map)
  have hc := SupercuspidalOrbitalVanishing.mul_cm_comp (A := G) (w := w) hn
  rw [hG] at hc
  set u := ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hw)).unit
  have eC : (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a) = u⁻¹.val * G * u.val := by
    rw [mul_assoc, show u.val = SupercuspidalOrbitalVanishing.cm G w from rfl, hc, ← mul_assoc,
      show (u⁻¹ : (Matrix (Fin n) (Fin n) (AlgebraicClosure K))ˣ).val * SupercuspidalOrbitalVanishing.cm G w = 1 from u.inv_mul, one_mul]
  rw [eC]
  let E : (AlgebraicClosure K) ⊗[K] A ≃ₗ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K) := ψ.toLinearEquiv.trans (conjugation₂ u)
  have eE : E.conj ((ad K (j y)).baseChange (AlgebraicClosure K)) = ad (AlgebraicClosure K) (u⁻¹.val * G * u.val) := by
    show ((ψ.toLinearEquiv.trans (conjugation₂ u)).conj ((ad K (j y)).baseChange (AlgebraicClosure K))) = _
    rw [ad_baseChange, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply, ad_conj, conj_ad]
  have g1 := (h.good.bc (AlgebraicClosure K)).conj E
  rw [eE] at g1
  refine ⟨_, g1, fun P hP => ?_⟩
  rw [hP.uniq g1, ← eE, ← map_add, det_conj', ← LinearMap.baseChange_add, LinearMap.det_baseChange]; rfl
theorem Alg.shift {L : Type} [CommRing L] [Algebra K L] {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} (h : Alg j y π)
    (hr : ∀ x l, π (x * j l) = π x * l) (l₁ : L) (hk : ∀ x, j l₁ * x = x * j l₁ → j (π x) = x) : Alg j l₁ π :=
  ⟨h.one, h.lin, fun z => by rw [map_sub, h.lin, hr, mul_comm, sub_self], hk⟩
theorem conj_aeval {F M : Type} [Field F] [Ring M] [Algebra F M] (u : Mˣ) (G : M) (P : F[X]) :
    u⁻¹.val * aeval G P * u.val = aeval (u⁻¹.val * G * u.val) P := by
  let φ : M →ₐ[F] M :=
    { toFun := fun x => u⁻¹.val * x * u.val, map_one' := by simp, map_mul' := fun x y => by simp [mul_assoc],
      map_zero' := by simp, map_add' := fun x y => by simp [mul_add, add_mul],
      commutes' := fun a => by simp [Algebra.commutes, mul_assoc] }
  exact (aeval_algHom_apply φ G P).symm
theorem norm_psi (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) (x : A) :
    algebraMap K (AlgebraicClosure K) (Algebra.norm K x) = (ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x)).det ^ n := by
  have e : (Algebra.lmul (AlgebraicClosure K) ((AlgebraicClosure K) ⊗[K] A) ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x) : Module.End (AlgebraicClosure K) _) = (Algebra.lmul K A x).baseChange (AlgebraicClosure K) :=
    TensorProduct.AlgebraTensorModule.ext fun a b => by simp [LinearMap.baseChange_tmul]
  rw [Algebra.norm_apply, ← LinearMap.det_baseChange, ← e, ← Algebra.norm_apply, ← Algebra.norm_eq_of_algEquiv ψ,
    SupercuspidalOrbitalVanishing.norm_mat]
theorem det_aeval_eq_det_companion_pow (hn : 0 < n) (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) {L : Type} [CommRing L] [Algebra K L]
    {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} {q : K[X]} (hp : DefiniteUnitaryGroup.IsPrd n K (j y) q) (hq : q.Separable) (P : K[X])
    (h : Alg j (aeval y P) π) :
    (∃ P', Good P' (ad (AlgebraicClosure K) (aeval (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a) P))) ∧
      (∀ P', Good P' (ad (AlgebraicClosure K) (aeval (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a) P)) →
      algebraMap K (AlgebraicClosure K) (LinearMap.det (TT j (aeval y P) π)) = LinearMap.det (P' + ad (AlgebraicClosure K)
        (aeval (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a) P))) ∧
      algebraMap K (AlgebraicClosure K) (Algebra.norm K (j (aeval y P))) =
        (aeval (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a) P).det ^ n := by
  set G := ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] j y)
  have hG : G.charpoly = q.map (algebraMap K (AlgebraicClosure K)) := charpoly_psi_one_tmul hn ψ hp
  obtain ⟨w, hw⟩ := SupercuspidalOrbitalVanishing.ex_cyc hn (hG ▸ hq.map)
  have hc := SupercuspidalOrbitalVanishing.mul_cm_comp (A := G) (w := w) hn
  rw [hG] at hc
  set u := ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hw)).unit
  have eC : (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a) = u⁻¹.val * G * u.val := by
    rw [mul_assoc, show u.val = SupercuspidalOrbitalVanishing.cm G w from rfl, hc, ← mul_assoc,
      show (u⁻¹ : (Matrix (Fin n) (Fin n) (AlgebraicClosure K))ˣ).val * SupercuspidalOrbitalVanishing.cm G w = 1 from u.inv_mul, one_mul]
  have eP : ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] j (aeval y P)) = aeval G P := by
    rw [← aeval_algHom_apply, ← Algebra.TensorProduct.includeRight_apply, ← aeval_algHom_apply]
    exact (aeval_algHom_apply (ψ.toAlgHom.restrictScalars K) _ P).symm
  rw [eC, ← conj_aeval]
  have hN : algebraMap K (AlgebraicClosure K) (Algebra.norm K (j (aeval y P))) = (u⁻¹.val * aeval G P * u.val).det ^ n := by
    rw [norm_psi ψ, eP, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.inv_mul,
      Matrix.det_one, one_mul]
  let E : (AlgebraicClosure K) ⊗[K] A ≃ₗ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K) := ψ.toLinearEquiv.trans (conjugation₂ u)
  have eE : E.conj ((ad K (j (aeval y P))).baseChange (AlgebraicClosure K)) = ad (AlgebraicClosure K) (u⁻¹.val * aeval G P * u.val) := by
    show ((ψ.toLinearEquiv.trans (conjugation₂ u)).conj ((ad K (j (aeval y P))).baseChange (AlgebraicClosure K))) = _
    rw [ad_baseChange, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply, ad_conj, conj_ad, eP]
  have g1 := (h.good.bc (AlgebraicClosure K)).conj E
  rw [eE] at g1
  refine ⟨Exists.intro _ g1, fun P' hP => ?_, hN⟩
  rw [hP.uniq g1, ← eE, ← map_add, det_conj', ← LinearMap.baseChange_add, LinearMap.det_baseChange]; rfl
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped TensorProduct
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] [FiniteDimensional K A] {n : ℕ}
theorem psi_aeval (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) (x : A) (p : K[X]) :
    ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] aeval x p) = aeval (ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x)) p := by
  rw [← Algebra.TensorProduct.includeRight_apply, ← aeval_algHom_apply]
  exact (aeval_algHom_apply (ψ.toAlgHom.restrictScalars K) _ p).symm
theorem aeval_eq_zero_of_reducedCharpoly (hn : 0 < n) (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) {x : A} {q : K[X]}
    (h : DefiniteUnitaryGroup.IsPrd n K x q) : aeval x q = 0 := by
  obtain ⟨Φ, h1, -⟩ := ex_phi (K := K) (A := A)
  rw [← h1 (aeval x q)]
  have : ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] aeval x q) = 0 := by
    have h3 := (ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x)).aeval_self_charpoly
    rw [charpoly_psi_one_tmul hn ψ h, aeval_map_algebraMap] at h3
    rw [psi_aeval, h3]
  rw [ψ.map_eq_zero_iff.1 this, map_zero]
theorem minpoly_eq (hn : 0 < n) (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) {x : A} {q : K[X]}
    (h : DefiniteUnitaryGroup.IsPrd n K x q) (hq : q.Separable) (hqd : q.natDegree = n) : minpoly K x = q := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have d1 : minpoly K x ∣ q := minpoly.dvd K x (aeval_eq_zero_of_reducedCharpoly hn ψ h)
  have hG : (ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x)).charpoly.Separable := by rw [charpoly_psi_one_tmul hn ψ h]; exact hq.map
  have d2 := SupercuspidalOrbitalVanishing.minpoly_deg hG
  have d3 : minpoly (AlgebraicClosure K) (ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x)) ∣ (minpoly K x).map (algebraMap K (AlgebraicClosure K)) :=
    minpoly.dvd _ _ (by rw [aeval_map_algebraMap, ← psi_aeval, minpoly.aeval, TensorProduct.tmul_zero, map_zero])
  have d4 := natDegree_le_of_dvd d3 ((minpoly.monic hx).map _).ne_zero
  rw [d2, natDegree_map] at d4
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx) h.1 d1 (by rw [hqd]; exact d4)).symm
def adjoinRootLiftAeval (q : K[X]) (x : A) (h : aeval x q = 0) : AdjoinRoot q →ₐ[K] A :=
  Ideal.Quotient.liftₐ (Ideal.span {q}) (aeval x) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha; simp [h]
theorem adjoinRootLift_mk {q : K[X]} {x : A} (h : aeval x q = 0) (P : K[X]) : adjoinRootLiftAeval q x h (AdjoinRoot.mk q P) = aeval x P := rfl
theorem jL_adjoinRoot_root {q : K[X]} {x : A} (h : aeval x q = 0) : adjoinRootLiftAeval q x h (AdjoinRoot.root q) = x := by
  rw [← AdjoinRoot.mk_X, adjoinRootLift_mk, aeval_X]
theorem jL_aeval_adjoinRoot_root {q : K[X]} {x : A} (h : aeval x q = 0) (P : K[X]) :
    adjoinRootLiftAeval q x h (aeval (AdjoinRoot.root q) P) = aeval x P := by
  rw [AdjoinRoot.aeval_eq, adjoinRootLift_mk]
theorem lift_inj {x : A} {q : K[X]} (hm : minpoly K x = q) (hq0 : aeval x q = 0) :
    Function.Injective (adjoinRootLiftAeval q x hq0) := (injective_iff_map_eq_zero _).2 fun l hl => by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective l
  rw [adjoinRootLift_mk] at hl
  rw [AdjoinRoot.mk_eq_zero, ← hm]; exact minpoly.dvd K x hl
theorem chi_root {q : K[X]} (hqm : q.Monic) [Module.Finite K (AdjoinRoot q)] : (Algebra.lmul K (AdjoinRoot q) (AdjoinRoot.root q)).charpoly = q := by
  let pb := AdjoinRoot.powerBasis' hqm
  rw [← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply]
  have := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.powerBasis'_gen] at this
  rw [this, AdjoinRoot.minpoly_root hqm.ne_zero, hqm.leadingCoeff, inv_one, C_1, mul_one]
theorem split_mat : Nonempty ((AlgebraicClosure K) ⊗[K] Matrix (Fin n) (Fin n) K ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) := by
  refine ⟨AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin n) K (AlgebraicClosure K)).symm.toRingEquiv) fun a => ?_⟩
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply]
theorem norm_gen (hn : 0 < n) (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) {x : A} {q : K[X]}
    (hp : DefiniteUnitaryGroup.IsPrd n K x q) (hq : q.Separable) (P : K[X]) : algebraMap K (AlgebraicClosure K) (Algebra.norm K (aeval x P)) =
      (aeval (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a) P).det ^ n := by
  set G := ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x)
  have hG : G.charpoly = q.map (algebraMap K (AlgebraicClosure K)) := charpoly_psi_one_tmul hn ψ hp
  obtain ⟨w, hw⟩ := SupercuspidalOrbitalVanishing.ex_cyc hn (hG ▸ hq.map)
  have hc := SupercuspidalOrbitalVanishing.mul_cm_comp (A := G) (w := w) hn
  rw [hG] at hc
  set u := ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hw)).unit
  have eC : (Matrix.of fun a i : Fin n => (X ^ ((i : ℕ) + 1) %ₘ q.map (algebraMap K (AlgebraicClosure K))).coeff a) = u⁻¹.val * G * u.val := by
    rw [mul_assoc, show u.val = SupercuspidalOrbitalVanishing.cm G w from rfl, hc, ← mul_assoc,
      show (u⁻¹ : (Matrix (Fin n) (Fin n) (AlgebraicClosure K))ˣ).val * SupercuspidalOrbitalVanishing.cm G w = 1 from u.inv_mul, one_mul]
  rw [eC, ← conj_aeval, norm_psi ψ, psi_aeval, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Units.inv_mul, Matrix.det_one, one_mul]
theorem closedBall_subset_of_inter_nonempty {B : Type} [Ring B] {r : RingNorm B} (hr : IsUltrametricRingNorm r) {a b : B} {s t : ℝ} (hst : t ≤ s)
    (h : ∃ x, r (x - a) ≤ s ∧ r (x - b) ≤ t) : ∀ x, r (x - b) ≤ t → r (x - a) ≤ s := by
  obtain ⟨x, hxa, hxb⟩ := h
  intro w hw
  have e : w - a = (w - b) + (-(x - b) + (x - a)) := by abel
  rw [e]
  refine (hr _ _).trans (max_le (hw.trans hst) ((hr _ _).trans (max_le ?_ hxa)))
  rw [map_neg_eq_map]; exact hxb.trans hst
end SimpleTraceFormula.ConjugationCharts
end
end
