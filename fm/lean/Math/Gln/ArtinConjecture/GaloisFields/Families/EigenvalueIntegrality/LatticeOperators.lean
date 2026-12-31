import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.Integrality
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.IntegralCohomologyLattice
set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.Fam.Intg
open DworkFamily.St (Ql)


lemma mem_integers_iff_norm_le_one₂₄ {B : ArtinGalois.Fam.Base} {c : ℂ} : c ∈ PadicIntegersInComplex B ↔ ‖B.iC.symm c‖ ≤ 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : Valued.v x ≤ 1 := hx
    rw [PadicAlgCl.valuation_def] at h
    simpa using (show ‖x‖ ≤ 1 by exact_mod_cast h)
  · intro h
    refine ⟨B.iC.symm c, ?_, by simp⟩
    change Valued.v (B.iC.symm c) ≤ 1
    rw [PadicAlgCl.valuation_def]
    exact_mod_cast h

lemma exists_eigvec {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (c : ℂ) (y : V) (hy : y ≠ 0)
    (m : ℕ) (h : ((T - c • 1) ^ m) y = 0) : ∃ y0, y0 ≠ 0 ∧ T y0 = c • y0 := by
  induction m with
  | zero => simp at h; exact absurd h hy
  | succ k ih =>
    by_cases hk : ((T - c • 1) ^ k) y = 0
    · exact ih hk
    · refine ⟨_, hk, sub_eq_zero.1 ?_⟩
      rw [pow_succ', Module.End.mul_apply] at h
      simpa using h

lemma eig_int {O : Subring ℂ} {H : Type} [AddCommGroup H] [Module ℂ H] (M : Submodule O H)
    (hfg : M.FG) (hspan : Submodule.span ℂ (M : Set H) = ⊤) (T : Module.End ℂ H) (hT : ∀ x ∈ M, T x ∈ M)
    (c : ℂ) (y : H) (hy : y ≠ 0) (hTy : T y = c • y) : IsIntegral O c := by
  have : Module.Finite O M := Module.Finite.iff_fg.2 hfg
  let T' : Module.End O M := (T.restrictScalars O).restrict hT
  obtain ⟨P, hP, hz⟩ := LinearMap.exists_monic_and_aeval_eq_zero O T'
  refine ⟨P, hP, ?_⟩
  have key : ∀ (Q : O[X]) (x : M), ((aeval T' Q) x : H) = (aeval T (Q.map (algebraMap O ℂ))) (x : H) := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => intro x; simp [ha x, hb x, Polynomial.map_add]
    | monomial k r =>
      intro x
      have hk : ∀ k (x : M), ((T' ^ k) x : H) = (T ^ k) (x : H) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
          rfl
      simp only [Polynomial.map_monomial, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
        SetLike.val_smul, hk]
      rfl
  have hzero : ∀ x : H, (aeval T (P.map (algebraMap O ℂ))) x = 0 := by
    have hle : Submodule.span ℂ (M : Set H) ≤ LinearMap.ker (aeval T (P.map (algebraMap O ℂ))) := by
      rw [Submodule.span_le]
      intro x hx
      have := key P ⟨x, hx⟩
      rw [hz] at this
      simpa using this.symm
    rw [hspan] at hle
    exact fun x => hle (Submodule.mem_top (x := x))
  have he : T.HasEigenvector c y := ⟨Module.End.mem_eigenspace_iff.2 hTy, hy⟩
  have h0 := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap O ℂ)) he
  rw [hzero y] at h0
  rcases smul_eq_zero.1 h0.symm with h | h
  · simpa [Polynomial.eval_map] using h
  · exact absurd h hy

lemma mem_OC_of_isIntegral {B : ArtinGalois.Fam.Base} {c : ℂ} (h : IsIntegral (PadicIntegersInComplex B) c) : c ∈ PadicIntegersInComplex B := by
  rw [mem_integers_iff_norm_le_one₂₄]
  by_contra hc
  push Not at hc
  obtain ⟨P, hP, hz⟩ := h
  have hz' : ∑ k ∈ Finset.range (P.natDegree + 1), B.iC.symm (P.coeff k : ℂ) * B.iC.symm c ^ k = 0 := by
    have := congrArg B.iC.symm (show P.eval₂ (algebraMap (PadicIntegersInComplex B) ℂ) c = 0 from hz)
    rw [Polynomial.eval₂_eq_sum_range, map_sum, map_zero] at this
    simp only [map_mul, map_pow] at this
    exact this
  rw [Finset.sum_range_succ, hP.coeff_natDegree] at hz'
  simp only [OneMemClass.coe_one, map_one, one_mul] at hz'
  have hn : 0 < P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
    · simp [h0] at hz'
    · exact h0
  have hlt : ‖∑ k ∈ Finset.range P.natDegree, B.iC.symm (P.coeff k : ℂ) * B.iC.symm c ^ k‖
      < ‖B.iC.symm c‖ ^ P.natDegree := by
    obtain ⟨k, hk, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.2 hn.ne') (fun k => B.iC.symm (P.coeff k : ℂ) * B.iC.symm c ^ k)
    refine hle.trans_lt ?_
    rw [norm_mul, norm_pow]
    calc ‖B.iC.symm (P.coeff k : ℂ)‖ * ‖B.iC.symm c‖ ^ k ≤ 1 * ‖B.iC.symm c‖ ^ k :=
          mul_le_mul_of_nonneg_right (mem_integers_iff_norm_le_one₂₄.1 (P.coeff k).2) (by positivity)
      _ = ‖B.iC.symm c‖ ^ k := one_mul _
      _ < ‖B.iC.symm c‖ ^ P.natDegree := pow_lt_pow_right₀ hc (Finset.mem_range.1 hk)
  rw [eq_neg_of_add_eq_zero_left hz', norm_neg, norm_pow] at hlt
  exact lt_irrefl _ hlt

lemma val_le {B : ArtinGalois.Fam.Base} {H : Type} [AddCommGroup H] [Module ℂ H] (M : Submodule (PadicIntegersInComplex B) H)
    (hfg : M.FG) (hspan : Submodule.span ℂ (M : Set H) = ⊤) (T : Module.End ℂ H) (la : ℂ) (hla : la ≠ 0)
    (hT : ∀ x ∈ M, la⁻¹ • T x ∈ M) (e : ℂ) (he : e ≠ 0) (y : H) (hy : y ≠ 0) (hTy : T y = e • y) :
    ArtinGalois.ParahoricJacquetModule.val B.iC la ≤ ArtinGalois.ParahoricJacquetModule.val B.iC e := by
  have h := mem_integers_iff_norm_le_one₂₄.1 (mem_OC_of_isIntegral (eig_int M hfg hspan (la⁻¹ • T) (fun x hx => by simpa using hT x hx)
    (la⁻¹ * e) y hy (by simp [hTy, smul_smul])))
  rw [map_mul, map_inv₀, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (by simpa using hla)), mul_one] at h
  unfold ArtinGalois.ParahoricJacquetModule.val
  exact neg_le_neg (Real.logb_le_logb_of_le (by exact_mod_cast B.fp.out.one_lt) (norm_pos_iff.2 (by simpa using he)) h)

end ArtinGaloisProofs.EigenvalueIntegrality
