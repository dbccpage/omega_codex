import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.CapelliTrace
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.Polynomial.IsIntegral
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CapelliParabolic
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Mathlib.GroupTheory.NoncommPiCoprod
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.SmoothKFinite
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Transport
section
open Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.MonicPolynomialFactors
open AutomorphicRepComparison.Cen (fac capelliPolynomial cdet_eq_eval_cpol coef_mem lin_prod low_deg)
section one
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
theorem monic_cpol (E : Fin n → Fin n → A) : (capelliPolynomial E).Monic := by
  nontriviality A
  have e : fac E 1 = fun b => X + C (E b b + algebraMap ℂ A (((n : ℂ) - 1) / 2 - b.val)) := funext fun b => by
    simp only [fac, Equiv.Perm.one_apply, if_true, map_add]; abel
  obtain ⟨a, b, -⟩ := lin_prod (fun b => E b b + algebraMap ℂ A (((n : ℂ) - 1) / 2 - b.val)) (List.finRange n)
  rw [List.length_finRange, ← e] at b
  rw [← e] at a
  refine monic_of_natDegree_le_of_coeff_eq_one n (natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_) ?_
  · refine (natDegree_smul_le _ _).trans ?_
    by_cases h : σ = 1
    · rw [h, b]
    · have := low_deg E h
      omega
  · rw [capelliPolynomial, finsetSum_coeff, Finset.sum_eq_single 1]
    · rw [Equiv.Perm.sign_one, Units.val_one, one_smul]
      have := a.coeff_natDegree
      rwa [b] at this
    · intro σ _ h
      have := low_deg E h
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    · simp
theorem coeff_mem (p : A[X]) (N : Submodule ℂ A) (h : ∀ u, eval₂ (RingHom.id A) (algebraMap ℂ A u) p ∈ N) (i : ℕ) :
    p.coeff i ∈ N := by
  refine coef_mem N (p.natDegree + i + 1) (fun i => p.coeff i) (fun u => ?_) (by omega)
  have := h u
  rw [eval₂_eq_sum_range' _ (n := p.natDegree + i + 1) (by omega)] at this
  convert this using 2 with i
  rw [← map_pow, RingHom.id_apply, ← Algebra.commutes, ← Algebra.smul_def]
end one
variable {W : Type} [AddCommGroup W] [Module ℂ W]
def keep (N : Submodule ℂ W) : Subalgebra ℂ (Module.End ℂ W) where
  carrier := {a | ∀ x ∈ N, a x ∈ N}
  mul_mem' ha hb x hx := ha _ (hb _ hx)
  add_mem' ha hb x hx := N.add_mem (ha _ hx) (hb _ hx)
  algebraMap_mem' c x hx := N.smul_mem c hx
theorem factors {B : Type} [CommRing B] [Algebra ℂ B] (ρ : B →ₐ[ℂ] Module.End ℂ W) {ι : Type} [Fintype ι]
    (p : ι → B[X]) (hp : ∀ i, (p i).Monic) (N U : Submodule ℂ W) [FiniteDimensional ℂ U]
    (hN : ∀ b, ∀ x ∈ N, ρ b x ∈ N) (hU : ∀ u : ℂ, ∀ x ∈ U, ρ (∏ i, (p i).eval (algebraMap ℂ B u)) x ∈ U ⊔ N) :
    ∃ R : Submodule ℂ W, FiniteDimensional ℂ R ∧ U ≤ R ∧ ∀ i (u : ℂ), ∀ x ∈ R, ρ ((p i).eval (algebraMap ℂ B u)) x ∈ R ⊔ N := by
  classical
  let A : Subalgebra ℂ B := (keep (U ⊔ N)).comap ρ
  have c : ∀ k, (∏ i, p i).coeff k ∈ A := coeff_mem _ (Subalgebra.toSubmodule A) fun u x hx => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [eval₂_id, eval_prod, map_add]
    exact add_mem (hU u y hy) (Submodule.mem_sup_right (hN _ z hz))
  obtain ⟨q, q1, -, q2⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap A B)
    ((lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, c k⟩, rfl⟩) (monic_prod_of_monic _ _ fun i _ => hp i)
  let s : Set B := ⋃ i, ((p i).coeffs : Set B)
  have fg : (Subalgebra.toSubmodule (Algebra.adjoin A s)).FG := fg_adjoin_of_finite
    (Set.finite_iUnion fun i => Finset.finite_toSet _) fun x hx => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.1 hi
      exact isIntegral_coeff_of_dvd q (p i) q2 (hp i) (q1 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) k
  obtain ⟨t, ht⟩ := fg
  let R : Submodule ℂ W := ⨆ b ∈ insert 1 t, U.map (ρ b)
  have key : ∀ b ∈ Algebra.adjoin A s, ∀ x ∈ U ⊔ N, ρ b x ∈ R ⊔ N := fun b hb => by
    have hb' : b ∈ Submodule.span A (t : Set B) := by rw [ht]; exact hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem b hb =>
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      refine Submodule.add_mem_sup ?_ (hN _ z hz)
      exact (le_iSup₂_of_le (f := fun b (_ : b ∈ insert 1 t) => U.map (ρ b)) b (Finset.mem_insert_of_mem hb) le_rfl)
        ⟨y, hy, rfl⟩
    | zero => intro x hx; simp
    | add a b _ _ ha hb => intro x hx; rw [map_add]; exact add_mem (ha x hx) (hb x hx)
    | smul a b _ hb =>
      intro x hx
      have : a • b = b * a.1 := mul_comm _ _
      rw [this, map_mul]
      exact hb _ (a.2 x hx)
  have ev : ∀ i u, (p i).eval (algebraMap ℂ B u) ∈ Algebra.adjoin A s := fun i u => by
    rw [eval_eq_sum_range]
    refine sum_mem fun k _ => mul_mem ?_ (pow_mem (Subalgebra.algebraMap_mem _ (algebraMap ℂ A u)) _)
    by_cases h : (p i).coeff k = 0
    · rw [h]; exact zero_mem _
    · exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, coeff_mem_coeffs h⟩)
  have eR : (insert 1 t).sup (fun b => U.map (ρ b)) = R := Finset.sup_eq_iSup _ _
  refine ⟨R, eR ▸ Submodule.finiteDimensional_finset_sup _ _, fun x hx => ?_, fun i u => ?_⟩
  · exact (le_iSup₂_of_le (f := fun b (_ : b ∈ insert 1 t) => U.map (ρ b)) 1 (Finset.mem_insert_self _ _) le_rfl)
      ⟨x, hx, by simp⟩
  · have : R ≤ (R ⊔ N).comap (ρ ((p i).eval (algebraMap ℂ B u))) := iSup₂_le fun b hb => by
      rintro _ ⟨x, hx, rfl⟩
      have m : b ∈ Algebra.adjoin A s := by
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact one_mem _
        · exact (ht.le (Submodule.subset_span hb) :)
      have := key _ (mul_mem (ev i u) m) x (Submodule.mem_sup_left hx)
      rwa [map_mul] at this
    exact this
end AutomorphicRepComparison.V.MonicPolynomialFactors
end
end
section
open Polynomial
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.MonicPolynomialFactors
open AutomorphicRepComparison.Cen (capelliPolynomial cdet_eq_eval_cpol)
open IsobaricSumTheory.CapelliDeterminantNilradical (blockSigmaEquiv blockOfIndex₂ restrict_reversedDet_eq_prod_blocks)
open IsobaricSumTheory.CapC0 (columnDet_mem_subalgebra)
open IsobaricSumTheory.CapC1 (mul_capelliDet_comm)
open RamanujanSelberg (capelliColumnDet capelliReversedDet)
open UnitaryBaseChange.ChevalleyEilenbergAlgebra (SatisfiesGLCommutationRelations)
section ring
variable {D : Type} [Ring D] [Algebra ℂ D] {r : ℕ} {m : Fin r → ℕ}
theorem algHom_map_cdet {D' : Type} [Ring D'] [Algebra ℂ D'] (f : D →ₐ[ℂ] D') {n : ℕ} (E : Fin n → Fin n → D) (u : ℂ) :
    f (capelliColumnDet E u) = capelliColumnDet (fun a b => f (E a b)) u := by
  simp only [capelliColumnDet, map_sum, map_zsmul, map_list_prod, List.map_map]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp, map_add]
  split_ifs <;> simp
def blockOperatorMatrix (E : Fin (∑ i, m i) → Fin (∑ i, m i) → D) (i : Fin r) (a b : Fin (m i)) : D :=
  E (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) - algebraMap ℂ D (if a = b then (AutomorphicRepresentation.rho m i : ℂ) else 0)
variable {E : Fin (∑ i, m i) → Fin (∑ i, m i) → D}
theorem commutator_sub_algebraMap (x y : D) (c d : ℂ) : (x - algebraMap ℂ D c) * (y - algebraMap ℂ D d) -
    (y - algebraMap ℂ D d) * (x - algebraMap ℂ D c) = x * y - y * x := by
  simp only [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module
theorem blockOperatorMatrix_gl_relations (h : SatisfiesGLCommutationRelations E) (i : Fin r) : SatisfiesGLCommutationRelations (blockOperatorMatrix E i) := fun a b c d => by
  have e : ∀ x y : Fin (m i), blockSigmaEquiv m ⟨i, x⟩ = blockSigmaEquiv m ⟨i, y⟩ ↔ x = y := fun x y => by simp
  rw [blockOperatorMatrix, blockOperatorMatrix, commutator_sub_algebraMap, h]
  simp only [e, blockOperatorMatrix]
  by_cases p : b = c <;> by_cases q : d = a
  · subst p q; simp
  · simp [p, q, Ne.symm q]
  · simp [p, q, Ne.symm p]
  · simp [p, q]
theorem blk_comm (h : SatisfiesGLCommutationRelations E) {i j : Fin r} (q : i ≠ j) (a b c d) : Commute (blockOperatorMatrix E i a b) (blockOperatorMatrix E j c d) := by
  refine sub_eq_zero.1 ?_
  rw [blockOperatorMatrix, blockOperatorMatrix, commutator_sub_algebraMap, h, if_neg (by simp [q]), if_neg (by simp [q.symm]), sub_zero]
theorem commute_capelliDet_of_commute_entries {n : ℕ} {F : Fin n → Fin n → D} {x : D} (h : ∀ a b, Commute x (F a b)) (u : ℂ) : Commute x (capelliColumnDet F u) :=
  columnDet_mem_subalgebra (Subalgebra.centralizer ℂ {x}) F (fun a b y hy => by obtain rfl : y = x := hy; exact (h a b).eq) u x rfl
theorem cc_comm (h : SatisfiesGLCommutationRelations E) (i j : Fin r) (u v : ℂ) : Commute (capelliColumnDet (blockOperatorMatrix E i) u) (capelliColumnDet (blockOperatorMatrix E j) v) := by
  refine commute_capelliDet_of_commute_entries (fun a b => ?_) v
  by_cases q : j = i
  · subst q; exact (mul_capelliDet_comm (blockOperatorMatrix_gl_relations h j) u a b).symm
  · exact (commute_capelliDet_of_commute_entries (fun c d => blk_comm h q a b c d) u).symm
def mprod (A : Fin r → Subalgebra ℂ D) (h : Pairwise fun i j => ∀ (x : A i) (y : A j), Commute x.1 y.1) : (∀ i, A i) →* D :=
  MonoidHom.noncommPiCoprod (fun i => ((A i).val : A i →* D)) h
theorem subalgebra_prod_update (A : Fin r → Subalgebra ℂ D) (h) [DecidableEq (Fin r)] (a : ∀ i, A i) (i : Fin r) (x : A i) :
    mprod A h (Function.update a i x) = x.1 * mprod A h (Function.update a i 1) := by
  have : Function.update a i x = Pi.mulSingle i x * Function.update a i 1 := funext fun j => by
    by_cases q : j = i
    · subst q; simp
    · simp [q]
  rw [this, map_mul, mprod, MonoidHom.noncommPiCoprod_mulSingle]
  rfl
def commutingProductMultilinear (A : Fin r → Subalgebra ℂ D) (h : Pairwise fun i j => ∀ (x : A i) (y : A j), Commute x.1 y.1) :
    MultilinearMap ℂ (fun i => A i) D where
  toFun := mprod A h
  map_update_add' a i x y := by rw [subalgebra_prod_update, subalgebra_prod_update A h a i x, subalgebra_prod_update A h a i y, ← add_mul]; rfl
  map_update_smul' a i c x := by rw [subalgebra_prod_update, subalgebra_prod_update A h a i x, ← smul_mul_assoc]; rfl
end ring
variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] {r : ℕ} {m : Fin r → ℕ}
  (res : W →ₗ[ℂ] V) {E : Fin (∑ i, m i) → Fin (∑ i, m i) → Module.End ℂ W}
theorem res_cdet_eq_res_noncommProd_cdet_blkE (hG : SatisfiesGLCommutationRelations E) (h0 : ∀ a b, blockOfIndex₂ m a < blockOfIndex₂ m b → ∀ x, res (E a b x) = 0)
    (hk : ∀ i a b x, res x = 0 → res (blockOperatorMatrix E i a b x) = 0) (u : ℂ) (x : W) :
    res (capelliColumnDet E u x) = res (Finset.univ.noncommProd (fun i => capelliColumnDet (blockOperatorMatrix E i) u) (fun i _ j _ _ => cc_comm hG i j u u) x) := by
  let A : Fin r → Subalgebra ℂ (Module.End ℂ W) := fun i => Algebra.adjoin ℂ {x | ∃ a b, x = blockOperatorMatrix E i a b}
  have hA : Pairwise fun i j => ∀ (x : A i) (y : A j), Commute x.1 y.1 := fun i j q x y =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2 (by
      rintro _ ⟨c, d, rfl⟩
      refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2 ?_).symm
      rintro _ ⟨a, b, rfl⟩
      exact (blk_comm hG q a b c d).symm)
  let Ei : ∀ i, Fin (m i) → Fin (m i) → A i := fun i a b => ⟨blockOperatorMatrix E i a b, Algebra.subset_adjoin ⟨a, b, rfl⟩⟩
  have gi : ∀ i, SatisfiesGLCommutationRelations (Ei i) := fun i a b c d => Subtype.ext (by
    have := blockOperatorMatrix_gl_relations hG i a b c d
    split_ifs at this ⊢ <;> exact this)
  have key := restrict_reversedDet_eq_prod_blocks res ⊤ E Ei res (commutingProductMultilinear A hA) (fun _ _ _ _ => trivial) (fun a b h x _ => h0 a b h x)
    (map_one (mprod A hA)) (map_mul (mprod A hA)) (fun i a b x _ y e => by
      have e1 : commutingProductMultilinear A hA (Pi.mulSingle i (Ei i a b)) = blockOperatorMatrix E i a b :=
        MonoidHom.noncommPiCoprod_mulSingle (fun i => ((A i).val : A i →* Module.End ℂ W)) (hcomm := hA) i (Ei i a b)
      have e2 := hk i a b (x - y) (by rw [map_sub, e, sub_self])
      rw [map_sub, map_sub, sub_eq_zero] at e2
      rw [e1, ← e2, ← e, blockOperatorMatrix, LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul, sub_add_cancel])
    u x trivial x rfl
  rw [(RamanujanSelberg.capAlg _ _ _ u hG).1, key]
  refine congrArg (fun P : Module.End ℂ W => res (P x)) ?_
  show Finset.univ.noncommProd (fun i => (capelliReversedDet (Ei i) u).1) (fun i _ j _ h => hA h _ _) = _
  refine Finset.noncommProd_congr rfl (fun i _ => ?_) _
  rw [← (RamanujanSelberg.capAlg _ _ _ u (gi i)).1]
  exact algHom_map_cdet (A i).val _ u
theorem alg_main (hG : SatisfiesGLCommutationRelations E) (h0 : ∀ a b, blockOfIndex₂ m a < blockOfIndex₂ m b → ∀ x, res (E a b x) = 0)
    (hk : ∀ i a b x, res x = 0 → res (blockOperatorMatrix E i a b x) = 0) (U : Submodule ℂ W) [FiniteDimensional ℂ U]
    (hU : ∀ u, ∀ x ∈ U, capelliColumnDet E u x ∈ U) : ∃ R : Submodule ℂ W, FiniteDimensional ℂ R ∧ U ≤ R ∧
      ∀ i u, ∀ x ∈ R, res (capelliColumnDet (blockOperatorMatrix E i) u x) ∈ R.map res := by
  let B : Subalgebra ℂ (Module.End ℂ W) := Algebra.adjoin ℂ {x | ∃ i u, x = capelliColumnDet (blockOperatorMatrix E i) u}
  have hc : IsMulCommutative B := CompatibilityTheory.Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i, u, rfl⟩ _ ⟨j, v, rfl⟩
    exact cc_comm hG i j u v)
  let _ : CommRing B := { (inferInstance : Ring B) with mul_comm := hc.is_comm.comm }
  have lift : ∀ i, ∃ q : B[X], q.map (B.val : B →+* _) = capelliPolynomial (blockOperatorMatrix E i) ∧ q.Monic := fun i => by
    obtain ⟨q, a, -, b⟩ := lifts_and_natDegree_eq_and_monic (f := (B.val : B →+* _)) ((lifts_iff_coeff_lifts _).2 fun k =>
      ⟨⟨_, coeff_mem (capelliPolynomial (blockOperatorMatrix E i)) (Subalgebra.toSubmodule B) (fun u => by
        rw [← cdet_eq_eval_cpol]; exact Algebra.subset_adjoin ⟨i, u, rfl⟩) k⟩, rfl⟩) (monic_cpol (blockOperatorMatrix E i))
    exact ⟨q, a, b⟩
  choose p hp hm using lift
  have ev : ∀ i u, B.val ((p i).eval (algebraMap ℂ B u)) = capelliColumnDet (blockOperatorMatrix E i) u := fun i u => by
    rw [cdet_eq_eval_cpol, ← hp, eval₂_id]
    exact (eval_map_apply (B.val : B →+* Module.End ℂ W) (algebraMap ℂ B u)).symm
  have kB : B ≤ keep (LinearMap.ker res) := Algebra.adjoin_le (by
    rintro _ ⟨i, u, rfl⟩
    exact columnDet_mem_subalgebra (keep (LinearMap.ker res)) (blockOperatorMatrix E i) (fun a b => hk i a b) u)
  obtain ⟨R, a, b, c⟩ := factors B.val p hm (LinearMap.ker res) U (fun b => kB b.2) fun u x hx => by
    have e : B.val (∏ i, (p i).eval (algebraMap ℂ B u)) =
        Finset.univ.noncommProd (fun i => capelliColumnDet (blockOperatorMatrix E i) u) (fun i _ j _ _ => cc_comm hG i j u u) := by
      rw [← Finset.noncommProd_eq_prod, Finset.map_noncommProd]
      exact Finset.noncommProd_congr rfl (fun i _ => ev i u) _
    refine Submodule.mem_sup.2 ⟨_, hU u x hx, _, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, e, res_cdet_eq_res_noncommProd_cdet_blkE res hG h0 hk, sub_self]
  refine ⟨R, a, b, fun i u x hx => ?_⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (c i u x hx)
  rw [← ev, ← e, map_add, LinearMap.mem_ker.1 hz, add_zero]
  exact ⟨y, hy, rfl⟩
end AutomorphicRepComparison.V.MonicPolynomialFactors
end
end
section
open NumberField Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison.V.MonicPolynomialFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (hasDerivAt_lD_of_smoothG expG_zero)
open AutomorphicRepresentation (HasLeviBlocks rho)
open RamanujanSelberg (GK GLFin SquareMatrix₇ elementaryLieDerivative cj capelli capelliColumnDet lie)
open RamanujanSelberg.CapelliOperatorCalculus (Sm SmoothFunctionEnd ElementaryMatrixOperator coe_Ee_eq_dE elementaryMatrixOperator_gl_relations)
open RamanujanSelberg.CapelliAlongHomomorphism (elementaryLieDerivative_comp_leftTranslate)
open InducedModule (AdelicLevi AdelicLeviFunction adelicBlockDiagonal₂ slc dlt)
open IsobaricSumTheory.CapelliDeterminantNilradical (blockSigmaEquiv blockOfIndex₂)
open IsobaricSumTheory.InducedCapelliEigenvalue (lev_N lev_L)
open IsobaricSumTheory.InducedInfinitesimalCharacter (det_nrm)
section gen
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (j : GLFin n 𝕜 →* H)
theorem map_cdet_apply_eq_capelli {W : Type} [AddCommGroup W] [Module ℂ W] (T : W →ₗ[ℂ] (H → ℂ)) (E : Fin n → Fin n → Module.End ℂ W)
    (hE : ∀ a b x, T (E a b x) = elementaryLieDerivative j a b (T x)) (u : ℂ) (x : W) : T (capelliColumnDet E u x) = capelli j u (T x) := by
  funext g
  simp only [capelliColumnDet, capelli, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.smul_apply, map_zsmul, Pi.smul_apply, zsmul_eq_mul]
  refine congrArg _ (congrFun ?_ g)
  induction List.finRange n with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.foldr_cons, ← ih, LinearMap.add_apply, map_add, hE]
    funext z
    split_ifs
    · rw [Module.algebraMap_end_apply, map_smul]; rfl
    · rw [LinearMap.zero_apply, map_zero]; rfl
theorem ex_E (S : Submodule ℂ (H → ℂ)) (hs : ∀ φ ∈ S, ∀ g, SmoothG fun x => φ (g * j x))
    (hd : ∀ φ ∈ S, ∀ a b, elementaryLieDerivative j a b φ ∈ S) : ∃ E : Fin n → Fin n → Module.End ℂ S,
      (∀ a b x, (E a b x).1 = elementaryLieDerivative j a b x.1) ∧ UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E := by
  let T : H → S →ₗ[ℂ] Sm 𝕜 n := fun g =>
    { toFun := fun φ => ⟨fun x => φ.1 (g * j x), hs _ φ.2 g⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : ∀ x y : S, (∀ g, T g x = T g y) → x = y := fun x y h => Subtype.ext (funext fun g => by
    simpa [T] using congrFun (congrArg Subtype.val (h g)) 1)
  have k : ∀ g a b (x : S), T g ⟨_, hd _ x.2 a b⟩ = (ElementaryMatrixOperator a b : SmoothFunctionEnd 𝕜 n) (T g x) := fun g a b x => Subtype.ext (by
    rw [coe_Ee_eq_dE]; exact (elementaryLieDerivative_comp_leftTranslate j g x.1 a b).symm)
  let E : Fin n → Fin n → Module.End ℂ S := fun a b =>
    { toFun := fun x => ⟨_, hd _ x.2 a b⟩
      map_add' := fun x y => inj _ _ fun g => by rw [map_add, k, k, k, map_add, map_add]
      map_smul' := fun c x => inj _ _ fun g => by rw [RingHom.id_apply, map_smul, k, k, map_smul, map_smul] }
  have k' : ∀ g a b x, T g (E a b x) = (ElementaryMatrixOperator a b : SmoothFunctionEnd 𝕜 n) (T g x) := k
  refine ⟨E, fun _ _ _ => rfl, fun a b c d => LinearMap.ext fun x => inj _ _ fun g => ?_⟩
  have := LinearMap.congr_fun (elementaryMatrixOperator_gl_relations (𝕜 := 𝕜) a b c d) (T g x)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, k'] at this ⊢
  rw [this]
  split_ifs <;> simp only [k', LinearMap.zero_apply, map_zero]
end gen
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem apply_eq_apply_levG_of_levI {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) {p y} (h : HasAdelicLeviComponent p y) : f p = f (adelicBlockDiagonal₂ y) := by
  obtain ⟨-, g2, g3, g4, -, -, g7, -⟩ := InducedModule.grp K r m
  have a := g7 _ _ _ _ h (g2 y⁻¹)
  rw [mul_inv_cancel] at a
  rw [← hf _ a (adelicBlockDiagonal₂ y), mul_assoc, ← (g3 _ _).1, inv_mul_cancel, g4, mul_one]
theorem modulus_mulSingle₂ (i : Fin r) (g : GK K (m i)) :
    dlt (Pi.mulSingle i g : AdelicLevi K m) = ((abI (adelicDet g) ^ rho m i : ℝ) : ℂ) := by
  unfold dlt
  rw [Finset.prod_eq_single i (fun l _ hl => by rw [Pi.mulSingle_eq_of_ne hl, adelicDet_one, ideleNorm_one₂, Real.one_rpow])
    (by simp), Pi.mulSingle_eq_same]
variable {J : ∀ n, GLFin n 𝕜 →* GK K n}
  (hlev : ∀ (q : GLFin (∑ i, m i) 𝕜) l, HasLeviBlocks q l → HasAdelicLeviComponent (J _ q) fun i => J _ (l i))
include hlev in
theorem slc_dE_eq_zero_of_blkI_lt {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) {a b : Fin (∑ i, m i)} (e : blockOfIndex₂ m a < blockOfIndex₂ m b) :
    slc (elementaryLieDerivative (J _) a b f) = 0 := by
  obtain ⟨-, g2, -, -, -, -, g7, -⟩ := InducedModule.grp K r m
  have c : ∀ (z : 𝕜) y, lie (J _) (single a b z) f (adelicBlockDiagonal₂ y) = 0 := fun z y => by
    have c : ∀ t, f (adelicBlockDiagonal₂ y * J _ (matrixExpGL (single a b z) t)) = f (adelicBlockDiagonal₂ y) := fun t => by
      have l1 := hlev _ _ (lev_N (m := m) e z t)
      have e1 : (fun i => J (m i) ((1 : ∀ i, GLFin (m i) 𝕜) i)) = (1 : AdelicLevi K m) := funext fun i => map_one _
      rw [e1] at l1
      have l2 := g7 _ _ _ _ (g2 y) l1
      rw [mul_one] at l2
      exact apply_eq_apply_levG_of_levI hf l2
    show deriv (fun t => f (adelicBlockDiagonal₂ y * J _ (matrixExpGL (single a b z) t))) 0 = 0
    simp only [c, deriv_const']
  funext y
  show (dlt y)⁻¹ * elementaryLieDerivative (J _) a b f (adelicBlockDiagonal₂ y) = 0
  simp [elementaryLieDerivative, c]
variable (hx : ∀ z : 𝕜, ‖NormedSpace.exp z‖ = Real.exp (RCLike.re z))
  (hab : ∀ n h, abI (adelicDet (J n h)) = ‖h.val.det‖ ^ Module.finrank ℝ 𝕜)
include hlev hx hab in
theorem lie_L {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) (hs : ∀ g, SmoothG fun x => f (g * J _ x)) (i : Fin r) (a b : Fin (m i))
    (z : 𝕜) (y : AdelicLevi K m) : lie (J _) (single a b z) (vr (slc f) i y) (y i) =
      (dlt y)⁻¹ * lie (J _) (single (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) z) f (adelicBlockDiagonal₂ y) -
        (Module.finrank ℝ 𝕜 * (if a = b then (rho m i : ℂ) else 0) * RCLike.re z) * slc f y := by
  obtain ⟨-, g2, g3, -, -, -, g7, -⟩ := InducedModule.grp K r m
  let w : ℂ := Module.finrank ℝ 𝕜 * (if a = b then (rho m i : ℂ) else 0) * RCLike.re z
  let X := single (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) z
  have e : ∀ t : ℝ, vr (slc f) i y (y i * J _ (matrixExpGL (single a b z) t)) =
      (dlt y)⁻¹ * (exp (t * -w) * f (adelicBlockDiagonal₂ y * J _ (1 * matrixExpGL X t))) := fun t => by
    have l1 := hlev _ _ (lev_L (m := m) i a b z t)
    have e1 : (fun l => J (m l) ((Pi.mulSingle i (matrixExpGL (single a b z) t) : ∀ l, GLFin (m l) 𝕜) l)) =
        (Pi.mulSingle i (J _ (matrixExpGL (single a b z) t)) : AdelicLevi K m) := funext fun l => by
      by_cases hl : l = i
      · subst hl; simp
      · simp [Pi.mulSingle_eq_of_ne hl]
    rw [e1] at l1
    have e2 : Function.update y i (y i * J _ (matrixExpGL (single a b z) t)) = y * Pi.mulSingle i (J _ (matrixExpGL (single a b z) t)) :=
      funext fun l => by
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
    have e3 : dlt (Pi.mulSingle i (J _ (matrixExpGL (single a b z) t)) : AdelicLevi K m) = exp (t * w) := by
      rw [modulus_mulSingle₂, hab, det_nrm hx, ← Real.exp_nat_mul, ← Real.exp_mul, ofReal_exp]
      congr 1
      simp only [w]
      split_ifs <;> push_cast <;> ring
    rw [vr, e2, one_mul, apply_eq_apply_levG_of_levI hf (g7 _ _ _ _ (g2 y) l1)]
    show (dlt _)⁻¹ * _ = _
    rw [(g3 _ _).2.1, e3, mul_neg, exp_neg, mul_inv, mul_assoc]
  show deriv (fun t => vr (slc f) i y (y i * J _ (matrixExpGL (single a b z) t))) 0 = _
  simp only [e]
  have d := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-w)).cexp).fun_mul (hasDerivAt_lD_of_smoothG (hs (adelicBlockDiagonal₂ y)) X 1)).const_mul (dlt y)⁻¹
  refine d.deriv.trans ?_
  have : AutomorphicRepresentationsGL.Loc.lD X (fun x => f (adelicBlockDiagonal₂ y * J _ x)) 1 = lie (J _) X f (adelicBlockDiagonal₂ y) := by
    show deriv (fun t => f (adelicBlockDiagonal₂ y * J _ (1 * matrixExpGL X t))) 0 = deriv (fun t => f (adelicBlockDiagonal₂ y * J _ (matrixExpGL X t))) 0
    simp only [one_mul]
  have s : slc f y = (dlt y)⁻¹ * f (adelicBlockDiagonal₂ y) := rfl
  rw [this, s]
  show _ = _ * lie (J _) X f (adelicBlockDiagonal₂ y) - w * _
  simp [expG_zero]; ring
include hlev hx hab in
theorem vr_slc_dE_sub_rho_smul {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) (hs : ∀ g, SmoothG fun x => f (g * J _ x)) (i : Fin r) (a b : Fin (m i))
    (y : AdelicLevi K m) : vr (slc (elementaryLieDerivative (J _) (blockSigmaEquiv m ⟨i, a⟩) (blockSigmaEquiv m ⟨i, b⟩) f - (if a = b then (rho m i : ℂ) else 0) • f)) i y =
      elementaryLieDerivative (J _) a b (vr (slc f) i y) := by
  have fr : (Module.finrank ℝ 𝕜 : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  funext h
  have k := fun z => lie_L hlev hx hab hf hs i a b z (Function.update y i h)
  have e : vr (slc f) i (Function.update y i h) = vr (slc f) i y := funext fun g => by simp [vr]
  rw [e, Function.update_self] at k
  rw [elementaryLieDerivative, k, k, vr, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  show (dlt _)⁻¹ * elementaryLieDerivative _ _ _ _ _ - _ = _
  rw [elementaryLieDerivative]
  simp only [RCLike.one_re, RCLike.I_re]
  field_simp
  push_cast
  ring
include hlev hx hab in
theorem core (h1 : ∀ X, lieDerivativeAlong (J _) X ∈ IsobaricSumTheory.Acts K (∑ i, m i))
    (h2 : ∀ φ : Fa K (∑ i, m i), RankinSelbergTheory.Sm φ → ∀ g, SmoothG fun x => φ (g * J _ x))
    {f : Fa K (∑ i, m i)} (hf : IsUnipotentRadicalInvariant₃ f) (U : Submodule ℂ (Fa K (∑ i, m i))) [FiniteDimensional ℂ U] (fU : f ∈ U)
    (hU : ∀ ψ ∈ U, Fin' ψ) (cU : ∀ u, ∀ ψ ∈ U, capelli (J _) u ψ ∈ U) :
    ∃ R : Submodule ℂ (AdelicLeviFunction K m), FiniteDimensional ℂ R ∧ slc f ∈ R ∧ (∀ Φ ∈ R, ∃ φ, Fin' φ ∧ IsUnipotentRadicalInvariant₃ φ ∧ slc φ = Φ) ∧
      ∀ i u, ∀ Φ ∈ R, blockCapelliOperator J i u Φ ∈ R := by
  obtain ⟨s1, -, s2, -⟩ := IsobaricSumTheory.smoothKFinite_statement_holds K (∑ i, m i)
  let S : Submodule ℂ (Fa K (∑ i, m i)) :=
    { carrier := {φ | φ ∈ IsobaricSumTheory.SmoothKFiniteSpan K _ ∧ IsUnipotentRadicalInvariant₃ φ}
      add_mem' := fun {x y} a b => ⟨add_mem a.1 b.1, fun u h g => by simp only [Pi.add_apply, a.2 u h, b.2 u h]⟩
      zero_mem' := ⟨zero_mem _, fun _ _ _ => rfl⟩
      smul_mem' := fun c x a => ⟨Submodule.smul_mem _ c a.1, fun u h g => by simp only [Pi.smul_apply, a.2 u h]⟩ }
  have sm : ∀ φ ∈ S, ∀ g, SmoothG fun x => φ (g * J _ x) := fun φ h => h2 φ ((s1 φ).1 h.1).sm
  obtain ⟨E, hE, hG⟩ := ex_E (J _) S sm fun φ h a b => by
    have l : ∀ X, lieDerivativeAlong (J _) X φ ∈ S := fun X => by
      obtain ⟨d, hd⟩ := s2 _ (h1 X)
      refine ⟨hd ⟨φ, h.1⟩ ▸ (d ⟨φ, h.1⟩).2, fun u hu g => ?_⟩
      simp only [lieDerivativeAlong, mul_assoc, h.2 u hu]
    have : elementaryLieDerivative (J _) a b φ = (Module.finrank ℝ 𝕜 : ℂ)⁻¹ • (lieDerivativeAlong (J _) (single a b 1) φ - I • lieDerivativeAlong (J _) (single a b RCLike.I) φ) :=
      funext fun g => by
        simp only [elementaryLieDerivative, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
        rfl
    rw [this]
    exact S.smul_mem _ (S.sub_mem (l _) (S.smul_mem _ (l _)))
  let res : S →ₗ[ℂ] AdelicLeviFunction K m := slc.comp S.subtype
  let T : ∀ i, AdelicLevi K m → S →ₗ[ℂ] Fa K (m i) := fun i y => (LinearMap.funLeft ℂ ℂ (Function.update y i)).comp res
  have hT : ∀ i y a b x, T i y (blockOperatorMatrix E i a b x) = elementaryLieDerivative (J _) a b (T i y x) := fun i y a b x => by
    refine Eq.trans ?_ (vr_slc_dE_sub_rho_smul hlev hx hab x.2.2 (sm _ x.2) i a b y)
    rw [← hE]
    rfl
  have ev : ∀ i y x, res x y = T i y x (y i) := fun i y x => by simp [T]
  have : FiniteDimensional ℂ (U.comap S.subtype) :=
    FiniteDimensional.of_injective (S.subtype.submoduleComap U) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : U => z.1) h))
  obtain ⟨R, a, b, c⟩ := alg_main res hG (fun a b e x => by
      show slc (E a b x).1 = 0
      rw [hE]; exact slc_dE_eq_zero_of_blkI_lt hlev x.2.2 e)
    (fun i a b x e => funext fun y => by
      have : T i y x = 0 := by simp only [T, LinearMap.comp_apply, e, map_zero]
      rw [ev i, hT, this]
      simp [elementaryLieDerivative, lie])
    (U.comap S.subtype) fun u x h => by
      show S.subtype _ ∈ U
      rw [map_cdet_apply_eq_capelli (J _) S.subtype E hE]
      exact cU u _ h
  refine ⟨R.map res, inferInstance, ⟨⟨f, (s1 f).2 (hU f fU), hf⟩, b fU, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨x.1, (s1 _).1 x.2.1, x.2.2, rfl⟩
  · rintro i u _ ⟨x, h, rfl⟩
    have : blockCapelliOperator J i u (res x) = res (capelliColumnDet (blockOperatorMatrix E i) u x) := funext fun y => by
      rw [ev i, map_cdet_apply_eq_capelli (J _) (T i y) _ (hT i y)]
      rfl
    rw [this]
    exact c i u x h
end AutomorphicRepComparison.V.MonicPolynomialFactors
open IsobaricSumTheory.InducedInfinitesimalCharacter IsobaricSumTheory.CapC2 AutomorphicRepresentationsGL AutomorphicRepComparison.V.MonicPolynomialFactors in
theorem AutomorphicRepComparison.V.zm : AutomorphicRepComparison.V.LeviCentreFinitenessStatement := by
  rintro K _ _ r m hm f hf ⟨U, _, fU, hU, c1, c2⟩
  refine ⟨fun w => ?_, fun w => ⟨?_, ?_⟩⟩
  · exact MonicPolynomialFactors.core (lev_R w) nrm_R (fun n => ab_R w) (fun X => .inr (.inr (.inl ⟨w, X, rfl⟩))) (fun φ h => smoothG_real_place h w)
      hf U fU hU (c1 w)
  · exact MonicPolynomialFactors.core (lev_C w) nrm_C (fun n => ab_C w) (fun X => .inr (.inr (.inr (.inl ⟨w, X, rfl⟩)))) (fun φ h => smoothG_complex_place h w)
      hf U fU hU (c2 w).1
  · exact MonicPolynomialFactors.core (lev_J w) nrm_C (fun n => ab_J w) (fun X => .inr (.inr (.inr (.inr ⟨w, X, rfl⟩)))) (fun φ h => smoothG_complex_place_conj h w)
      hf U fU hU (c2 w).2
end
end
