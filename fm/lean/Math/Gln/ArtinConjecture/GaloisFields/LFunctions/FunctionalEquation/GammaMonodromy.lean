import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.MultiplicityIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.CharacterMultiplicities
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.DirectSum
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FrobeniusEigenvalues
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Polynomial ArtinGalois.EL
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationOperations
open ArtinGaloisProofs.e_e22 (E mem_E kN mu S count_eq q_pow inv_st dual_k nrm_add)
open ArtinGaloisProofs.WeilDeligneDecomposition (Dec z0)
variable {x : LF} {n m : ℕ}

theorem pow_ex (x : LF) {l : ℂ} (hl : l ≠ 0) : ∃ z : ℂ, (x.q : ℂ) ^ (-z) = l := by
  refine ⟨-(Complex.log l / Complex.log (x.q : ℂ)), ?_⟩
  have hL : Complex.log (x.q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), Complex.ofReal_ne_zero]
    exact (Real.log_pos (by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x)).ne'
  rw [neg_neg, Complex.cpow_def_of_ne_zero (LocalFieldBasicFacts.q_ne x), mul_div_cancel₀ _ hL, Complex.exp_log hl]

theorem zero_notMem₂ (V : WD x n) (Φ : x.W) : (0 : ℂ) ∉ S V Φ := by
  intro h
  rw [S, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero] at h
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ 0).2 h).exists_hasEigenvector
  refine hv.2 (Subtype.ext ?_)
  have e : V.ρ Φ *ᵥ (v : Fin n → ℂ) = 0 := by
    have := congrArg Subtype.val hv.apply_eq_smul
    simpa [ArtinGaloisProofs.e_e22.A, LinearMap.restrict_apply] using this
  have := congrArg (V.ρ Φ⁻¹ *ᵥ ·) e
  simpa [Matrix.mulVec_mulVec, ← map_mul] using this

theorem multiset_eq_of_count_cpow_eq (x : LF) {P Q : Multiset ℂ} (hP : (0 : ℂ) ∉ P) (hQ : (0 : ℂ) ∉ Q)
    (h : ∀ z : ℂ, P.count ((x.q : ℂ) ^ (-z)) = Q.count ((x.q : ℂ) ^ (-z))) : P = Q := by
  ext l
  rcases eq_or_ne l 0 with rfl | hl
  · rw [Multiset.count_eq_zero.2 hP, Multiset.count_eq_zero.2 hQ]
  · obtain ⟨z, rfl⟩ := pow_ex x hl
    exact h z

theorem kN_eq_sum_of_decomposition {ι : Type} [Fintype ι] {d : ι → ℕ} {V : WD x n} {U : ∀ i, WD x (d i)}
    {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (h : Dec V U j) (hN : ∀ i, V.N * j i = j i * (U i).N) (μ : x.W → ℂ) :
    kN V μ = ∑ i, kN (U i) μ := by
  obtain ⟨hn, hj, hr⟩ := h
  obtain ⟨p, h1, h2, h3⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.proj_ex j hn hj
  have hp : ∀ i w, p i * V.ρ w = (U i).ρ w * p i := fun i w => ArtinGaloisProofs.WeilDeligneDecomposition.proj_comm h1 h2 h3 (fun i => hr i w) i
  have hq : ∀ i, p i * V.N = (U i).N * p i := ArtinGaloisProofs.WeilDeligneDecomposition.proj_comm h1 h2 h3 hN
  let e : ↥(E V.ρ μ ⊓ LinearMap.ker V.N.mulVecLin) ≃ₗ[ℂ]
      ∀ i, ↥(E (U i).ρ μ ⊓ LinearMap.ker (U i).N.mulVecLin) :=
    { toFun := fun v i => ⟨p i *ᵥ v.1, mem_E.2 fun w => by
          rw [Matrix.mulVec_mulVec, ← hp i w, ← Matrix.mulVec_mulVec, mem_E.1 v.2.1 w, Matrix.mulVec_smul], by
          show (U i).N *ᵥ (p i *ᵥ v.1) = 0
          rw [Matrix.mulVec_mulVec, ← hq i, ← Matrix.mulVec_mulVec, show V.N *ᵥ v.1 = 0 from v.2.2, Matrix.mulVec_zero]⟩
      map_add' := fun a b => by funext i; apply Subtype.ext; simp [Matrix.mulVec_add]
      map_smul' := fun c a => by funext i; apply Subtype.ext; simp [Matrix.mulVec_smul]
      invFun := fun a => ⟨∑ i, j i *ᵥ (a i).1, mem_E.2 fun w => by
          rw [Matrix.mulVec_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec_mulVec, hr i w, ← Matrix.mulVec_mulVec, mem_E.1 (a i).2.1 w, Matrix.mulVec_smul], by
          show V.N *ᵥ (∑ i, j i *ᵥ (a i).1) = 0
          rw [Matrix.mulVec_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Matrix.mulVec_mulVec, hN i, ← Matrix.mulVec_mulVec, show (U i).N *ᵥ (a i).1 = 0 from (a i).2.2,
            Matrix.mulVec_zero]⟩
      left_inv := fun v => by
          apply Subtype.ext
          show ∑ i, j i *ᵥ (p i *ᵥ v.1) = v.1
          simp only [Matrix.mulVec_mulVec]
          rw [← ArtinGaloisProofs.WeilDeligneDecomposition.sum_mulVec', h1, Matrix.one_mulVec]
      right_inv := fun a => by
          funext i; apply Subtype.ext
          show p i *ᵥ (∑ k, j k *ᵥ (a k).1) = (a i).1
          rw [Matrix.mulVec_sum, Finset.sum_eq_single i
            (fun k _ hk => by rw [Matrix.mulVec_mulVec, h3 i k (Ne.symm hk), Matrix.zero_mulVec])
            (fun h => absurd (Finset.mem_univ i) h), Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] }
  unfold kN
  rw [e.finrank_eq, Module.finrank_pi_fintype]

theorem S_dec {ι : Type} [Fintype ι] {d : ι → ℕ} {V : WD x n} {U : ∀ i, WD x (d i)}
    {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (h : Dec V U j) (hN : ∀ i, V.N * j i = j i * (U i).N)
    {Φ : x.W} (hΦ : deg Φ = -1) : S V Φ = ∑ i, S (U i) Φ := by
  refine multiset_eq_of_count_cpow_eq x (zero_notMem₂ V Φ) (fun h0 => ?_) fun z => ?_
  · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h0
    exact zero_notMem₂ (U i) Φ hi
  · rw [Multiset.count_sum', count_eq V hΦ z, kN_eq_sum_of_decomposition h hN]
    exact Finset.sum_congr rfl fun i _ => (count_eq (U i) hΦ z).symm

def M (V : WD x n) (Φ : x.W) : Multiset ℂ := S (z0 V) Φ

theorem M_dec {ι : Type} [Fintype ι] {d : ι → ℕ} {V : WD x n} {U : ∀ i, WD x (d i)}
    {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (h : Dec V U j) {Φ : x.W} (hΦ : deg Φ = -1) :
    M V Φ = ∑ i, M (U i) Φ :=
  S_dec (V := z0 V) (U := fun i => z0 (U i)) (j := j) ⟨h.1, h.2.1, h.2.2⟩ (fun i => by simp [z0]) hΦ

theorem M_tr {V : WD x n} {U : WD x m} (e : V.tr = U.tr) {Φ : x.W} (hΦ : deg Φ = -1) : M V Φ = M U Φ := by
  obtain ⟨h, g, hg⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.iso_of_tr V U e
  subst h
  have hd : Dec (ι := Unit) V (fun _ => U) fun _ => g.val := by
    refine ⟨by simp, ?_, fun _ w => hg w⟩
    rw [iSup_const, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_isUnit.2 g.isUnit
  simpa using M_dec hd hΦ

theorem M_sum {k l : ℕ} {d : Fin k → ℕ} {d' : Fin l → ℕ} (V : ∀ i, WD x (d i)) (W : ∀ i, WD x (d' i))
    (e : ∑ i, (V i).tr = ∑ i, (W i).tr) {Φ : x.W} (hΦ : deg Φ = -1) : ∑ i, M (V i) Φ = ∑ i, M (W i) Φ := by
  obtain ⟨A, j, hA⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.sum_ex V
  obtain ⟨B, j', hB⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.sum_ex W
  rw [← M_dec hA hΦ, ← M_dec hB hΦ]
  exact M_tr (by rw [ArtinGaloisProofs.WeilDeligneDecomposition.tr_dec hA, ArtinGaloisProofs.WeilDeligneDecomposition.tr_dec hB, e]) hΦ

theorem eps_sum {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (hE : IsEps a ε) (D : Ms x) (s : ℂ) : ∀ {k : ℕ} {d : Fin k → ℕ} (V : ∀ i, WD x (d i)),
    ε x D.ψ ((∑ i, (V i).tr) * nrm s) = ∏ i, ε x D.ψ ((V i).tr * nrm s) := by
  have tr_tw : ∀ {l : ℕ} (U : WD x l),
      (ArtinGaloisProofs.e_e22.tw U (ArtinGaloisProofs.e_e22.nrmHom x s) (ArtinGaloisProofs.e_e22.open_nrm x s)).tr = U.tr * nrm s := fun U => by
    funext w
    show ((ArtinGaloisProofs.e_e22.nrmHom x s w : ℂ) • U.ρ w).trace = _
    rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  intro k
  induction k with
  | zero =>
    intro d V
    obtain ⟨A, j, hA⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.sum_ex V
    let T := ArtinGaloisProofs.e_e22.tw A (ArtinGaloisProofs.e_e22.nrmHom x s) (ArtinGaloisProofs.e_e22.open_nrm x s)
    have h0 : T.tr = 0 := by
      rw [tr_tw, ArtinGaloisProofs.WeilDeligneDecomposition.tr_dec hA]; simp
    have h1 := hE.add x D _ _ _ T T T (by rw [h0, add_zero])
    have h2 := hE.ne x D _ T
    rw [h0] at h1 h2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, zero_mul]
    exact (mul_left_cancel₀ h2 (by rw [mul_one]; exact h1)).symm
  | succ k ih =>
    intro d V
    obtain ⟨A, j, hA⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.sum_ex V
    obtain ⟨B, j', hB⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.sum_ex fun i : Fin k => V i.succ
    have tA := ArtinGaloisProofs.WeilDeligneDecomposition.tr_dec hA
    have tB := ArtinGaloisProofs.WeilDeligneDecomposition.tr_dec hB
    rw [Fin.prod_univ_succ, ← ih fun i : Fin k => V i.succ, ← tA, ← tB, ← tr_tw, ← tr_tw, ← tr_tw]
    refine hE.add x D _ _ _ _ _ _ ?_
    rw [tr_tw, tr_tw, tr_tw, tA, tB, Fin.sum_univ_succ, add_mul]

def P (T : Multiset ℂ) (d : ℂ) : ℂ := (T.map fun l => 1 - d / l).prod

theorem P_id {T : Multiset ℂ} (h0 : (0 : ℂ) ∉ T) {c : ℂ} (hc : c ≠ 0) :
    (T.map fun l => -c * l).prod * P T c⁻¹ = (T.map fun l => 1 - c * l).prod := by
  rw [P, ← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun l hl => ?_)
  have : l ≠ 0 := fun e => h0 (e ▸ hl)
  field_simp
  ring

theorem prod_ne {T : Multiset ℂ} (h0 : (0 : ℂ) ∉ T) {c : ℂ} (hc : c ≠ 0) : (T.map fun l => -c * l).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨l, hl, e⟩ := Multiset.mem_map.1 h
  rcases mul_eq_zero.1 e with h1 | rfl
  · exact hc (neg_eq_zero.1 h1)
  · exact h0 hl

theorem det_neg (V : WD x n) (Φ : x.W) {c : ℂ} :
    detOn (-c • V.ρ Φ) V.inertiaInvariantsKerMonodromy = ((S V Φ).map fun l => -c * l).prod := by
  have hst : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (-c • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := fun a ha => by
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact V.inertiaInvariantsKerMonodromy.smul_mem _ (inv_st V Φ a ha)
  rw [detOn, dif_pos hst]
  have e : (-c • V.ρ Φ).mulVecLin.restrict hst = -c • ArtinGaloisProofs.e_e22.A V Φ := by
    ext a
    simp [ArtinGaloisProofs.e_e22.A, LinearMap.restrict_apply, Matrix.smul_mulVec]
  rw [e, LinearMap.det_smul, S, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate,
    ← (IsAlgClosed.splits (ArtinGaloisProofs.e_e22.A V Φ).charpoly).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  congr 1
  exact Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)

theorem inv_z0 (V : WD x n) : (z0 V).inertiaInvariantsKerMonodromy = V.inv := by
  unfold LocalCorrespondence.WD.inertiaInvariantsKerMonodromy
  rw [show (z0 V).N = 0 from rfl, Matrix.mulVecLin_zero, LinearMap.ker_zero, inf_top_eq]
  rfl

theorem eps_eq (ε : EpsilonFactorFunction) (V : WD x n) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s = ε x ψ (V.tr * nrm s) *
      (((M V Φ).map fun l => -(x.q : ℂ) ^ (-s) * l).prod / ((S V Φ).map fun l => -(x.q : ℂ) ^ (-s) * l).prod) := by
  rw [LocalCorrespondence.WD.eps, det_neg V Φ, ← inv_z0 V, M, ← det_neg (z0 V) Φ]
  rfl

theorem S_dual {V U : WD x n} (h : V.IsDual U) {Φ : x.W} (hΦ : deg Φ = -1) :
    (S U Φ).map (fun l => (x.q : ℂ) / l) + M V Φ = (M V Φ).map (fun l => (x.q : ℂ) * l) + S V Φ := by
  have hq : (x.q : ℂ) ≠ 0 := LocalFieldBasicFacts.q_ne x
  refine multiset_eq_of_count_cpow_eq x ?_ ?_ fun z => ?_
  · simp only [Multiset.mem_add, Multiset.mem_map, not_or, not_exists, not_and]
    exact ⟨fun l hl => div_ne_zero hq fun e => zero_notMem₂ U Φ (e ▸ hl), zero_notMem₂ (z0 V) Φ⟩
  · simp only [Multiset.mem_add, Multiset.mem_map, not_or, not_exists, not_and]
    exact ⟨fun l hl => mul_ne_zero hq fun e => zero_notMem₂ (z0 V) Φ ((show l = 0 from e) ▸ hl), zero_notMem₂ V Φ⟩
  · have i1 : Function.Injective fun l : ℂ => (x.q : ℂ) / l := fun u v e => by
      simp only at e
      rw [← div_div_cancel₀ (b := u) hq, e, div_div_cancel₀ hq]
    have e1 : (x.q : ℂ) ^ (-z) = (x.q : ℂ) / (x.q : ℂ) ^ (-(-z - 1)) := by
      rw [eq_div_iff (q_pow x _), ← Complex.cpow_add _ _ hq]
      conv_rhs => rw [← Complex.cpow_one (x.q : ℂ)]
      congr 1; ring
    have e2 : (x.q : ℂ) ^ (-z) = (x.q : ℂ) * (x.q : ℂ) ^ (-(z + 1)) := by
      conv_rhs => lhs; rw [← Complex.cpow_one (x.q : ℂ)]
      rw [← Complex.cpow_add _ _ hq]
      congr 1; ring
    rw [Multiset.count_add, Multiset.count_add]
    conv_lhs => lhs; rw [e1, Multiset.count_map_eq_count' (fun l : ℂ => (x.q : ℂ) / l) _ i1, count_eq U hΦ]
    conv_rhs => lhs; rw [e2, Multiset.count_map_eq_count' _ _ (mul_right_injective₀ hq), M, count_eq (z0 V) hΦ]
    rw [M, count_eq (z0 V) hΦ, count_eq V hΦ]
    have hm : ∀ μ, kN (z0 V) μ = mu V μ := fun μ => by
      unfold kN mu
      rw [show (z0 V).N = 0 from rfl, Matrix.mulVecLin_zero, LinearMap.ker_zero, inf_top_eq]
      rfl
    rw [hm, hm]
    exact dual_k h (nrm (z + 1)) (nrm (-z - 1)) (nrm z) (fun w => by rw [nrm_add]; simp [nrm])
      (fun w => by rw [nrm_add])

theorem inverse_lFactor_dual_mul_eq {V U : WD x n} (h : V.IsDual U) {Φ : x.W} (hΦ : deg Φ = -1) (s : ℂ) :
    U.WeilDeligneLFactorInv Φ (1 - s) * P (M V Φ) ((x.q : ℂ) ^ s) =
      P ((M V Φ).map fun l => (x.q : ℂ) * l) ((x.q : ℂ) ^ s) * P (S V Φ) ((x.q : ℂ) ^ s) := by
  have hq : (x.q : ℂ) ≠ 0 := LocalFieldBasicFacts.q_ne x
  have e : U.WeilDeligneLFactorInv Φ (1 - s) = P ((S U Φ).map fun l => (x.q : ℂ) / l) ((x.q : ℂ) ^ s) := by
    rw [ArtinGaloisProofs.e_e22.invLFactor_eq_prod, P, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun l _ => ?_)
    show 1 - _ = 1 - _
    rw [div_div_eq_mul_div, show -(1 - s) = s + -1 by ring, Complex.cpow_add _ _ hq, Complex.cpow_neg_one]
    ring
  rw [e]
  simp only [P, ← Multiset.prod_add, ← Multiset.map_add, S_dual h hΦ]

def T1 (V : WD x n) (Φ : x.W) (s : ℂ) : ℂ := ((M V Φ).map fun l => 1 - (x.q : ℂ) ^ (-s) * l).prod
def T2 (V : WD x n) (Φ : x.W) (s : ℂ) : ℂ := P ((M V Φ).map fun l => (x.q : ℂ) * l) ((x.q : ℂ) ^ s)

theorem gam (ε : EpsilonFactorFunction) {V U : WD x n} (h : V.IsDual U) {Φ : x.W} (hΦ : deg Φ = -1) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s * V.WeilDeligneLFactorInv Φ s * T2 V Φ s = ε x ψ (V.tr * nrm s) * T1 V Φ s * U.WeilDeligneLFactorInv Φ (1 - s) := by
  have hc := q_pow x (-s)
  have hd : ((x.q : ℂ) ^ (-s))⁻¹ = (x.q : ℂ) ^ s := by rw [Complex.cpow_neg, inv_inv]
  have a := P_id (zero_notMem₂ V Φ) hc
  have b : ((M V Φ).map fun l => -(x.q : ℂ) ^ (-s) * l).prod * P (M V Φ) ((x.q : ℂ) ^ s) = T1 V Φ s := by
    rw [← hd]; exact P_id (zero_notMem₂ (z0 V) Φ) hc
  rw [hd] at a
  have c := inverse_lFactor_dual_mul_eq h hΦ s
  rw [eps_eq, ArtinGaloisProofs.e_e22.invLFactor_eq_prod V, ← a, ← b, T2]
  have hne := prod_ne (zero_notMem₂ V Φ) hc
  generalize ((S V Φ).map fun l => -(x.q : ℂ) ^ (-s) * l).prod = u at hne ⊢
  generalize ((M V Φ).map fun l => -(x.q : ℂ) ^ (-s) * l).prod = w
  field_simp
  linear_combination (-(ε x ψ (V.tr * nrm s)) * w) * c

end ArtinGaloisProofs.FunctionalEquationOperations
end
