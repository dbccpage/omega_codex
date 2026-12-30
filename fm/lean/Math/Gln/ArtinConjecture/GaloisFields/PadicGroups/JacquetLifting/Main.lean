import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.TwistedAverage
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.ParahoricCongruenceSubgroup
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.IwahoriFactorisation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.Projection
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymplecticTransfer Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f41
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n i c : ℕ} {σ : LocalCorrespondence.Irr x n} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem pq_star_of_isLevi {l : GL (Fin n) x.K} (hl : IsLev i l) (v : σ.V) :
    pq σ i (ArtinGalois.ParahoricJacquetModule.star σ i l v) = (idx (x := x) i l : ℂ) • pq σ i (σ.π l v) := by
  rw [star_eq]
  exact map_cosetSum_of_invariant (fin_lev hl) (pq σ i) fun k hk => pq_apply_of_mem_NO hk _
theorem jacquetKernel_le_comap_diagonal (t : x.Kˣ) : JacquetKernel σ i ≤ (JacquetKernel σ i).comap (σ.π (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, a, rfl⟩
  refine Submodule.subset_span ⟨(t : x.K) • u, σ.π (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t) a, ?_⟩
  rw [map_sub, ← conj_uni t u]
  simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
def CentralJacquetOperator (σ : LocalCorrespondence.Irr x n) (i : ℕ) (t : x.Kˣ) : Jac σ i →ₗ[ℂ] Jac σ i :=
  (JacquetKernel σ i).mapQ (JacquetKernel σ i) (σ.π (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t)) (jacquetKernel_le_comap_diagonal t)
theorem ZJ_injective (t : x.Kˣ) : Function.Injective (CentralJacquetOperator σ i t) := by
  refine Function.LeftInverse.injective (g := CentralJacquetOperator σ i t⁻¹) fun y => ?_
  induction y using Submodule.Quotient.induction_on with
  | _ a =>
    simp only [CentralJacquetOperator, Submodule.mapQ_apply]
    rw [← Module.End.mul_apply, ← map_mul, ← lp_mul, inv_mul_cancel, lp_one, map_one, Module.End.one_apply]
def JacquetHeckeOperator₂ (σ : LocalCorrespondence.Irr x n) (i : ℕ) (ϖ : x.Kˣ) : Module.End ℂ (Jac σ i) :=
  (idx (x := x) (n := n) i (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ) : ℂ) • CentralJacquetOperator σ i ϖ
theorem RJ_injective : Function.Injective (JacquetHeckeOperator₂ σ i ϖ) := by
  have : (idx (x := x) (n := n) i (ArtinGalois.CyclicBaseChangeInputs.lp i ϖ) : ℂ) ≠ 0 :=
    haveI := fin_lev (x := x) (n := n) (lp_lev (i := i) ϖ)
    Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  exact fun a b h => ZJ_injective ϖ (smul_right_injective _ this h)
theorem pq_TT_eq_RJ_pq (v : σ.V) : pq σ i (TT σ i ϖ v) = JacquetHeckeOperator₂ σ i ϖ (pq σ i v) := by
  rw [← congrFun (zOp_eq (σ := σ) (i := i) (ϖ := ϖ)) v]
  exact pq_star_of_isLevi (lp_lev ϖ) v
theorem pq_TT_pow_eq_RJ_pow_pq : ∀ (m : ℕ) (v : σ.V), pq σ i ((TT σ i ϖ ^ m) v) = (JacquetHeckeOperator₂ σ i ϖ ^ m) (pq σ i v)
  | 0, _ => rfl
  | m + 1, v => by rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, pq_TT_eq_RJ_pq, pq_TT_pow_eq_RJ_pow_pq m v]

theorem integralLevi_le_congruenceSet (hw : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {l : GL (Fin n) x.K} (hl : l ∈ IntegralLeviSubgroup (x := x) i) :
    l ∈ ParahoricCongruenceSet x n i c := by
  refine (mem_parahoricCongruence_iff_congruenceSet hw hc).1 ((Subgroup.closure_le _).2 ?_ hl)
  rintro g ⟨hg, hk⟩
  refine (mem_parahoricCongruence_iff_congruenceSet hw hc).2 ⟨maximalCompact_eq_integralGL₆ (x := x) (n := n) ▸ hk, fun a b => ?_⟩
  rw [(lev_iff.1 hg).2]; simpa using (uniformizerPowNorm_pos c).le

theorem projection_mem_jacquetEigenspace (hw : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ EJs σ i c ϖ χ) :
    pq σ i v ∈ JacquetModuleEigenspace σ i χ :=
  Submodule.subset_span ⟨v, rfl, fun l hl => by
    show pq σ i (σ.π l v) = _
    rw [(mem_congruenceEigenspace_iff hw hc).1 hv l (integralLevi_le_congruenceSet hw hc hl), map_smul]; rfl⟩

theorem exists_lift_of_mem_jacquetEigenspace (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ) :
    ∃ d, ∃ w ∈ EJs σ i (c + d) ϖ χ, pq σ i w = y := by
  obtain ⟨a, rfl, ha⟩ : ∃ a, pq σ i a = y ∧ ∀ l ∈ IntegralLeviSubgroup (x := x) i, pq σ i (σ.π l a) = χ (secondBlockDet i l) • pq σ i a := by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a, e, h⟩ := hy; exact ⟨a, e, h⟩
    | zero => exact ⟨0, map_zero _, fun l _ => by simp only [map_zero, smul_zero]⟩
    | add p q _ _ hp hq =>
      obtain ⟨a, e, h⟩ := hp
      obtain ⟨b, e', h'⟩ := hq
      exact ⟨a + b, by rw [map_add, e, e'], fun l hl => by rw [map_add, map_add, h l hl, h' l hl, map_add, smul_add]⟩
    | smul r p _ hp =>
      obtain ⟨a, e, h⟩ := hp
      exact ⟨r • a, by rw [map_smul, e], fun l hl => by rw [map_smul, map_smul, h l hl, map_smul, smul_comm]⟩
  obtain ⟨M, hM⟩ := exists_fix a
  have hw := hχ.1
  set d := M
  have hd : c ≤ c + d := Nat.le_add_right c d
  have hc' : 1 ≤ c + d := hc.trans hd
  have hχ' := chi_mono hχ hd
  have hfix : ∀ m ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) (c + d), σ.π m a = a := hM (c + d) (Nat.le_add_left _ _)
  have hJ : ∀ g ∈ ParahoricCongruenceSubgroup (x := x) i (c + d) ϖ, g ∈ ParahoricCongruenceSet x n i (c + d) := fun g hg => (mem_parahoricCongruence_iff_congruenceSet hw hc').1 hg
  refine ⟨d, ?_⟩
  refine (eig (π := σ.π) (J := ParahoricCongruenceSubgroup (x := x) i (c + d) ϖ) (U := PrincipalCongruenceSubgroupGL x.v (Fin n) (c + d))
    (fin_open integralGLSubgroup_compact (principalCongruenceSubgroupGL_open _) (fun g hg => (hJ g hg).1) inf_le_right) (fun g => χ (secondBlockDet i g))
    (fun g hg h hh => psi_mul hχ' hc' (hJ g hg) (hJ h hh)) (fun g hg => psi_ne hc' (hJ g hg)) (a := a)
    (fun h _ hh => ?_) (pq σ i) fun g hg => ?_).imp fun w h => ⟨h.1, h.2⟩
  · have hb : Cong x.v (c + d) (bD i h.val) := fun p q => by
      rw [Matrix.sub_apply, show (1 : Matrix (SecondBlockIndex₂ n i) (SecondBlockIndex₂ n i) x.K) p q = (1 : Mx x n) p.1 q.1 by
        simp [Matrix.one_apply, Subtype.ext_iff]]
      exact (mem_principalCongruenceSubgroupGL.1 hh).1 p.1 q.1
    rw [hfix h hh, secondBlockDet_eq_det_block, hχ'.2.2 _ ((val_le hw _ _).2 (det_cong hb)), one_smul]
  · obtain ⟨u, l, m, hu, hl, hm, he, hd2⟩ := decomp hw hc' (hJ g hg)
    have hlL : l ∈ IntegralLeviSubgroup (x := x) i := Subgroup.subset_closure ⟨hl.1, (maximalCompact_eq_integralGL₆ (x := x) (n := n)).symm ▸ hl.2.1⟩
    rw [he, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hfix m hm.1, pq_apply_of_mem_NO hu, ha l hlL, ← he, hd2]

theorem main (hE : ParahoricEigenspaceFinite) (hc : 1 ≤ c) (hχ : IsChi c ϖ χ) :
    Set.InjOn (pq σ i) (InvertiblePartEigenspace σ i c ϖ χ) ∧ pq σ i '' (InvertiblePartEigenspace σ i c ϖ χ) = (JacquetModuleEigenspace σ i χ : Set (Jac σ i)) := by
  have hw := hχ.1
  set E := EJs σ i c ϖ χ
  haveI : FiniteDimensional ℂ E := by
    have := hE x n i c σ ϖ χ
    rwa [show Submodule.span ℂ (ParahoricEigenvectors σ i c ϖ χ) = E from Submodule.span_eq E] at this
  let T : Module.End ℂ E := (TT σ i ϖ).restrict fun v hv => TT_mem hχ hc hv
  have coeT : ∀ (m : ℕ) (v : E), ((T ^ m) v : σ.V) = (TT σ i ϖ ^ m) v := by
    intro m
    induction m with
    | zero => exact fun v => rfl
    | succ m ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  have itz : ∀ (m : ℕ) (v : σ.V), (centralBlockOperator σ i ϖ)^[m] v = (TT σ i ϖ ^ m) v := fun m v => by
    rw [zOp_eq, Module.End.pow_apply]
  have hinv : ∀ v : E, (v : σ.V) ∈ InvertiblePartEigenspace σ i c ϖ χ ↔ ∀ m, v ∈ LinearMap.range (T ^ m) := by
    refine fun v => ⟨fun h m => ?_, fun h => ⟨v.2, fun m => ?_⟩⟩
    · obtain ⟨u, hu, e⟩ := h.2 m
      exact ⟨⟨u, hu⟩, Subtype.ext ((coeT m _).trans ((itz m u).symm.trans e))⟩
    · obtain ⟨u, e⟩ := h m
      exact ⟨u, u.2, (itz m u).trans ((coeT m u).symm.trans (congrArg Subtype.val e))⟩
  constructor
  · intro a ha b hb e
    let a' : E := ⟨a, ha.1⟩
    let b' : E := ⟨b, hb.1⟩
    have hr : ∀ m, a' - b' ∈ LinearMap.range (T ^ m) := fun m =>
      sub_mem ((hinv a').1 ha m) ((hinv b').1 hb m)
    obtain ⟨m, hm⟩ := TT_kill hw (fixed_integralUnipotent_of_mem_congruenceEigenspace hw hc (a' - b').2) (show pq σ i (a - b) = 0 by rw [map_sub, e, sub_self])
    obtain ⟨D, hD, hmD⟩ := ((LinearMap.eventually_isCompl_ker_pow_range_pow T).and (eventually_ge_atTop m)).exists
    have hk : a' - b' ∈ LinearMap.ker (T ^ D) := by
      rw [LinearMap.mem_ker]
      refine Subtype.ext ?_
      rw [coeT, ← Nat.sub_add_cancel hmD, pow_add, Module.End.mul_apply, hm, map_zero, Submodule.coe_zero]
    exact congrArg Subtype.val (sub_eq_zero.1 (Submodule.disjoint_def.1 hD.disjoint _ hk (hr D)))
  · refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact projection_mem_jacquetEigenspace hw hc hv.1
    · set S := E.map (pq σ i)
      obtain ⟨d, w, hwm, rfl⟩ := exists_lift_of_mem_jacquetEigenspace hχ hc hy
      have hmap : ∀ y ∈ S, JacquetHeckeOperator₂ σ i ϖ y ∈ S := by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨TT σ i ϖ v, TT_mem hχ hc hv, pq_TT_eq_RJ_pq v⟩
      let R : Module.End ℂ S := (JacquetHeckeOperator₂ σ i ϖ).restrict hmap
      have hR : Function.Injective R := fun a b h => Subtype.ext (RJ_injective (congrArg Subtype.val h))
      have coeR : ∀ (m : ℕ) (v : S), ((R ^ m) v : Jac σ i) = (JacquetHeckeOperator₂ σ i ϖ ^ m) v := by
        intro m
        induction m with
        | zero => exact fun v => rfl
        | succ m ih =>
          intro v
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
          rfl
      have surj : ∀ m : ℕ, Function.Surjective ⇑(R ^ m) := fun m => by
        refine LinearMap.surjective_of_injective ?_
        rw [Module.End.coe_pow]; exact hR.iterate m
      have injR : ∀ m : ℕ, Function.Injective ⇑(JacquetHeckeOperator₂ σ i ϖ ^ m) := fun m => by
        rw [Module.End.coe_pow]; exact RJ_injective.iterate m
      obtain ⟨s, hs⟩ := surj d ⟨_, ⟨_, TT_descend hχ hc d hwm, pq_TT_pow_eq_RJ_pow_pq d w⟩⟩
      have hwS : pq σ i w = s := (injR d ((coeR d s).symm.trans (congrArg Subtype.val hs))).symm
      obtain ⟨D, hD⟩ := (LinearMap.eventually_iInf_range_pow_eq T).exists
      obtain ⟨s', hs'⟩ := surj D s
      obtain ⟨v, hv, hvs⟩ := s'.2
      refine ⟨((T ^ D) ⟨v, hv⟩ : E), (hinv _).2 fun m => ?_, ?_⟩
      · exact Submodule.mem_iInf _ |>.1 (hD ▸ LinearMap.mem_range_self (T ^ D) _) m
      · rw [hwS, ← hs', coeT, pq_TT_pow_eq_RJ_pow_pq, coeR, hvs]

end ArtinGaloisProofs.f41

namespace ArtinGalois.ParahoricJacquetModule
theorem invertiblePartIsoJacquetOfAdmissible_holds : InvertiblePartIsoJacquetOfAdmissible := by
  intro _ hE x n i c σ _ _ hc ϖ χ hχ
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.f41.main (σ := σ) (i := i) hE hc hχ
  exact ⟨h1, h2, fun l v hl => ArtinGaloisProofs.f41.pq_star_of_isLevi hl.1 v⟩
end ArtinGalois.ParahoricJacquetModule
