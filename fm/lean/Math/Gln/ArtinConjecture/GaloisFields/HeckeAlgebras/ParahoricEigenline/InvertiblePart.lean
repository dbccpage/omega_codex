import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.JacquetProjection
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev CentralHeckeEndomorphism (σ : LocalCorrespondence.Irr x n) (i : ℕ) (ϖ : x.Kˣ) : Module.End ℂ σ.V := starL σ i (dg ϖ (pz i))

theorem lp_eq (j : ℕ) (ϖ : x.Kˣ) : lp (n := n) j ϖ = dg ϖ (pz j) := by
  unfold ArtinGalois.CyclicBaseChangeInputs.lp dg; congr 1; funext a
  by_cases h : a.val < j <;> simp [h]

theorem zOp_eq {σ : LocalCorrespondence.Irr x n} {i : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) : centralBlockOperator σ i ϖ = ⇑(CentralHeckeEndomorphism σ i ϖ) := by
  funext v
  rw [starL_eq (fin_of_idx (unipotentIndex_uniformizerDiagonal_ne_zero hu (isBlockPositivePredicate_central i))), ← lp_eq]
  rfl

theorem heckeOperator_eq_centralHeckeEndomorphism {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {v : σ.V}
    (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) : hkJ σ i χ (dg ϖ (pz i)) v = CentralHeckeEndomorphism σ i ϖ v := by
    unfold hkJ
    have ho : MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) ((dg ϖ (pz i) : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i) =
        {((dg ϖ (pz i) : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i)} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
      rintro _ ⟨k, rfl⟩
      refine QuotientGroup.eq.2 ?_
      show (k.1 * dg ϖ (pz i))⁻¹ * dg ϖ (pz i) ∈ _
      rw [← z_comm (mem_integralLevi_iff.1 k.2).1, show (dg ϖ (pz i) * k.1)⁻¹ * dg ϖ (pz i) = k.1⁻¹ by group]
      exact inv_mem k.2
    rw [ho, finsum_mem_singleton]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (IntegralLeviSubgroup (x := x) (n := n) i) (dg ϖ (pz i))
    rw [hk, star_mul_right (nFix_of_mem_EJ hv) k.2, hv _ (mem_parahoricCongruence_of_integralLevi k.2), secondBlockDet_levi_mul (isLev_dg i ϖ (pz i)), secondBlockDet_centralDiagonal, one_mul,
      ← starL_eq (fin_of_idx (unipotentIndex_uniformizerDiagonal_ne_zero hχ.1 (isBlockPositivePredicate_central i))), map_smul, smul_smul, inv_mul_cancel₀, one_smul]
    exact chi_ne fun e => by have := valuation_secondBlockDet_eq_one hχ.1 hc (mem_parahoricCongruence_of_integralLevi (c := c) (ϖ := ϖ) k.2); simp [e] at this

theorem centralHeckeEndomorphism_mem_eigenspace {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {v : σ.V}
    (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) : CentralHeckeEndomorphism σ i ϖ v ∈ ParahoricEigenvectors σ i c ϖ χ := by
  have h := heckeOperator_diagonal_mem_eigenspace hχ hc (isBlockPositivePredicate_central i) hv
  rwa [heckeOperator_eq_centralHeckeEndomorphism hχ hc hv] at h

theorem leviHecke_centralHeckeEndomorphism_comm {σ : LocalCorrespondence.Irr x n} {i : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop}
    (hp : IsBlockPositivePredicate i p) {v : σ.V} (hv : IsFixedByIntegralUnipotent σ i v) : LeviHeckeOnRepresentation σ i χ hu p (CentralHeckeEndomorphism σ i ϖ v) = CentralHeckeEndomorphism σ i ϖ (LeviHeckeOnRepresentation σ i χ hu p v) := by
  rw [LeviHeckeOnRepresentation, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' := (orb_finite hu p).mem_toFinset.1 hh
  obtain ⟨hpos, -, hf⟩ := orb_pos hu hp hh'
  have hz := positive_uniformizerDiagonal (ϖ := ϖ) hu (isBlockPositivePredicate_central (n := n) i)
  have hfz := fin_of_idx (unipotentIndex_uniformizerDiagonal_ne_zero (ϖ := ϖ) hu (isBlockPositivePredicate_central (n := n) i))
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, star_comp hv hpos.2.1 hz.2.1,
    star_comp hv hz.2.1 hpos.2.1, z_comm (out_lev hh')]

theorem exists_submodule_coe_eq_EJ {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} :
    ∃ M : Submodule ℂ σ.V, (M : Set σ.V) = ParahoricEigenvectors σ i c ϖ χ :=
  ⟨{ carrier := ParahoricEigenvectors σ i c ϖ χ
     add_mem' := fun {u w} hu hw g hg => by rw [map_add, hu g hg, hw g hg, smul_add]
     zero_mem' := fun g hg => by rw [map_zero, smul_zero]
     smul_mem' := fun r u hu g hg => by rw [map_smul, hu g hg, smul_comm] }, rfl⟩

def InvertibleEigenSubmodule (σ : LocalCorrespondence.Irr x n) (i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (hu : RamanujanSelberg.Unif x.v ϖ) : Submodule ℂ σ.V where
  carrier := InvertiblePartEigenspace σ i c ϖ χ
  zero_mem' := ⟨fun g hg => by simp, fun m => ⟨0, fun g hg => by simp, by
    rw [zOp_eq hu, ← Module.End.coe_pow, map_zero]⟩⟩
  add_mem' := fun {u w} hu' hw => by
    obtain ⟨M, hM⟩ := exists_submodule_coe_eq_EJ (σ := σ) (i := i) (c := c) (ϖ := ϖ) (χ := χ)
    refine ⟨hM ▸ M.add_mem (hM ▸ hu'.1 : u ∈ (M : Set σ.V)) (hM ▸ hw.1 : w ∈ (M : Set σ.V)), fun m => ?_⟩
    obtain ⟨a, ha, ea⟩ := hu'.2 m
    obtain ⟨b, hb, eb⟩ := hw.2 m
    refine ⟨a + b, hM ▸ M.add_mem (hM ▸ ha : a ∈ (M : Set σ.V)) (hM ▸ hb : b ∈ (M : Set σ.V)), ?_⟩
    rw [zOp_eq hu, ← Module.End.coe_pow] at ea eb ⊢
    rw [map_add, ea, eb]
  smul_mem' := fun r u hu' => by
    obtain ⟨M, hM⟩ := exists_submodule_coe_eq_EJ (σ := σ) (i := i) (c := c) (ϖ := ϖ) (χ := χ)
    refine ⟨hM ▸ M.smul_mem r (hM ▸ hu'.1 : u ∈ (M : Set σ.V)), fun m => ?_⟩
    obtain ⟨a, ha, ea⟩ := hu'.2 m
    refine ⟨r • a, hM ▸ M.smul_mem r (hM ▸ ha : a ∈ (M : Set σ.V)), ?_⟩
    rw [zOp_eq hu, ← Module.End.coe_pow] at ea ⊢
    rw [map_smul, ea]

theorem centralHeckeEndomorphism_pow_mem_eigenspace {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {v : σ.V}
    (hv : v ∈ ParahoricEigenvectors σ i c ϖ χ) : ∀ m : ℕ, (CentralHeckeEndomorphism σ i ϖ ^ m) v ∈ ParahoricEigenvectors σ i c ϖ χ
  | 0 => hv
  | m + 1 => by rw [pow_succ', Module.End.mul_apply]; exact centralHeckeEndomorphism_mem_eigenspace hχ hc (centralHeckeEndomorphism_pow_mem_eigenspace hχ hc hv m)

theorem centralHeckeEndomorphism_mem_invertiblePart {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {v : σ.V}
    (hv : v ∈ InvertiblePartEigenspace σ i c ϖ χ) : CentralHeckeEndomorphism σ i ϖ v ∈ InvertiblePartEigenspace σ i c ϖ χ := by
  refine ⟨centralHeckeEndomorphism_mem_eigenspace hχ hc hv.1, fun m => ?_⟩
  obtain ⟨a, ha, ea⟩ := hv.2 m
  refine ⟨_, centralHeckeEndomorphism_mem_eigenspace hχ hc ha, ?_⟩
  rw [zOp_eq hχ.1] at ea ⊢
  rw [← ea, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem HJ_mem_invertiblePartEigenspace {σ : LocalCorrespondence.Irr x n} {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
    {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) {v : σ.V} (hv : v ∈ InvertiblePartEigenspace σ i c ϖ χ) :
    LeviHeckeOnRepresentation σ i χ hχ.1 p v ∈ InvertiblePartEigenspace σ i c ϖ χ := by
  have hE : ∀ w ∈ ParahoricEigenvectors σ i c ϖ χ, LeviHeckeOnRepresentation σ i χ hχ.1 p w ∈ ParahoricEigenvectors σ i c ϖ χ := fun w hw => by
    rw [← heckeOperator_eq_leviHeckeOnRepresentation hχ.1 hp]; exact heckeOperator_diagonal_mem_eigenspace hχ hc hp hw
  refine ⟨hE v hv.1, fun m => ?_⟩
  obtain ⟨a, ha, ea⟩ := hv.2 m
  refine ⟨_, hE a ha, ?_⟩
  rw [zOp_eq hχ.1, ← Module.End.coe_pow] at ea ⊢
  rw [← ea]; clear ea hv
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, leviHecke_centralHeckeEndomorphism_comm hχ.1 hp (nFix_of_mem_EJ (centralHeckeEndomorphism_pow_mem_eigenspace hχ hc ha m))]

theorem mk_leviHeckeOnRepresentation {σ : LocalCorrespondence.Irr x n} {i : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop}
    (hp : IsBlockPositivePredicate i p)
    (F3 : ∀ l v, Pos i ϖ l → (Submodule.Quotient.mk (star σ i l v) : Jac σ i) = (idx i l : ℂ) • Submodule.Quotient.mk (σ.π l v))
    (v : σ.V) : (Submodule.Quotient.mk (LeviHeckeOnRepresentation σ i χ hu p v) : Jac σ i) =
      ((idx i (dg ϖ p) : ℂ) • LeviHeckeOnJacquet σ i χ hu p : Module.End ℂ (Jac σ i)) (Submodule.Quotient.mk v) := by
  rw [LeviHeckeOnRepresentation, LeviHeckeOnJacquet, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
  rw [show (Submodule.Quotient.mk (p := JacquetKernel σ i)) = ⇑(JacquetKernel σ i).mkQ from rfl, map_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' := (orb_finite hu p).mem_toFinset.1 hh
  obtain ⟨hpos, hidx, hf⟩ := orb_pos hu hp hh'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, starL_eq hf]
  simp only [Submodule.mkQ_apply]
  rw [F3 _ _ hpos, hidx, jacquetAction_mk hpos.1, smul_comm]

theorem mk_centralHeckeEndomorphism {σ : LocalCorrespondence.Irr x n} {i : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ)
    (F3 : ∀ l v, Pos i ϖ l → (Submodule.Quotient.mk (star σ i l v) : Jac σ i) = (idx i l : ℂ) • Submodule.Quotient.mk (σ.π l v))
    (v : σ.V) : (Submodule.Quotient.mk (CentralHeckeEndomorphism σ i ϖ v) : Jac σ i) =
      ((idx i (dg (n := n) ϖ (pz i)) : ℂ) • piJ σ i (dg ϖ (pz i)) : Module.End ℂ (Jac σ i)) (Submodule.Quotient.mk v) := by
  rw [starL_eq (fin_of_idx (unipotentIndex_uniformizerDiagonal_ne_zero hu (isBlockPositivePredicate_central i))), F3 _ _ (positive_uniformizerDiagonal hu (isBlockPositivePredicate_central i)), LinearMap.smul_apply,
    jacquetAction_mk (isLev_dg i ϖ (pz i))]
