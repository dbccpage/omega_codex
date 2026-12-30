import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.TwistedInvariants

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P ArtinGalois.TateSenFontaineInputs Filter Topology

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def EBe : Submodule (Qp p) (BdRScalarExtension p) :=
  (LinearMap.eqLocus (coeffTensorMap (Qp p) (φB (p := p))).toLinearMap LinearMap.id).map (jQ (p := p)).toLinearMap

variable (p) in
def EBp : Submodule (Qp p) (BdRScalarExtension p) := LinearMap.range (pQ (p := p)).toLinearMap

theorem mem_EBe_iff {x : BdRScalarExtension p} : x ∈ EBe p ↔ ∃ y, coeffTensorMap (Qp p) (φB (p := p)) y = y ∧ jQ y = x := Iff.rfl

theorem mem_EBp_iff {x : BdRScalarExtension p} : x ∈ EBp p ↔ ∃ y, pQ y = x := Iff.rfl

theorem σ_φ (g : Γ p) (x : Qp p ⊗[ℤ_[p]] Bcris p) :
    algClosureTensorMap (σB g) (coeffTensorMap (Qp p) φB x) = coeffTensorMap (Qp p) φB (algClosureTensorMap (σB g) x) :=
  tmap_cmap_comm φB (σB g) (σB g) (fun y => galois_frobenius_comm_bcris g y) x

theorem tmap_galois_mem_EBe {x : BdRScalarExtension p} (g : Γ p) (h : x ∈ EBe p) : algClosureTensorMap (σD g) x ∈ EBe p := by
  obtain ⟨y, hy, rfl⟩ := mem_EBe_iff.1 h
  exact mem_EBe_iff.2 ⟨algClosureTensorMap (σB g) y, by rw [← σ_φ, hy], (jQ_equivariant g y).symm⟩

theorem tmap_galois_mem_EBp {x : BdRScalarExtension p} (g : Γ p) (h : x ∈ EBp p) : algClosureTensorMap (σD g) x ∈ EBp p := by
  obtain ⟨y, rfl⟩ := mem_EBp_iff.1 h
  exact mem_EBp_iff.2 ⟨_, (pQ_equivariant g y).symm⟩

theorem incl_lam : IsCrisIncl (PeriodModulesAndTowers.PeriodRingRegularity.lam p) := by
  refine ⟨fun x => PeriodModulesAndTowers.PeriodRingRegularity.lam_cc x, fun k => ⟨k, fun z => ?_⟩⟩
  obtain ⟨r, d, h⟩ := PeriodModulesAndTowers.PeriodRingRegularity.lam_bdd k z
  refine ⟨r, ?_⟩
  rw [kerP_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨d, by change _ - aD p r = _; rw [h, add_sub_cancel_left]; rfl⟩

theorem JB_mem_Be {b : Bcris p} (h : b ∈ BeM p) : BcrisToBdR b ∈ BcrisFrobeniusInvariants p :=
  ⟨_, (BcrisToBdR (p := p)).toRingHom, b, incl_lam, fun a => JB_algebraMap₂ a, mem_BeM_iff_frobenius_fixed.1 h, rfl⟩

theorem exists_lTensor_ker_subtype_eq_of_lTensor_eq_zero {N P : Type} [AddCommGroup N] [Module ℤ_[p] N] [AddCommGroup P] [Module ℤ_[p] P]
    (f : N →ₗ[ℤ_[p]] P) {u : Qp p ⊗[ℤ_[p]] N} (h : f.lTensor (Qp p) u = 0) :
    ∃ n, (LinearMap.ker f).subtype.lTensor (Qp p) n = u :=
  (Module.Flat.lTensor_exact (Qp p) (LinearMap.exact_subtype_ker_map f) u).1 h

variable (hT3 : @FundamentalExactSequenceAlgebraic p _)
include hT3

theorem e_inter {x : BdRScalarExtension p} (h : x ∈ EBe p) (h' : x ∈ EBp p) : ∃ a : Qp p, x = algebraMap (Qp p) (BdRScalarExtension p) a := by
  obtain ⟨y, hy, rfl⟩ := mem_EBe_iff.1 h
  obtain ⟨z, hz⟩ := mem_EBp_iff.1 h'
  obtain ⟨w, rfl⟩ := fix_tens.1 hy
  let f : ↥(BeM p) × BdRPlus p →ₗ[ℤ_[p]] BdR p :=
    ((BcrisToBdR (p := p)).toLinearMap.comp (BeM p).subtype).coprod (-(ιD (p := p)).toLinearMap)
  let q : ↥(BeM p) × BdRPlus p →ₗ[ℤ_[p]] BdR p := ((BcrisToBdR (p := p)).toLinearMap.comp (BeM p).subtype).comp (LinearMap.fst _ _ _)
  let u : Qp p ⊗[ℤ_[p]] (↥(BeM p) × BdRPlus p) := (LinearMap.inl ℤ_[p] _ _).lTensor (Qp p) w + (LinearMap.inr ℤ_[p] _ _).lTensor (Qp p) z
  have e1 : ∀ w, f.lTensor (Qp p) ((LinearMap.inl ℤ_[p] _ _).lTensor (Qp p) w) =
      jQ ((BeM p).subtype.lTensor (Qp p) w) := fun w => by
    induction w with
    | zero => simp
    | tmul a b => simp [f, jQ, coeffTensorMap]
    | add a b ha hb => simp [map_add, ha, hb]
  have e2 : ∀ z, f.lTensor (Qp p) ((LinearMap.inr ℤ_[p] _ _).lTensor (Qp p) z) = -pQ z := fun z => by
    induction z with
    | zero => simp
    | tmul a b => simp [f, pQ, coeffTensorMap, TensorProduct.tmul_neg]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, neg_add]
  have hu : f.lTensor (Qp p) u = 0 := by
    change f.lTensor (Qp p) (_ + _) = 0
    rw [map_add, e1, e2, hz, add_neg_cancel]
  obtain ⟨n, hn⟩ := exists_lTensor_ker_subtype_eq_of_lTensor_eq_zero f hu
  have e3 : jQ ((BeM p).subtype.lTensor (Qp p) w) = q.lTensor (Qp p) u := by
    change _ = q.lTensor (Qp p) (_ + _)
    rw [map_add, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    have h1 : q.comp (LinearMap.inr ℤ_[p] ↥(BeM p) (BdRPlus p)) = 0 := by ext x; simp [q]
    rw [h1, LinearMap.lTensor_zero, LinearMap.zero_apply, add_zero]
    clear hy hz h h' hu hn u
    induction w with
    | zero => simp
    | tmul a b => simp [q, jQ, coeffTensorMap]
    | add a b ha hb => simp [map_add, ha, hb]
  rw [e3, ← hn]
  clear e3 hn
  induction n with
  | zero => exact ⟨0, by simp⟩
  | tmul a m =>
    obtain ⟨⟨b, v⟩, hm⟩ := m
    have hm' : BcrisToBdR (b : Bcris p) = ιD v := by
      have : f (b, v) = 0 := hm
      simpa [f, ← sub_eq_add_neg, sub_eq_zero] using this
    obtain ⟨c, k, hc⟩ := hT3.1 _ (JB_mem_Be b.2) ⟨v, hm'.symm⟩
    refine ⟨a / (p : Qp p) ^ k * algebraMap ℤ_[p] (Qp p) c, ?_⟩
    have hp : (p : Qp p) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    calc q.lTensor (Qp p) ((LinearMap.ker f).subtype.lTensor (Qp p) (a ⊗ₜ ⟨(b, v), hm⟩))
        = ((p : ℤ_[p]) ^ k • (a / (p : Qp p) ^ k)) ⊗ₜ[ℤ_[p]] BcrisToBdR (b : Bcris p) := by
          simp [q, Algebra.smul_def, mul_div_cancel₀ a hp]
      _ = (a / (p : Qp p) ^ k) ⊗ₜ[ℤ_[p]] ((p : ℤ_[p]) ^ k • BcrisToBdR (b : Bcris p)) := TensorProduct.smul_tmul _ _ _
      _ = (a / (p : Qp p) ^ k) ⊗ₜ[ℤ_[p]] (c • (1 : BdR p)) := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_pow, map_natCast, hc]
      _ = _ := by
          rw [← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def, mul_comm]; rfl
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb, map_add]⟩

theorem e_sum (x : BdRScalarExtension p) : ∃ e ∈ EBe p, e - x ∈ EBp p := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | tmul a y =>
    obtain ⟨b, hb, v, hv⟩ := hT3.2 y
    obtain ⟨c, hc, rfl⟩ := exists_BcrisToBdR_eq_of_mem_Be hb
    refine ⟨jQ (a ⊗ₜ c), mem_EBe_iff.2 ⟨_, fix_of (mem_BeM_iff_frobenius_fixed.1 hc) a, rfl⟩, mem_EBp_iff.2 ⟨a ⊗ₜ v, ?_⟩⟩
    change a ⊗ₜ[ℤ_[p]] ιD v = a ⊗ₜ[ℤ_[p]] BcrisToBdR c - a ⊗ₜ[ℤ_[p]] y
    rw [← TensorProduct.tmul_sub]
    exact congrArg _ hv
  | add x y hx hy =>
    obtain ⟨e, he, he'⟩ := hx
    obtain ⟨f, hf, hf'⟩ := hy
    exact ⟨e + f, add_mem he hf, by rw [add_sub_add_comm]; exact add_mem he' hf'⟩

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
