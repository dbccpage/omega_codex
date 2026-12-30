import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.VanishingOrder.OrderPreservation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix AbsoluteGrothendieck.DepthThreeToAllJets.VanishingOrder
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
open Polynomial

def HasWeightModulo (Θ : Module.End K M) (Z : Submodule K M) (a : K) (v : M) : Prop := ∃ L : ℕ, ((Θ - a • 1) ^ L) v ∈ Z

theorem aeval_X_sub_C_pow_eq (Θ : Module.End K M) (a : K) (L : ℕ) : aeval Θ ((X - C a) ^ L) = (Θ - a • 1) ^ L := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

theorem descProd_eq_aeval_prod (Θ : Module.End K M) (m : ℕ) : PP Θ m = aeval Θ (∏ i : Fin m, (X - C ((i : ℕ) : K))) := by
  induction m with
  | zero => simp [PP]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, map_mul, PP, ih]
    simp

theorem exists_weight_projectors_modulo [CharZero K] (Θ : Module.End K M) (Z : Submodule K M) (hZ : ∀ v ∈ Z, Θ v ∈ Z) (m L0 : ℕ)
    (hP : ∀ v, (PP Θ (m + 1) ^ L0) v ∈ Z) : ∃ e : Fin (m + 1) → K[X], ∑ w, e w = 1 ∧ ∀ w : Fin (m + 1),
      (∀ v, ((Θ - ((w : ℕ) : K) • 1) ^ L0) (aeval Θ (e w) v) ∈ Z) ∧
      ∀ (a : K) (v : M), a ≠ ((w : ℕ) : K) → HasWeightModulo Θ Z a v → aeval Θ (e w) v ∈ Z := by
  have hst : ∀ (f : K[X]), ∀ v ∈ Z, aeval Θ f v ∈ Z := fun f v hv => aeval_apply_smul_mem_of_le_comap hv f Θ hZ
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime'
    (s := fun i : Fin (m + 1) => (X - C ((i : ℕ) : K)) ^ L0)).2 fun i j hij =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne fun e => hij (Fin.ext (Nat.cast_injective e))).isUnit).pow
  refine ⟨_, hμ, fun w => ?_⟩
  have h1 : ∀ v, ((Θ - ((w : ℕ) : K) • 1) ^ L0)
      (aeval Θ (μ w * ∏ j ∈ ({w}ᶜ : Finset (Fin (m + 1))), (X - C ((j : ℕ) : K)) ^ L0) v) ∈ Z := fun v => by
    rw [← aeval_X_sub_C_pow_eq, ← Module.End.mul_apply, ← map_mul, mul_left_comm,
      ← Fintype.prod_eq_mul_prod_compl w fun j : Fin (m + 1) => (X - C ((j : ℕ) : K)) ^ L0, Finset.prod_pow,
      map_mul, map_pow, ← descProd_eq_aeval_prod, Module.End.mul_apply]
    exact hst _ _ (hP v)
  refine ⟨h1, fun a v ha ⟨L, hL⟩ => ?_⟩
  obtain ⟨α, β, h⟩ : IsCoprime ((X - C a) ^ L) ((X - C ((w : ℕ) : K)) ^ L0) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne ha).isUnit).pow
  obtain ⟨f, hf⟩ : ∃ f, f = μ w * ∏ j ∈ ({w}ᶜ : Finset (Fin (m + 1))), (X - C ((j : ℕ) : K)) ^ L0 := ⟨_, rfl⟩
  rw [← hf] at h1 ⊢
  have e : f = (α * f) * (X - C a) ^ L + β * ((X - C ((w : ℕ) : K)) ^ L0 * f) := by
    linear_combination (-f) * h
  rw [e, map_add, LinearMap.add_apply, map_mul _ (α * f), map_mul _ β, map_mul _ (_ ^ L0) f, aeval_X_sub_C_pow_eq, aeval_X_sub_C_pow_eq]
  exact add_mem (hst _ _ hL) (hst _ _ (h1 v))

structure IsNilpotentPartModulo (Θ : Module.End K M) (Z : Submodule K M) (m : ℕ) (N : Module.End K M) : Prop where
  mem : ∀ v ∈ Z, N v ∈ Z
  wt : ∀ a v, HasWeightModulo Θ Z a v → N v - (Θ v - a • v) ∈ Z
  out : ∀ a v, HasWeightModulo Θ Z a v → (∀ w : ℕ, w ≤ m → a ≠ w) → v ∈ Z
  spn : ∀ v, ∃ u : Fin (m + 1) → M, ∑ w, u w = v ∧ ∀ w : Fin (m + 1), HasWeightModulo Θ Z ((w : ℕ) : K) (u w)
  dual : ∃ L0 : ℕ, ∀ v u, (∀ φ : M →ₗ[K] K, (∀ z ∈ Z, φ z = 0) → ∀ w : ℕ,
    (∀ x, φ (((Θ - (w : K) • 1) ^ L0) x) = 0) → φ (Θ v - (w : K) • v) = φ u) → N v - u ∈ Z

theorem mem_of_forall_dual_eq_zero {Z : Submodule K M} {v : M} (H : ∀ φ : M →ₗ[K] K, (∀ z ∈ Z, φ z = 0) → φ v = 0) : v ∈ Z :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff Z v).1 fun φ hφ =>
    H φ ((Submodule.mem_dualAnnihilator φ).1 hφ)

theorem exists_isNilpotentPartModulo [CharZero K] (Θ : Module.End K M) (Z : Submodule K M) (hZ : ∀ v ∈ Z, Θ v ∈ Z) (m L0 : ℕ)
    (hP : ∀ v, (PP Θ (m + 1) ^ L0) v ∈ Z) : ∃ N, IsNilpotentPartModulo Θ Z m N := by
  have hst : ∀ (f : K[X]), ∀ v ∈ Z, aeval Θ f v ∈ Z := fun f v hv => aeval_apply_smul_mem_of_le_comap hv f Θ hZ
  obtain ⟨e, h1, he⟩ := exists_weight_projectors_modulo Θ Z hZ m L0 hP
  have hs : ∀ v, ∑ w, aeval Θ (e w) v = v := fun v => by
    rw [← LinearMap.sum_apply, ← map_sum, h1, map_one, Module.End.one_apply]
  have hc : ∀ (f g : K[X]) v, aeval Θ f (aeval Θ g v) = aeval Θ g (aeval Θ f v) := fun f g v => by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  obtain ⟨N, hN⟩ : ∃ N : Module.End K M, ∀ v, N v = ∑ w : Fin (m + 1), aeval Θ (e w) (Θ v - ((w : ℕ) : K) • v) :=
    ⟨∑ w : Fin (m + 1), aeval Θ (e w) * (Θ - ((w : ℕ) : K) • 1), fun v => by simp [LinearMap.sum_apply]⟩
  refine ⟨N, fun v hv => ?_, fun a v hv => ?_, fun a v hv ha => ?_, fun v => ⟨_, hs v, fun w => ⟨L0, (he w).1 v⟩⟩,
    L0, fun v u H => mem_of_forall_dual_eq_zero fun ψ hψ => ?_⟩
  · rw [hN]
    exact sum_mem fun w _ => hst _ _ (sub_mem (hZ v hv) (Z.smul_mem _ hv))
  · rw [hN, ← hs (Θ v - a • v), ← Finset.sum_sub_distrib]
    refine sum_mem fun w _ => ?_
    rw [← map_sub, sub_sub_sub_cancel_left, ← sub_smul, map_smul]
    by_cases h : a = ((w : ℕ) : K)
    · rw [h, sub_self, zero_smul]; exact zero_mem _
    · exact Z.smul_mem _ ((he w).2 a v h hv)
  · rw [← hs v]
    exact sum_mem fun w _ => (he w).2 a v (ha w (Nat.lt_succ_iff.1 w.2)) hv
  · rw [hN, ← hs u, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_sub, sub_eq_zero]
    refine H (ψ ∘ₗ aeval Θ (e w)) (fun z hz => hψ _ (hst _ z hz)) w fun x => hψ _ ?_
    rw [← aeval_X_sub_C_pow_eq, hc, aeval_X_sub_C_pow_eq]
    exact (he w).1 x

end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetExtension
