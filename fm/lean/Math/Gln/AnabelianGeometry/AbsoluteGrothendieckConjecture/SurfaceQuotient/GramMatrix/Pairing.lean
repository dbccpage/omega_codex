import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.GramMatrix.IntersectionForm

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def gr_J {g : ℕ} (a : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p] :=
  Sum.elim (fun i => -a (ProPSurfaceGroupDuality.gb i)) (Sum.elim (fun i => a (ProPSurfaceGroupDuality.ga i)) fun _ => 0)

theorem gr_J_dot {g : ℕ} (a x : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : ∑ j, x j * gr_J a j = generatorIntersectionForm a x := by
  simp only [Fintype.sum_sum_type, gr_J, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_zero, add_zero, generatorIntersectionForm,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem generatorIntersectionForm_zero_left {g : ℕ} (y : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : generatorIntersectionForm 0 y = 0 := by
  simp [generatorIntersectionForm]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W V : Subgroup F} (L : SurfaceTowerFloor p ρ W)

theorem gr_hom_vec (lam : ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p]) :
    ∃ l : F → ℤ_[p], IsHom p W l ∧ ∀ j, l (L.s j) = lam j := by
  classical
  obtain ⟨ld, hld⟩ := exists_homs_dual_to_generators L
  refine ⟨fun y => ∑ j, lam j * ld j y, ⟨?_, ?_⟩, ?_⟩
  · exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hld j).1.1
  · intro x hx y hy
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [(hld j).1.2 x hx y hy, mul_add]
  · intro i
    show ∑ j, lam j * ld j (L.s i) = lam i
    rw [Finset.sum_eq_single i]
    · rw [(hld i).2 i, if_pos rfl, mul_one]
    · intro j _ hj
      rw [(hld j).2 i, if_neg (Ne.symm hj), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

theorem surfaceForm_eq_generatorIntersectionForm (l l' : F → ℤ_[p]) (a a' : ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p]) (hl : ∀ j, l (L.s j) = gr_J a j)
    (hl' : ∀ j, l' (L.s j) = gr_J a' j) :
    om p (fun i : Fin L.g => L.s (ProPSurfaceGroupDuality.ga i)) (fun i : Fin L.g => L.s (ProPSurfaceGroupDuality.gb i)) l l' = generatorIntersectionForm a a' := by
  unfold SecondMomentModules.om generatorIntersectionForm
  simp only [hl, hl', gr_J, ProPSurfaceGroupDuality.ga, ProPSurfaceGroupDuality.gb, Sum.elim_inl, Sum.elim_inr]
  exact Finset.sum_congr rfl fun i _ => by ring

def chainEndMatrix (E : L.P →ₗ[padicIntMvPowerSeries p L.h] L.P) : Matrix (ProPSurfaceGroupDuality.Gen L.g 0) (ProPSurfaceGroupDuality.Gen L.g 0) (padicIntMvPowerSeries p L.h) :=
  fun i j => E (Pi.single j 1) i
def gr_eM (E : L.P →ₗ[padicIntMvPowerSeries p L.h] L.P) : Matrix (ProPSurfaceGroupDuality.Gen L.g 0) (ProPSurfaceGroupDuality.Gen L.g 0) ℤ_[p] :=
  fun i j => MvPowerSeries.constantCoeff (E (Pi.single j 1) i)
def gr_lift (x : ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p]) : L.P := fun j => MvPowerSeries.C (x j)

theorem gr_cc_lift (x : ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p]) :
    (fun j => MvPowerSeries.constantCoeff (gr_lift L x j)) = x := by
  funext j
  simp [gr_lift]

theorem gr_E_mulVec (E : L.P →ₗ[padicIntMvPowerSeries p L.h] L.P) (z : L.P) : E z = chainEndMatrix L E *ᵥ z := by
  classical
  have hz : z = ∑ j, z j • (Pi.single j 1 : L.P) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  funext i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, chainEndMatrix]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem gr_eps_E (E : L.P →ₗ[padicIntMvPowerSeries p L.h] L.P) (z : L.P) :
    (fun i => MvPowerSeries.constantCoeff (E z i)) = gr_eM L E *ᵥ (fun j => MvPowerSeries.constantCoeff (z j)) := by
  rw [gr_E_mulVec L E z]
  funext i
  exact RingHom.map_mulVec MvPowerSeries.constantCoeff (chainEndMatrix L E) z i

theorem gr_pair (A : Act L V) (N : Subgroup F) (r : ℕ) (hNW : N ≤ W) (hS : L.Spl N r) :
    ∃ l l' : F → ℤ_[p], UniformWeights.IsContinuousHomKilling p W N l ∧ UniformWeights.IsContinuousHomKilling p W N l' ∧
      om p (fun i : Fin L.g => L.s (ProPSurfaceGroupDuality.ga i)) (fun i : Fin L.g => L.s (ProPSurfaceGroupDuality.gb i)) l l' ≠ 0 := by
  classical
  have := gr_dom (p := p) L.h
  have hh : 1 ≤ L.h := le_trans (by norm_num) hS.1
  obtain ⟨-, -, -, c, E, -, hErel, hEE, hFormAdjoint, -, hEJ, -⟩ := hS
  have hq : ((p : ℤ_[p]) ^ c) ≠ 0 := pow_ne_zero c (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hf1 : ∀ x y, generatorIntersectionForm (gr_eM L E *ᵥ x) y = generatorIntersectionForm x (gr_eM L E *ᵥ y) := by
    intro x y
    have h := congrArg MvPowerSeries.constantCoeff (hFormAdjoint (gr_lift L x) (gr_lift L y))
    rw [gr_eps_b L, gr_eps_b L, gr_eps_E L E, gr_eps_E L E, gr_cc_lift, gr_cc_lift] at h
    exact h
  have hf2 : ∀ x, gr_eM L E *ᵥ (gr_eM L E *ᵥ x) = ((p : ℤ_[p]) ^ c) • (gr_eM L E *ᵥ x) := by
    intro x
    have h := congrArg (fun z : L.P => fun j => MvPowerSeries.constantCoeff (z j)) (hEE (gr_lift L x))
    have e : (fun j => MvPowerSeries.constantCoeff ((((p : padicIntMvPowerSeries p L.h) ^ c) • E (gr_lift L x)) j)) =
        ((p : ℤ_[p]) ^ c) • (fun j => MvPowerSeries.constantCoeff (E (gr_lift L x) j)) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
    rw [e, gr_eps_E L E, gr_eps_E L E, gr_cc_lift] at h
    exact h
  have hf3 : ∀ x, ∀ k ∈ L.ChainSpan N, generatorIntersectionForm (gr_eM L E *ᵥ x) (fun j => MvPowerSeries.constantCoeff (k j)) =
      ((p : ℤ_[p]) ^ c) * generatorIntersectionForm x (fun j => MvPowerSeries.constantCoeff (k j)) := by
    intro x k hk
    obtain ⟨m, hm⟩ := hEJ k hk
    have hEk : (fun j => MvPowerSeries.constantCoeff (E k j)) =
        ((p : ℤ_[p]) ^ c) • (fun j => MvPowerSeries.constantCoeff (k j)) := by
      funext j
      have h1 := congrFun hm j
      have h2 := congrFun (gr_eps_rel L) j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      simp only [Pi.zero_apply] at h2
      have h3 : E k j = (p : padicIntMvPowerSeries p L.h) ^ c * k j + m * L.rel j := by rw [← h1]; ring
      rw [h3, map_add, map_mul, map_mul, h2, mul_zero, add_zero, map_pow, map_natCast]
      rfl
    have h := congrArg MvPowerSeries.constantCoeff (hFormAdjoint (gr_lift L x) k)
    rw [gr_eps_b L, gr_eps_b L, gr_eps_E L E (gr_lift L x), gr_cc_lift, hEk, generatorIntersectionForm_smul_right] at h
    exact h
  have hf4 : ∃ x0, ((p : ℤ_[p]) ^ c) • x0 - gr_eM L E *ᵥ x0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hM : gr_eM L E = ((p : ℤ_[p]) ^ c) • (1 : Matrix (ProPSurfaceGroupDuality.Gen L.g 0) (ProPSurfaceGroupDuality.Gen L.g 0) ℤ_[p]) := by
      ext i j
      have h1 := congrFun (hcon (Pi.single j 1)) i
      have h7 : (gr_eM L E *ᵥ Pi.single j 1) i = gr_eM L E i j := by simp
      rw [Pi.sub_apply, h7] at h1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply] at h1
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      linear_combination -h1
    have hd0 : (chainEndMatrix L E).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1
      ⟨L.rel, as_rel_ne L A hh, (gr_E_mulVec L E L.rel).symm.trans hErel⟩
    have h5 := RingHom.map_det (MvPowerSeries.constantCoeff : padicIntMvPowerSeries p L.h →+* ℤ_[p]) (chainEndMatrix L E)
    rw [hd0, map_zero] at h5
    have h6 : (gr_eM L E).det = 0 := h5.symm
    rw [hM, Matrix.det_smul, Matrix.det_one, mul_one] at h6
    exact pow_ne_zero _ hq h6
  have hker : ∀ x, gr_eM L E *ᵥ (((p : ℤ_[p]) ^ c) • x - gr_eM L E *ᵥ x) = 0 := by
    intro x
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hf2 x, sub_self]
  have horth : ∀ x, ∀ k ∈ L.ChainSpan N,
      generatorIntersectionForm (((p : ℤ_[p]) ^ c) • x - gr_eM L E *ᵥ x) (fun j => MvPowerSeries.constantCoeff (k j)) = 0 := by
    intro x k hk
    have h := hf3 (((p : ℤ_[p]) ^ c) • x - gr_eM L E *ᵥ x) k hk
    rw [hker x, generatorIntersectionForm_zero_left] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hq
  have hval : ∀ x z, generatorIntersectionForm (((p : ℤ_[p]) ^ c) • x - gr_eM L E *ᵥ x) (((p : ℤ_[p]) ^ c) • z - gr_eM L E *ᵥ z) =
      ((p : ℤ_[p]) ^ c) * generatorIntersectionForm (((p : ℤ_[p]) ^ c) • x - gr_eM L E *ᵥ x) z := by
    intro x z
    rw [generatorIntersectionForm_sub_right, generatorIntersectionForm_smul_right, ← hf1, hker x, generatorIntersectionForm_zero_left, sub_zero]
  have hhom : ∀ a : ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p], (∀ k ∈ L.ChainSpan N, generatorIntersectionForm a (fun j => MvPowerSeries.constantCoeff (k j)) = 0) →
      ∃ l : F → ℤ_[p], UniformWeights.IsContinuousHomKilling p W N l ∧ ∀ j, l (L.s j) = gr_J a j := by
    intro a ha
    obtain ⟨l, hl, hlv⟩ := gr_hom_vec L (gr_J a)
    refine ⟨l, ⟨hl, fun y hy => ?_⟩, hlv⟩
    obtain ⟨k, hk⟩ := Submodule.mkQ_surjective _ (A.D ⟨y, hNW hy⟩)
    have h1 : l y = _ := A.D_aug l ⟨y, hNW hy⟩ k hl hk
    simp only [hlv] at h1
    exact (h1.trans (gr_J_dot a fun j => MvPowerSeries.constantCoeff (k j))).trans
      (ha k (mem_chainSpan_of_class_eq L A N hy hk))
  obtain ⟨x0, hx0⟩ := hf4
  obtain ⟨y, hy⟩ : ∃ y, generatorIntersectionForm (((p : ℤ_[p]) ^ c) • x0 - gr_eM L E *ᵥ x0) y ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hx0 (generatorIntersectionForm_nondegenerate _ hcon)
  obtain ⟨l, hl, hlv⟩ := hhom _ (horth x0)
  obtain ⟨l', hl', hlv'⟩ := hhom _ (horth y)
  refine ⟨l, l', hl, hl', ?_⟩
  rw [surfaceForm_eq_generatorIntersectionForm L l l' _ _ hlv hlv', hval x0 y]
  exact mul_ne_zero hq hy

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
