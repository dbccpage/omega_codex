import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Normalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Commutators

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology ProPGrothendieck.SO.F ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D : Subgroup Z.E} {χ : Z.E →* ℤ_[p]ˣ}
theorem no_sc : ∀ k ∈ Z.κ '' D, Continuous k := by
  rintro _ ⟨e, _, rfl⟩
  exact continuous_kappa Z e
theorem conj_mem_image_of_isCyclotomicWeightSubgroup (sw : IsCyclotomicWeightSubgroup D χ) (e' : Z.E) : ∀ k ∈ Z.κ '' D, (Z.κ e')⁻¹ * k * Z.κ e' ∈ Z.κ '' D := by
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e'⁻¹ * e * e', by simpa using sw.2.1.conj_mem e he e'⁻¹, by simp⟩
theorem no_h1 (sw : IsCyclotomicWeightSubgroup D χ) : ∀ k ∈ Z.κ '' D, HasMultiplier₂ k 1 := by
  rintro _ ⟨e, he, rfl⟩
  have := (sw.2.2.2.2.2.1 e).2
  rwa [show χ e = 1 from sw.2.2.2.1 he] at this
theorem no_c6 (hi : F.InnerOverFieldAtAllDepths) (sw : IsCyclotomicWeightSubgroup D χ) (mo : IsInfiniteNodeFree (D.map Z.κ)) : ∃ k ∈ Z.κ '' D, ∀ n ≠ 0, k ^ (n : ℕ) ∉ In Y := by
  by_contra! n
  refine one_ne_zero ((Subgroup.relIndex_eq_one.2 ?_).symm.trans mo.2.1)
  rintro _ ⟨e, he, rfl⟩
  have sm := fun e => (sw.2.2.2.2.2.1 e).1
  exact hi p Y (Z.κ e) (sm e) fun c => by
    obtain ⟨_, _, _, _, l3, _⟩ := c6_lev Z c
    have := l3 e⁻¹ (sm _) (n _ ⟨e⁻¹, inv_mem he, rfl⟩)
    rwa [inv_inv] at this
theorem exists_common_node (vu : CommutatorFlagStatement) (hi : F.InnerOverFieldAtAllDepths) (xp : AutomorphismSetCondition) (f1 : F1) (uf : U.UF') (sw : IsCyclotomicWeightSubgroup D χ) (so : IsVirtuallySolubleOnLayers Z.κ.range) (mo : IsInfiniteNodeFree (D.map Z.κ)) : ∃ x, ∀ k ∈ Z.κ '' D, HoldsForPowersOnAllLayers p (.zpowers k) x := by
  by_cases w : ∃ W, W2 (Z.κ '' D) W
  · have hD := no_sc (D := D)
    obtain ⟨x, hx⟩ := uf p Y (LogarithmCommonKernel (Z.κ '' D)) (Z.κ '' D) ⟨⟨fun U o => ⟨commonKernel_saturated hD o, fun U' le o' => Xk_mono hD o o' le⟩, by
        rintro _ ⟨q, rfl⟩
        rw [← k_j Z q]; exact Ks_Xk_of_normalizes (continuous_kappa Z _) (conj_mem_image_of_isCyclotomicWeightSubgroup sw _)⟩, fun k m => ⟨fun k' m' O cr => by
        obtain ⟨P, -, u⟩ := (vu p Y Z D χ sw so mo).2.2 O cr
        exact exists_Lg_pow_of_mem_zpowers (u 1) m k' m', no_h1 sw k m, by
        obtain ⟨e, _, rfl⟩ := m
        exact Ks_Xk_of_normalizes (continuous_kappa Z _) (conj_mem_image_of_isCyclotomicWeightSubgroup sw _), xp p Y Z D χ sw so mo k m⟩, no_c6 hi sw mo⟩ rfl w
    exact ⟨x, fun k m => node_of_le le_sup_left (hx k m)⟩
  · exact f1 p Y Z D χ sw so mo (not_exists.1 w)
theorem no_of (vu : CommutatorFlagStatement) (hi : F.InnerOverFieldAtAllDepths) (fu : F.NearIdentityNodeStatement) (xp : AutomorphismSetCondition) (f1 : F1) (uf : U.UF') : NoCyclotomicWeightData := by
  intro p _ Y Z D χ sw so mo
  obtain ⟨x, hx⟩ := exists_common_node vu hi xp f1 uf sw so mo
  obtain ⟨N, hN⟩ := fu p Y x
  obtain ⟨T, -, nd, hT⟩ := lc_st Z (hx 1 ⟨1, one_mem D, map_one _⟩).1
  obtain ⟨P, hP⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Z.E))
    (P := fun e q => (Z.κ e q)⁻¹ * q ∈ N) fun q _ => (((k_con Z).inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one))
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  have key : P.toSubgroup ⊓ D ≤ (T.map Z.κ).comap Z.κ := fun e ⟨a, b⟩ =>
    ⟨e, (hN _ (continuous_kappa Z e) (fun q => interior_subset (hP a) q trivial) (hx _ ⟨e, b, rfl⟩)).elim (hT e), rfl⟩
  refine mo.2.2.2 x (H.nd_of_relIndex_ne_zero (fun z => ?_) nd)
  rw [← Subgroup.relIndex_comap] at z
  have := Subgroup.relIndex_eq_zero_of_le_left key z
  rw [Subgroup.inf_relIndex_right] at this
  exact P.toSubgroup.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero this)
end ProPGrothendieck.SO.S
