import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.FloorExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Main

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation
open AbsoluteGrothendieck.L0 (form)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem tw_form_sum {n m : ℕ} (a : Fin m → ℂ_[p]) (cc : Fin m → Fin n → ℂ_[p]) (x : Fin n → ℤ_[p]) :
    form (∑ k, a k • cc k) x = ∑ k, a k * form (cc k) x := by
  simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem form_eq_zero_of_sen_eigenvalue_one {W : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab0 : F → Fin h → ℤ_[p]}
    (hP : Pair p ρ W act ab0) {N : Matrix (Fin h) (Fin h) ℂ_[p]} (hL : OpenSubgroupModule.Lat p act N) {c : Fin h → ℂ_[p]}
    (hc : c ∈ Module.End.eigenspace (Matrix.toLin' N) ((1 : ℤ) : ℂ_[p])) (v : W)
    (hv : ∀ φ ∈ HomsOfWeight₂ p ρ W 1, φ v = 0) : form c (ab0 v) = 0 := by
  obtain ⟨cc, w, hli, hw⟩ := hL.2.2.2.1
  have hsp : Submodule.span ℂ_[p] (Set.range cc) = ⊤ := hli.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hsp ▸ Submodule.mem_top (x := c))
  have hN : N.mulVec c = c := by
    have := Module.End.mem_eigenspace_iff.1 hc
    simpa [Matrix.toLin'_apply] using this
  have hNc : N.mulVec c = ∑ k, (a k * w k) • cc k := by
    rw [← ha, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hL.2.2.2.2 (w k) (cc k) (hw k), smul_smul]
  have h0 : ∑ k, (a k * ((w k : ℂ_[p]) - 1)) • cc k = 0 := by
    simp only [mul_sub, mul_one, sub_smul, Finset.sum_sub_distrib]
    rw [← hNc, hN, ha, sub_self]
  have hz := Fintype.linearIndependent_iff.1 hli _ h0
  rw [← ha, tw_form_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : w k = 1
  · have hwk : WtF p act 1 (cc k) := hk ▸ hw k
    have := hv _ ((ab_wt hP 1 (cc k)).1 hwk)
    rw [this, mul_zero]
  · have hk' : (w k : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.2 fun e => hk (by exact_mod_cast e)
    rw [(mul_eq_zero.1 (hz k)).resolve_right hk', zero_mul]

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem tw_fac (hG : GalHypS p H0 F ρ) {W : Subgroup F} (hW : IsOpen (W : Set F)) (L : SurfaceTowerFloor p ρ W)
    (u : Fin L.h → F) (hu : ∀ i, u i ∈ W) (hue : ∀ i, L.ab (u i) = Pi.single i 1) (φ : W → ℂ_[p])
    (hφ : isContinuousHomToCp p W φ) (hk : ∀ v : W, L.ab v = 0 → φ v = 0) (v : W) :
    φ v = ∑ i, GaussFieldAbelConverse.zc p (L.ab v i) * φ ⟨u i, hu i⟩ := by
  classical
  obtain ⟨n, gg, π, hπ, -, hs, hrep, hz⟩ := ab_dual hG hW
  have hφz := hz φ hφ
  have hrepL : ∀ z ∈ W, ∀ j, L.ab z j = ∑ i, L.ab (gg i) j * π z i := fun z hz' j => by
    rw [hrep _ (L.hom j) z hz']
  let y : Fin n → ℤ_[p] := ∑ k, L.ab v k • π (u k)
  obtain ⟨w, hw, hwx⟩ := hs (π v - y)
  have hw0 : L.ab w = 0 := by
    funext j
    rw [hrepL w hw j, hwx]
    simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Pi.zero_apply]
    rw [← hrepL v v.2 j]
    have e : ∑ i, L.ab (gg i) j * ∑ k, L.ab (↑v) k * π (u k) i = ∑ k, L.ab (↑v) k * L.ab (u k) j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrepL (u k) (hu k) j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    simp [hue, Pi.single_apply]
  have h1 := hk ⟨w, hw⟩ hw0
  rw [congrFun hφz ⟨w, hw⟩] at h1
  rw [hwx, show π v - y = π v + (-1 : ℤ_[p]) • y by simp [sub_eq_add_neg], tw_form_add, tw_form_smul] at h1
  have h2 : form (fun i => φ (gg i)) (π v) = form (fun i => φ (gg i)) y := by
    simp only [map_neg, map_one, neg_mul, one_mul] at h1
    linear_combination h1
  rw [congrFun hφz v]
  rw [h2]
  simp only [y]
  have e3 : ∀ (m : ℕ) (t : Fin m → Fin n → ℤ_[p]), form (fun i => φ (gg i)) (∑ k, t k) =
      ∑ k, form (fun i => φ (gg i)) (t k) := by
    intro m t
    simp only [form, Finset.sum_apply, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tw_form_smul, congrFun hφz ⟨u k, hu k⟩]

theorem one_add_index_mul_le_floor_rank (hG : GalHypS p H0 F ρ) {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p ρ s) {W : Subgroup F}
    (hW : IsOpen (W : Set F)) (L : SurfaceTowerFloor p ρ W) : 1 + W.index * s 1 ≤ L.h := by
  classical
  obtain ⟨h, act, ab0, hP, hfull, -⟩ := ab_pair hG hW
  obtain ⟨N, hL⟩ := ab_lat hG hW hP hfull
  have hm := ab_mult hG hU hW hP hfull hL 1
  simp only [one_ne_zero, if_false, if_true, zero_add] at hm
  choose u hu hue using fun i => L.onto (Pi.single i 1)
  let E := Module.End.eigenspace (Matrix.toLin' N) ((1 : ℤ) : ℂ_[p])
  let T0 : (Fin h → ℂ_[p]) →ₗ[ℂ_[p]] (Fin L.h → ℂ_[p]) :=
    LinearMap.pi fun i => (LinearMap.proj (⟨u i, hu i⟩ : W)) ∘ₗ (ContinuousPadicComplexHoms p W).subtype ∘ₗ ab_Phi hP.2.2.1
  have hT0 : ∀ c i, T0 c i = form c (ab0 (u i)) := fun _ _ => rfl
  have hinj : Function.Injective (T0 ∘ₗ E.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    rw [Submodule.mem_bot]
    have hφ := ab_form_hom hP.2.2.1 (c : Fin h → ℂ_[p])
    have hk : ∀ v : W, L.ab v = 0 → form (c : Fin h → ℂ_[p]) (ab0 v) = 0 := fun v hv =>
      form_eq_zero_of_sen_eigenvalue_one hP hL c.2 v ((L.ker v).1 hv)
    have hall := tw_fac hG hW L u hu hue _ hφ hk
    have hzero : ab_Phi hP.2.2.1 (c : Fin h → ℂ_[p]) = 0 := by
      refine Subtype.ext (funext fun v => ?_)
      show form (c : Fin h → ℂ_[p]) (ab0 v) = 0
      rw [hall v]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hc i
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, Pi.zero_apply] at this
      rw [hT0] at this
      simp only [this, mul_zero]
    exact Subtype.ext ((ab_Phi_inj hP) (hzero.trans (map_zero _).symm))
  have h3 := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at h3
  have h4 : Module.finrank ℂ_[p] E = W.index * s 1 + 1 := by simpa using hm
  omega

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
