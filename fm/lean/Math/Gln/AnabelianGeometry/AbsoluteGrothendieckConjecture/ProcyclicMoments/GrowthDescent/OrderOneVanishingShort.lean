import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.NonEigenvectorsOpen
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.AutomorphismFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthStatement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def HasOrderOneGrowthAtPrimitive (Q : Dist p F) (j : ℕ) : Prop :=
  ∀ (V : Subgroup F) (z : F), IsOpen (V : Set F) → z ∈ V → z ∉ NN p 1 V → ∀ k : ℕ, 1 ≤ k →
    ∀ f, IsInd p f {x | z⁻¹ * x ∈ NN p k V} → ‖(V.index : ℂ_[p]) * Q f‖ ≤ (p : ℝ) ^ (k + 2 * j)

def Top2Hyp (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (j : ℕ) : Prop :=
  Continuous φ ∧ ProP p F ∧ χ ∈ U2 p ∧
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasCosetGrowthOrder p Q j V ∧
      HasIntegralCharacterTransform p Q V ∧ IsCharacterEquivariant p φ χ Q V ∧ PowerNearlyFixesHoms p φ V) ∧ (∀ g : F, Inv p Q fun x => g * x * g⁻¹)

end Group

def P1_Cut : Prop :=
  OrderOneCellMassBound p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (Q : Dist p F) (j : ℕ),
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasCosetGrowthOrder p Q j V ∧ HasIntegralCharacterTransform p Q V) →
    (∀ g : F, Inv p Q fun x => g * x * g⁻¹) → HasOrderOneGrowthAtPrimitive p Q j

def S_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (j : ℕ),
    Top2Hyp p φ χ Q j → HasOrderOneGrowthAtPrimitive p Q j → ∀ (V : Subgroup F) (z : F), IsOpen (V : Set F) → z ∈ V →
      z ∉ NN p 1 V → IsNotEigenvector p φ V z → VanAt p Q V z

def NEOpen0_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F)
    (V : Subgroup F), Continuous φ → IsOpen (V : Set F) → HasAbelianisationCoordinates p V → PowerNearlyFixesHoms p φ V →
    ∀ d ∈ V, IsNotEigenvector p φ V d → ∃ O : Set F, IsOpen O ∧ d ∈ O ∧ O ⊆ V ∧ ∀ y ∈ O, IsNotEigenvector p φ V y

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem isNotEigenvector_of_le_of_powerNearlyFixesHoms {φ : MulAut F} (hφ : Continuous φ) {V W : Subgroup F} {y : F}
    (hO : PowerNearlyFixesHoms p φ V) (hWV : W ≤ V) (h : IsNotEigenvector p φ V y) : IsNotEigenvector p φ W y := by
  rintro ⟨j, u, hK, he⟩
  obtain ⟨c, hKc, -⟩ := hO
  have hT : Continuous (φ ^ p ^ j : MulAut F) := continuous_mulAut_pow₆ hφ _
  have hit := hom_eigenvalue_pow p hT hK he (p ^ c)
  apply h
  refine ⟨j + c, u ^ p ^ c, ?_, fun lam hlam => ?_⟩
  · have : (φ ^ p ^ (j + c) : MulAut F) = (φ ^ p ^ c) ^ (p ^ j) := by
      rw [← pow_mul, ← pow_add, add_comm]
    rw [this]; exact keeps_pow_of_keeps hKc _
  · have : (φ ^ p ^ (j + c) : MulAut F) = (φ ^ p ^ j) ^ (p ^ c) := by
      rw [← pow_mul, ← pow_add]
    rw [this]
    exact hit lam (isHom_mono₂ p hlam hWV)

theorem not_isNotEigenvector_one_of_powerNearlyFixesHoms {φ : MulAut F} {V : Subgroup F} (hO : PowerNearlyFixesHoms p φ V) : ¬ IsNotEigenvector p φ V 1 := by
  obtain ⟨c, hc, -⟩ := hO
  intro h
  apply h
  refine ⟨c, 0, hc, fun lam hlam => ?_⟩
  rw [map_one, isHom_map_one₂ p hlam, zero_mul]

theorem powerNearlyFixesHoms_of_powerTrivialModLevel {φ : MulAut F} {V : Subgroup F} (hO : PowerTrivialModLevel p φ V) : PowerNearlyFixesHoms p φ V := by
  obtain ⟨c, hc⟩ := hO
  exact ⟨0 + c, (hc 0).1, fun lam hlam x hx =>
    (hc 0).2.2 V (by rw [e_NS0 p V]) le_rfl lam hlam x hx⟩

end Group

theorem non_eigenvectors_open_of_powerNearlyFixesHoms (hCL : NonEigenvectorSetOpen p) : NEOpen0_Cut p := by
  intro F _ _ _ φ V hφ hVo hAb hO d hdV hne
  classical
  obtain ⟨⟨h, π, hπ, hsurj, hrep⟩, -⟩ := hAb
  obtain ⟨c, hK, hsm⟩ := hO
  set T : MulAut F := φ ^ p ^ c with hTdef
  have hT : Continuous T := continuous_mulAut_pow₆ hφ _
  have hsmall : ∀ i, ∀ x ∈ V, ‖π i (T x) - π i x‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun i x hx =>
    hsm (π i) (hπ i) x hx
  obtain ⟨L, hL⟩ := exists_chart_eq_one_add_sq_smul p hπ hsurj hrep T hT hK hsmall
  set pv : F → Lat p (Fin h) := fun x i => π i x with hpv
  have hit : ∀ m : ℕ, ∀ x ∈ V, pv ((T ^ m) x) = (One p 2 L ^ m) (pv x) := by
    intro m
    induction m with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      rw [pow_succ, MulAut.mul_apply, ih (T x) ((hK x).mpr hx), pow_succ, Module.End.mul_apply]
      exact congrArg _ (hL x hx)
  have hpow : ∀ j, (φ ^ p ^ (j + c) : MulAut F) = T ^ (p ^ j) := by
    intro j
    rw [hTdef, ← pow_mul, ← pow_add, add_comm]
  have hto : ∀ y ∈ V, ¬ IsNotEigenvector p φ V y → ∃ j, Eig p (One p 2 L ^ p ^ j) (pv y) := by
    intro y hy hy'
    obtain ⟨j, u, hKj, he⟩ := not_not.mp hy'
    have hTj : Continuous (φ ^ p ^ j : MulAut F) := continuous_mulAut_pow₆ hφ _
    have h2 := hom_eigenvalue_pow p hTj hKj he (p ^ c)
    refine ⟨j, u ^ p ^ c, ?_⟩
    rw [← hit _ y hy]
    funext i
    have h3 := h2 (π i) (hπ i)
    rw [← pow_mul, ← pow_add] at h3
    rw [hpow j] at h3
    simpa [hpv] using h3
  have hfrom : ∀ y ∈ V, (∃ j, Eig p (One p 2 L ^ p ^ j) (pv y)) → ¬ IsNotEigenvector p φ V y := by
    rintro y hy ⟨j, u, hu⟩ hN
    apply hN
    refine ⟨j + c, u, by rw [hpow j]; exact keeps_pow_of_keeps hK _, fun lam hlam => ?_⟩
    obtain ⟨a, ha⟩ := hrep lam hlam
    have hmem : (T ^ (p ^ j)) y ∈ V := (keeps_pow_of_keeps hK _ y).mpr hy
    rw [hpow j, ha _ hmem, ha y hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 := congrFun (hit (p ^ j) y hy) i
    rw [hu] at h5
    simp only [hpv, Pi.smul_apply, smul_eq_mul] at h5
    rw [h5]; ring
  have hE := hCL h L
  have hpvc : ContinuousOn pv V := continuousOn_pi.mpr fun i => (hπ i).1
  refine ⟨(V : Set F) ∩ pv ⁻¹' {v | ¬ ∃ j : ℕ, Eig p (One p 2 L ^ p ^ j) v},
    hpvc.isOpen_inter_preimage hVo hE, ⟨hdV, fun hh => hfrom d hdV hh hne⟩,
    fun x hx => hx.1, fun y hy hN => hy.2 (hto y hy.1 (not_not.mpr hN))⟩

theorem g5_van_of_short {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {φ : MulAut F} {χ : ℤ_[p]}
    {Q : Dist p F} {j : ℕ} (hNEO : NEOpen0_Cut p) (hS : S_Cut p) (hTH : Top2Hyp p φ χ Q j)
    (h1 : HasOrderOneGrowthAtPrimitive p Q j) (d : F) (hdZ : d ∉ EigenclassElements p φ) :
    ∃ (V : Subgroup F) (O : Set F) (M : OpenNormalSubgroup F),
      IsOpen (V : Set F) ∧ O ⊆ V ∧ (1 : F) ∉ O ∧
      (∀ z ∈ O, ∀ W : Subgroup F, IsOpen (W : Set F) → W ≤ V → z ∈ W → z ∉ NN p 1 W →
        VanAt p Q W z) ∧ ∀ k ∈ (M : Subgroup F), d * k ∈ O := by
  obtain ⟨hφ, -, -, hV, -⟩ := id hTH
  simp only [EigenclassElements, Set.mem_setOf_eq, not_forall] at hdZ
  obtain ⟨V, hVo, hdV, hne⟩ := hdZ
  have hOV : PowerNearlyFixesHoms p φ V := (hV V hVo).2.2.2.2.2
  obtain ⟨O, hOo, hdO, hOVs, hO2⟩ := hNEO F φ V hφ hVo (hV V hVo).1 hOV d hdV hne
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hOo.preimage (continuous_mul_left d)) (show d * 1 ∈ O by rw [mul_one]; exact hdO)
  refine ⟨V, O, M, hVo, hOVs, fun h1' => not_isNotEigenvector_one_of_powerNearlyFixesHoms p hOV (hO2 1 h1'), ?_, fun k hk => hM hk⟩
  intro z hz W hWo hWV hzW hprim
  exact hS F φ χ Q j hTH h1 W z hWo hzW hprim (isNotEigenvector_of_le_of_powerNearlyFixesHoms p hφ hOV hWV (hO2 z hz))

theorem momentVanishingWithoutRank_of_nonEigenvectorSetOpen (hO : OrderOneCellMassBound p) (hP1 : P1_Cut p) (hS : S_Cut p) (hCL : NonEigenvectorSetOpen p) :
    MomentVanishingWithoutRank p := by
  intro F _ _ _ _ _ _ φ χ Q j hφ hP hχ hV hconj f hf
  have hTH : Top2Hyp p φ χ Q j := ⟨hφ, hP, hχ, hV, hconj⟩
  have h1 : HasOrderOneGrowthAtPrimitive p Q j := hP1 hO F Q j (fun V hVo =>
    ⟨(hV V hVo).1, (hV V hVo).2.1, (hV V hVo).2.2.1, (hV V hVo).2.2.2.1⟩) hconj
  exact dist_eq_zero_of_local_vanishing p Q hP (fun V hVo => (hV V hVo).1) f fun d hd =>
    g5_van_of_short p (non_eigenvectors_open_of_powerNearlyFixesHoms p hCL) hS hTH h1 d (fun h => hd (hf d h))

theorem picardReductionImplication_of_momentVanishingWithoutRank (h2 : MomentVanishingWithoutRank p) : ProcyclicMomentsTheorem p := by
  intro F _ _ _ _ _ _ φ χ Q j hφ hP hχ hV hconj f hf
  exact h2 F φ χ Q j hφ hP hχ (fun V hVo => ⟨(hV V hVo).1, (hV V hVo).2.1, (hV V hVo).2.2.2.1,
    (hV V hVo).2.2.2.2.1, (hV V hVo).2.2.2.2.2.1, powerNearlyFixesHoms_of_powerTrivialModLevel p (hV V hVo).2.2.2.2.2.2⟩)
    hconj f hf

theorem familyVanishing_of_short (hO : OrderOneCellMassBound p) (hP1 : P1_Cut p) (hS : S_Cut p) (hCL : NonEigenvectorSetOpen p) :
    AutomorphismFamilyMoments p := by
  intro F _ _ _ _ _ _ I φ χ Q j hφ hP hχ hV hconj f hf
  have h1 : HasOrderOneGrowthAtPrimitive p Q j := hP1 hO F Q j (fun V hVo =>
    ⟨(hV V hVo).1, (hV V hVo).2.1, (hV V hVo).2.2.2.1, (hV V hVo).2.2.2.2.1⟩) hconj
  apply dist_eq_zero_of_local_vanishing p Q hP (fun V hVo => (hV V hVo).1) f
  intro d hd
  have hdZ : ∃ a, d ∉ EigenclassElements p (φ a) := by
    by_contra hn
    push_neg at hn
    exact hd (hf d hn)
  obtain ⟨a, hdZ⟩ := hdZ
  have hTH : Top2Hyp p (φ a) (χ a) Q j :=
    ⟨hφ a, hP, hχ a, fun V hVo => ⟨(hV V hVo).1, (hV V hVo).2.1, (hV V hVo).2.2.2.1,
      (hV V hVo).2.2.2.2.1, ((hV V hVo).2.2.2.2.2 a).1,
      powerNearlyFixesHoms_of_powerTrivialModLevel p ((hV V hVo).2.2.2.2.2 a).2⟩, hconj⟩
  exact g5_van_of_short p (non_eigenvectors_open_of_powerNearlyFixesHoms p hCL) hS hTH h1 d hdZ

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
