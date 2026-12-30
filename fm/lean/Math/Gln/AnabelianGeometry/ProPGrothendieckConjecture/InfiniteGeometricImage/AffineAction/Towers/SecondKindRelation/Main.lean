import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.Estimate
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.SecondKindRelation.RootDifferences

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Multiplicative ProPGrothendieck.SO.C ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (PreservesSubgroupFamily PowerHasSingleRoot FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open Subgroup (zpowers)
open MulAut (conj)
open ProPGrothendieck.VirtuallySolubleAction (AdK IsPolynomialAlongLayer)
open scoped Classical
theorem j2_of (fr : AffineActionFrame) (tx : RootTowerProperties) : J2 := by
  rintro p hp Y τ s q u₀ tp ss st nq k bk O σ Γ u π dp nn ⟨⟨n, n0, g, hg, hu⟩, kb, lgs, ⟨a₀, a1, hσ, -, η, -, -, υ, cυ, υ1, rel⟩, hπ, sπ, hc, I, pa, m8⟩ r a rs m N tw Dm h3 α h4
  obtain ⟨L0, hmt, -, frO⟩ := fr p Y τ s q u₀ tp ss st nq
  obtain ⟨T, -, kss, -, -⟩ := tx p Y τ s q u₀ tp ss st nq k bk
  obtain ⟨G, gS, -, H, gpw⟩ := gr_ad Y
  have o := dp.1
  obtain ⟨-, a2, -⟩ := SO.U.t0_of p Y _ O T o
  have tG := gS _ st
  have sG := gS _ ss
  have lH : ∀ i, FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O ≤ FrattiniTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i := fun i => iInf_le _ i
  have ke : IsOpenInvariant u O := ⟨o, fun y => (kb.2 y).1⟩
  have cu := kb.1
  have hmu : HasMultiplier₂ u 1 := by
    rw [hu]
    simpa using multiplier_Hm_mul (hasMultiplier_pow hmt n) (hasMultiplier_conj_one g)
  obtain ⟨N', lgN⟩ := lgs 0
  have c1 : ∀ g' f : Y.Q → ℂ_[p], IsZeroExtendedHom O g' → f = g' ∘ u - g' → f ∘ u = f → (∀ y, IsRootDifference (zpowers (τ (ofAdd 1))) O y → f y = 0) → f = 0 :=
    fun g' f h1 e fu r => j2_c1 H o tG st.1 (gpw _ tG) bk n0 hg hu cu ke lgN h1 e fu r
  have uH : ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, u z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O := fun z hz => by
    have := mul_mem ((kb.2 z).2 (lH 0 hz)) hz
    simpa using this
  have mI : ∀ y ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, ∀ i, Γ.I i (π y) (π z) = I (FrattiniTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i) y z :=
    fun y hy z hz i => ((m8 ⟨z, lH 0 hz⟩ hz).2.2 ⟨y, lH 0 hy⟩).2 hy i
  have hρ : ∀ y : O, ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, Γ.ρ y (π z) = π (y * z * y⁻¹) := fun y z hz => ((m8 ⟨z, lH 0 hz⟩ hz).2.2 y).1
  have hρ' : ∀ y : O, ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, Γ.ρ y (π z) = π ((y : Y.Q) * z * (y : Y.Q)⁻¹) := hρ
  have hS : ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, Γ.S (π z) = π ((s ^ a₀) z) := fun z hz => by rw [(m8 ⟨z, lH 0 hz⟩ hz).2.1, hσ]
  have hD : ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, π z + Γ.D (π z) = π (u z) := fun z hz => (m8 ⟨z, lH 0 hz⟩ hz).1
  have ks : IsOpenInvariant (s ^ a₀) O := ⟨o, fun y => ⟨fun h => by
    have e : (s ^ a₀) (σ⁻¹ ⟨_, h⟩ : O) = (s ^ a₀) y := by rw [← hσ]; simp
    rw [← (s ^ a₀).injective e]
    exact (σ⁻¹ ⟨_, h⟩ : O).2, fun h => hσ ⟨y, h⟩ ▸ (σ ⟨y, h⟩).2⟩⟩
  have sH : ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, (s ^ a₀) z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O := fun z hz => j2_sH T o (continuous_coe_pow ss.1 a₀) (towerStable_pow ss.1 kss a₀) ks hz
  have hq : Γ.q = q ^ a₀ := j2_q tp ss.1 n0 hu cυ υ1 rel
  obtain ⟨c₀, la, hL⟩ := j2_lq nq
  obtain ⟨μ, hμ, rfl⟩ := sπ.ge (Set.mem_univ m)
  obtain ⟨β, hβ, rfl⟩ := sπ.ge (Set.mem_univ α)
  have hK := fun (l : Y.Q → ℤ_[p]) (hl : IsZeroExtendedHom O l) => j2_K dp nn pa mI hπ sπ hl
  have cj := fun y (hy : y ∈ O) z (hz : z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O) => conj_mem_towerTop_of_twoFormsKillEachFloor dp hy hz
  have ev : ∀ f : Y.Q → ℂ_[p], IsZeroExtendedHom O f → lg s f μ = ((k : ℂ_[p]) + 1) * lm p (zC p q) * f μ := fun f hf => by
    rw [hL]
    exact j2_ev H o sG ss.1 (gpw _ sG) la a1 hq ks sH hS hρ hK cj sπ hμ tw hf
  have n1 : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n0
  have kt : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ u = l → lg (τ (ofAdd 1)) l = 0 := fun l hl e => by
    have b := j2_lt H o st.1 (gpw _ tG) hg hu ke hl
    rw [j2_ker e] at b
    exact (smul_eq_zero.1 b.symm).resolve_left n1
  have c3 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ u = l → l μ = 0 := fun l hl e => j2_c3 H o tG sG L0 bk.1 (frO O o) (a2 O o (lH 0) hμ) ev hl (kt l hl e)
  obtain ⟨i1, i2, i3, -, -⟩ := pa O o
  have ho : ∀ y ∈ O, IsZeroExtendedHom O (I O y) := fun y hy => (i1 _).2 ⟨y, hy, rfl⟩
  have πe : ∀ y ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, π y = π z → ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom O l → l y = l z := fun y hy z hz e l hl => by
    obtain ⟨K, hK'⟩ := hK l hl
    rw [← hK' y hy, ← hK' z hz, e]
  have Iu : I O (u μ) = I O μ := funext fun ξ => by
    by_cases hξ : ξ ∈ O
    · rw [i2, i2 μ, πe _ (uH μ hμ) _ hμ (by rw [← hD μ hμ, Dm, add_zero]) _ (ho ξ hξ)]
    · rw [i2, i2 μ, SO.U.u_off pa o hξ, SO.U.u_off pa o hξ]
  have fu : I O μ ∘ u = I O μ := funext fun ζ => by
    have := i3 u 1 hmu ke μ ζ
    rw [Iu, Units.val_one, one_mul] at this
    exact this
  have π1 : π 1 = 0 := by simpa using hπ.2 1 (one_mem _) 1 (one_mem _)
  have πi : ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, π z⁻¹ = -π z := fun z hz => by
    have := hπ.2 z hz _ (inv_mem hz)
    rw [mul_inv_cancel, π1] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have cH : ∀ y ∈ O, y * (u y)⁻¹ ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O := fun y hy => by
    have := inv_mem ((kb.2 y).2 hy)
    simpa using this
  have stH : ∀ y ∈ O, ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, y * z * (u y)⁻¹ ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O := fun y hy z hz => by
    have := mul_mem (cj y hy z hz) (cH y hy)
    simpa [mul_assoc] using this
  have stπ : ∀ y : O, ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, Γ.st y (π z) = π (y * z * (u y)⁻¹) := fun y z hz => by
    rw [FloorPairingModule.st, hρ' y z hz, hc y, ← hπ.2 _ (cj _ y.2 _ hz) _ (cH _ y.2)]
    congr 1
    simp [mul_assoc]
  have r1 : ∀ y, IsRootDifference (zpowers (τ (ofAdd 1))) O y → I O μ y = 0 := fun y hy => zC_injective (by
    have := rs 0 (zC p ∘ I O μ) (isForm_padicComplex_comp (ho μ (lH 0 hμ))) (kt _ (isForm_padicComplex_comp (ho μ (lH 0 hμ))) (by rw [Function.comp_assoc, fu])) (fun y' hy' j j' => congrArg (zC p) (by
      have h := h3 ⟨y', hy'⟩ j j'
      rw [stπ _ _ (a j).2, map_sub, mI μ hμ _ (stH y' hy' _ (a j).2) 0, mI μ hμ _ (a j').2 0, sub_eq_zero] at h
      exact h)) y hy
    simpa using this)
  have z0 : I O μ = 0 := j2_s1 o pa hmu ke c1 (lH 0 hμ) c3 fu r1
  obtain ⟨f₀, hf, f0, kx, dv⟩ := j2_f0 T dp
  have wH : ∀ y ∈ O, y * β * (u y)⁻¹ * β⁻¹ ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O := fun y hy => mul_mem (stH y hy β hβ) (inv_mem hβ)
  have h4' : ∀ (y x : O) (i : ℕ), I (FrattiniTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i) μ ((x : Y.Q)⁻¹ * ((y : Y.Q) * β * (u y)⁻¹ * β⁻¹) * x) =
      N * ((if y⁻¹ * x ∈ RelativeTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i then 1 else 0) - if x ∈ RelativeTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i then 1 else 0) := fun y x i => by
    have w1 : (x : Y.Q)⁻¹ * ((y : Y.Q) * β * (u y)⁻¹ * β⁻¹) * x ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O := by simpa using cj _ (inv_mem x.2) _ (wH y y.2)
    rw [← h4 y i x, stπ y β hβ, sub_eq_add_neg, ← πi β hβ, ← hπ.2 _ (stH y y.2 β hβ) _ (inv_mem hβ), ← mI μ hμ _ w1 i, ← (Γ.iv.1 i x (π μ) _).1, hρ' x _ w1]
    congr 2
    simp [mul_assoc]
  have s2 := j2_s2 dp pa (fun y => (kb.2 y).1) hf dv hμ (lH 0 hβ) z0 wH h4'
  have fu' : (zC p ∘ f₀) ∘ u = zC p ∘ f₀ := funext fun y => congrArg (zC p) (by
    by_cases hy : y ∈ O
    · have := hf.2.2 _ (lH 0 ((kb.2 y).2 hy)) _ hy
      rw [inv_mul_cancel_right, kx _ (a2 O o (lH 0) ((kb.2 y).2 hy)), zero_add] at this
      exact this
    · rw [hf.2.1 _ (mt (kb.2 y).1.1 hy), hf.2.1 _ hy])
  have fne : zC p ∘ f₀ ≠ 0 := fun e => f0 (funext fun y => zC_injective (by simpa using congrFun e y))
  obtain ⟨h, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨c, c_1, c_2⟩ := j2_sep b cu ke (isForm_padicComplex_comp hf) fun g' hg' e => fne (c1 g' _ hg' e fu' fun y hy => by simp [kx y (rootDifference_mem_imageRootWeightZeroSubgroup hy)])
  exact j2_fin (x := Subtype.val ∘ x) c_1 c_2 (fun j => (x j).2) s2
end ProPGrothendieck.SO.A.B
