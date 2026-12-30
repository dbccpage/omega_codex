import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.TopModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection Kb)
open ProPGrothendieck.SO.F (lm)
open Subgroup (zpowers)
theorem Vn_le_of_succ_le {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} (h : ∀ i, FrattiniTowerStep X O (i + 1) ≤ FrattiniTowerStep X O i) (i : ℕ) : FrattiniTowerStep X O i ≤ O := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (h i).trans ih
theorem orthogonality_of_rootTower (fr : AffineActionFrame) (tx : RootTowerProperties) : LA := by
  intro p _ Y τ s q u₀ tp ss st hq k bk O σ Γ u π dp nn md r a rs
  obtain ⟨L0, ht, -, frU⟩ := fr p Y τ s q u₀ tp ss st hq
  obtain ⟨tw, -, -, -, -⟩ := tx p Y τ s q u₀ tp ss st hq k bk
  obtain ⟨t0, hX, -⟩ := SO.U.t0_of p Y _ O tw dp.1
  obtain ⟨G, gS, gP, ad, gpw⟩ := gr_ad Y
  obtain ⟨⟨n, n0, g, gO, eu⟩, kb, lgs, -, hπ, onto, hc, I, pa, hI⟩ := md
  have le := Vn_le_of_succ_le fun i => (t0 i).2.2.1
  have HO : FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O ≤ O := iInf_le (fun i => FrattiniTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i) 0
  have nH : ∀ y ∈ O, ∀ z ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O, y * z * y⁻¹ ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O := fun y hy z hz => Subgroup.mem_iInf.2 fun i =>
    Subgroup.mem_subgroupOf.1 ((dp.2.1.2.2.2.1 i).1.conj_mem ⟨z, HO hz⟩ (Subgroup.mem_subgroupOf.2 (Subgroup.mem_iInf.1 hz i)) ⟨y, hy⟩)
  have hx : ∀ (y : O) j, (y : Y.Q) * a j * (u y)⁻¹ ∈ FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O := fun y j => by
    rw [show (y : Y.Q) * a j * (u y)⁻¹ = (y * a j * (y : Y.Q)⁻¹) * (u y * (y : Y.Q)⁻¹)⁻¹ by group]
    exact mul_mem (nH _ y.2 _ (a j).2) (inv_mem ((kb.2 y).2 y.2))
  have Mm : ∀ i, LaM Γ i π I (FrattiniTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i) (FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O) u := fun i =>
    ⟨hπ.2, fun m => by
      have : m ∈ π '' (FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O : Set Y.Q) := onto ▸ Set.mem_univ m
      obtain ⟨y, hy, e⟩ := this
      exact ⟨y, hy, e⟩, fun z hz => (hI ⟨z, HO hz⟩ hz).1, fun y hy z hz => ((hI ⟨z, HO hz⟩ hz).2.2 ⟨y, HO hy⟩).2 hy i⟩
  have πr : ∀ (y : O) j j', π (y * a j * (u y)⁻¹ * (a j' : Y.Q)⁻¹) = Γ.st y (π (a j)) - π (a j') := fun y j j' => by
    rw [hπ.2 _ (hx y j) _ (inv_mem (a j').2), (Mm 0).inv (a j').2, show (y : Y.Q) * a j * (u y)⁻¹ = (y * a j * (y : Y.Q)⁻¹) * (y * (u y)⁻¹) by group,
      hπ.2 _ (nH _ y.2 _ (a j).2) _ (by simpa using inv_mem ((kb.2 y).2 y.2)), ← hc y, ← sub_eq_add_neg]
    exact congrArg (· + Γ.c y - π (a j')) ((hI ⟨a j, HO (a j).2⟩ (a j).2).2.2 y).1.symm
  have hu' : ∀ y, u y = (τ (ofAdd 1) ^ n) g * (τ (ofAdd 1) ^ n) y * ((τ (ofAdd 1) ^ n) g)⁻¹ := fun y => by
    rw [eu, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
  have gO' : (τ (ofAdd 1) ^ n) g ∈ O := by
    have := (kb.2 g).1.2 gO
    rwa [hu' g, mul_inv_cancel_right] at this
  have S : ∀ i, TowerLevelData₂ I (FrattiniTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i) (FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O) (τ (ofAdd 1)) s u (lm p (zC p q)) k {z | ∃ (y : O) (j j' : Fin (r + 1)), z = y * a j * (u y)⁻¹ * (a j' : Y.Q)⁻¹} G := fun i => by
    have HU : FrattiniTowerIntersection (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O ≤ FrattiniTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i := iInf_le _ i
    have o := (t0 i).1
    obtain ⟨e, he⟩ := dp.2.1.1 _ (dp.2.1.2.2.2.1 i).2 (dp.2.1.2.2.2.1 i).1
    have pe : ∀ y ∈ O, y ^ p ^ e ∈ FrattiniTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i := fun y hy => by
      have := (dp.2.1.2.2.2.1 i).1
      have h1 : (⟨y, hy⟩ : O) ^ p ^ e ∈ RelativeTowerStep (ImageRootWeightZeroSubgroup (τ (ofAdd 1)) s) O i := (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow, ← he]; exact pow_card_eq_one')
      exact Subgroup.mem_subgroupOf.1 h1
    exact
      { pa := pa, o := o, HU := HU, ad := ad, tG := gS _ st, sG := gS _ ss, pt := gP _ (gS _ st), ps := gP _ (gS _ ss), ht := ht, hs := ⟨u₀, tp.2.1, bk.2.1⟩, L0 := L0, k0 := bk.1
        bk := bk.2.2.2 _ o, fr := frU _ o
        hu := by rw [eu]; simpa using multiplier_Hm_mul (hasMultiplier_pow ht n) (hasMultiplier_conj_one g)
        cu := continuous_inv_mulAut_of_t2 kb.1
        eu := ⟨o, fun y => by
          by_cases hy : y ∈ O
          · have c := HU ((kb.2 y).2 hy)
            exact ⟨fun h => by simpa using mul_mem (inv_mem c) h, fun h => by simpa using mul_mem c h⟩
          · exact ⟨fun h => absurd ((kb.2 y).1.1 (le i h)) hy, fun h => absurd (le i h) hy⟩⟩
        lu := lgs i
        nu := ⟨n, n0, fun l hl => (log_twisted_eq_log ad (G.pow_mem (gS _ st) n) hu' gO' (le i) (fun y hy => HU ((kb.2 y).2 hy)) pe o hl).trans (gpw _ (gS _ st) l n (growth_property_of_homomorphism ad o hl))⟩
        uH := fun y hy => ⟨by simpa using mul_mem ((kb.2 y).2 (HO hy)) hy, by
          have a1 : u⁻¹ y ∈ O := (kb.2 _).1.1 (by rw [MulAut.apply_inv_self]; exact HO hy)
          have a2 := (kb.2 _).2 a1
          rw [MulAut.apply_inv_self] at a2
          simpa using mul_mem (inv_mem a2) hy⟩
        SubgroupLeWeightZero := hX _ o HU
        RH := by
          rintro _ ⟨y, j, j', rfl⟩
          exact mul_mem (hx y j) (inv_mem (a j').2)
        rs := fun l hl h0 h z hz => rs i l hl h0 (fun y hy j j' => by
          have := h _ ⟨⟨y, hy⟩, j, j', rfl⟩
          rw [hl.2.2 _ (HU (hx ⟨y, hy⟩ j)) _ (inv_mem (HU (a j').2)), form_apply_inv₂ hl (HU (a j').2), ← sub_eq_add_neg] at this
          exact sub_eq_zero.1 this) z hz }
  refine ⟨fun i m h => pairing_D_pow_eq_zero_of_roots (S i) (Mm i) m ?_, fun Wm wD hon i m h => ?_⟩
  · rintro _ ⟨y, j, j', rfl⟩
    rw [πr]
    exact h y j j'
  · obtain ⟨n₀, n0', hon⟩ := hon
    refine pairing_eq_zero_of_orthogonal_submodule (S i) (Mm i) Wm wD n0' ?_ m h
    rintro _ ⟨y, j, j', rfl⟩
    obtain ⟨w, hw, e⟩ := hon y j j'
    exact ⟨w, hw, by rw [πr]; exact e⟩
end ProPGrothendieck.SO.A.B
