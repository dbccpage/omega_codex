import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem eval_map_ringEquiv_apply (τ : ℂ ≃+* ℂ) (p : ℂ[X]) (w : ℂ) :
    (p.map (τ : ℂ →+* ℂ)).eval (τ w) = τ (p.eval w) := by
  have := Polynomial.eval₂_at_apply (p := p) (τ : ℂ →+* ℂ) w
  rw [Polynomial.eval_map]; simpa using this

theorem collision_parameters_map_eq_image {I : Type} (τ : ℂ ≃+* ℂ) (h : I → ℂ[X]) :
    ({0} ∪ {z | ¬ Function.Injective fun i => ((h i).map (τ : ℂ →+* ℂ)).eval z} : Set ℂ) =
      τ '' ({0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z}) := by
  have key : ∀ w, τ w ∈ ({0} ∪ {z | ¬ Function.Injective fun i =>
      ((h i).map (τ : ℂ →+* ℂ)).eval z} : Set ℂ) ↔
      w ∈ ({0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z} : Set ℂ) := by
    intro w
    have e : (fun i => ((h i).map (τ : ℂ →+* ℂ)).eval (τ w)) =
        (τ : ℂ → ℂ) ∘ (fun i => (h i).eval w) := by
      funext i; exact eval_map_ringEquiv_apply τ (h i) w
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, e,
      Function.Injective.of_comp_iff τ.injective, map_eq_zero_iff _ τ.injective]
  ext z
  constructor
  · intro hz
    exact ⟨τ.symm z, (key _).1 (by rwa [RingEquiv.apply_symm_apply]), τ.apply_symm_apply z⟩
  · rintro ⟨w, hw, rfl⟩
    exact (key w).2 hw

theorem turnStatement_of_circleImage_of_conjugate (hV2 : V2) (hL1 : L1) (hCU : CuspStatement₂) (hTN1 : TurnIsCircleImage) (hTN2 : TurnsConjugate) : TurnStatement := by
  intro τ m t E hChi hTow I _ A a g hg
  classical
  obtain ⟨b, γ, ⟨z0, r, hin, hout, hγ⟩, t0, ht0, rfl⟩ := hg
  have hpc : PathConnectedSpace (M I) := (hV2 I).2
  rcases A.eq_empty_or_nonempty with hA0 | ⟨i0, hi0⟩
  ·
    have hc : cls γ = 1 := by
      rw [cls_congr γ (Path.refl b) (fun s => Subtype.ext (funext fun i =>
        (hγ s).2 i (by simp [hA0]))), cls_refl]
    refine ⟨cls (PathConnectedSpace.somePath a (t I a)), cls_mem _, ?_⟩
    simp [hc, lp, K.one_profinitePow]
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) (hin i0 hi0)
  have hb : ∀ i ∉ A, b.1 i ≠ z0 := fun i hi e => by
    have := hout i hi; rw [e, sub_self, norm_zero] at this; linarith
  set h : I → ℂ[X] := fun i => if i ∈ A then C z0 + C (b.1 i - z0) * X else C (b.1 i) with hh
  have hA : ∀ i ∈ A, h i = C z0 + C (b.1 i - z0) * X := fun i hi => by simp [hh, hi]
  have hnA : ∀ i ∉ A, h i = C (b.1 i) := fun i hi => by simp [hh, hi]
  obtain ⟨hSf, l, hl, -, hsm⟩ := hTN1 I A b z0 h hb hA hnA _ rfl
  obtain ⟨z1, γ1, hz1, hC1⟩ := hsm r hin hout
  let b' : PlaneConfiguration I := ⟨fun i => τ (b.1 i), τ.injective.comp b.2⟩
  set h' : I → ℂ[X] := fun i => (h i).map (τ : ℂ →+* ℂ) with hh'
  have hA' : ∀ i ∈ A, h' i = C (τ z0) + C (b'.1 i - τ z0) * X := fun i hi => by
    simp [hh', hA i hi, Polynomial.map_add, Polynomial.map_mul, b']
  have hnA' : ∀ i ∉ A, h' i = C (b'.1 i) := fun i hi => by simp [hh', hnA i hi, b']
  have hb' : ∀ i ∉ A, b'.1 i ≠ τ z0 := fun i hi => τ.injective.ne (hb i hi)
  obtain ⟨-, l', hl', ⟨z2, γ2, hC2, hT2⟩, -⟩ := hTN1 I A b' (τ z0) h' hb' hA' hnA' _ rfl
  obtain ⟨u, F, hEL⟩ := (hL1 τ).1 _ _ hSf (collision_parameters_map_eq_image τ h)
  have hnat := (hTow.2.2.2 I _ _ u F h (mk.comp l) (mk.comp l') hEL
    (fun z => ⟨l z, funext (hl z), rfl⟩) (fun z => ⟨l' z, funext (hl' z), rfl⟩))
  have hC2' : Circ (τ 0) γ2 := by rw [map_zero]; exact hC2
  obtain ⟨ε, hε, hF⟩ := hCU τ m _ _ u F 0 z1 γ1 z2 γ2 hChi hEL hC1 hC2'
  have hpt : ∀ s, (γ1.map l.continuous) s = γ s := fun s => by
    apply Subtype.ext; funext i
    have e1 : (γ1 s).1 = ex s := by rw [hC1.2.2 s, hz1]; ring
    simp only [Path.map_coe, Function.comp_apply]
    rw [hl, e1]
    by_cases hi : i ∈ A
    · rw [hA i hi, (hγ s).1 i hi]; simp [ex]; ring
    · rw [hnA i hi, (hγ s).2 i hi]; simp
  have hL : profinitePathMap mk (cls γ) = profinitePathMap (mk.comp l) (cls γ1) := by
    rw [profinitePathMap_comp, gmap_cls_eq_cls_map l, cls_congr _ γ hpt]
  have hu1 : t I (mk b) = mk.comp l' (u z1) := by
    refine (hTow.1 I).1 b (l' (u z1)) fun i => ?_
    rw [hl', hEL.2.1 z1, eval_map_ringEquiv_apply]
    congr 1
    rw [hz1]
    by_cases hi : i ∈ A
    · rw [hA i hi]; simp
    · rw [hnA i hi]; simp
  set p := cls (PathConnectedSpace.somePath (mk (l' z2)) a) with hp
  have hpP : p ∈ P (mk (l' z2)) a := cls_mem _
  have hk : profinitePathMap (mk.comp l') (cls γ2) = profinitePathMap mk (cls (γ2.map l'.continuous)) := by
    rw [profinitePathMap_comp, gmap_cls_eq_cls_map]
  obtain ⟨c, hc, hcg⟩ := hTN2 I A a (t0 * profinitePathMap mk (cls γ) * t0⁻¹)
    (p * profinitePathMap mk (cls (γ2.map l'.continuous)) * p⁻¹) ⟨b, γ, ⟨z0, r, hin, hout, hγ⟩, t0, ht0, rfl⟩
    ⟨l' z2, γ2.map l'.continuous, hT2, p, hpP, rfl⟩
  have hk2 : profinitePathMap (mk.comp l') (cls γ2) =
      (p⁻¹ * c) * (t0 * profinitePathMap mk (cls γ) * t0⁻¹) * (p⁻¹ * c)⁻¹ := by
    rw [hk, show (p⁻¹ * c) * (t0 * profinitePathMap mk (cls γ) * t0⁻¹) * (p⁻¹ * c)⁻¹ =
      p⁻¹ * (c * (t0 * profinitePathMap mk (cls γ) * t0⁻¹) * c⁻¹) * p by group, ← hcg]; group
  have hEt : E I t0 ∈ P (t I (mk b)) (t I a) := (hTow.2.1 I (mk b) a).mapsTo ht0
  have hgε : profinitePathMap (mk.comp l') ε ∈ P (mk.comp l' z2) (t I (mk b)) := hu1 ▸ P.map _ hε
  refine ⟨E I t0 * profinitePathMap (mk.comp l') ε * p⁻¹ * c,
    P.mul (P.mul (P.mul hEt hgε) (P.inv hpP)) hc, ?_⟩
  rw [map_mul, map_mul, map_inv, hL, ← hnat, hF, map_mul, map_mul, map_inv, K.lp_map, hk2,
    K.lp_conj, hL]
  group

theorem turnStatementImplication_holds : turnStatementImplication := fun hV2 hL1 _ hCU hTN1 hTN2 => turnStatement_of_circleImage_of_conjugate hV2 hL1 hCU hTN1 hTN2

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
