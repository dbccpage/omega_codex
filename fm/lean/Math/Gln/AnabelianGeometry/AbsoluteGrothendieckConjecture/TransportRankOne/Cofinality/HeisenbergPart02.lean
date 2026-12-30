import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.WeightOneKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Heis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.LiftModPrimePower

namespace AbsoluteGrothendieck.TransportRankOne.Cof
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions.MM Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem exists_heisenberg_lift₂ {X : Ctx p} (M : Mod X) (k : ℕ) (i0 l0 : Fin M.h) :
    ∃ T : M.V →* cf_H (p ^ k), IsLocallyConstant T ∧ ∀ v : M.V,
      (T v).x = PadicInt.toZModPow k (M.ab v i0) ∧ (T v).y = PadicInt.toZModPow k (M.ab v l0) := by
  have hb := M.ex.2.1
  obtain ⟨T, ⟨hTlc, hTb⟩, -⟩ := hb (cf_H (p ^ k)) (cofinality_lemma4 p k)
    (fun r => ⟨PadicInt.toZModPow k (M.ab (M.b r) i0), PadicInt.toZModPow k (M.ab (M.b r) l0), 0⟩)
  refine ⟨T, hTlc, fun v => ⟨?_, ?_⟩⟩
  · have hu := (hb (Multiplicative (ZMod (p ^ k))) (isPGroup_multiplicative_zmod_pow₃ p k)
      (fun r => Multiplicative.ofAdd (PadicInt.toZModPow k (M.ab (M.b r) i0)))).unique
      (y₁ := cofinalityDef2.comp T) (y₂ := homReductionModPow p (isHom_ab_apply M i0) k)
      ⟨hTlc.comp cofinalityDef2, fun r => by show Multiplicative.ofAdd (T (M.b r)).x = _; rw [hTb r]⟩
      ⟨red_lc p (isHom_ab_apply M i0) k, fun r => rfl⟩
    exact congrArg (fun φ : M.V →* Multiplicative (ZMod (p ^ k)) => Multiplicative.toAdd (φ v)) hu
  · have hu := (hb (Multiplicative (ZMod (p ^ k))) (isPGroup_multiplicative_zmod_pow₃ p k)
      (fun r => Multiplicative.ofAdd (PadicInt.toZModPow k (M.ab (M.b r) l0)))).unique
      (y₁ := cofinalityDef3.comp T) (y₂ := homReductionModPow p (isHom_ab_apply M l0) k)
      ⟨hTlc.comp cofinalityDef3, fun r => by show Multiplicative.ofAdd (T (M.b r)).y = _; rw [hTb r]⟩
      ⟨red_lc p (isHom_ab_apply M l0) k, fun r => rfl⟩
    exact congrArg (fun φ : M.V →* Multiplicative (ZMod (p ^ k)) => Multiplicative.toAdd (φ v)) hu

open Classical in
noncomputable def heisenbergCentreCoord {X : Ctx p} {M : Mod X} {k : ℕ} (T : M.V →* cf_H (p ^ k)) (w : X.F) : ZMod (p ^ k) :=
  if hw : w ∈ M.V then (T ⟨w, hw⟩).z else 0

theorem heisenbergCentreCoord_eq {X : Ctx p} {M : Mod X} {k : ℕ} (T : M.V →* cf_H (p ^ k)) {w : X.F} (hw : w ∈ M.V) :
    heisenbergCentreCoord T w = (T ⟨w, hw⟩).z := by
  unfold heisenbergCentreCoord; rw [dif_pos hw]

theorem heisenbergCentreCoord_mul {X : Ctx p} {M : Mod X} {k : ℕ} {i0 l0 : Fin M.h} (T : M.V →* cf_H (p ^ k))
    (hT : ∀ v : M.V, (T v).x = PadicInt.toZModPow k (M.ab v i0) ∧ (T v).y = PadicInt.toZModPow k (M.ab v l0))
    {w w' : X.F} (hw : w ∈ abModPowKernel₃ M k) (hw' : w' ∈ abModPowKernel₃ M k) :
    heisenbergCentreCoord T (w * w') = heisenbergCentreCoord T w + heisenbergCentreCoord T w' := by
  rw [heisenbergCentreCoord_eq T (M.V.mul_mem hw.1 hw'.1), heisenbergCentreCoord_eq T hw.1, heisenbergCentreCoord_eq T hw'.1,
    show (⟨w * w', M.V.mul_mem hw.1 hw'.1⟩ : M.V) = ⟨w, hw.1⟩ * ⟨w', hw'.1⟩ from rfl, map_mul, cofinality_lemma11,
    (hT _).1]
  simp only [hw.2 i0, zero_mul, add_zero]

theorem tau_lc {X : Ctx p} {M : Mod X} {k : ℕ} (T : M.V →* cf_H (p ^ k)) (hTlc : IsLocallyConstant T) :
    IsLocallyConstant fun v : abModPowKernel₃ M k => heisenbergCentreCoord T v := by
  have hc : Continuous fun v : abModPowKernel₃ M k => (⟨v.1, v.2.1⟩ : M.V) :=
    continuous_subtype_val.subtype_mk _
  have h := (hTlc.comp fun a : cf_H (p ^ k) => a.z).comp_continuous hc
  have he : (fun v : abModPowKernel₃ M k => heisenbergCentreCoord T v) =
      ((fun a : cf_H (p ^ k) => a.z) ∘ T) ∘ fun v : abModPowKernel₃ M k => (⟨v.1, v.2.1⟩ : M.V) :=
    funext fun v => heisenbergCentreCoord_eq T v.2.1
  rw [he]; exact h

theorem exists_step_centreCoordinate_vanishes (hS : NoUniversalUnramifiedNorm p) {X : Ctx p} {M : Mod X} {z : Pt M} (hF : M.IsFull)
    (hz : z.Level) (k : ℕ) (τ : X.F → ZMod (p ^ k))
    (hτ : ∀ w ∈ abModPowKernel₃ M k, ∀ w' ∈ abModPowKernel₃ M k, τ (w * w') = τ w + τ w')
    (hτlc : IsLocallyConstant fun v : abModPowKernel₃ M k => τ v) (MM : ℕ → Mod X)
    (hMM : ∀ j, (MM j).V = abModPowKernel₃ M j ∧ (MM j).IsFull) :
    ∃ m, ∀ y ∈ weightOneKernel (MM (k + m)), τ y = 0 := by
  by_contra hne
  push Not at hne
  have hVc : IsClosed (abModPowKernel₃ M k : Set X.F) := (abModPowKernel₃ M k).isClosed_of_isOpen (isOpen_modPowerKernel M k)
  set Z : Set X.F := Subtype.val '' {v : abModPowKernel₃ M k | τ v ≠ 0} with hZ
  have hZc : IsClosed Z := hVc.isClosedMap_subtype_val _ (hτlc.isOpen_fiber 0).isClosed_compl
  have hle : ∀ m, (MM (k + m)).V ≤ abModPowKernel₃ M k := fun m => by
    rw [(hMM _).1]; exact modPowerKernel_antitone M (by omega)
  let t : ℕ → Set X.F := fun m => weightOneKernel (MM (k + m)) ∩ Z
  have htcl : ∀ m, IsClosed (t m) := fun m => (Y_closed _).inter hZc
  have htd : ∀ m, t (m + 1) ⊆ t m := fun m y hy => ⟨Y_anti (hMM _).2 (hMM _).2
    (by rw [(hMM _).1, (hMM _).1]; exact modPowerKernel_antitone M (by omega)) hy.1, hy.2⟩
  have htn : ∀ m, (t m).Nonempty := fun m => by
    obtain ⟨y, hy, hτy⟩ := hne m
    exact ⟨y, hy, ⟨y, hle m ((mem_weightOneKernel_iff _ y).1 hy).1⟩, hτy, rfl⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  have hyt : ∀ m, y ∈ t m := Set.mem_iInter.1 hy
  obtain ⟨⟨y', hyk⟩, hτy, rfl⟩ := (hyt 0).2
  have hkM : (MM k).V = abModPowKernel₃ M k := (hMM k).1
  have hyMk : y' ∈ (MM k).V := by rw [hkM]; exact hyk
  let g : (MM k).V →* Multiplicative (ZMod (p ^ k)) :=
    { toFun := fun v => Multiplicative.ofAdd (τ v)
      map_one' := by
        have h1 := hτ 1 (abModPowKernel₃ M k).one_mem 1 (abModPowKernel₃ M k).one_mem
        rw [one_mul] at h1
        show Multiplicative.ofAdd (τ 1) = Multiplicative.ofAdd 0
        rw [left_eq_add.mp h1]
      map_mul' := fun v w => by
        have hv : (v : X.F) ∈ abModPowKernel₃ M k := hkM ▸ v.2
        have hw : (w : X.F) ∈ abModPowKernel₃ M k := hkM ▸ w.2
        show Multiplicative.ofAdd (τ (v * w)) = Multiplicative.ofAdd (τ v) * Multiplicative.ofAdd (τ w)
        rw [hτ _ hv _ hw, ofAdd_add] }
  have hglc : IsLocallyConstant g := by
    have hc : Continuous fun v : (MM k).V => (⟨v.1, hkM ▸ v.2⟩ : abModPowKernel₃ M k) :=
      continuous_subtype_val.subtype_mk _
    exact (hτlc.comp_continuous hc).comp Multiplicative.ofAdd
  obtain ⟨l, hl, hlmod⟩ := exists_padic_lift_hom_mod_prime_pow k (MM k).ex.2.1 g hglc
  have hl' : IsHom p (abModPowKernel₃ M k) l := hkM ▸ hl
  have h0 : l y' = 0 := by
    refine hS X M z hF hz y' ?_ k (abModPowKernel₃ M k) (isModPowerKernel_modPowerKernel M k) l hl'
    intro kk W hW
    have hY := (mem_weightOneKernel_iff _ y').1 (hyt kk).1
    have hsub : (MM (k + kk)).V ≤ W := by
      rw [(hMM _).1]
      intro v hv
      exact (hW v).2 ((isModPowerKernel_modPowerKernel M kk v).1 (modPowerKernel_antitone M (by omega) hv))
    refine ⟨hsub hY.1, fun φ hφ => ?_⟩
    exact ((hMM (k + kk)).2 ⟨y', hY.1⟩).1 hY.2 _ (restrict_mem_weightHom_of_le X.ρ hsub 1 φ hφ)
  apply hτy
  have := hlmod ⟨y', hyMk⟩
  rw [h0, map_zero] at this
  exact this.symm

end AbsoluteGrothendieck.TransportRankOne.Cof
