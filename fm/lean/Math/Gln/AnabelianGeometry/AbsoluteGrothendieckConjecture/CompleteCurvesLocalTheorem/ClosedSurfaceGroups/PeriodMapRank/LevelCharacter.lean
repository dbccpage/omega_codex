import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.WeightOneKernel

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.SecondMomentDistributions.MM Filter Topology
open AbsoluteGrothendieck.TransportRankOne.Cof (pow_dvd_iff_toZModPow_eq_zero₃ restrict_mem_weightHom_of_le)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_character_eq_zero_on_weightOneKernel (hCu : ClosedSurfaceClasses.L0.CuspStatement p) (hS : NoUniversalUnramifiedNorm p) {X : Ctx p} {M : Mod X} {z : Pt M} (hF : M.IsFull)
    (hz : z.Level) (k : ℕ) (τ : X.F → ZMod (p ^ k))
    (hτ : ∀ w ∈ abCongruenceSubgroup₂ M k, ∀ w' ∈ abCongruenceSubgroup₂ M k, τ (w * w') = τ w + τ w')
    (hτlc : IsLocallyConstant fun v : abCongruenceSubgroup₂ M k => τ v) (MM : ℕ → Mod X)
    (hMM : ∀ j, (MM j).V = abCongruenceSubgroup₂ M j ∧ (MM j).IsFull) :
    ∃ m, ∀ y ∈ r1_c_Y (MM (k + m)), τ y = 0 := by
  by_contra hne
  push Not at hne
  have hVc : IsClosed (abCongruenceSubgroup₂ M k : Set X.F) := (abCongruenceSubgroup₂ M k).isClosed_of_isOpen (isOpen_abCongruenceSubgroup M k)
  set Z : Set X.F := Subtype.val '' {v : abCongruenceSubgroup₂ M k | τ v ≠ 0} with hZ
  have hZc : IsClosed Z := hVc.isClosedMap_subtype_val _ (hτlc.isOpen_fiber 0).isClosed_compl
  have hle : ∀ m, (MM (k + m)).V ≤ abCongruenceSubgroup₂ M k := fun m => by
    rw [(hMM _).1]; exact abCongruenceSubgroup_antitone M (by omega)
  let t : ℕ → Set X.F := fun m => r1_c_Y (MM (k + m)) ∩ Z
  have htcl : ∀ m, IsClosed (t m) := fun m => (r1_c_Y_closed _).inter hZc
  have htd : ∀ m, t (m + 1) ⊆ t m := fun m y hy => ⟨r1_c_Y_anti (hMM _).2 (hMM _).2
    (by rw [(hMM _).1, (hMM _).1]; exact abCongruenceSubgroup_antitone M (by omega)) hy.1, hy.2⟩
  have htn : ∀ m, (t m).Nonempty := fun m => by
    obtain ⟨y, hy, hτy⟩ := hne m
    exact ⟨y, hy, ⟨y, hle m ((r1_c_Y_mem _ y).1 hy).1⟩, hτy, rfl⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    (htcl 0).isCompact htcl
  have hyt : ∀ m, y ∈ t m := Set.mem_iInter.1 hy
  obtain ⟨⟨y', hyk⟩, hτy, rfl⟩ := (hyt 0).2
  have hkM : (MM k).V = abCongruenceSubgroup₂ M k := (hMM k).1
  have hyMk : y' ∈ (MM k).V := by rw [hkM]; exact hyk
  let g : (MM k).V →* Multiplicative (ZMod (p ^ k)) :=
    { toFun := fun v => Multiplicative.ofAdd (τ v)
      map_one' := by
        have h1 := hτ 1 (abCongruenceSubgroup₂ M k).one_mem 1 (abCongruenceSubgroup₂ M k).one_mem
        rw [one_mul] at h1
        show Multiplicative.ofAdd (τ 1) = Multiplicative.ofAdd 0
        rw [left_eq_add.mp h1]
      map_mul' := fun v w => by
        have hv : (v : X.F) ∈ abCongruenceSubgroup₂ M k := hkM ▸ v.2
        have hw : (w : X.F) ∈ abCongruenceSubgroup₂ M k := hkM ▸ w.2
        show Multiplicative.ofAdd (τ (v * w)) = Multiplicative.ofAdd (τ v) * Multiplicative.ofAdd (τ w)
        rw [hτ _ hv _ hw, ofAdd_add] }
  have hglc : IsLocallyConstant g := by
    have hc : Continuous fun v : (MM k).V => (⟨v.1, hkM ▸ v.2⟩ : abCongruenceSubgroup₂ M k) :=
      continuous_subtype_val.subtype_mk _
    exact (hτlc.comp_continuous hc).comp Multiplicative.ofAdd
  obtain ⟨l, hl, hlmod⟩ := exists_padic_lift_of_isLocallyConstant (r1_surf hCu (MM k)) k g hglc
  have hl' : IsHom p (abCongruenceSubgroup₂ M k) l := hkM ▸ hl
  have h0 : l y' = 0 := by
    refine hS X M z hF hz y' ?_ k (abCongruenceSubgroup₂ M k) (r1_c_Vk_isModPowerKernel M k) l hl'
    intro kk W hW
    have hY := (r1_c_Y_mem _ y').1 (hyt kk).1
    have hsub : (MM (k + kk)).V ≤ W := by
      rw [(hMM _).1]
      intro v hv
      exact (hW v).2 ((r1_c_Vk_isModPowerKernel M kk v).1 (abCongruenceSubgroup_antitone M (by omega) hv))
    refine ⟨hsub hY.1, fun φ hφ => ?_⟩
    exact ((hMM (k + kk)).2 ⟨y', hY.1⟩).1 hY.2 _ (restrict_mem_weightHom_of_le X.ρ hsub 1 φ hφ)
  apply hτy
  have := hlmod ⟨y', hyMk⟩
  rw [h0, map_zero] at this
  exact this.symm

section
variable {X : Ctx p} {M : Mod X} {k : ℕ}
  {B : (Fin M.h → ZMod (p ^ k)) →+ (Fin M.h → ZMod (p ^ k)) →+ ZMod (p ^ k)}

open Classical in
def r1_c_tau (T : M.V →* r1_H B) (w : X.F) : ZMod (p ^ k) :=
  if hw : w ∈ M.V then (T ⟨w, hw⟩).z else 0

theorem r1_c_tau_eq (T : M.V →* r1_H B) {w : X.F} (hw : w ∈ M.V) : r1_c_tau T w = (T ⟨w, hw⟩).z := by
  unfold r1_c_tau; rw [dif_pos hw]

theorem r1_c_x0 (T : M.V →* r1_H B) (hT : ∀ (v : M.V) i, (T v).x i = PadicInt.toZModPow k (M.ab v i))
    {w : X.F} (hw : w ∈ abCongruenceSubgroup₂ M k) : (T ⟨w, hw.1⟩).x = 0 := funext fun i => (hT _ i).trans (hw.2 i)

theorem r1_c_tau_mul (T : M.V →* r1_H B) (hT : ∀ (v : M.V) i, (T v).x i = PadicInt.toZModPow k (M.ab v i))
    {w w' : X.F} (hw : w ∈ abCongruenceSubgroup₂ M k) (hw' : w' ∈ abCongruenceSubgroup₂ M k) :
    r1_c_tau T (w * w') = r1_c_tau T w + r1_c_tau T w' := by
  rw [r1_c_tau_eq T (M.V.mul_mem hw.1 hw'.1), r1_c_tau_eq T hw.1, r1_c_tau_eq T hw'.1,
    show (⟨w * w', M.V.mul_mem hw.1 hw'.1⟩ : M.V) = ⟨w, hw.1⟩ * ⟨w', hw'.1⟩ from rfl, map_mul, r1_Hmul_z,
    r1_c_x0 T hT hw, map_zero, AddMonoidHom.zero_apply, add_zero]

theorem r1_c_tau_lc (T : M.V →* r1_H B) (hTlc : IsLocallyConstant T) :
    IsLocallyConstant fun v : abCongruenceSubgroup₂ M k => r1_c_tau T v := by
  have hc : Continuous fun v : abCongruenceSubgroup₂ M k => (⟨v.1, v.2.1⟩ : M.V) :=
    continuous_subtype_val.subtype_mk _
  have h := (hTlc.comp fun a : r1_H B => a.z).comp_continuous hc
  have he : (fun v : abCongruenceSubgroup₂ M k => r1_c_tau T v) =
      ((fun a : r1_H B => a.z) ∘ T) ∘ fun v : abCongruenceSubgroup₂ M k => (⟨v.1, v.2.1⟩ : M.V) :=
    funext fun v => r1_c_tau_eq T v.2.1
  rw [he]; exact h
end

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
