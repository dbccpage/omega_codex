import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.JetFunctionals.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.Eigenvectors

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.LocalDataAssembly₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet
  AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA MvPowerSeries Filter Topology
noncomputable section

theorem exists_continuous_equivariant_retraction {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F)
    (hV : IsOpen (V : Set F)) : ∃ vp : F → F, Continuous vp ∧ (∀ y, vp y ∈ V) ∧ (∀ y ∈ V, vp y = y) ∧
      ∀ z ∈ V, ∀ y, vp (z * y) = z * vp y := by
  classical
  let t : F → F := fun y => if y ∈ V then 1 else (Quotient.mk (QuotientGroup.rightRel V) y).out
  have ht : ∀ z ∈ V, ∀ y, t (z * y) = t y := fun z hz y => by
    have e : Quotient.mk (QuotientGroup.rightRel V) (z * y) = Quotient.mk (QuotientGroup.rightRel V) y :=
      Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using V.inv_mem hz))
    simp only [t, e, V.mul_mem_cancel_left hz]
  have hl : IsLocallyConstant t := (IsLocallyConstant.iff_eventually_eq t).2 fun y => by
    have h1 : IsOpen {y' : F | y' * y⁻¹ ∈ V} := hV.preimage (continuous_id.mul continuous_const)
    filter_upwards [h1.mem_nhds (by simp)] with y' hy'
    have := ht _ hy' y
    rwa [inv_mul_cancel_right] at this
  refine ⟨fun y => y * (t y)⁻¹, continuous_id.mul hl.continuous.inv, fun y => ?_, fun y hy => ?_, fun z hz y => ?_⟩
  · by_cases hy : y ∈ V
    · simpa [t, hy] using hy
    · simp only [t, if_neg hy]
      exact QuotientGroup.rightRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel V) y)))
  · simp [t, hy]
  · simp only [ht z hz y, mul_assoc]

variable (p : ℕ) [Fact p.Prime]

theorem jet_functional_mem_weight_span (X : SurfaceGroupLiftData p) (hM : ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → N.Normal → ∀ j : ℕ,
      Spd p X.ρ {f | IsJetFunctional p N j f}) (M : OpenSubgroupAugmentationModule X) (ζ : Fin M.h → ℂ_[p]) (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (j : ℕ) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ M.act.G ∧
      ∀ l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p], (∀ x ∈ relationSpanModOrder p M.toDat ζ j, l x = 0) →
        (fun y : M.V => l fun r => AbsoluteGrothendieck.L0.shift p ζ (zA p (M.D (surfaceGroupLiftSection p X (y : X.F)) r))) ∈
          WeightFunctionSpan p (acW p X.ρ M.V) H Set.univ := by
  classical
  obtain ⟨n, hn⟩ := constantCoeff_translate_groupElem_sub_one hζ
  have hab := M.pair.2.2.1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (JetFunctionals.isOpen_divisibilitySubgroup p M.V_open M.ab hab n) (JetFunctionals.powDivisibleSubgroup p M.V M.ab hab n).one_mem
  have hNV : ∀ v ∈ N.toSubgroup, v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ n ∣ M.ab v i := fun v hv => hN hv
  obtain ⟨H, hHo, hH0, hsp⟩ := hM N.toSubgroup N.isOpen' N.isNormal' j
  obtain ⟨vp, hvc, hvm, hv1, hvz⟩ := exists_continuous_equivariant_retraction M.V M.V_open
  have hadd : ∀ x ∈ M.V, ∀ y ∈ M.V, M.ab (x * y) = M.ab x + M.ab y := fun x hx y hy =>
    funext fun i => (hab i).2 x hx y hy
  have hab1 : M.ab 1 = 0 := by
    have := hadd 1 M.V.one_mem 1 M.V.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  refine ⟨H ⊓ M.act.G, hHo.inter M.act.G_open, inf_le_right, fun l hl => ?_⟩
  let f0 : X.F → ℂ_[p] := fun y => if y ∈ M.V then translatedJetFunctional hζ l (M.D (surfaceGroupLiftSection p X y)) else 0
  have hkey : ∀ z ∈ M.V, ∀ y, f0 (vp (z * y)) - f0 (vp z) =
      translatedJetFunctional hζ l (th p (M.ab z) • M.D (surfaceGroupLiftSection p X (vp y))) := fun z hz y => by
    have h1 := translatedJetFunctional_deriv_lift_cocycle hζ hl hz (hvm y) 1
    simp only [one_smul, one_mul, sub_smul, map_sub] at h1
    simp only [f0, hvz z hz y, hv1 z hz, if_pos hz, if_pos (M.V.mul_mem hz (hvm y))]
    linear_combination h1
  have hdif : ∀ (x : Fin M.R → padicIntMvPowerSeries p M.h) (L : List X.F), (∀ v ∈ L, v ∈ N.toSubgroup) →
      ∀ (m : ℕ) (P : padicIntMvPowerSeries p M.h), (m : ℕ∞) ≤ (iwasawaShiftRingHom hζ P).order → j ≤ m + L.length →
      dif L (fun z => translatedJetFunctional hζ l ((P * th p (M.ab z)) • x)) = 0 := fun x L => by
    induction L with
    | nil =>
      intro _ m P hP hm
      show translatedJetFunctional hζ l ((P * th p (M.ab 1)) • x) = 0
      rw [mul_smul]
      exact translatedJetFunctional_smul_eq_zero_of_le_order hζ hl hP (by simpa using hm) _
    | cons v L ih =>
      intro hL m P hP hm
      have hv := hNV v (hL v (by simp))
      have hL' : ∀ w ∈ L, w ∈ N.toSubgroup := fun w hw => hL w (by simp [hw])
      show dif L (fun z => translatedJetFunctional hζ l ((P * th p (M.ab (v * z))) • x) - translatedJetFunctional hζ l ((P * th p (M.ab z)) • x)) = 0
      rw [iteratedDiff_congr_of_eqOn_subgroup N.toSubgroup L hL' _ (fun z => translatedJetFunctional hζ l ((P * (th p (M.ab v) - 1) * th p (M.ab z)) • x))
        fun z hz => by
          rw [← map_sub, ← sub_smul, hadd v hv.1 z (hNV z hz).1, OpenGroupFoxCalculus.binomialMonomial_add]
          congr 2
          ring]
      refine ih hL' (m + 1) _ ?_ (by simp at hm; omega)
      rw [map_mul]
      refine le_trans ?_ le_order_mul
      push_cast
      exact add_le_add hP (one_le_order_iff_constCoeff_eq_zero.2 (hn _ hv.2))
  have hs := hsp (fun y => f0 (vp y)) ⟨(continuous_translatedJetFunctional_extend_zero hζ hl).comp hvc, ?_, fun u hu v hv w hw y => ?_,
    fun L hL hLj y => ?_⟩
  · let r : (X.F → ℂ_[p]) →ₗ[ℂ_[p]] (M.V → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : M.V → X.F)
    have e : (fun y : M.V => l fun r => AbsoluteGrothendieck.L0.shift p ζ (zA p (M.D (surfaceGroupLiftSection p X (y : X.F)) r))) =
        r (fun y => f0 (vp y)) := by
      funext y
      show _ = f0 (vp y)
      rw [hv1 _ y.2]
      exact (if_pos y.2).symm
    rw [e]
    refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span r hs)
    rintro _ ⟨f, ⟨-, k, hk⟩, rfl⟩
    unfold WeightFunctionSpan
    refine Submodule.subset_span ⟨k, Set.mem_univ k, fun σ hσ y => ?_⟩
    have hσ0 : σ ∈ X.H0 := M.pair.1 hσ.2
    have hy : X.ρ ⟨σ, hσ0⟩ (y : X.F) ∈ M.V := (M.pair.2.1 ⟨σ, hσ0⟩ hσ.2 y).2 y.2
    have ea : acW p X.ρ M.V σ y = ⟨X.ρ ⟨σ, hσ0⟩ y, hy⟩ := by
      rw [acW, dif_pos ⟨hσ0, hy⟩]
    simp only [r, LinearMap.funLeft_apply, ea]
    exact hk ⟨σ, hσ0⟩ hσ.1 y
  · have h1 := translatedJetFunctional_deriv_lift_cocycle hζ hl M.V.one_mem M.V.one_mem 1
    simp only [mul_one, sub_self, hab1, OpenGroupFoxCalculus.binomialMonomial_zero, mul_zero, zero_smul, map_zero, add_zero, one_smul] at h1
    simp only [f0, hv1 1 M.V.one_mem, if_pos M.V.one_mem]
    exact h1.symm
  · have hu' := (hNV u hu).1
    have hv' := (hNV v hv).1
    have hw' := (hNV w hw).1
    rw [hkey _ (M.V.mul_mem hw' (M.V.mul_mem hu' hv')), hkey _ (M.V.mul_mem hw' (M.V.mul_mem hv' hu')),
      hadd _ hw' _ (M.V.mul_mem hu' hv'), hadd _ hw' _ (M.V.mul_mem hv' hu'), hadd _ hu' _ hv', hadd _ hv' _ hu',
      add_comm (M.ab u)]
  · rw [iteratedDiff_congr_of_eqOn_subgroup N.toSubgroup L hL _ (fun z => translatedJetFunctional hζ l ((1 * th p (M.ab z)) • M.D (surfaceGroupLiftSection p X (vp y))))
      fun z hz => by rw [one_mul]; exact hkey z (hNV z hz).1 y]
    exact hdif _ L hL 0 1 (by simp) (by omega)

theorem as_jet : Jet_Cut p := fun X hX M ζ hζ j =>
  semisimpleJetsOfEigenspan_holds M.toDat ζ hζ j (senEigenspanOfWeightVectors_holds X M ζ hζ j (hX.elim (fun h => jetFunctionals_spanned_by_weight_vectors p X h M ζ hζ j) fun h => jet_functional_mem_weight_span p X h M ζ hζ j))

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.LocalDataAssembly₂
