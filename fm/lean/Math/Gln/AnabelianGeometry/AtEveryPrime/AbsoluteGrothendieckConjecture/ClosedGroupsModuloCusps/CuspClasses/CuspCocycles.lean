import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspCocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspVectorSpan
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0
open AbsoluteGrothendieck.L0 (form chi)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (isClosed_rad₂ y_rad cyc_le_of_isClosed)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem two_le_prime_cuspClasses_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h2 : 2 ≤ p := X.hyp.1.1
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem exists_cusp_cocycles_atEveryPrime {U : Subgroup (padicInertiaSubgroup p)} (hUo : IsOpen (U : Set (padicInertiaSubgroup p))) (hU0 : U ≤ X.H0)
    (hUk : actionPreservesSubgroup p X.ρ U M.V) {g n : ℕ} {α β : Fin g → M.V}
    {y : Fin n → M.V} (hM : MarkSys p α β y) (hC : CuspsOf X.x M.V y) :
    ∃ (t : Fin n → padicInertiaSubgroup p → X.F) (H : Subgroup (padicInertiaSubgroup p)),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ U ∧ (∀ f σ, t f σ ∈ M.V) ∧ (∀ f, ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H →
        X.ρ σ (y f) ∈ Cyc (t f σ * y f * (t f σ)⁻¹) ∧
        M.D (X.ρ σ (y f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (M.ab (t f σ))) • M.D (y f)) ∧
      (∀ f, ContinuousOn (fun τ => M.ab (t f τ)) H) ∧
      ∀ f, ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ τ ∈ H,
        M.ab (t f (σ * τ)) = M.ab (t f σ) + M.ab (X.ρ σ (t f τ)) := by
  classical
  obtain ⟨e, H1, he, he1, hH1, hH⟩ := eucl_over_atEveryPrime X M.V M.ex.1 y hC
  have hA : isJointlyContinuousAction p X.H0 X.F X.ρ := X.hyp.1.2.2.2.2.1
  obtain ⟨o, mal⟩ := CappedGroupWeights.cusps_malnormal_openSubgroup_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 M.V M.ex.1 α β y hM
  have : CompactSpace M.V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ M.ex.1).isCompact
  set W := H1 ⊓ U with hW
  have hWo : IsOpen (W : Set (padicInertiaSubgroup p)) := hH1.inter hUo
  let E : Fin n → Multiplicative ℤ_[p] →* X.F := fun f => M.V.subtype.comp (e f)
  have hE : ∀ f, Continuous (E f) := fun f => continuous_subtype_val.comp (he f)
  have hE1 : ∀ f, E f (Multiplicative.ofAdd 1) = y f := fun f => congrArg Subtype.val (he1 f)
  have hEc : ∀ f c, E f c ∈ Cyc (y f : X.F) := fun f c => hE1 f ▸ CuspGroups₂.padicInt_hom_mem_cyc p (E f) (hE f) c
  let Q : Fin n → X.H0 → X.F → Prop := fun f σ v =>
    X.ρ σ (y f) = v * E f (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * v⁻¹
  have hex : ∀ f (σ : padicInertiaSubgroup p), ∃ v ∈ M.V, ∀ h : σ ∈ W, Q f ⟨σ, hU0 h.2⟩ v := by
    intro f σ
    by_cases h : σ ∈ W
    · obtain ⟨v, hv⟩ := hH ⟨σ, hU0 h.2⟩ h.1 f
      exact ⟨v, v.2, fun _ => hv⟩
    · exact ⟨1, one_mem _, fun h' => absurd h' h⟩
  choose t htV ht using hex
  have hab := isHom_abelianization_coord_atEveryPrime M
  have uniq : ∀ f σ v v', v ∈ M.V → v' ∈ M.V → Q f σ v → Q f σ v' → M.ab v = M.ab v' := by
    intro f σ v v' hv hv' h1 h2
    have hs := M.V.mul_mem (M.V.inv_mem hv') hv
    have h3 : E f (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) ≠ 1 := by
      intro h
      simp only [Q, h, mul_one, mul_inv_cancel, EmbeddingLike.map_eq_one_iff] at h1
      exact o f h1
    have h4 := (mal f f (v'⁻¹ * v) _ hs h3 (hEc f _) (by
      have h5 : v'⁻¹ * v * E f (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * (v'⁻¹ * v)⁻¹ =
          v'⁻¹ * (v * E f (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * v⁻¹) * v' := by group
      rw [h5, ← show _ = _ from h1, show _ = _ from h2]
      simpa [mul_assoc] using hEc f _)).2
    have h6 := M.cap.2 _ (cyc_le_of_isClosed (isClosed_rad₂ _) (y_rad hC f) h4)
    have h7 := abelianCoords_mul hab hv' hs
    rwa [mul_inv_cancel_left, h6, add_zero] at h7
  refine ⟨t, W, hWo, inf_le_right, htV, fun f σ hσ => ⟨?_, ?_⟩, fun f => ?_, fun f σ hτ τ' hτ' => ?_⟩
  · rw [show X.ρ σ (y f) = _ from ht f σ hσ, CappedGroupWeights.mem_cyc_conj_iff_conj_mem]
    simpa [mul_assoc] using hEc f _
  · obtain ⟨h1, h2⟩ := eucl_D_pow_atEveryPrime M (e f) (he f) (by rw [he1]; exact y_rad hC f) (inertiaCyclotomicCharVal p σ)
    rw [show X.ρ σ (y f) = _ from ht f σ hσ]
    refine (eucl_D_conj_atEveryPrime M (htV f σ) h1).trans ?_
    rw [h2, he1, smul_smul, mul_comm]
  · refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_isClosed.2 fun C hCc => ?_)
    let i : W → X.H0 := fun τ => ⟨τ, hU0 τ.2.2⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    have hc1 : Continuous fun v : M.V => M.ab v := continuous_pi fun k => (hab k).1.domRestrict
    have hchi : Continuous fun τ : W => inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) :=
      (inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val
    have hZ : IsClosed {q : W × M.V | M.ab q.2 ∈ C ∧ Q f (i q.1) q.2} := by
      refine (hCc.preimage (hc1.comp continuous_snd)).inter (isClosed_eq ?_ ?_)
      · exact hA.comp ((hi.comp continuous_fst).prodMk continuous_const)
      · have hv : Continuous fun q : W × M.V => (q.2 : X.F) := continuous_subtype_val.comp continuous_snd
        exact (hv.mul ((hE f).comp (continuous_ofAdd.comp (hchi.comp continuous_fst)))).mul hv.inv
    convert isClosedMap_fst_of_compactSpace _ hZ using 1
    ext τ
    refine ⟨fun h => ⟨(τ, ⟨t f τ, htV f τ⟩), ⟨h, ht f τ τ.2⟩, rfl⟩, ?_⟩
    rintro ⟨⟨τ', v⟩, ⟨h1, h2⟩, rfl⟩
    show M.ab (t f τ') ∈ C
    rwa [uniq f _ _ _ (htV f τ') v.2 (ht f τ' τ'.2) h2]
  · obtain ⟨τ, hτ0⟩ := σ
    let σ : X.H0 := ⟨τ, hτ0⟩
    let σ' : X.H0 := ⟨τ', hU0 hτ'.2⟩
    have hρ : X.ρ σ (t f τ') ∈ M.V := (hUk σ hτ.2 _).2 (htV f τ')
    have h1 := CuspGroups₂.grp_loc_ext p (X.ρ σ) (EquivariantQuotient.quo_cont X.ρ hA σ) (E f) (hE f) (inertiaCyclotomicCharVal p τ) (t f τ)
      (by rw [hE1]; exact ht f τ hτ) (inertiaCyclotomicCharVal p τ')
    have h2 : Q f (σ * σ') (X.ρ σ (t f τ') * t f τ) := by
      show X.ρ (σ * σ') (y f) = _
      rw [map_mul, MulAut.mul_apply, show X.ρ σ' (y f) = _ from ht f τ' hτ', map_mul, map_mul, map_inv,
        CuspGroups₂.grp_loc_chi_mul, h1]
      simp only [σ, σ', mul_assoc, mul_inv_rev]
    show M.ab (t f (τ * τ')) = _
    rw [uniq f (σ * σ') _ _ (htV f _) (M.V.mul_mem hρ (htV f τ)) (ht f (τ * τ') (W.mul_mem hτ hτ')) h2,
      abelianCoords_mul hab hρ (htV f τ)]
    exact add_comm _ _

theorem eucl_gal_atEveryPrime (z : PtAtEveryPrime M) {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) {g n : ℕ} {α β : Fin g → M.V}
    {y : Fin n → M.V} (hM : MarkSys p α β y) (hC : CuspsOf X.x M.V y) :
    ∃ (a : Fin n → Fin (M.d + 1) → ℂ_[p]) (t : Fin n → padicInertiaSubgroup p → X.F) (H : Subgroup (padicInertiaSubgroup p)),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ U ∧ ∀ f, ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → t f σ ∈ M.V ∧
        X.ρ σ (y f) ∈ Cyc (t f σ * y f * (t f σ)⁻¹) ∧
        M.D (X.ρ σ (y f)) = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) * th p (M.ab (t f σ))) • M.D (y f) ∧
        ∀ j, form (z.c j) (M.ab (t f σ)) =
          chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a f j - a f j := by
  obtain ⟨hUo, hU0, hUk, hUf⟩ := hU
  obtain ⟨t, W, hWo, hle, htV, h1, h2, h3⟩ := exists_cusp_cocycles_atEveryPrime hUo hU0 hUk hM hC
  have hcoc : ∀ f j, ∃ a : ℂ_[p], ∀ τ ∈ W, form (z.c j) (M.ab (t f τ)) =
      GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p τ ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) * τ • a - a := by
    intro f j
    refine GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂_atEveryPrime p W 1 (fun τ => form (z.c j) (M.ab (t f τ))) (two_le_prime_cuspClasses_atEveryPrime X) hWo one_ne_zero
      ((TransportRankOne.Pair.continuous_form_right (z.c j)).comp_continuousOn (h2 f)) fun τ hτ τ' hτ' => ?_
    show form (z.c j) (M.ab (t f (τ * τ'))) = _
    rw [h3 f ⟨τ, hU0 (hle hτ)⟩ hτ τ' hτ', TransportRankOne.Pair.form_map_add, hUf ⟨τ, hU0 (hle hτ)⟩ (hle hτ) _ (htV f τ') j,
      zpow_one]
    rfl
  choose a ha using hcoc
  refine ⟨a, t, W, hWo, hle, fun f σ hσ => ⟨htV f σ, (h1 f σ hσ).1, (h1 f σ hσ).2, fun j => ?_⟩⟩
  rw [ha f j σ hσ, zpow_one]
  rfl

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
