import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.SpecialLiftConjugates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.ColumnGroupStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorClosedSurface Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem specialLift_conj_cyclotomic_scaling_atEveryPrime : ColLift_Cut_atEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e V d gt H a U n Th hU ψ hψ _hψn m ts
    xs hxs
  obtain ⟨_, _, _hprc, _, _, hker, hAct, _, hec, he1, hlift⟩ := hU.1
  have hV : IsOpen (V : Set F) := hU.2.1
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  set R : Subgroup Ph := AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen with hRdef
  have hRS : R ≤ (V.comap pr) := fun r hr => by
    show pr r ∈ V
    rw [(hker r).2 hr]
    exact V.one_mem
  have hRn : R.Normal := Subgroup.is_normal_topologicalClosure _
  have hRc : IsClosed (R : Set Ph) := Subgroup.isClosed_topologicalClosure _
  set χ' : (V.comap pr) →* ℂ_[p]ˣ := ψ.comp (comapProjection pr V) with hχ'
  have hχR : ∀ r (hr : r ∈ R), χ' ⟨r, hRS hr⟩ = 1 := by
    intro r hr
    have : comapProjection pr V ⟨r, hRS hr⟩ = 1 := Subtype.ext ((hker r).2 hr)
    show ψ (comapProjection pr V ⟨r, hRS hr⟩) = 1
    rw [this, map_one]
  have hxR : AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen ∈ R :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
  set KF : Set F := Subtype.val '' (ψ ⁻¹' {1}) with hKF
  have hKFo : IsOpen KF := hV.isOpenMap_subtype_val _ (hψ.isOpen_fiber 1)
  set W : Set Ph := pr ⁻¹' KF with hW
  have hWo : IsOpen W := hKFo.preimage _hprc
  set O : Set H0 := ⋂ t, {σ : H0 | ρt σ (ts t) * (ts t)⁻¹ ∈ W} with hO
  have hOo : IsOpen O := isOpen_iInter_of_finite fun t =>
    hWo.preimage ((hAct.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  have h1O : (1 : H0) ∈ O := by
    rw [hO, Set.mem_iInter]
    intro t
    show pr (ρt 1 (ts t) * (ts t)⁻¹) ∈ KF
    rw [map_one, MulAut.one_apply, mul_inv_cancel, map_one]
    exact ⟨1, by simp, rfl⟩
  have hSo : IsOpen (Subtype.val '' O : Set (padicInertiaSubgroup p)) := hH0.isOpenMap_subtype_val _ hOo
  obtain ⟨N, hNo, -, hNs⟩ := AbsoluteGrothendieck.SenDataFromTilt.CharP.exists_open_normal_subgroup_subset_baseGaloisGroup p hSo ⟨1, h1O, rfl⟩
  refine ⟨N, hNo, fun σ hσN φ hφ t h => ?_⟩
  have hσO : σ ∈ O := by
    obtain ⟨σ', hσ'O, hσσ'⟩ := hNs hσN
    rw [← Subtype.ext hσσ']
    exact hσ'O
  rw [hO, Set.mem_iInter] at hσO
  set T : Ph := ts t with hT
  set u : Ph := ρt σ T * T⁻¹ with hu
  obtain ⟨v, hv1, hvu⟩ := hσO t
  have huS : u ∈ (V.comap pr) := by
    show pr u ∈ V
    rw [← hvu]
    exact v.2
  have hχu : χ' ⟨u, huS⟩ = 1 := by
    have : comapProjection pr V ⟨u, huS⟩ = v := Subtype.ext hvu.symm
    show ψ (comapProjection pr V ⟨u, huS⟩) = 1
    rw [this]
    exact hv1
  set E : Ph := e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) with hE
  set c : Ph := ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) * E⁻¹ with hc
  have hcl : c ∈ (⁅R, R⁆ : Subgroup Ph).topologicalClosure := (hlift σ).2
  have hρx : ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) = c * E := by rw [hc, inv_mul_cancel_right]
  have hρxR : ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) ∈ R := ((hlift σ).1 _).2 hxR
  set y : Ph := T * ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) * T⁻¹ with hy
  have hyR : y ∈ R := hRn.conj_mem _ hρxR T
  have hyS : y ∈ (V.comap pr) := hRS hyR
  have hcR : c ∈ R :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left R R) hRc hcl
  obtain ⟨_, hlin⟩ := crossedHom_conj_padicInt_linear p (V.comap pr) R hRn hRc χ' hRS hχR hφ e hec (he1 ▸ hxR)
  have hE1 : e (Multiplicative.ofAdd 1) = AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen := he1
  have hxsS : T * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen * T⁻¹ ∈ (V.comap pr) := by
    rw [← hxs t]; exact (xs t).2
  have hxsS' : T * e (Multiplicative.ofAdd 1) * T⁻¹ ∈ (V.comap pr) := by rw [hE1]; exact hxsS
  have hcS : T * c * T⁻¹ ∈ (V.comap pr) := hRS (hRn.conj_mem _ hcR T)
  have hER : E ∈ R := (crossedHom_conj_padicInt_linear p (V.comap pr) R hRn hRc χ' hRS hχR hφ e hec (he1 ▸ hxR)).1 _
  have hES : T * E * T⁻¹ ∈ (V.comap pr) := hRS (hRn.conj_mem _ hER T)
  have hyS' : T * (c * E) * T⁻¹ ∈ (V.comap pr) := by rw [← hρx]; exact hyS
  calc φ ⟨ρt σ (xs t : Ph), h⟩ = φ (⟨u, huS⟩ * ⟨y, hyS⟩ * ⟨u, huS⟩⁻¹) := by
        apply congrArg φ
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hu, hy, hT, hxs t, map_mul, map_inv]
        group
    _ = φ ⟨y, hyS⟩ := crossedHom_conj_of_char_eq_one₂ p (V.comap pr) χ' hφ _ _ hχu (hχR _ hyR)
    _ = φ ⟨T * (c * E) * T⁻¹, hyS'⟩ := apply_subgroup_mk_congr p (V.comap pr) φ _ _ (by rw [hy, hρx])
    _ = φ ⟨T * c * T⁻¹, hcS⟩ + φ ⟨T * E * T⁻¹, hES⟩ :=
        map_conj_mul_eq_add p (V.comap pr) R hRn χ' hRS hχR hφ T c E hcR _ _ _
    _ = 0 + algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) : ℤ_[p]) : ℚ_[p]) *
          φ ⟨T * e (Multiplicative.ofAdd 1) * T⁻¹, hxsS'⟩ := by
        rw [crossedHom_conj_closure_commutator_eq_zero p (V.comap pr) R hRn hRc χ' hRS hχR hφ T c hcl hcS, hlin T _ hES hxsS']
    _ = cyclotomicCharCp p σ * φ (xs t) := by
        rw [zero_add]
        congr 1
        exact apply_subgroup_mk_congr p (V.comap pr) φ _ _ (by rw [hE1, hxs t])

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
