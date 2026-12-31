import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Tripod
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.CuspCocycles
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cusp_conj_action_eq_character {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (z : F) (hc : AtCusp p ρ z) (V : Subgroup F)
    [hN : V.Normal] (q : F) (y : V) (hcy : Cyc (y : F) = Cyc (q⁻¹ * z * q⁻¹⁻¹) ⊓ V) (h10 : H1 ≤ H0)
    (ρ1 : H1 →* MulAut V) (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v) :
    ∃ e : Multiplicative ℤ_[p] →* V, Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
      ∀ σ : H1, q⁻¹ * ρ ⟨σ, h10 σ.2⟩ (q * y * q⁻¹) * q =
        e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
  let ρq : H0 →* MulAut F := (MulAut.conj (MulAut.conj q⁻¹)).toMonoidHom.comp ρ
  have hρq : ∀ σ u, ρq σ u = q⁻¹ * ρ σ (q * u * q⁻¹) * q := fun σ u => by
    simp [ρq, MulAut.conj_apply, MulAut.mul_apply]
  let ρq1 : H1 →* MulAut V := (MulAut.conj (MulAut.conjNormal q⁻¹ : MulAut V)).toMonoidHom.comp ρ1
  have hρq1 : ∀ (σ : H1) (u : V), ((ρq1 σ u : V) : F) = ρq ⟨σ, h10 σ.2⟩ u := fun σ u => by
    rw [hρq]
    simp [ρq1, MulAut.conj_apply, MulAut.mul_apply, hρ1]
  have hAq : isJointlyContinuousAction p H0 F ρq := by
    unfold isJointlyContinuousAction
    simp only [hρq]
    exact (continuous_const.mul (hA.comp (continuous_fst.prodMk
      ((continuous_const.mul continuous_snd).mul continuous_const)))).mul continuous_const
  have hcq : AtCusp p ρq (q⁻¹ * z * q⁻¹⁻¹) := by
    obtain ⟨e, he, he1, heσ⟩ := hc
    refine ⟨(MulAut.conj q⁻¹).toMonoidHom.comp e, (continuous_const.mul he).mul continuous_const,
      by simp [he1], fun σ => ?_⟩
    rw [hρq, show q * (q⁻¹ * z * q⁻¹⁻¹) * q⁻¹ = z by group, heσ]
    simp
  obtain ⟨e, he, he1, heσ⟩ := atCusp_res p ρq hAq _ hcq V y hcy h10
    ρq1 hρq1
  exact ⟨e, he, he1, fun σ => by rw [← heσ, hρq1, hρq]⟩

theorem exists_cusp_cocycle_near {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (q : F) (h10 : H1 ≤ H0) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (ρ1 : H1 →* MulAut V) (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v) :
    ∃ f : H1 → V, Coc p ρ1 f ∧ Near p H1 fun σ => (f σ : F) = q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q := by
  classical
  let φ : H1 → F := fun σ => q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q
  have hinc : Continuous fun σ : H1 => (⟨σ, h10 σ.2⟩ : H0) := continuous_subtype_val.subtype_mk _
  have hφc : Continuous φ := continuous_const.mul (hA.comp (hinc.prodMk continuous_const))
  have hφm : ∀ σ τ : H1, φ (σ * τ) = φ σ * ρ ⟨σ, h10 σ.2⟩ (φ τ) := by
    intro σ τ
    have e : (⟨(σ * τ : H1), h10 (σ * τ).2⟩ : H0) = ⟨σ, h10 σ.2⟩ * ⟨τ, h10 τ.2⟩ := rfl
    simp only [φ, e, map_mul, map_inv, MulAut.mul_apply]
    group
  have hφ1 : φ 1 = 1 := by
    have e : (⟨(1 : H1), h10 (1 : H1).2⟩ : H0) = 1 := rfl
    simp only [φ, e, map_one, MulAut.one_apply, inv_mul_cancel]
  have hk : ∀ (σ : H1) (u : F), u ∈ V → ρ ⟨σ, h10 σ.2⟩ u ∈ V := fun σ u hu => by
    rw [← hρ1 σ ⟨u, hu⟩]; exact (ρ1 σ ⟨u, hu⟩).2
  let K : Subgroup H1 :=
    { carrier := {σ | φ σ ∈ V}
      mul_mem' := fun {σ τ} hσ hτ => by
        show φ _ ∈ V
        rw [hφm]; exact V.mul_mem hσ (hk σ _ hτ)
      one_mem' := by
        show φ _ ∈ V
        rw [hφ1]; exact V.one_mem
      inv_mem' := fun {σ} hσ => by
        show φ _ ∈ V
        have h1 := hφm σ⁻¹ σ
        rw [inv_mul_cancel, hφ1] at h1
        rw [eq_inv_of_mul_eq_one_left h1.symm]
        exact V.inv_mem (hk σ⁻¹ _ hσ) }
  have hKo : IsOpen ((K.map H1.subtype : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_map]
    exact hH1.isOpenMap_subtype_val _ (hV.preimage hφc)
  have hKle : K.map H1.subtype ≤ H1 := Subgroup.map_subtype_le K
  have hKm : ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ K.map H1.subtype → φ σ ∈ V := by
    rintro σ ⟨τ, hτ, e⟩
    rw [← show τ = σ from Subtype.ext e]; exact hτ
  let f : H1 → V := fun σ => if h : φ σ ∈ V then ⟨φ σ, h⟩ else 1
  have hf : ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ K.map H1.subtype → (f σ : F) = φ σ := fun σ hσ => by
    simp only [f, dif_pos (hKm σ hσ)]
  refine ⟨f, ⟨K.map H1.subtype, hKo, hKle, ?_, fun σ τ hσ hτ => Subtype.ext ?_⟩,
    K.map H1.subtype, hKo, hKle, hf⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hφc.continuousOn.congr fun σ hσ => hf σ hσ
  · rw [hf _ (Subgroup.mul_mem _ hσ hτ), Subgroup.coe_mul, hf σ hσ, hρ1, hf τ hτ, hφm]

theorem cusp_at_of_near {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (z : F) (hc : AtCusp p ρ z) (V : Subgroup F)
    [hN : V.Normal] (q : F) (y : V) (hcy : Cyc (y : F) = Cyc (q⁻¹ * z * q⁻¹⁻¹) ⊓ V) (h10 : H1 ≤ H0)
    (ρ1 : H1 →* MulAut V) (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v)
    (f : H1 → V) (hf : Near p H1 fun σ => (f σ : F) = q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q) : TwistActsByCharacterPower p ρ1 f y := by
  obtain ⟨K, hKo, hKle, hK⟩ := hf
  obtain ⟨e, he, he1, heσ⟩ := cusp_conj_action_eq_character p ρ hA z hc V q y hcy h10 ρ1 hρ1
  refine ⟨e, he, he1, K, hKo, hKle, fun σ hσ => Subtype.ext ?_⟩
  have h1 : (f σ : F) = q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q := hK σ hσ
  show (f σ : F) * ((ρ1 σ y : V) : F) * (f σ : F)⁻¹ = _
  rw [← heσ, h1, hρ1, map_mul, map_mul, map_inv]
  group

theorem cuspDifferenceLowersWeight_holds : CuspProperties p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V hV hN
  have hA : isJointlyContinuousAction p H0 F ρ := hM.1.2.2.2.2.1
  obtain ⟨g', m, α', β', y, hMS, hCO, hlast⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p F g n α β x hM.1.2.2.1 hM.2.1 V hV c
  obtain ⟨H1, h10, ρ1, hρ1, hM1, -, hW1⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup p H0 F ρ g n α β x hM V g' (m + 1) α' β' y hV hMS hCO
  refine ⟨H1, h10, ρ1, g', m, α', β', y, hρ1, hM1, hW1 hW,
    atCusp_res p ρ hA (x c) hc V (y (Fin.last m)) hlast h10 ρ1 hρ1, fun q => ?_⟩
  have hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)) := hM1.1.2.1
  obtain ⟨f, hf, hK⟩ := exists_cusp_cocycle_near p ρ hA V hV q h10 hH1 ρ1 hρ1
  obtain ⟨c', v, hv, hcy⟩ := hCO.2 c q⁻¹
  exact ⟨f, c', ⟨v, hv⟩, hf, cusp_at_of_near p ρ hA (x c) hc V q _ hcy.symm h10 ρ1 hρ1 f hK, hK⟩

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.CuspCocycles
