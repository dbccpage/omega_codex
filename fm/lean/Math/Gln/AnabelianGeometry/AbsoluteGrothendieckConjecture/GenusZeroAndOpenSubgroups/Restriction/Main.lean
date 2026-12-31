import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}

theorem coe_mem_of_map_subtype (U : Subgroup V) (w : U.map V.subtype) : (w : F) ∈ V := by
  obtain ⟨v, _, e⟩ := w.2
  exact e ▸ v.2

theorem mk_mem_of_map_subtype (U : Subgroup V) (w : U.map V.subtype) : (⟨w, coe_mem_of_map_subtype U w⟩ : V) ∈ U := by
  obtain ⟨v, hv, e⟩ := w.2
  have : (⟨w, coe_mem_of_map_subtype U w⟩ : V) = v := Subtype.ext e.symm
  rw [this]
  exact hv

def toMapSubtype (U : Subgroup V) (u : U) : U.map V.subtype := ⟨((u : V) : F), ⟨(u : V), u.2, rfl⟩⟩

def ofMapSubtype (U : Subgroup V) (w : U.map V.subtype) : U := ⟨⟨w, coe_mem_of_map_subtype U w⟩, mk_mem_of_map_subtype U w⟩

theorem isOpen_map_subtype_of_isOpen₂ (hV : IsOpen (V : Set F)) (U : Subgroup V) (hU : IsOpen (U : Set V)) :
    IsOpen ((U.map V.subtype : Subgroup F) : Set F) := by
  rw [Subgroup.coe_map]
  exact hV.isOpenMap_subtype_val _ hU

theorem isHom_comp_toMapSubtype (U : Subgroup V) {ψ : U.map V.subtype → ℂ_[p]}
    (hψ : isContinuousHomToCp p (U.map V.subtype) ψ) : isContinuousHomToCp p U fun u => ψ (toMapSubtype U u) :=
  ⟨hψ.1.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _),
    fun u v => hψ.2 (toMapSubtype U u) (toMapSubtype U v)⟩

theorem isHom_comp_ofMapSubtype (U : Subgroup V) {φ : U → ℂ_[p]} (hφ : isContinuousHomToCp p U φ) :
    isContinuousHomToCp p (U.map V.subtype) fun w => φ (ofMapSubtype U w) :=
  ⟨hφ.1.comp (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _),
    fun u v => hφ.2 (ofMapSubtype U u) (ofMapSubtype U v)⟩

theorem mem_cyc_of_coe_mem_cyc [IsTopologicalGroup F] (w d : V) (h : (d : F) ∈ Cyc (w : F)) : d ∈ Cyc w := by
  have h1 : (d : F) ∈ closure ((Subgroup.zpowers (w : F) : Subgroup F) : Set F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact h
  have h2 : d ∈ closure ((Subgroup.zpowers w : Subgroup V) : Set V) := by
    rw [closure_subtype]
    refine closure_mono ?_ h1
    rintro z ⟨k, rfl⟩
    exact ⟨w ^ k, ⟨k, rfl⟩, by simp⟩
  rw [← Subgroup.topologicalClosure_coe] at h2
  exact h2

theorem proP_subgroup_of_isOpen [IsTopologicalGroup F] [CompactSpace F] (hP : ProP p F)
    (hV : IsOpen (V : Set F)) : ProP p V := by
  intro M hMo _
  have hM'o := isOpen_map_subtype_of_isOpen₂ hV M hMo
  have : Finite (F ⧸ M.map V.subtype) := (M.map V.subtype).quotient_finite_of_isOpen hM'o
  have : (M.map V.subtype).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hKo : IsOpen ((M.map V.subtype).normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      ((M.map V.subtype).normalCore_isClosed ((M.map V.subtype).isClosed_of_isOpen hM'o))
  obtain ⟨a, ha⟩ := hP _ hKo (Subgroup.normalCore_normal _)
  have h1 : (M.map V.subtype).index ∣ p ^ a :=
    ha ▸ Subgroup.index_dvd_of_le (M.map V.subtype).normalCore_le
  have h2 : M.index ∣ (M.map V.subtype).index := by
    rw [Subgroup.index_map_subtype]
    exact dvd_mul_right _ _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (h2.trans h1)
  exact ⟨j, hj⟩

variable {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) (V) (H1 : Subgroup (padicInertiaSubgroup p))
  (h10 : H1 ≤ H0) (hK : actionPreservesSubgroup p ρ H1 V)

def restrictedMulAut (σ : H1) : MulAut V where
  toFun v := ⟨ρ ⟨σ, h10 σ.2⟩ v, (hK ⟨σ, h10 σ.2⟩ σ.2 v).2 v.2⟩
  invFun v := ⟨(ρ ⟨σ, h10 σ.2⟩)⁻¹ v, (hK ⟨σ, h10 σ.2⟩ σ.2 _).1 (by
    rw [MulAut.apply_inv_self]; exact v.2)⟩
  left_inv v := Subtype.ext (MulAut.inv_apply_self _ _ _)
  right_inv v := Subtype.ext (MulAut.apply_inv_self _ _ _)
  map_mul' a b := Subtype.ext (map_mul (ρ ⟨σ, h10 σ.2⟩) (a : F) (b : F))

def restrictedActionHom : H1 →* MulAut V :=
  MonoidHom.mk' (restrictedMulAut p V ρ H1 h10 hK) fun σ τ => MulEquiv.ext fun v => Subtype.ext (by
    show ρ ⟨((σ * τ : H1) : padicInertiaSubgroup p), _⟩ (v : F) = ρ ⟨σ, h10 σ.2⟩ (ρ ⟨τ, h10 τ.2⟩ (v : F))
    have : (⟨((σ * τ : H1) : padicInertiaSubgroup p), h10 (σ * τ).2⟩ : H0) = ⟨σ, h10 σ.2⟩ * ⟨τ, h10 τ.2⟩ := rfl
    rw [this, map_mul]
    rfl)

variable {ρ V H1 h10} (ρ1 : H1 →* MulAut V)
  (hρ1 : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v)
include hρ1

theorem eig_up {U : Subgroup V} {H H' : Subgroup (padicInertiaSubgroup p)} (hHH : H' ≤ H) {k : ℤ}
    {ψ : U.map V.subtype → ℂ_[p]} (hψ : isCyclotomicEigenHom p ρ (U.map V.subtype) H k ψ) :
    isCyclotomicEigenHom p ρ1 U H' k fun u => ψ (toMapSubtype U u) := by
  refine ⟨isHom_comp_toMapSubtype p U hψ.1, fun σ hσ u h => ?_⟩
  have h' : ρ ⟨σ, h10 σ.2⟩ ((toMapSubtype U u : U.map V.subtype) : F) ∈ U.map V.subtype :=
    ⟨ρ1 σ u, h, hρ1 σ u⟩
  refine Eq.trans ?_ (hψ.2 ⟨σ, h10 σ.2⟩ (hHH hσ) (toMapSubtype U u) h')
  exact congrArg ψ (Subtype.ext (hρ1 σ u))

theorem eig_dn {U : Subgroup V} {H : Subgroup (padicInertiaSubgroup p)} (hH1 : H ≤ H1) {k : ℤ}
    {φ : U → ℂ_[p]} (hφ : isCyclotomicEigenHom p ρ1 U H k φ) :
    isCyclotomicEigenHom p ρ (U.map V.subtype) H k fun w => φ (ofMapSubtype U w) := by
  refine ⟨isHom_comp_ofMapSubtype p U hφ.1, fun σ hσ w h => ?_⟩
  have e : ((ρ1 ⟨σ, hH1 hσ⟩ (ofMapSubtype U w : V) : V) : F) = ρ σ w := hρ1 ⟨σ, hH1 hσ⟩ _
  have h' : ρ1 ⟨σ, hH1 hσ⟩ (ofMapSubtype U w : V) ∈ U := by
    have h2 := mk_mem_of_map_subtype U ⟨_, h⟩
    have h3 : ρ1 ⟨σ, hH1 hσ⟩ (ofMapSubtype U w : V) = ⟨ρ σ w, coe_mem_of_map_subtype U ⟨_, h⟩⟩ := Subtype.ext e
    rw [h3]
    exact h2
  refine Eq.trans ?_ (hφ.2 ⟨σ, hH1 hσ⟩ hσ (ofMapSubtype U w) h')
  exact congrArg φ (Subtype.ext (Subtype.ext e.symm))

theorem isAction_restrict_subgroup (hA : isJointlyContinuousAction p H0 F ρ) : isJointlyContinuousAction p H1 V ρ1 := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  have h1 : (Subtype.val ∘ fun q : H1 × V => ρ1 q.1 q.2) =
      (fun q : H0 × F => ρ q.1 q.2) ∘ fun q : H1 × V => ((⟨q.1, h10 q.1.2⟩ : H0), (q.2 : F)) :=
    funext fun q => hρ1 q.1 q.2
  exact Eq.mpr (congrArg Continuous h1) (Continuous.comp hA
    ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
      (continuous_subtype_val.comp continuous_snd)))

theorem restriction_g1 (hV : IsOpen (V : Set F)) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (hG : openSubgroupHomologyHodgeTate p H0 F ρ) : openSubgroupHomologyHodgeTate p H1 V ρ1 := by
  intro U hU
  obtain ⟨H, hHo, -, hKp, hdec⟩ := hG (U.map V.subtype) (isOpen_map_subtype_of_isOpen₂ hV U hU)
  refine ⟨H ⊓ H1, by rw [Subgroup.coe_inf]; exact hHo.inter hH1, inf_le_right,
    fun σ hσ u => ?_, fun φ hφ => ?_⟩
  · have h1 := hKp ⟨σ, h10 σ.2⟩ hσ.1 (u : F)
    rw [← hρ1] at h1
    have h2 : ∀ v : V, (v : F) ∈ U.map V.subtype ↔ v ∈ U := fun v =>
      Subgroup.mem_map_iff_mem V.subtype_injective
    rwa [h2, h2] at h1
  · obtain ⟨m, c, ψ, k, hψ, he⟩ := hdec _ (isHom_comp_ofMapSubtype p U hφ)
    refine ⟨m, c, fun i u => ψ i (toMapSubtype U u), k,
      fun i => eig_up p ρ1 hρ1 inf_le_left (hψ i), ?_⟩
    funext u
    exact congrFun he (toMapSubtype U u)

theorem coe_mem_ZG_of_mem_ZG_restrict (hG : openSubgroupHomologyHodgeTate p H0 F ρ) (d : V) (hd : d ∈ GaloisEigenclassElements p ρ1) : (d : F) ∈ GaloisEigenclassElements p ρ := by
  intro W hW hdW
  obtain ⟨H, hHo, hH1, -, hu⟩ := hd (W.subgroupOf V) (hW.preimage continuous_subtype_val)
    (Subgroup.mem_subgroupOf.2 hdW)
  obtain ⟨H', hH'o, hH'0, hK', -⟩ := hG W hW
  refine ⟨H ⊓ H', by rw [Subgroup.coe_inf]; exact hHo.inter hH'o, inf_le_right.trans hH'0,
    fun σ hσ => hK' σ hσ.2, fun σ hσ => ?_⟩
  obtain ⟨u, hu'⟩ := hu ⟨σ, hH1 hσ.1⟩ hσ.1
  refine ⟨u, fun lam hlam => ?_⟩
  have h1 := hu' (fun v => lam (v : F))
    ⟨hlam.1.comp continuous_subtype_val.continuousOn fun v hv => hv,
      fun a ha b hb => hlam.2 _ ha _ hb⟩
  beta_reduce at h1
  rwa [hρ1] at h1

theorem weightsZeroOne_restrict_open (hV : IsOpen (V : Set F)) (hW : OnlyWeightsZeroOne p ρ) : OnlyWeightsZeroOne p ρ1 := by
  intro U H k φ hU hH hH1 hφ0 hφ
  exact hW (U.map V.subtype) H k (fun w => φ (ofMapSubtype U w)) (isOpen_map_subtype_of_isOpen₂ hV U hU) hH (hH1.trans h10)
    (fun h => hφ0 (funext fun u => congrFun h (toMapSubtype U u))) (eig_dn p ρ1 hρ1 hH1 hφ)

end

theorem restrictionToOpenSubgroup_holds₃ : RestrictionStatement p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp V g' n' α' β' y hV hM' hC
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (V.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  have hNn : V.normalCore.Normal := Subgroup.normalCore_normal V
  have hNV : V.normalCore ≤ V := V.normalCore_le
  choose e he he1 _ using hyp.2.2
  obtain ⟨H1, hH1o, h10, hL⟩ := vanishingOfLocalVanishing_holds₂ p H0 F ρ g n α β x hyp e he he1 V.normalCore hNn hNo
  have hK : actionPreservesSubgroup p ρ H1 V := by
    intro σ hσ u
    have hm := hNV ((hL σ hσ).1 u)
    exact ⟨fun h => V.inv_mem_iff.1 ((V.mul_mem_cancel_right h).1 hm),
      fun h => (V.mul_mem_cancel_left (V.inv_mem h)).1 hm⟩
  have hρ1 : ∀ (σ : H1) (v : V), ((restrictedActionHom p V ρ H1 h10 hK σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v :=
    fun _ _ => rfl
  have hfree : IsFreeProP p (⊤ : Subgroup V) := by
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := hM'.1; omega⟩
    exact EquivariantQuotient.quo_free α' β' y hM'
  refine ⟨H1, h10, restrictedActionHom p V ρ H1 h10 hK, hρ1, ⟨⟨hyp.1.1, hH1o, proP_subgroup_of_isOpen p hyp.1.2.2.1 hV, hfree,
    isAction_restrict_subgroup p _ hρ1 hyp.1.2.2.2.2.1, restriction_g1 p _ hρ1 hV hH1o hyp.1.2.2.2.2.2⟩, hM', fun j => ?_⟩,
    fun hZ d hd => ?_, weightsZeroOne_restrict_open p _ hρ1 hV⟩
  · obtain ⟨c, t, hct⟩ := hC.1 j
    have hy1 : (y j : F) ∈ Cyc (t * e c (Multiplicative.ofAdd 1) * t⁻¹) := by
      rw [he1]
      exact (hct ▸ CuspGroups₂.grp_self (y j : F) : (y j : F) ∈ Cyc (t * x c * t⁻¹) ⊓ V).1
    obtain ⟨a, ha⟩ := CuspWeights.cyc_range p (e c) (he c) t _ hy1
    let f : Multiplicative ℤ_[p] →* F :=
      ((MulAut.conj t).toMonoidHom.comp (e c)).comp (CuspGroups₂.padicMulHom p a)
    have hfc : Continuous f :=
      ((continuous_const.mul ((he c).comp (CuspGroups₂.padicMulHom_cont p a))).mul continuous_const)
    have hfv : ∀ b : ℤ_[p], f (Multiplicative.ofAdd b) = t * e c (Multiplicative.ofAdd (a * b)) * t⁻¹ := by
      intro b
      show t * e c (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd b)) * t⁻¹ = _
      rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd]
    have hf1 : f (Multiplicative.ofAdd 1) = (y j : F) := by rw [hfv, mul_one, ha]
    have hfV : ∀ b, f b ∈ V := by
      intro b
      have h1 := CuspGroups₂.padicInt_hom_mem_cyc p f hfc b
      rw [hf1, hct] at h1
      exact h1.2
    refine ⟨f.codRestrict V hfV, Continuous.subtype_mk hfc _, Subtype.ext hf1, fun σ => ?_⟩
    obtain ⟨hz, hs⟩ := hL ⟨σ, h10 σ.2⟩ σ.2
    obtain ⟨s, hsN, hs⟩ := hs c
    have hw : ρ ⟨σ, h10 σ.2⟩ t * s * t⁻¹ ∈ V := by
      have h1 : ρ ⟨σ, h10 σ.2⟩ t * s * t⁻¹ = t * (t⁻¹ * ρ ⟨σ, h10 σ.2⟩ t * s) * t⁻¹ := by group
      rw [h1]
      exact hNV (hNn.conj_mem _ (V.normalCore.mul_mem (hz t) hsN) t)
    refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
    show ρ ⟨σ, h10 σ.2⟩ (y j : F) = (ρ ⟨σ, h10 σ.2⟩ t * s * t⁻¹) *
      f (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * (ρ ⟨σ, h10 σ.2⟩ t * s * t⁻¹)⁻¹
    rw [hfv, ha, map_mul, map_mul, map_inv, hs, mul_comm a]
    group
  · obtain ⟨c, t, hdc⟩ := hZ (coe_mem_ZG_of_mem_ZG_restrict p _ hρ1 hyp.1.2.2.2.2.2 d hd)
    obtain ⟨j, v, hv, hjv⟩ := hC.2 c t
    have h1 : (d : F) ∈ Cyc (v * (y j : F) * v⁻¹) := hjv ▸ ⟨hdc, d.2⟩
    exact ⟨j, ⟨v, hv⟩, mem_cyc_of_coe_mem_cyc _ d h1⟩

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂
