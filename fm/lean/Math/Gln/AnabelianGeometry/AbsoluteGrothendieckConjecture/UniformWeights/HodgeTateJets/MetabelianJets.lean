import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.JetConditionStatements

namespace AbsoluteGrothendieck.UniformWeights.Jet
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem Spd_restrict_of_stable {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F D : Type} [Group F] [TopologicalSpace F] [Group D]
    [TopologicalSpace D] (ρ : H0 →* MulAut F) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut D) (i : D → F)
    (he : ∀ (σ : H1) (v : D), i (ρ1 σ v) = ρ ⟨σ, h σ.2⟩ (i v)) (S : Set (F → ℂ_[p])) (hS : Spd p ρ S)
    (S' : Submodule ℂ_[p] (D → ℂ_[p])) (hx : ∀ f ∈ S', ∃ f' ∈ S, ∀ v : D, f' (i v) = f v)
    (H2 : Subgroup (padicInertiaSubgroup p)) (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p))) (h21 : H2 ≤ H1)
    (hst : ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ f ∈ S', semilinearPullback p ρ1 σ f ∈ S') : Spd p ρ1 S' := by
  obtain ⟨H, hH, hHH, hsp⟩ := hS
  refine ⟨H ⊓ H2, by rw [Subgroup.coe_inf]; exact hH.inter hH2, inf_le_right.trans h21, fun f hf => ?_⟩
  obtain ⟨f', hf', e⟩ := hx f hf
  refine mem_span_weightVectors_of_stable p ρ1 (H ⊓ H2) S' (fun σ hσ => hst σ hσ.2) f hf ?_
  have h1 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] i) (hsp f' hf')
  have e2 : LinearMap.funLeft ℂ_[p] ℂ_[p] i f' = f := funext e
  rw [e2] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨g, ⟨-, k, hk⟩, rfl⟩
  refine ⟨k, fun σ hσ y => ?_⟩
  change g (i (ρ1 σ y)) = _ * ((σ : padicInertiaSubgroup p) • g (i y))
  rw [he]
  exact hk ⟨σ, h σ.2⟩ hσ.1 (i y)

theorem Spd_quotient_of_stable {H0 : Subgroup (padicInertiaSubgroup p)} {F E : Type} [Group F] [TopologicalSpace F] [Group E]
    [TopologicalSpace E] (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F → E) (hs : Function.Surjective π)
    (he : ∀ (σ : H0) (z : F), π (ρ σ z) = ρ' σ (π z)) (S : Set (F → ℂ_[p])) (hS : Spd p ρ S)
    (S' : Submodule ℂ_[p] (E → ℂ_[p])) (hx : ∀ f ∈ S', (fun z => f (π z)) ∈ S)
    (H2 : Subgroup (padicInertiaSubgroup p)) (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p)))
    (hst : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ f ∈ S', semilinearPullback p ρ' σ f ∈ S') : Spd p ρ' S' := by
  obtain ⟨H, hH, hHH, hsp⟩ := hS
  refine ⟨H ⊓ H2, by rw [Subgroup.coe_inf]; exact hH.inter hH2, inf_le_left.trans hHH, fun f hf => ?_⟩
  let L : (E → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] π
  have hL : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ hs
  have h2 := mem_span_weightVectors_of_stable p ρ (H ⊓ H2) (S'.map L) (by
      rintro σ hσ _ ⟨f', hf', rfl⟩
      refine ⟨semilinearPullback p ρ' σ f', hst σ hσ.2 f' hf', ?_⟩
      funext y
      change inertiaRingHom p _ (f' (ρ' σ (π y))) = inertiaRingHom p _ (f' (π (ρ σ y)))
      rw [he]) (L f) ⟨f, hf, rfl⟩
    (Submodule.span_mono (by
      rintro f' ⟨-, k, hk⟩
      exact ⟨k, fun σ hσ => hk σ hσ.1⟩) (hsp _ (hx f hf)))
  rw [← Submodule.apply_mem_span_image_iff_mem_span hL]
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨⟨f', hf', rfl⟩, k, hk⟩
  refine ⟨f', ⟨hf', k, fun σ hσ y => ?_⟩, rfl⟩
  obtain ⟨v, rfl⟩ := hs y
  rw [← he]
  exact hk σ hσ v

def metabelianJetFunctionals {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (j : ℕ) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := {f | IsJetFunctional p V j f}
  add_mem' := by
    rintro f g ⟨f1, f2, f3, f4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨f1.add g1, by simp [f2, g2], fun u hu v hv w hw y => ?_, fun l h1 h2 y => ?_⟩
    · simp only [Pi.add_apply]
      linear_combination f3 u hu v hv w hw y + g3 u hu v hv w hw y
    · have := dif_fun_add₂ l (fun z => f (z * y) - f z) fun z => g (z * y) - g z
      rw [f4 l h1 h2 y, g4 l h1 h2 y, add_zero] at this
      rw [← this]
      congr 1
      funext z
      simp only [Pi.add_apply]
      ring
  zero_mem' := ⟨continuous_const, rfl, fun _ _ _ _ _ _ _ => rfl, fun l _ _ _ => by simpa using dif_fun_zero₂ l⟩
  smul_mem' := by
    rintro c f ⟨f1, f2, f3, f4⟩
    refine ⟨continuous_const.mul f1, by simp [f2], fun u hu v hv w hw y => ?_, fun l h1 h2 y => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c * f3 u hu v hv w hw y
    · have := dif_map_addMonoidHom (AddMonoidHom.mulLeft c) l fun z => f (z * y) - f z
      rw [f4 l h1 h2 y, map_zero] at this
      rw [← this]
      congr 1
      funext z
      simp [mul_sub]

theorem jetF_comp₂ {F E : Type} [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] (N : Subgroup F)
    (N' : Subgroup E) (φ : N →* E) (hφ : ∀ u, φ u ∈ N') (s : F → E) (hs : Continuous s) (h1 : s 1 = 1)
    (hm : ∀ (u : N) (y : F), s (u * y) = φ u * s y) (T : ℂ_[p] →+ ℂ_[p]) (hT : Continuous T) (j : ℕ)
    (f : E → ℂ_[p]) (hf : IsJetFunctional p N' j f) : IsJetFunctional p N j fun y => T (f (s y)) := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  have h0 : ∀ u : N, s u = φ u := fun u => by simpa [h1] using hm u 1
  refine ⟨hT.comp (f1.comp hs), by simp [h1, f2], fun u hu v hv w hw y => ?_, fun l h2 h3 y => ?_⟩
  · have e1 := hm (⟨w, hw⟩ * (⟨u, hu⟩ * ⟨v, hv⟩)) y
    have e2 := hm (⟨w, hw⟩ * (⟨v, hv⟩ * ⟨u, hu⟩)) y
    have e3 := h0 (⟨w, hw⟩ * (⟨u, hu⟩ * ⟨v, hv⟩))
    have e4 := h0 (⟨w, hw⟩ * (⟨v, hv⟩ * ⟨u, hu⟩))
    simp only [map_mul, Subgroup.coe_mul] at e1 e2 e3 e4
    beta_reduce
    rw [e1, e2, e3, e4, ← map_sub, ← map_sub, f3 _ (hφ _) _ (hφ _) _ (hφ _)]
  · obtain ⟨l', rfl⟩ : ∃ l' : List N, l = l'.map N.subtype :=
      ⟨l.pmap (fun v hv => (⟨v, hv⟩ : N)) h2, by simp [List.map_pmap]⟩
    rw [← dif_comp_monoidHom₂]
    have e : (fun z : N => T (f (s (N.subtype z * y))) - T (f (s (N.subtype z)))) =
        fun z : N => T (f (φ z * s y) - f (φ z)) := by
      funext z
      rw [map_sub, ← hm, ← h0]
      rfl
    rw [e, dif_map_addMonoidHom T l' fun z => f (φ z * s y) - f (φ z), dif_comp_monoidHom₂ φ l' fun z => f (z * s y) - f z,
      f4 _ (fun v hv => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
        exact hφ u) (by simpa using h3), map_zero]

theorem M_stable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (σ : H0) (hc : Continuous (ρ σ)) (N : Subgroup F) (hN : ∀ u ∈ N, ρ σ u ∈ N) (j : ℕ) :
    ∀ f ∈ metabelianJetFunctionals p N j, semilinearPullback p ρ σ f ∈ metabelianJetFunctionals p N j := fun f hf =>
  jetF_comp₂ p N N ((ρ σ).toMonoidHom.comp N.subtype) (fun u => hN u u.2) (ρ σ) hc (map_one _)
    (fun u y => map_mul (ρ σ) _ _) (inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹).toAddMonoidHom (continuous_inertiaRingHom p _) j f hf

theorem metabelianJets_quotient : ConditionPassesToQuotients p (cM p) := by
  intro H0 F _ _ _ _ _ _ ρ E _ _ _ _ _ _ ρ' π hH0 hA hπ hs he hJ N hNn hN j
  have hNo : IsOpen ((N.comap π : Subgroup F) : Set F) := hN.preimage hπ
  obtain ⟨H2, hH2, -, hK⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH0 hA _ hNo
  have hq : Topology.IsQuotientMap π := (hπ.isClosedMap).isQuotientMap hπ hs
  have hc : ∀ σ : H0, Continuous (ρ' σ) := fun σ => by
    rw [hq.continuous_iff]
    have : ρ' σ ∘ π = π ∘ ρ σ := funext fun z => (he σ z).symm
    rw [this]
    exact hπ.comp (continuous_action_apply₃ p hA σ)
  refine Spd_quotient_of_stable p ρ ρ' π hs he _ (hJ (N.comap π) (hNn.comap π) hNo j) (metabelianJetFunctionals p N j) (fun f hf =>
    jetF_comp₂ p _ N (π.comp (N.comap π).subtype) (fun u => u.2) π hπ (map_one _) (fun u y => map_mul π _ _)
      (AddMonoidHom.id _) continuous_id j f hf) H2 hH2 fun σ hσ => M_stable p ρ' σ (hc σ) N (fun u hu => ?_) j
  obtain ⟨v, rfl⟩ := hs u
  rw [← he]
  exact (hK σ hσ v).2 hu

theorem exists_equivariant_retraction_open_subgroup {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F)
    (hV : IsOpen (V : Set F)) :
    ∃ s : F → V, Continuous s ∧ (∀ (v : V) (y : F), s (v * y) = v * s y) ∧ ∀ v : V, s v = v := by
  classical
  let q : F → F := fun y => if y ∈ V then 1 else (Quotient.mk (QuotientGroup.rightRel V) y).out
  have hq : ∀ y, y * (q y)⁻¹ ∈ V := fun y => by
    by_cases hy : y ∈ V
    · simpa [q, hy] using hy
    · simp only [q, if_neg hy]
      exact QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel V) y)
  have hv : ∀ (v : V) y, q (v * y) = q y := fun v y => by
    have : Quotient.mk (QuotientGroup.rightRel V) (v * y) = Quotient.mk _ y :=
      Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))
    simp only [q, V.mul_mem_cancel_left v.2, this]
  refine ⟨fun y => ⟨_, hq y⟩, Continuous.subtype_mk (continuous_iff_continuousAt.2 fun y => ?_) _,
    fun v y => Subtype.ext (by simp [hv, mul_assoc]), fun v => Subtype.ext (by simp [q])⟩
  refine ((continuous_id.mul (continuous_const (y := (q y)⁻¹))).continuousAt).congr ?_
  have : {z : F | z * y⁻¹ ∈ V} ∈ nhds y :=
    (hV.preimage (continuous_id.mul continuous_const)).mem_nhds (by simp)
  filter_upwards [this] with z hz
  have := hv ⟨_, hz⟩ y
  simp only [inv_mul_cancel_right] at this
  simp [this]

theorem isOpen_normalCore_of_compactSpace {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (U : Subgroup F) (hU : IsOpen (U : Set F)) : IsOpen (U.normalCore : Set F) := by
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU))

theorem metabelianJets_openSubgroup : PassesToOpenSubgroups₂ p (cM p) := by
  intro H0 F _ _ _ _ _ _ ρ V H1 h ρ1 hV hH1 hA he hJ N hNn hN j
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hA1 := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isAction_restrict_subgroup p (ρ := ρ) (h10 := h) ρ1 he hA
  have hMo := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isOpen_map_subtype_of_isOpen₂ hV N hN
  obtain ⟨s, hs, hm, h1⟩ := exists_equivariant_retraction_open_subgroup V hV
  obtain ⟨H2, hH2, h21, hK⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ1 hH1 hA1 _ hN
  have hle : (N.map V.subtype).normalCore ≤ V :=
    (N.map V.subtype).normalCore_le.trans (Subgroup.map_subtype_le N)
  refine Spd_restrict_of_stable p ρ h ρ1 (fun v => (v : F)) he _ (hJ _ inferInstance (isOpen_normalCore_of_compactSpace _ hMo) j) (metabelianJetFunctionals p N j)
    (fun f hf => ⟨_, jetF_comp₂ p _ N (Subgroup.inclusion hle)
      (fun u => GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.mk_mem_of_map_subtype N ⟨u, Subgroup.normalCore_le _ u.2⟩) s hs (h1 1)
      (fun u y => hm (Subgroup.inclusion hle u) y) (AddMonoidHom.id _) continuous_id j f hf,
      fun v => congrArg f (h1 v)⟩) H2 hH2 h21
    fun σ hσ => M_stable p ρ1 σ (continuous_action_apply₃ p hA1 σ) N (fun u hu => (hK σ hσ u).2 hu) j

theorem dif_snoc {F A : Type} [Group F] [AddCommGroup A] (l : List F) (v : F) (h : F → A) :
    dif (l ++ [v]) h = dif l fun z => h (z * v) - h z := by
  induction l generalizing h with
  | nil => simp [dif]
  | cons a l ih =>
    simp only [List.cons_append, dif, ih]
    congr 1
    funext z
    simp only [mul_assoc]
    abel

theorem ImpP_cJ_cM : ConditionImplies p (cJ p) (cM p) := by
  intro H0 F _ _ _ _ _ _ ρ hH0 hA hJ N hNn hN j
  obtain ⟨H2, hH2, h21, hK⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH0 hA _ hN
  refine Spd_restrict_of_stable p ρ le_rfl ρ id (fun _ _ => rfl) _ (hJ N hN hNn (j + 1)) (metabelianJetFunctionals p N j)
    (fun f hf => ⟨f, ⟨hf.1, fun l h1 h2 y => ?_⟩, fun _ => rfl⟩) H2 hH2 h21
    fun σ hσ => M_stable p ρ σ (continuous_action_apply₃ p hA σ) N (fun u hu => (hK σ hσ u).2 hu) j
  obtain ⟨l0, v, rfl⟩ : ∃ l0 v, l = l0 ++ [v] := by
    rcases List.eq_nil_or_concat l with rfl | ⟨l0, v, rfl⟩
    · simp at h2
    · exact ⟨l0, v, by simp⟩
  have hl : ∀ w ∈ l0, w ∈ N := fun w hw => h1 w (by simp [hw])
  have hj : l0.length = j := by simpa using h2
  have e := dif_fun_add₂ l0 (fun z => f (z * v * y) - f (z * y)) fun z => f (z * y) - f z
  simp only [sub_add_sub_cancel, mul_assoc] at e
  rw [hf.2.2.2 l0 hl hj, hf.2.2.2 l0 hl hj, add_zero] at e
  rw [dif_snoc]
  simp only [mul_assoc]
  exact e.symm

end
end AbsoluteGrothendieck.UniformWeights.Jet
