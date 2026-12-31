import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.ProPResidual
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section

section Lc
variable {G KK X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field KK] [TopologicalSpace X]
theorem isLocallyConstant_action_of_open_stabilisers (a : G →* RingAut KK) (ha : ∀ z : KK, IsOpen {g : G | a g z = z}) (g : X → G) (hg : Continuous g)
    (w : X → KK) (hw : IsLocallyConstant w) : IsLocallyConstant fun x : X => a (g x) (w x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x0 => ?_
  have h1 := (IsLocallyConstant.iff_eventually_eq _).1 hw x0
  have h2 : ∀ᶠ x in nhds x0, (g x0)⁻¹ * g x ∈ {g : G | a g (w x0) = w x0} :=
    ((ha _).preimage (continuous_const.mul hg)).mem_nhds (by simp)
  filter_upwards [h1, h2] with x e1 e2
  have e3 : a (g x) = a (g x0) * a ((g x0)⁻¹ * g x) := by rw [← map_mul, mul_inv_cancel_left]
  rw [e1, e3]
  exact congrArg (a (g x0)) e2
theorem continuous_of_isLocallyConstant_action₂ [CompactSpace G] (a : G →* RingAut KK) (ha : ∀ z : KK, IsOpen {g : G | a g z = z})
    (hi : Function.Injective a) (g : X → G) (h : ∀ z : KK, IsLocallyConstant fun x : X => a (g x) z) :
    Continuous g := by
  letI : TopologicalSpace KK := ⊥
  haveI : DiscreteTopology KK := ⟨rfl⟩
  have hc : Continuous fun (f : G) (z : KK) => a f z := continuous_pi fun z =>
    (isLocallyConstant_action_of_open_stabilisers a ha id continuous_id (fun _ => z) (IsLocallyConstant.const z)).continuous
  have he := hc.isClosedEmbedding fun f f' e => hi (RingEquiv.ext fun z => congrFun e z)
  exact he.isEmbedding.continuous_iff.2 (continuous_pi fun z => (h z).continuous)
end Lc

variable {F1 D : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
omit [T2Space F1] in
theorem continuous_induced_conjugation_action {KK : Type} [Field KK] (af : F1 →* RingAut KK) (ha : ∀ z : KK, IsOpen {g : F1 | af g z = z})
    (hi : Function.Injective af) (Φ : D →* RingAut KK) (hΦ : ∀ z : KK, IsOpen {d : D | Φ d z = z})
    (κ : D →* MulAut F1) (hκ : ∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f)) :
    Continuous fun x : D × F1 => κ x.1 x.2 := by
  refine continuous_of_isLocallyConstant_action₂ af ha hi _ fun z => ?_
  have := isLocallyConstant_action_of_open_stabilisers Φ hΦ _ (continuous_fst (X := D) (Y := F1)) _ (isLocallyConstant_action_of_open_stabilisers af ha _ continuous_snd _
    (isLocallyConstant_action_of_open_stabilisers Φ hΦ _ continuous_fst.inv _ (IsLocallyConstant.const z)))
  convert this using 2 with x
  rw [← hκ, ← map_inv]
  rfl
theorem maxCyc_map_of_continuous_mulEquiv (φ : F1 ≃* F1) (h : Continuous φ) (h' : Continuous φ.symm) {c : F1} (hc : MaxCyc c) :
    MaxCyc (φ c) := by
  have key : ∀ (ψ : F1 ≃* F1), Continuous ψ → ∀ a b : F1, Cyc a ≤ Cyc b → Cyc (ψ a) ≤ Cyc (ψ b) := by
    intro ψ hψ a b hab
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_) (Subgroup.isClosed_topologicalClosure _)
    have h1 : Cyc b ≤ (Cyc (ψ b)).comap ψ.toMonoidHom :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2
        (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
        ((Subgroup.isClosed_topologicalClosure _).preimage hψ)
    exact h1 (hab (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
  refine ⟨by simpa using hc.1, fun c' h1 => ?_⟩
  have h2 := key φ.symm h' _ _ h1
  rw [φ.symm_apply_apply] at h2
  simpa using key φ h _ _ (hc.2 _ h2)
theorem exists_open_subgroup_fixing_conjCyc_class [CompactSpace D] (κ : D →* MulAut F1) (hκ : Continuous fun x : D × F1 => κ x.1 x.2) {c : F1}
    (hc : MaxCyc c) (S : Finset F1) (hS : ∀ d : D, ∃ z ∈ S, ConjCyc z (κ d c)) :
    ∃ St : Subgroup D, IsOpen (St : Set D) ∧ ∀ d ∈ St, ConjCyc c (κ d c) := by
  have k1 : ∀ d : D, Continuous (κ d) := fun d => hκ.comp (Continuous.prodMk_right d)
  have mp : ∀ (d : D) {a b : F1}, ConjCyc a b → ConjCyc (κ d a) (κ d b) := fun d _ _ h =>
    conjCyc_map (κ d : F1 →* F1) (k1 d) h
  have mm : ∀ d d' : D, κ d (κ d' c) = κ (d * d') c := fun d d' => by rw [map_mul]; rfl
  let St : Subgroup D :=
    { carrier := {d | ConjCyc c (κ d c)}
      one_mem' := by simpa using conjCyc_refl₂ c
      mul_mem' := fun {a b} ha hb => conjCyc_trans ha (mm a b ▸ mp a hb)
      inv_mem' := fun {a} ha => by
        have := mp a⁻¹ ha
        rw [mm, inv_mul_cancel, map_one] at this
        exact conjCyc_symm₂ this }
  choose z hz hz' using hS
  have hfin : Finite (D ⧸ St) := by
    refine Finite.of_injective (fun t : D ⧸ St => (⟨z t.out, hz _⟩ : S)) fun t t' e => ?_
    have e' : z t.out = z t'.out := congrArg Subtype.val e
    have h1 := mp t.out⁻¹ (conjCyc_trans (conjCyc_symm₂ (hz' t.out)) (e' ▸ hz' t'.out))
    rw [mm, mm, inv_mul_cancel, map_one] at h1
    rw [← t.out_eq', ← t'.out_eq']
    exact QuotientGroup.eq.2 h1
  have : St.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨St, Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_, fun d hd => hd⟩
  have hK : IsCompact ((fun x : F1 × F1 => x.1 * x.2 * x.1⁻¹) '' (Set.univ ×ˢ (Cyc c : Set F1))) :=
    (isCompact_univ.prod (Subgroup.isClosed_topologicalClosure _).isCompact).image (by fun_prop)
  have hcj : ∀ t : F1, Cyc (t * c * t⁻¹) = (Cyc c).map (MulAut.conj t).toMonoidHom := fun t =>
    CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_map (MulAut.conj t).toMonoidHom (IsTopologicalGroup.continuous_conj t) c
  convert hK.isClosed.preimage (hκ.comp (Continuous.prodMk_left c)) using 1
  ext d
  constructor
  · rintro ⟨t, ht⟩
    have : κ d c ∈ Cyc (t * c * t⁻¹) := ht ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
    rw [hcj] at this
    obtain ⟨u, hu, e⟩ := this
    exact ⟨(t, u), ⟨trivial, hu⟩, e⟩
  · rintro ⟨⟨t, u⟩, ⟨-, hu⟩, e⟩
    have h1 : Cyc (κ d c) ≤ Cyc (t * c * t⁻¹) :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (by rw [hcj]; exact ⟨u, hu, e⟩))
        (Subgroup.isClosed_topologicalClosure _)
    refine ⟨t, le_antisymm h1 ((maxCyc_map_of_continuous_mulEquiv (κ d) (k1 d) ?_ hc).2 _ h1)⟩
    have := k1 d⁻¹
    rwa [map_inv] at this

end
end AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
