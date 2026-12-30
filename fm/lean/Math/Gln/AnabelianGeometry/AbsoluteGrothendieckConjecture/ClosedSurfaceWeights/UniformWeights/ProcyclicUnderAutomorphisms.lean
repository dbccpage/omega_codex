import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem self_mem_cyc₃ (x : F) : x ∈ Cyc x :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)

theorem cyc_le_cyc_of_mem {y z : F} (h : y ∈ Cyc z) : Cyc y ≤ Cyc z :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).mpr h)
    (Subgroup.isClosed_topologicalClosure _)

theorem map_mem_cyc_map (φ : F →* F) (hφ : Continuous φ) {x y : F} (hy : y ∈ Cyc x) :
    φ y ∈ Cyc (φ x) := by
  have hcl : IsClosed ((φ : F → F) ⁻¹' ((Cyc (φ x) : Subgroup F) : Set F)) :=
    (Subgroup.isClosed_topologicalClosure (Subgroup.zpowers (φ x))).preimage hφ
  have hsub : ((Subgroup.zpowers x : Subgroup F) : Set F) ⊆
      (φ : F → F) ⁻¹' ((Cyc (φ x) : Subgroup F) : Set F) := by
    intro z hz
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    show φ (x ^ n) ∈ Cyc (φ x)
    rw [map_zpow]
    exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ n)
  have hy' : y ∈ closure ((Subgroup.zpowers x : Subgroup F) : Set F) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact hy
  exact hcl.closure_subset_iff.mpr hsub hy'

theorem cyc_map_le_cyc_map (φ : F →* F) (hφ : Continuous φ) {a b : F} (h : Cyc a ≤ Cyc b) :
    Cyc (φ a) ≤ Cyc (φ b) :=
  cyc_le_cyc_of_mem (map_mem_cyc_map φ hφ (h (self_mem_cyc₃ a)))

theorem cyc_map_eq_cyc_map (φ : F →* F) (hφ : Continuous φ) {a b : F} (h : Cyc a = Cyc b) : Cyc (φ a) = Cyc (φ b) :=
  le_antisymm (cyc_map_le_cyc_map φ hφ h.le) (cyc_map_le_cyc_map φ hφ h.ge)

theorem maxCyc_map_of_continuous_inverse (φ ψ : F →* F) (hφ : Continuous φ) (hψ : Continuous ψ)
    (h1 : ∀ y, φ (ψ y) = y) (h2 : ∀ y, ψ (φ y) = y) {c : F} (hc : MaxCyc c) : MaxCyc (φ c) := by
  refine ⟨fun h => hc.1 ?_, fun c' hc' => ?_⟩
  · rw [← h2 c, h, map_one]
  · have h3 := cyc_map_le_cyc_map ψ hψ hc'
    rw [h2] at h3
    have h4 := cyc_map_le_cyc_map φ hφ (hc.2 _ h3)
    rwa [h1] at h4

theorem continuous_mulAut_conj₃ (t : F) : Continuous ((MulAut.conj t : MulAut F) : F →* F) := by
  have : ⇑((MulAut.conj t : MulAut F) : F →* F) = fun y => t * y * t⁻¹ :=
    funext fun y => MulAut.conj_apply t y
  rw [this]
  exact (continuous_const.mul continuous_id).mul continuous_const

theorem cyc_conj_eq_cyc_conj (t : F) {a b : F} (h : Cyc a = Cyc b) :
    Cyc (t * a * t⁻¹) = Cyc (t * b * t⁻¹) := by
  have := cyc_map_eq_cyc_map ((MulAut.conj t : MulAut F) : F →* F) (continuous_mulAut_conj₃ t) h
  simpa using this

theorem conj_mem_cyc_conj_of_mem₂ (t : F) {x y : F} (hy : y ∈ Cyc x) : t * y * t⁻¹ ∈ Cyc (t * x * t⁻¹) := by
  have := map_mem_cyc_map ((MulAut.conj t : MulAut F) : F →* F) (continuous_mulAut_conj₃ t) hy
  simpa using this

theorem maxCyc_conj_of_maxCyc (t : F) {c : F} (hc : MaxCyc c) : MaxCyc (t * c * t⁻¹) := by
  have := maxCyc_map_of_continuous_inverse ((MulAut.conj t : MulAut F) : F →* F) ((MulAut.conj t⁻¹ : MulAut F) : F →* F)
    (continuous_mulAut_conj₃ t) (continuous_mulAut_conj₃ t⁻¹) (fun y => by simp [mul_assoc])
    (fun y => by simp [mul_assoc]) hc
  simpa using this

theorem conjCyc_refl₂ (x : F) : ConjCyc x x := ⟨1, by simp⟩

theorem conjCyc_symm₂ {x y : F} (h : ConjCyc x y) : ConjCyc y x := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t⁻¹, ?_⟩
  have := cyc_conj_eq_cyc_conj t⁻¹ ht
  rw [this]
  congr 1
  group

theorem conjCyc_trans {x y z : F} (h : ConjCyc x y) (h' : ConjCyc y z) : ConjCyc x z := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := h'
  refine ⟨s * t, ?_⟩
  rw [hs, cyc_conj_eq_cyc_conj s ht]
  congr 1
  group

theorem conjCyc_map (φ : F →* F) (hφ : Continuous φ) {x y : F} (h : ConjCyc x y) : ConjCyc (φ x) (φ y) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨φ t, ?_⟩
  rw [cyc_map_eq_cyc_map φ hφ ht]
  simp
end

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem continuous_action_mulAut (hA : isJointlyContinuousAction p H0 F ρ) (τ : H0) : Continuous ((ρ τ : MulAut F) : F →* F) :=
  hA.comp (continuous_const.prodMk continuous_id)

theorem action_apply_inv_apply₂ (τ : H0) (y : F) : ρ τ (ρ τ⁻¹ y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem action_inv_apply_apply₂ (τ : H0) (y : F) : ρ τ⁻¹ (ρ τ y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem maxCyc_action (hA : isJointlyContinuousAction p H0 F ρ) (τ : H0) {c : F} (hc : MaxCyc c) :
    MaxCyc (ρ τ c) :=
  maxCyc_map_of_continuous_inverse ((ρ τ : MulAut F) : F →* F) ((ρ τ⁻¹ : MulAut F) : F →* F)
    (continuous_action_mulAut p hA τ) (continuous_action_mulAut p hA τ⁻¹) (action_apply_inv_apply₂ p τ) (action_inv_apply_apply₂ p τ) hc

theorem conjCyc_action (hA : isJointlyContinuousAction p H0 F ρ) (τ : H0) {x y : F} (h : ConjCyc x y) :
    ConjCyc (ρ τ x) (ρ τ y) :=
  conjCyc_map ((ρ τ : MulAut F) : F →* F) (continuous_action_mulAut p hA τ) h
end

theorem actionKeepsMaximalProcyclic_holds : actionKeepsMaximalProcyclic p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL τ c d
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  exact ⟨fun hc => maxCyc_action p hA τ hc,
    fun hd => map_mem_cyc_map ((ρ τ : MulAut F) : F →* F) (continuous_action_mulAut p hA τ) hd⟩

theorem existsProperOpenNormal_holds : existsProperOpenNormal p := by
  intro F _ _ _ _ _ _ hP hS
  obtain ⟨g, a, b, hg, -, huniv⟩ := hS
  have hp := (Fact.out : p.Prime)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hPp : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card, ZMod.card])
  let i0 : Fin g := ⟨0, by omega⟩
  let α : Fin g → Multiplicative (ZMod p) :=
    fun i => if i = i0 then Multiplicative.ofAdd 1 else 1
  obtain ⟨t, ⟨htl, hta, -⟩, -⟩ := huniv (Multiplicative (ZMod p)) hPp α (fun _ => 1) (by simp)
  let t' : F →* Multiplicative (ZMod p) :=
    { toFun := fun x => t ⟨x, Subgroup.mem_top x⟩
      map_one' := t.map_one
      map_mul' := fun x y => t.map_mul ⟨x, Subgroup.mem_top x⟩ ⟨y, Subgroup.mem_top y⟩ }
  have hf : Continuous (fun x : F => (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup F))) :=
    continuous_id.subtype_mk _
  have hlc : IsLocallyConstant (⇑t ∘ fun x : F => (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup F))) :=
    htl.comp_continuous hf
  refine ⟨t'.ker, inferInstance, ?_, ?_⟩
  · have : ((t'.ker : Subgroup F) : Set F) =
        (⇑t ∘ fun x : F => (⟨x, Subgroup.mem_top x⟩ : (⊤ : Subgroup F))) ⁻¹' {1} := by
      ext x
      rfl
    rw [this]
    exact hlc.isOpen_fiber 1
  · have e : Nat.card t'.range = Nat.card (Set.range t') := by rw [← MonoidHom.coe_range]; rfl
    rw [Subgroup.index_ker, e]
    have h1 : t' ((a i0 : F)) = Multiplicative.ofAdd 1 := by
      show t (a i0) = _
      rw [hta]
      simp [α]
    have hne : (Multiplicative.ofAdd (1 : ZMod p)) ≠ 1 := by
      intro h
      have : (1 : ZMod p) = 0 := by simpa using congrArg Multiplicative.toAdd h
      exact one_ne_zero this
    have hlt : 1 < (Set.range t').ncard := by
      rw [Set.one_lt_ncard_iff (Set.toFinite _)]
      exact ⟨_, _, ⟨(a i0 : F), rfl⟩, ⟨1, rfl⟩, by rw [h1, t'.map_one]; exact hne⟩
    rw [Nat.card_coe_set_eq]
    omega

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
