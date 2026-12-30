import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupSides.DoubleCrossedMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.FixedOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.OpenNormalLimits

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupSides
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D]

theorem s2_fix (hP : ProP p D) (R : Subgroup D) (hR : IsClosed (R : Set D)) (Γ : Subgroup D)
    (μ : measureModP p (D ⧸ R)) (hμ : ∀ g ∈ Γ, ∀ f, μ (s2_cm p g f) = μ f) (h0 : μ 1 ≠ 0) :
    ∃ s : D, ∀ g ∈ Γ, s⁻¹ * g * s ∈ R := by
  have := InvariantBilinearForms.totallySeparatedSpace_quotient_of_isClosed R hR
  have : Subsingleton (orbitRel.Quotient D (D ⧸ R)) :=
    (MulAction.pretransitive_iff_subsingleton_quotient D _).1 inferInstance
  have : Finite (orbitRel.Quotient D (D ⧸ R)) := Finite.of_subsingleton
  obtain ⟨y, hy⟩ := tr_lim (F := D) (fun W => {y : D ⧸ R | ∀ g ∈ Γ, ∃ w ∈ W, w • y = g • y})
    (fun W _ hWo => by
      have e : {y : D ⧸ R | ∀ g ∈ Γ, ∃ w ∈ W, w • y = g • y} =
          ⋂ g : Γ, {y | ∃ w ∈ W, w • id y = (g : D) • y} := by
        ext y
        simp only [Set.mem_iInter, Subtype.forall]
        rfl
      rw [e]
      exact isClosed_iInter fun g => tr_closed W (W.isClosed_of_isOpen hWo) _ _ continuous_id
        (continuous_const_smul _))
    (fun W _ hWo => by
      obtain ⟨y, -, hy⟩ := tr_fp p hP W hWo Γ μ hμ 1 (fun _ _ _ => rfl) h0
      exact ⟨y, hy⟩)
    (fun W W' h y hy g hg => by
      obtain ⟨w, hw, e⟩ := hy g hg
      exact ⟨w, h hw, e⟩)
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨s, fun g hg => ?_⟩
  have := tr_sep (F := D) _ _ fun W hn ho => hy W hn ho g hg
  rw [MulAction.Quotient.smul_mk, smul_eq_mul] at this
  have h2 := QuotientGroup.eq.1 this.symm
  rwa [mul_assoc]

variable {k : ℕ} (c : Fin k → D) (Q : Fin k → Prop) (R : Subgroup D) (τ : Fin k → D)
  (hτ : ∀ s, Q s → ∀ y ∈ Cyc (c s), (τ s)⁻¹ * y * τ s ∈ R)

open Classical in
def s2_ev : locallyConstantModP p (D ⧸ R) →ₗ[ZMod p] locallyConstantModP p (procyclicCosetSpace c) where
  toFun φ :=
    { toFun := fun e => Quotient.liftOn' e.2 (fun g => if Q e.1 then φ ((g * τ e.1 : D) : D ⧸ R) else 0)
        fun a b hab => by
          split_ifs with h
          · congr 1
            refine QuotientGroup.eq.2 ?_
            have := hτ _ h _ (QuotientGroup.leftRel_apply.1 hab)
            rwa [show (a * τ e.1)⁻¹ * (b * τ e.1) = (τ e.1)⁻¹ * (a⁻¹ * b) * τ e.1 by group]
          · rfl
      isLocallyConstant := isLocallyConstant_of_forall_sigmaMk _ fun s => isLocallyConstant_quotient_of_comp_mk _ (by
        change IsLocallyConstant fun g : D => if Q s then φ ((g * τ s : D) : D ⧸ R) else 0
        split_ifs
        · exact φ.isLocallyConstant.comp_continuous
            (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))
        · exact IsLocallyConstant.const _) }
  map_add' φ ψ := locallyConstant_ext_smul_baseEdge p c _ _ fun g s => by
    change (if Q s then (φ + ψ) _ else 0) = (if Q s then φ _ else 0) + (if Q s then ψ _ else 0)
    split_ifs <;> simp
  map_smul' a φ := locallyConstant_ext_smul_baseEdge p c _ _ fun g s => by
    change (if Q s then (a • φ) _ else 0) = a • (if Q s then φ _ else 0)
    split_ifs <;> simp

open Classical in
theorem s2_ev_apply (φ : locallyConstantModP p (D ⧸ R)) (g : D) (s : Fin k) :
    s2_ev p c Q R τ hτ φ (g • baseEdge c s) = if Q s then φ ((g * τ s : D) : D ⧸ R) else 0 := by
  change (if Q s then φ ((g * 1 * τ s : D) : D ⧸ R) else 0) = _
  rw [mul_one]

theorem s2_ev_cm [ContinuousSMul D (procyclicCosetSpace c)] (φ : locallyConstantModP p (D ⧸ R)) (g : D) :
    s2_cm p g (s2_ev p c Q R τ hτ φ) = s2_ev p c Q R τ hτ (s2_cm p g φ) :=
  locallyConstant_ext_smul_baseEdge p c _ _ fun h s => by
    rw [s2_cm_apply, smul_smul, s2_ev_apply, s2_ev_apply, s2_cm_apply, MulAction.Quotient.smul_mk,
      smul_eq_mul, mul_assoc]
end

theorem s2_side_main : StabiliserOnOneSide p := by
  classical
  intro hC F _ _ _ _ _ _ g n α β x _ _ D _ _ _ _ _ _ G A B i i' r t c0 hD k c ι V _ _ _ _ _ _ o' t' hι hinj
    hmax hT hN v
  have := InvariantBilinearForms.bi_cs c
  have hi := hD.2.2.1
  have hi' := hD.2.2.2.1
  have ht0 := hD.2.2.2.2.2.2.2.1
  have hrel := hD.2.2.2.2.2.2.2.2.1
  have hc0 : IsClosed (i.range : Set D) := by rw [MonoidHom.coe_range]; exact (isCompact_range hi).isClosed
  have hc1 : IsClosed (i'.range : Set D) := by rw [MonoidHom.coe_range]; exact (isCompact_range hi').isClosed
  obtain ⟨u, hu, u1, u2, u3⟩ := exists_crossedMap_double_of_fixed_points p hD (procyclicCosetSpace c) (fun b => baseEdge c (ι b)) fun b => by
    rw [← hι b]
    refine congrArg (Sigma.mk (ι b)) (QuotientGroup.eq.2 ?_)
    change (c (ι b) * 1)⁻¹ * 1 ∈ Cyc (c (ι b))
    simpa using UniformWeights₂.self_mem_cyc₃ (c (ι b))
  let Q : Fin k → Prop := fun s => ∃ b, ι b = s
  let τ : Fin k → D := fun s => if h : Q s then t h.choose else 1
  have hτι : ∀ b, τ (ι b) = t b := fun b => by
    have h : Q (ι b) := ⟨b, rfl⟩
    simp only [τ, dif_pos h, hinj h.choose_spec]
  have h0 : ∀ s, Q s → ∀ y ∈ Cyc (c s), ((fun _ => (1 : D)) s)⁻¹ * y * (fun _ => (1 : D)) s ∈ i.range := by
    rintro _ ⟨b, rfl⟩ y hy
    simpa using MalnormalProcyclic.cyc_le_of_isClosed₂ hc0 ⟨x b, (hι b).symm⟩ hy
  have h1 : ∀ s, Q s → ∀ y ∈ Cyc (c s), (τ s)⁻¹ * y * τ s ∈ i'.range := by
    rintro _ ⟨b, rfl⟩ y hy
    have h2 := UniformWeights₂.conj_mem_cyc_conj_of_mem₂ (t b)⁻¹ hy
    rw [hτι, ← inv_inv (t b), inv_inv (t b)⁻¹]
    refine MalnormalProcyclic.cyc_le_of_isClosed₂ hc1 ⟨x b, ?_⟩ h2
    rw [hι, hrel b]; group
  have ev0 : ∀ φ (w : D) b, s2_ev p c Q i.range _ h0 φ (w • baseEdge c (ι b)) = φ (w : D ⧸ i.range) := fun φ w b => by
    rw [s2_ev_apply, if_pos ⟨b, rfl⟩, mul_one]
  have ev1 : ∀ φ (w : D) b, s2_ev p c Q i'.range _ h1 φ (w • baseEdge c (ι b)) = φ ((w * t b : D) : D ⧸ i'.range) :=
    fun φ w b => by rw [s2_ev_apply, if_pos ⟨b, rfl⟩, hτι]
  have ev0' := fun φ b => (congrArg _ (one_smul D _).symm).trans (ev0 φ 1 b)
  have ev1' := fun φ b => (congrArg _ (one_smul D _).symm).trans (ev1 φ 1 b)
  have hu1 : ∀ w w' f, u (w * w') f = u w f + u w' (s2_cm p w f) := fun w w' f => by rw [hu.1]; rfl
  have I0 := s2_zero p hD (fun w φ => s2_cm p w φ) (s2_cm_one p)
    (fun w φ => u w (s2_ev p c Q i.range _ h0 φ) - φ ((1 : D) : D ⧸ i.range) + φ (w : D ⧸ i.range))
    (fun w w' φ => by
      simp only [hu1, s2_ev_cm, s2_cm_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      ring)
    (fun φ => ((hu.2 _).continuous.sub continuous_const).add (φ.continuous.comp QuotientGroup.continuous_mk))
    (fun a φ => by
      rw [u1, show ((i a : D) : D ⧸ i.range) = ((1 : D) : D ⧸ i.range) from
        QuotientGroup.eq.2 (by simp)]
      ring)
    (fun a φ => by rw [u2, ev0, ev0']; ring) (fun b φ => by rw [u3, ev0, ev0']; ring)
  have I1 := s2_zero p hD (fun w φ => s2_cm p w φ) (s2_cm_one p)
    (fun w φ => u w (s2_ev p c Q i'.range _ h1 φ)) (fun w w' φ => by simp only [hu1, s2_ev_cm])
    (fun φ => (hu.2 _).continuous) (fun a φ => u1 _ _)
    (fun a φ => by
      rw [u2, ev1, ev1', ht0, show ((i' a * 1 : D) : D ⧸ i'.range) = ((1 * 1 : D) : D ⧸ i'.range) from
        QuotientGroup.eq.2 (by simp), sub_self])
    (fun b φ => by rw [u3, ev1, ev1', ht0, one_mul, mul_one, sub_self])
  obtain ⟨m, hm⟩ := hC D G A B k c V o' t' hD.1 hD.2.1 hT hmax hN u hu v
  have hm' : ∀ w ∈ stabilizer D v, ∀ f, m (s2_cm p w f) = m f - u w f := fun w hw f => by
    rw [hm w hw]
    change _ = m f - (m f - m (s2_cm p w f))
    ring
  have e1 : s2_ev p c Q i.range _ h0 1 = s2_ev p c Q i'.range _ h1 1 :=
    locallyConstant_ext_smul_baseEdge p c _ _ fun w s => by rw [s2_ev_apply, s2_ev_apply]; rfl
  by_cases hz : m (s2_ev p c Q i'.range _ h1 1) = 0
  · obtain ⟨s, hs⟩ := s2_fix p hD.1 i.range hc0 (stabilizer D v)
      (LocallyConstant.evalₗ (ZMod p) ((1 : D) : D ⧸ i.range) - m.comp (s2_ev p c Q i.range _ h0))
      (fun w hw φ => by
        change s2_cm p w φ _ - m (s2_ev p c Q i.range _ h0 (s2_cm p w φ)) = φ _ - m (s2_ev p c Q i.range _ h0 φ)
        rw [← s2_ev_cm, hm' w hw, s2_cm_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
        linear_combination I0 w φ)
      (by
        change (1 : ZMod p) - m (s2_ev p c Q i.range _ h0 1) ≠ 0
        rw [e1, hz, sub_zero]
        exact one_ne_zero)
    exact ⟨s, Or.inl fun z hz => by
      obtain ⟨f, hf⟩ := hs z hz
      exact ⟨f, by rw [hf]; group⟩⟩
  · obtain ⟨s, hs⟩ := s2_fix p hD.1 i'.range hc1 (stabilizer D v) (m.comp (s2_ev p c Q i'.range _ h1))
      (fun w hw φ => by
        change m (s2_ev p c Q i'.range _ h1 (s2_cm p w φ)) = m (s2_ev p c Q i'.range _ h1 φ)
        rw [← s2_ev_cm, hm' w hw, I1 w φ, sub_zero]) hz
    exact ⟨s, Or.inr fun z hz => by
      obtain ⟨f, hf⟩ := hs z hz
      exact ⟨f, by rw [hf]; group⟩⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupSides
