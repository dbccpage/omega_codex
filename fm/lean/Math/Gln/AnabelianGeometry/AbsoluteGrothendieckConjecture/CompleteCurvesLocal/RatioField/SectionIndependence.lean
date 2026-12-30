import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SectionChangeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Independence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.CuspClassCount

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 H3 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]

theorem eig_of_conj_section {ρ : H0 →* MulAut F} {ρ' : H3 →* MulAut F} {U : Subgroup F} {H K : Subgroup (padicInertiaSubgroup p)}
    (hKH : K ≤ H) (hK0 : K ≤ H0)
    (h : ∀ (τ : H3) (σ : H0), (τ : padicInertiaSubgroup p) = σ → (τ : padicInertiaSubgroup p) ∈ K →
      (∃ u ∈ U, ∀ y, ρ' τ y = u * ρ σ y * u⁻¹) ∧ ∀ y ∈ U, ρ σ y ∈ U)
    {k : ℤ} {ψ : U → ℂ_[p]} (he : isCyclotomicEigenHom p ρ U H k ψ) : isCyclotomicEigenHom p ρ' U K k ψ := by
  refine ⟨he.1, fun τ hτ y hy' => ?_⟩
  obtain ⟨⟨u, hu, e⟩, hk⟩ := h τ ⟨τ, hK0 hτ⟩ rfl hτ
  have hy := hk y y.2
  have e1 : (⟨ρ' τ (y : F), hy'⟩ : U) = ⟨u, hu⟩ * ⟨ρ ⟨τ, hK0 hτ⟩ (y : F), hy⟩ * (⟨u, hu⟩ : U)⁻¹ :=
    Subtype.ext (e y)
  rw [e1, additive_padicComplex_conj_eq p U ψ he.1.2, he.2 ⟨τ, hK0 hτ⟩ (hKH hτ) y hy]

theorem conj_mem_iff_of_mem₂ {U : Subgroup F} {u : F} (hu : u ∈ U) (y : F) : u * y * u⁻¹ ∈ U ↔ y ∈ U := by
  rw [U.mul_mem_cancel_right (U.inv_mem hu), U.mul_mem_cancel_left hu]

variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem ratioField_key {ρ : H0 →* MulAut F} {ρ' : H3 →* MulAut F} (hle : H3 ≤ H0) (ho : IsOpen (H3 : Set (padicInertiaSubgroup p)))
    (hA : isJointlyContinuousAction p H0 F ρ) (hA' : isJointlyContinuousAction p H3 F ρ') (hG : openSubgroupHomologyHodgeTate p H0 F ρ)
    (hc : ∀ (τ : H3) (σ : H0), (τ : padicInertiaSubgroup p) = σ → ∃ u : F, ∀ y, ρ' τ y = u * ρ σ y * u⁻¹)
    {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    ∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ K ≤ H3 ∧
      ∀ (τ : H3) (σ : H0), (τ : padicInertiaSubgroup p) = σ → (τ : padicInertiaSubgroup p) ∈ K →
        (∃ u ∈ U, ∀ y, ρ' τ y = u * ρ σ y * u⁻¹) ∧ ∀ y, ρ σ y ∈ U ↔ y ∈ U := by
  have hi : Continuous (Subgroup.inclusion hle) := continuous_subtype_val.subtype_mk _
  obtain ⟨K, hK, h⟩ := CurveSurfaceGroup.w86_Inn H3 F (ρ.comp (Subgroup.inclusion hle)) ρ' U
    (Continuous.comp hA ((hi.comp continuous_fst).prodMk continuous_snd)) hA'
    (fun τ => hc τ (Subgroup.inclusion hle τ) rfl) hU
  obtain ⟨H, hH, -, hk, -⟩ := hG U hU
  refine ⟨K.map H3.subtype ⊓ H, (ho.isOpenMap_subtype_val _ hK).inter hH, fun s hs => ?_,
    fun τ σ e hτ => ⟨?_, hk σ (e ▸ hτ.2)⟩⟩
  · obtain ⟨t, -, rfl⟩ := hs.1
    exact t.2
  · obtain ⟨t, ht, e2⟩ := hτ.1
    obtain rfl : t = τ := Subtype.ext e2
    obtain rfl : Subgroup.inclusion hle t = σ := Subtype.ext e
    exact h t ht

theorem homology_hypotheses_section_independent : Tw_Cut p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ g a b G3 H3 ρ3 ρ' hS hA hH hW h31 hA3 hc
  have hle : H3 ≤ H0 := fun τ hτ => (hA.2.2.1 τ).2 (h31 ((hA3.2.2.1 τ).1 hτ))
  have ho : IsOpen (H3 : Set (padicInertiaSubgroup p)) := by
    have e : (H3 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G3 : Set (padicAbsGaloisGroup p)) := Set.ext hA3.2.2.1
    rw [e]; exact hA3.1.preimage continuous_subtype_val
  let j : H3 → G3 := fun τ => ⟨_, (hA3.2.2.1 τ).1 τ.2⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have ej : ∀ τ, ρ3 (j τ) = ρ' τ := fun τ => hA3.2.2.2 τ (j τ) rfl
  have hA' : isJointlyContinuousAction p H3 F ρ' := by
    have h1 : Continuous fun q : H3 × F => ρ3 (j q.1) q.2 :=
      hA3.2.1.comp ((hj.comp continuous_fst).prodMk continuous_snd)
    simp only [ej] at h1
    exact h1
  have hc' : ∀ (τ : H3) (σ : H0), (τ : padicInertiaSubgroup p) = σ → ∃ u : F, ∀ y, ρ' τ y = u * ρ σ y * u⁻¹ := fun τ σ e => by
    rw [← ej, ← hA.2.2.2 σ ⟨_, (hA.2.2.1 σ).1 σ.2⟩ rfl]
    exact hc _ _ (congrArg Subtype.val e)
  have key := fun (U : Subgroup F) (hU : IsOpen (U : Set F)) =>
    ratioField_key hle ho hS.2.2.2.2.1 hA' hS.2.2.2.2.2 hc' hU
  refine ⟨⟨hS.1, ho, hS.2.2.1, hS.2.2.2.1, hA', fun U hU => ?_⟩, fun τ l l' hl hl' => ?_,
    fun V H k φ hV hHo _ hφ he => ?_, fun hN c hm hx => ?_⟩
  · obtain ⟨K, hK, hK3, h⟩ := key U hU
    obtain ⟨H, hHo, -, -, hd⟩ := hS.2.2.2.2.2 U hU
    refine ⟨K ⊓ H, hK.inter hHo, inf_le_left.trans hK3, fun τ hτ y => ?_, fun φ hφ => ?_⟩
    · obtain ⟨⟨u, hu, e⟩, hk⟩ := h τ ⟨τ, hle τ.2⟩ rfl hτ.1
      rw [e, conj_mem_iff_of_mem₂ hu, hk]
    · obtain ⟨n, c, ψ, k, hψ, e⟩ := hd φ hφ
      exact ⟨n, c, ψ, k, fun i => eig_of_conj_section inf_le_right (inf_le_left.trans (hK3.trans hle))
        (fun τ σ e hτ => ⟨(h τ σ e hτ.1).1, fun y hy => ((h τ σ e hτ.1).2 y).2 hy⟩) (hψ i), e⟩
  · obtain ⟨u, hu⟩ := hc τ ⟨τ, h31 τ.2⟩ rfl
    have e : ∀ l0, IsHom p ⊤ l0 → (fun z : F => l0 (ρ3 τ z)) = fun z : F => l0 (ρ1 ⟨τ, h31 τ.2⟩ z) :=
      fun l0 h0 => funext fun z => by
        rw [hu, isHom_apply_conj_of_mem p ⊤ l0 h0 (Subgroup.mem_top _) (Subgroup.mem_top _)]
    rw [e l hl, e l' hl']
    exact hH ⟨τ, h31 τ.2⟩ l l' hl hl'
  · obtain ⟨K, hK, hK3, h⟩ := key V hV
    refine hW V (K ⊓ H) k φ hV (hK.inter hHo) (inf_le_left.trans (hK3.trans hle)) hφ
      (eig_of_conj_section inf_le_right (inf_le_left.trans hK3) (fun σ τ e hσ => ?_) he)
    obtain ⟨⟨u, hu, e1⟩, hk⟩ := h τ σ e.symm (e ▸ hσ.1)
    exact ⟨⟨u⁻¹, V.inv_mem hu, fun y => by rw [e1]; group⟩, fun y hy => by rw [e1, conj_mem_iff_of_mem₂ hu, hk]; exact hy⟩
  · rintro ⟨H, hHo, h⟩
    refine hN c hm hx ⟨H ⊓ G3, hHo.inter hA3.1, fun σ hσ => ?_⟩
    obtain ⟨t, ht⟩ := h ⟨σ, hσ.2⟩ hσ.1
    obtain ⟨u, hu⟩ := hc ⟨σ, hσ.2⟩ σ rfl
    refine ⟨u⁻¹ * t, Subgroup.ext fun d => ?_⟩
    have h1 := SetLike.ext_iff.mp ht (u * d * u⁻¹)
    rw [hu, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem] at h1
    rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cyc_conj_iff_conj_mem]
    simpa [mul_assoc] using h1

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
