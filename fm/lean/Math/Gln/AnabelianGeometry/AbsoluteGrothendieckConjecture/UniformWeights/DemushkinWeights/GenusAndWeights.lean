import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.Nondegeneracy
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.WeightDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.Conclusion

namespace AbsoluteGrothendieck.UniformWeights.DemushkinWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

set_option synthInstance.maxHeartbeats 100000 in
theorem genus_and_weights_of_open_subgroup {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {s : ℤ → ℕ} (hSym : UniformWeightSurfaceGroups.SymAuxiliaryStatement p)
    (hTow : UniformWeightSurfaceGroups.TowerProperty p) (hH : UniformWeights.Hyp p ρ a b s) (hNN : NoNeg p ρ) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (hDem : UniformWeights.DemushkinQuotientIsSurfaceGroupFormNonzero p ρ V) :
    UniformWeights.IsProPSurfaceQuotient p V (TowerIntersection p ρ V) (1 + V.index * s 0) ∧
    (∀ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (ψ : V → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
      actionPreservesSubgroup p ρ H V → isCyclotomicEigenHom p ρ V H k ψ → (∀ u : V, (u : F) ∈ TowerIntersection p ρ V → ψ u = 0) →
      k ≠ 0 → k ≠ 1 → ψ = 0) ∧
    (∀ (H : Subgroup (padicInertiaSubgroup p)) (ψ : V → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
      actionPreservesSubgroup p ρ H V → isCyclotomicEigenHom p ρ V H 0 ψ → ∀ u : V, (u : F) ∈ TowerIntersection p ρ V → ψ u = 0) := by
  classical
  have hG := hH.1
  have hU := hH.2.2.2
  have := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd ρ hG V hV
  obtain ⟨-, hsym, -, h0s, -⟩ := hSym H0 F ρ g a b s hH
  have hT := hTow H0 F ρ g a b s hH V hV
  obtain ⟨HN, hHNo, -, hHNK⟩ := hT.2.2.1
  have hNle : TowerIntersection p ρ V ≤ V := NV_le_self p ρ V
  have hw1 : ∀ φ ∈ HomsOfWeight₂ p ρ V 1, ∀ y : V, (y : F) ∈ TowerIntersection p ρ V → φ y = 0 := (hT.2.2.2 V hV hNle).2.2.2
  obtain ⟨⟨g', hSQ⟩, gD, aD, bD, l, l', hSD, hl, hl', hne⟩ := hDem
  have hSQ' := hSQ
  obtain ⟨Γ, _, _, _, _, _, _, π, aΓ, bΓ, hQ, hSrf⟩ := hSQ
  obtain ⟨Ph, _, _, _, _, _, _, gen, pr, ρt, e, hLS⟩ :=
    AbsoluteGrothendieck.InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hH.2.1 hG.2.2.2.2.1 hH.2.2.1
  have hrel := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_h2g p H0 F ρ hG Ph g gen pr ρt e hLS V hV gD aD bD hSD
  set N := TowerIntersection p ρ V with hNdef
  set X := homsKillingSubgroup (p := p) V N with hXdef
  set B := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionBilinCp p aD bD with hBdef
  set E : ℤ → Submodule ℂ_[p] (ContinuousPadicComplexHoms p V) := fun k => Submodule.span ℂ_[p] (homsOfWeight ρ V k) with hEdef
  set I0 := Submodule.span ℂ_[p] (homsOfWeight ρ V 0 ∩ (X : Set (ContinuousPadicComplexHoms p V))) with hyp182
  set S' : Set (ContinuousPadicComplexHoms p V) := {ψ | (ψ : V → ℂ_[p]) ∈ weightHomsKilling ρ V N} with hS'def
  have hmult := finrank_span_homsOfWeight hG hU V hV
  have hs10 : s 1 = s 0 := by have := hsym 0; simp at this; omega
  have hE1 : Module.finrank ℂ_[p] (E 1) = V.index * s 0 + 1 := by
    have := hmult 1; simp at this; rw [← hs10]; exact this
  have hE0 : Module.finrank ℂ_[p] (E 0) = V.index * s 0 + 1 := by
    have := hmult 0; simp at this; exact this
  have hI1X : E 1 ≤ X := Submodule.span_le.2 fun φ hφ => by
    obtain ⟨H, hHo, hHH0, -, hE⟩ := hφ
    exact fun u hu => hw1 _ ⟨H, hHo, hHH0, hE⟩ u hu
  have hI0X : I0 ≤ X := Submodule.span_le.2 fun φ hφ => hφ.2
  have hI0E : I0 ≤ E 0 := Submodule.span_mono Set.inter_subset_left
  have hXS : X ≤ Submodule.span ℂ_[p] S' := by
    intro φ hφ
    have h := mem_span_weightHomsKilling ρ hG.1 hG.2.2.2.2.2 hV hHNo hHNK (φ : V → ℂ_[p]) φ.2 hφ
    have himg : (ContinuousPadicComplexHoms p V).subtype '' S' = weightHomsKilling ρ V N := by
      refine Set.ext fun f => ⟨?_, fun hf => ?_⟩
      · rintro ⟨ψ, hψ, rfl⟩; exact hψ
      · have hE := hf.2.choose_spec.choose_spec.2.2.2
        exact ⟨⟨f, hE.1⟩, hf, rfl⟩
    rw [← himg, ← Submodule.map_span] at h
    obtain ⟨φ', hφ', he⟩ := h
    have : φ' = φ := Subtype.ext he
    rwa [← this]
  have horth : ∀ k k' : ℤ, k + k' ≠ 1 → ∀ x ∈ E k, ∀ y ∈ E k', B x y = 0 :=
    fun k k' hk => form_eq_zero_of_weight_add_ne_one hG.1 hV hSD hrel hk
  have hneg : ∀ (ψ : ContinuousPadicComplexHoms p V) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ), IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 →
      isCyclotomicEigenHom p ρ V H k (ψ : V → ℂ_[p]) → (∀ u : V, (u : F) ∈ N → (ψ : V → ℂ_[p]) u = 0) → k < 0 → ψ = 0 :=
    fun ψ H k hHo hHH0 hE hkill hk => Subtype.ext (hNN V V hV hV hNle le_rfl k _ hk ⟨H, hHo, hHH0, hE⟩ hkill)
  have hidx : 1 ≤ V.index := by
    have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
    exact Nat.one_le_iff_ne_zero.2 Subgroup.index_ne_zero_of_finite
  by_cases hg2 : 2 ≤ g'
  swap
  · exfalso
    have hle : Module.finrank ℂ_[p] X ≤ 2 * g' := finrank_homsKillingSubgroup_le hV hQ hSrf
    have hEq : E 1 = X := Submodule.eq_of_le_of_finrank_le hI1X (by
      rw [hE1]; have := Nat.mul_le_mul hidx h0s; omega)
    have hmem : ∀ (m : F → ℤ_[p]) (hm : UniformWeights.IsContinuousHomKilling p V N m),
        (⟨fun u => (rankOneBaseCp p).ι (m u), AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_isHomC p hm.1⟩ : ContinuousPadicComplexHoms p V) ∈ E 1 := by
      intro m hm
      rw [hEq]
      intro u hu
      show (rankOneBaseCp p).ι (m u) = 0
      rw [hm.2 u hu, map_zero]
    have h0 := horth 1 1 (by norm_num) _ (hmem l hl) _ (hmem l' hl')
    have e : B ⟨fun u => (rankOneBaseCp p).ι (l u), AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_isHomC p hl.1⟩
        ⟨fun u => (rankOneBaseCp p).ι (l' u), AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_isHomC p hl'.1⟩ = (rankOneBaseCp p).ι (om p aD bD l l') := by
      rw [hBdef, AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionBilinCp_apply]
      exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.intersectionFormCp_coe p aD bD l l'
    rw [e] at h0
    exact hne (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_iota_inj p h0)
  obtain ⟨y, hy0, hy⟩ := form_pullback_eq_mul_quotient_form hV hQ hSrf hg2 hSD hl hl' hne
  have hrad : ∀ φ ∈ X, (∀ ψ ∈ X, B φ ψ = 0) → φ = 0 :=
    fun φ hφ h0 => X_nondeg hV hQ hSrf hg2 hy0 hy φ hφ h0
  have norms_le_uniformBound : ∀ (ψ : ContinuousPadicComplexHoms p V) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ), ψ ∈ S' → IsOpen (H : Set (padicInertiaSubgroup p)) →
      H ≤ H0 → actionPreservesSubgroup p ρ H V → isCyclotomicEigenHom p ρ V H k (ψ : V → ℂ_[p]) → 2 ≤ k → ψ = 0 := by
    intro ψ H k hψ hHo hHH0 hK hE hk
    apply hrad ψ hψ.1
    intro x hx
    refine span_orth B (S := {ψ}) (T := S') ?_ ψ (Submodule.subset_span rfl) x (hXS hx)
    rintro ψ1 rfl ψ' hψ'
    obtain ⟨hkill', H', k', hH'o, hH'H0, hK', hE'⟩ := hψ'
    by_cases hk' : k' < 0
    · rw [hneg ψ' H' k' hH'o hH'H0 hE' hkill' hk', map_zero]
    · exact horth k k' (by omega) _ (Submodule.subset_span ⟨H, hHo, hHH0, hK, hE⟩) _
        (Submodule.subset_span ⟨H', hH'o, hH'H0, hK', hE'⟩)
  have hXsup : X ≤ I0 ⊔ E 1 := by
    refine le_trans hXS (Submodule.span_le.2 ?_)
    intro ψ hψ
    obtain ⟨hkill, H, k, hHo, hHH0, hK, hE⟩ := id hψ
    rcases lt_trichotomy k 0 with hk | hk | hk
    · rw [hneg ψ H k hHo hHH0 hE hkill hk]; exact Submodule.zero_mem _
    · subst hk
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨H, hHo, hHH0, hK, hE⟩, hkill⟩)
    · by_cases hk1 : k = 1
      · subst hk1
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨H, hHo, hHH0, hK, hE⟩)
      · rw [norms_le_uniformBound ψ H k hψ hHo hHH0 hK hE (by omega)]; exact Submodule.zero_mem _
  have hXeq : X = I0 ⊔ E 1 := le_antisymm hXsup (sup_le hI0X hI1X)
  have hiso0 : ∀ x ∈ I0, ∀ z ∈ I0, B x z = 0 :=
    fun x hx z hz => horth 0 0 (by norm_num) x (hI0E hx) z (hI0E hz)
  have hiso1 : ∀ x ∈ E 1, ∀ z ∈ E 1, B x z = 0 := horth 1 1 (by norm_num)
  have hall : ∀ x ∈ X, (∀ z ∈ I0, B x z = 0) → (∀ z ∈ E 1, B x z = 0) → x = 0 := by
    intro x hx h0 h1
    apply hrad x hx
    intro z hz
    rw [hXeq] at hz
    obtain ⟨z0, hz0, z1, hz1, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add, h0 z0 hz0, h1 z1 hz1, add_zero]
  have hinf : I0 ⊓ E 1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact hall x (hI0X hx.1) (hiso0 x hx.1) (hiso1 x hx.2)
  have hd01 : Module.finrank ℂ_[p] I0 ≤ Module.finrank ℂ_[p] (E 1) := by
    have : FiniteDimensional ℂ_[p] (E 1) := FiniteDimensional.finiteDimensional_submodule _
    have : FiniteDimensional ℂ_[p] (Module.Dual ℂ_[p] (E 1)) := inferInstance
    let T : I0 →ₗ[ℂ_[p]] Module.Dual ℂ_[p] (E 1) := B.domRestrict₁₂ I0 (E 1)
    have hTinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      refine Subtype.ext (hall x (hI0X x.2) (hiso0 x x.2) fun z hz => ?_)
      exact LinearMap.congr_fun hx ⟨z, hz⟩
    have := LinearMap.finrank_le_finrank_of_injective hTinj
    rwa [Subspace.dual_finrank_eq] at this
  have hd10 : Module.finrank ℂ_[p] (E 1) ≤ Module.finrank ℂ_[p] I0 := by
    have : FiniteDimensional ℂ_[p] I0 := FiniteDimensional.finiteDimensional_submodule _
    have : FiniteDimensional ℂ_[p] (Module.Dual ℂ_[p] I0) := inferInstance
    let T : E 1 →ₗ[ℂ_[p]] Module.Dual ℂ_[p] I0 := B.domRestrict₁₂ (E 1) I0
    have hTinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      refine Subtype.ext (hall x (hI1X x.2) (fun z hz => ?_) (hiso1 x x.2))
      exact LinearMap.congr_fun hx ⟨z, hz⟩
    have := LinearMap.finrank_le_finrank_of_injective hTinj
    rwa [Subspace.dual_finrank_eq] at this
  have hdimX : Module.finrank ℂ_[p] X = Module.finrank ℂ_[p] I0 + Module.finrank ℂ_[p] (E 1) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq I0 (E 1)
    rw [hinf, finrank_bot, add_zero] at this
    rw [hXeq, this]
  have hXg : Module.finrank ℂ_[p] X = 2 * g' := finrank_homsKillingSubgroup_eq hV hQ hSrf hg2
  have h1 : Module.finrank ℂ_[p] I0 = Module.finrank ℂ_[p] (E 1) := le_antisymm hd01 hd10
  have hg' : g' = 1 + V.index * s 0 := by
    have := hdimX
    rw [hXg, h1, hE1] at this
    omega
  have hI0E0 : I0 = E 0 := Submodule.eq_of_le_of_finrank_eq hI0E (by rw [h1, hE1, hE0])
  refine ⟨hg' ▸ hSQ', ?_, ?_⟩
  · intro H k ψ hHo hHH0 hK hE hkill hk0 hk1
    have hψS : (⟨ψ, hE.1⟩ : ContinuousPadicComplexHoms p V) ∈ S' := ⟨hkill, H, k, hHo, hHH0, hK, hE⟩
    rcases lt_or_gt_of_ne hk0 with hk | hk
    · exact congrArg Subtype.val (hneg ⟨ψ, hE.1⟩ H k hHo hHH0 hE hkill hk)
    · exact congrArg Subtype.val (norms_le_uniformBound ⟨ψ, hE.1⟩ H k hψS hHo hHH0 hK hE (by omega))
  · intro H ψ hHo hHH0 hK hE u hu
    have hm : (⟨ψ, hE.1⟩ : ContinuousPadicComplexHoms p V) ∈ E 0 := Submodule.subset_span ⟨H, hHo, hHH0, hK, hE⟩
    rw [← hI0E0] at hm
    exact hI0X hm u hu

end
end
end AbsoluteGrothendieck.UniformWeights.DemushkinWeights
