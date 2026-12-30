import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FixedSectionBoundary
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Q F B E W : Type} [Group Q] [TopologicalSpace Q] [Group F] [TopologicalSpace F]
  [Group B] [TopologicalSpace B] [Group E] [TopologicalSpace E] {χ : B →* ℤ_[p]ˣ}
  {la : Q →* ℤ_[p]ˣ} {ac : Q →* MulAut F} (Γ : MeasureFilteredGroup₂ la ac) (M : Mx χ g n F E)
def sectionStabilizerPairs (s : F →* Q) (j : ℕ) : Subgroup (E × Q) where
  carrier := {x | (la x.2 = χ (M.π x.1) ∧ ac x.2 = KernelConj M x.1) ∧ sectionCongr Γ j (sectionConjAction ac x.2 s) s}
  one_mem' := ⟨by simp, by rw [Prod.snd_one, sectionConjAction_one]; exact sectionCongr_refl⟩
  mul_mem' := by
    rintro a b ⟨⟨h1, h2⟩, h3⟩ ⟨⟨k1, k2⟩, k3⟩
    refine ⟨by simp [h1, h2, k1, k2], ?_⟩
    rw [Prod.snd_mul, sectionConjAction_mul]
    exact sectionCongr_trans (sectionCongr_sectionConjAction _ k3) h3
  inv_mem' := by
    rintro a ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by simp [h1, h2], ?_⟩
    have := sectionCongr_sectionConjAction a.2⁻¹ h3
    rw [← sectionConjAction_mul, inv_mul_cancel, sectionConjAction_one] at this
    exact sectionCongr_symm this
theorem continuous_sectionConjAction_mul_inv [Pf Q] (hac : ∀ f, Continuous fun b => ac b f) {s : F →* Q} (hs : isInnerSection la ac s) (f : F) :
    Continuous fun b => sectionConjAction ac b s f * (s f)⁻¹ :=
  ((continuous_id.mul (hs.1.comp ((hac f).comp continuous_inv))).mul continuous_inv).mul continuous_const
theorem isClosed_sectionStabilizerPairs [Pf Q] [Pf F] [Pf E] (hχ : Continuous χ) (hla : Continuous la) (hac : ∀ f, Continuous fun b => ac b f) {s : F →* Q} (hs : isInnerSection la ac s)
    (j : ℕ) (hH : IsClosed (Γ.H j : Set Q)) : IsClosed (sectionStabilizerPairs Γ M s j : Set (E × Q)) := by
  refine IsClosed.inter (IsClosed.inter (isClosed_eq (hla.comp continuous_snd) (hχ.comp (M.π.continuous.comp continuous_fst))) ?_) ?_
  · change IsClosed {x : E × Q | ac x.2 = KernelConj M x.1}
    simp only [MulEquiv.ext_iff]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_eq ((hac f).comp continuous_snd) (continuous_kernelConj_apply M continuous_fst continuous_const)
  · change IsClosed {x : E × Q | ∀ f, sectionConjAction ac x.2 s f * (s f)⁻¹ ∈ Γ.H j}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun f => hH.preimage ((continuous_sectionConjAction_mul_inv hac hs f).comp continuous_snd)
theorem sectionConjAction_section_self {s : F →* Q} (hs : isInnerSection la ac s) (f : F) : sectionConjAction ac (s f) s = s := by
  ext x
  rw [sectionConjAction_apply, ← map_inv, hs.2.2]
  simp [mul_assoc]
theorem sectionStabilizerPairs_succ [Pf Q] [Pf F] [Pf E] [Pf B] (hAL : HypothesisPassesToNextLevel) (hCI : NoInvariantFunctional) (hRL : SurfaceGroupFunctionalLemma) (hHI : FixedClassVanishing) (hHC : MarkedAutomorphismMainLemma) (hy : 2 < 2 * g + n) (J : W → Subgroup B) (w₀ : W) (hA : ArithmeticCharacterCondition χ J)
    (hla : Continuous la) (hac : ∀ f, Continuous fun b => ac b f) (hH : ∀ j, IsClosed (Γ.H j : Set Q))
    (lc : ∀ j k φ, IsLocallyConstant fun b : Γ.H j => Γ.pr j b k φ)
    (nj : ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsAutomorphismLeadingTerm m ↔ ∃ b ∈ Γ.H (j + 1), Γ.pr (j + 1) b = m)
    (s : W → F →* Q) (hs : ∀ w, isInnerSection la ac (s w))
    (hw : ∀ w e, M.π e ∈ J w → ∃ b, (la b = χ (M.π e) ∧ ac b = KernelConj M e) ∧ sectionConjAction ac b (s w) = s w) (j : ℕ)
    (h1 : ∀ e, ∃ b, (e, b) ∈ sectionStabilizerPairs Γ M (s w₀) (j + 1)) (h2 : ∀ w, ∃ a ∈ Γ.H 1, sectionCongr Γ (j + 1) (sectionConjAction ac a (s w)) (s w₀)) :
    (∀ e, ∃ b, (e, b) ∈ sectionStabilizerPairs Γ M (s w₀) (j + 2)) ∧ ∀ w, ∃ a ∈ Γ.H 1, sectionCongr Γ (j + 2) (sectionConjAction ac a (s w)) (s w₀) := by
  let G := sectionStabilizerPairs Γ M (s w₀) (j + 1)
  have : CompactSpace G := isCompact_iff_compactSpace.1 (isClosed_sectionStabilizerPairs Γ M hA.1 hla hac (hs w₀) _ (hH _)).isCompact
  have : Pf G := {}
  have : Nonempty W := ⟨w₀⟩
  let ε : G →ₜ* B := ⟨M.π.toMonoidHom.comp ((MonoidHom.fst _ _).comp G.subtype), M.π.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
  have hε : Function.Surjective ε := fun x => by
    obtain ⟨e, rfl⟩ := M.surj x
    obtain ⟨b, hb⟩ := h1 e
    exact ⟨⟨_, hb⟩, rfl⟩
  have hA' := hAL p B G W χ ε J hε hA
  let ac' : G →* MulAut F := (KernelConj M).comp ((MonoidHom.fst _ _).comp G.subtype)
  have hFa : IsCompactMarkedAutGroup M.S (χ.comp ε.toMonoidHom) ac' ε.toMonoidHom.ker := by
    refine ⟨hA'.1, continuous_kernelConj_apply M (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) continuous_snd,
      fun x => M.mark x.1.1 _ (j_kernelConj M _), inferInstance, isClosed_eq ε.continuous continuous_const, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq⟩ := (M.ex x.1.1).1 hx
      exact ⟨q, by rw [← kernelConj_j_eq_conj M, hq]; rfl⟩
    · rintro _ ⟨q, rfl⟩
      refine ⟨⟨(M.j q, s w₀ q), ⟨?_, ?_⟩, ?_⟩, Mx_proj_comp_j M q, kernelConj_j_eq_conj M q⟩
      · rw [(hs w₀).2.1, Mx_proj_comp_j, map_one]
      · rw [(hs w₀).2.2, kernelConj_j_eq_conj]
      · rw [sectionConjAction_section_self (hs w₀)]; exact sectionCongr_refl
  let o : G → F → TestFunctionFunctional p (Fin (j + 1) → F) := fun x => sectionDiff Γ (j + 1) (sectionConjAction ac x.1.2 (s w₀)) (s w₀)
  have mv : ∀ (x : G) {t t' : F →* Q}, sectionCongr Γ (j + 1) t t' → IsScaledTransportOf (ac' x) ((χ.comp ε.toMonoidHom) x) (sectionDiff Γ (j + 1) t t')
      (sectionDiff Γ (j + 1) (sectionConjAction ac x.1.2 t) (sectionConjAction ac x.1.2 t')) := fun x t t' h => by
    have := sectionDiff_sectionConjAction_transport x.1.2 h
    rwa [x.2.1.1, x.2.1.2] at this
  choose a ha ha' using h2
  have loc : ∀ w (x : G), ε x ∈ J w → IsMeasureCoboundary₂ (o x - (sectionDiff Γ (j + 1) (sectionConjAction ac (a w) (s w)) (s w₀) -
      sectionDiff Γ (j + 1) (sectionConjAction ac x.1.2 (sectionConjAction ac (a w) (s w))) (sectionConjAction ac x.1.2 (s w₀)))) := fun w x hx => by
    obtain ⟨b, ⟨b1, b2⟩, b3⟩ := hw w x.1.1 hx
    have c1 := sectionCongr_sectionConjAction x.1.2 (ha' w)
    have c2 := sectionCongr_trans (sectionCongr_trans c1 x.2.2) (sectionCongr_symm (ha' w))
    have := isMeasureCoboundary_sectionDiff_of_fixed hCI M.S hy (isInnerSection_sectionConjAction Γ (a w) (hs w)) (b := x.1.2) (b' := a w * b * (a w)⁻¹)
      (by simp [(mem_filtration_one_iff.1 (ha w)).1, b1, x.2.1.1]) (by simp [(mem_filtration_one_iff.1 (ha w)).2, b2, x.2.1.2])
      (by rw [← sectionConjAction_mul, inv_mul_cancel_right, sectionConjAction_mul, b3]) c2
    convert this using 1
    have e := (sectionDiff_trans_eq_add c1 x.2.2).symm.trans (sectionDiff_trans_eq_add c2 (ha' w))
    rw [← eq_sub_iff_add_eq] at e
    rw [e]
    simp only [o]
    abel
  have key := hHC p g n F M.S j G W _ ac' _ _ w₀ o hy hA' hFa (fun w x hx => by
      change ε x ∈ J w
      rw [show ε x = 1 from hx]; exact one_mem _)
    (fun x => sectionDiff_cocycle lc (isInnerSection_sectionConjAction Γ _ (hs w₀)) (hs w₀) x.2.2)
    (fun f k φ => by
      have := (lc (j + 1) k φ).comp_continuous (f := fun x : G => ⟨sectionConjAction ac x.1.2 (s w₀) f * (s w₀ f)⁻¹, x.2.2 f⟩)
        (((continuous_sectionConjAction_mul_inv hac (hs w₀) f).comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      exact this)
    (fun x y => by
      convert mv x y.2.2 using 1
      have : o (x * y) = _ := (congrArg (fun t => sectionDiff Γ (j + 1) t (s w₀)) (sectionConjAction_mul x.1.2 y.1.2 (s w₀))).trans (sectionDiff_trans_eq_add (sectionCongr_sectionConjAction _ y.2.2) x.2.2)
      rw [this]
      exact add_sub_cancel_right _ _)
    (fun w => ⟨_, sectionDiff_cocycle lc (isInnerSection_sectionConjAction Γ _ (hs w)) (hs w₀) (ha' w), fun x hx => ⟨_, mv x (ha' w), loc w x hx⟩⟩)
    (fun x hx => by
      obtain ⟨b, ⟨b1, b2⟩, b3⟩ := hw w₀ x.1.1 hx
      exact isMeasureCoboundary_sectionDiff_of_fixed hCI M.S hy (hs w₀) (x.2.1.1.trans b1.symm) (x.2.1.2.trans b2.symm) b3 x.2.2)
  refine ⟨fun e => ?_, fun w => ?_⟩
  · obtain ⟨b, hb⟩ := h1 e
    obtain ⟨c, hc, hc'⟩ := exists_sectionCongr_succ_of_coboundary hRL M.S hy nj (isInnerSection_sectionConjAction Γ b (hs w₀)) hb.2 (key ⟨_, hb⟩)
    refine ⟨c * b, ⟨?_, ?_⟩, ?_⟩
    · rw [map_mul, (mem_filtration_one_iff.1 hc).1, one_mul]; exact hb.1.1
    · rw [map_mul, (mem_filtration_one_iff.1 hc).2, one_mul]; exact hb.1.2
    · rw [sectionConjAction_mul]; exact hc'
  · obtain ⟨x, hx, hx'⟩ := hA'.2.1 w
    have := hHI p g n F M.S j G _ ac' _ x _ _ hy hFa hx' (sectionDiff_cocycle lc (isInnerSection_sectionConjAction Γ _ (hs w)) (hs w₀) (ha' w)) (mv x (ha' w)) (by
      have := isMeasureCoboundary_sub (key x) (loc w x hx)
      rwa [sub_sub_cancel] at this)
    obtain ⟨c, hc, hc'⟩ := exists_sectionCongr_succ_of_coboundary hRL M.S hy nj (isInnerSection_sectionConjAction Γ _ (hs w)) (ha' w) this
    exact ⟨c * a w, mul_mem hc (ha w), by rw [sectionConjAction_mul]; exact hc'⟩
theorem sectionCongr_one {s s' : F →* Q} (hs : isInnerSection la ac s) (hs' : isInnerSection la ac s') : sectionCongr Γ 1 s s' := fun f =>
  mem_filtration_one_iff.2 ⟨by simp [hs.2.1, hs'.2.1], by simp [hs.2.2, hs'.2.2]⟩
theorem exists_closed_section_stabilizer [Pf Q] [Pf F] [Pf E] [Pf B] (hAL : HypothesisPassesToNextLevel) (hCI : NoInvariantFunctional) (hRL : SurfaceGroupFunctionalLemma) (hHI : FixedClassVanishing) (hHC : MarkedAutomorphismMainLemma) (hy : 2 < 2 * g + n) (J : W → Subgroup B) (w₀ : W) (hA : ArithmeticCharacterCondition χ J)
    (hla : Continuous la) (hac : ∀ f, Continuous fun b => ac b f) (hH : ∀ j, IsClosed (Γ.H j : Set Q))
    (lc : ∀ j k φ, IsLocallyConstant fun b : Γ.H j => Γ.pr j b k φ)
    (nj : ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsAutomorphismLeadingTerm m ↔ ∃ b ∈ Γ.H (j + 1), Γ.pr (j + 1) b = m)
    (s : W → F →* Q) (hs : ∀ w, isInnerSection la ac (s w))
    (hw : ∀ w e, M.π e ∈ J w → ∃ b, (la b = χ (M.π e) ∧ ac b = KernelConj M e) ∧ sectionConjAction ac b (s w) = s w)
    (hon : ∀ e, ∃ b, la b = χ (M.π e) ∧ ac b = KernelConj M e) :
    ∃ G : Subgroup (E × Q), IsClosed (G : Set (E × Q)) ∧ (∀ x ∈ G, la x.2 = χ (M.π x.1) ∧ ac x.2 = KernelConj M x.1) ∧
      (∀ e, ∃ b, (e, b) ∈ G) ∧ ∀ b, (1, b) ∈ G → ∀ j, b ∈ Γ.H j := by
  have key : ∀ j, (∀ e, ∃ b, (e, b) ∈ sectionStabilizerPairs Γ M (s w₀) (j + 1)) ∧ ∀ w, ∃ a ∈ Γ.H 1, sectionCongr Γ (j + 1) (sectionConjAction ac a (s w)) (s w₀) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun e => ?_, fun w => ⟨1, one_mem _, sectionCongr_one Γ (isInnerSection_sectionConjAction Γ _ (hs w)) (hs w₀)⟩⟩
      obtain ⟨b, hb⟩ := hon e
      exact ⟨b, hb, sectionCongr_one Γ (isInnerSection_sectionConjAction Γ _ (hs w₀)) (hs w₀)⟩
    | succ j ih => exact sectionStabilizerPairs_succ Γ M hAL hCI hRL hHI hHC hy J w₀ hA hla hac hH lc nj s hs hw j ih.1 ih.2
  have hc := fun j => isClosed_sectionStabilizerPairs Γ M hA.1 hla hac (hs w₀) (j + 1) (hH _)
  refine ⟨⨅ j, sectionStabilizerPairs Γ M (s w₀) (j + 1), ?_, fun x hx => (Subgroup.mem_iInf.1 hx 0).1, fun e => ?_, fun b hb j => ?_⟩
  · rw [Subgroup.coe_iInf]; exact isClosed_iInter hc
  · have hc' : ∀ j, IsClosed {b | (e, b) ∈ sectionStabilizerPairs Γ M (s w₀) (j + 1)} := fun j => (hc j).preimage (Continuous.prodMk_right e)
    obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => {b | (e, b) ∈ sectionStabilizerPairs Γ M (s w₀) (j + 1)})
      (fun j b hb => ⟨hb.1, fun f => Γ.anti _ (hb.2 f)⟩) (fun j => (key j).1 e) (hc' 0).isCompact hc'
    exact ⟨b, Subgroup.mem_iInf.2 fun j => Set.mem_iInter.1 hb j⟩
  · have := Subgroup.mem_iInf.1 hb j
    exact Γ.anti j (mem_H_succ_of_sectionCongr hCI M.S hy (hs w₀) (mem_filtration_one_iff.2 (by simpa using this.1)) j this.2)
end ProPGrothendieck.CuspidalExtension
