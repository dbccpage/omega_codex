import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.GaloisFixedPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part02
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.Incomparability
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.MinpolyCoefficients
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFields.FiniteExtensionForm
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_pair_fixed_imp_place_fixed {κ K : Type} [Field κ] [IsAlgClosed κ] [Field K] [Algebra κ K] (hF : IsFunField κ K)
    (w : HPlace κ K) : ∃ y g : K, ∀ φ : K →+* K, (∀ c : κ, ∃ c', φ (algebraMap κ K c) = algebraMap κ K c') →
      φ y = y → φ g = g → ∀ z, φ z ∈ w.1 ↔ z ∈ w.1 := by
  obtain ⟨g0, -, hg0i, -⟩ := GaloisFixesSpecialFibrePoles.sep hF ∅ w
  have hg00 : g0 ≠ 0 := by
    rintro rfl; rw [inv_zero] at hg0i; exact hg0i w.1.zero_mem
  have hy0 : g0⁻¹ ≠ 0 := inv_ne_zero hg00
  have hfin : {W : HPlace κ K | g0⁻¹ ∉ W.1}.Finite := by
    obtain ⟨D, hD⟩ := PadicSections.H.exists_divisor_of_ne_zero κ K hF g0⁻¹ hy0
    refine D.support.finite_toSet.subset (fun W hW => ?_)
    obtain ⟨s, hs⟩ := PadicSections.V.Sec4RUnifB_unif.{0} κ K hF W
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro hz
    have h1 := hD W s hs
    rw [hz, zpow_zero] at h1
    exact hW ((ValuationSubring.valuation_le_one_iff _ _).1 h1.le)
  obtain ⟨g, -, hg2, hg3⟩ := GaloisFixesSpecialFibrePoles.sep hF hfin.toFinset w
  refine ⟨g0⁻¹, g, fun φ hκ hφy hφg => ?_⟩
  have hκ' : ∀ c : κ, algebraMap κ K c ∈ w.1.comap φ := fun c => by
    obtain ⟨c', hc'⟩ := hκ c
    rw [ValuationSubring.mem_comap, hc']; exact w.2.1 c'
  have hny : g0⁻¹ ∉ w.1.comap φ := by rw [ValuationSubring.mem_comap, hφy]; exact hg0i
  let W'' : HPlace κ K := ⟨w.1.comap φ, hκ', fun h => hny (by rw [h]; exact ValuationSubring.mem_top _)⟩
  have hW : W'' = w := by
    by_contra hne
    have hmem : W'' ∈ hfin.toFinset := by rw [Set.Finite.mem_toFinset]; exact hny
    have h2 : g⁻¹ ∈ w.1.comap φ := (hg3 W'' hmem hne).2
    apply hg2
    rwa [ValuationSubring.mem_comap, map_inv₀, hφg] at h2
  have hcm : w.1.comap φ = w.1 := congrArg Subtype.val hW
  intro z
  rw [← ValuationSubring.mem_comap, hcm]

theorem exists_finset_fixed_imp_eq_id {κ K : Type} [Field κ] [Field K] [Algebra κ K] (hF : IsFunField κ K) :
    ∃ G : Finset K, ∀ φ : K →+* K, (∀ c : κ, φ (algebraMap κ K c) = algebraMap κ K c) →
      (∀ y ∈ G, φ y = y) → ∀ y, φ y = y := by
  obtain ⟨G, hG⟩ := hF.1
  refine ⟨G, fun φ hc hfix z => ?_⟩
  let T : IntermediateField κ K :=
    { carrier := {y | φ y = y}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *; rw [ha, hb]
      one_mem' := map_one φ
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *; rw [ha, hb]
      zero_mem' := map_zero φ
      algebraMap_mem' := fun c => hc c
      inv_mem' := fun x hx => by
        simp only [Set.mem_ofPred_eq, map_inv₀] at *; rw [hx] }
  have hle : IntermediateField.adjoin κ (G : Set K) ≤ T := IntermediateField.adjoin_le_iff.2 fun y hy => hfix y hy
  rw [hG] at hle
  exact hle IntermediateField.mem_top

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

theorem exists_extension_fixing_finset {j : Ω →+* ℂ_[l]} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : ArtinSchreierPicard.Ac j k τ) (X : Finset F) :
    ∃ kX : FinitePadicSubfield l, k.1 ≤ kX.1 ∧ ∀ σ, IsIsometryFixingField kX σ → ∀ x ∈ X, (τ σ).σ x = x := by
  induction X using Finset.induction_on with
  | empty => exact ⟨k, le_rfl, fun _ _ x hx => by simp at hx⟩
  | insert a X ha ih =>
    obtain ⟨kX, hk, hkX⟩ := ih
    obtain ⟨ka, hka⟩ := hA.smooth₅ a
    have := kX.2
    have := ka.2
    refine ⟨⟨kX.1 ⊔ ka.1, inferInstance⟩, le_trans hk le_sup_left, fun σ hσ x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hka σ ⟨hσ.1, fun c hc => hσ.2 c (le_sup_right (a := kX.1) hc)⟩
    · exact hkX σ ⟨hσ.1, fun c hc => hσ.2 c (le_sup_left (b := ka.1) hc)⟩ x hx

theorem pic_push_sub_mem_of_point_differences (s : ConstantPreservingAut₃ Ω F) (H : AddSubgroup (Pic Ω F))
    (h : ∀ Q, df (HPlace.push s Q) Q ∈ H) (x : Pic Ω F) : Pic.push s x - x ∈ H := by
  refine QuotientAddGroup.induction_on x fun D => ?_
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D1 D2 h1 h2 =>
    have e : Pic.push s (QuotientAddGroup.mk (D1 + D2) : Pic Ω F) - (QuotientAddGroup.mk (D1 + D2) : Pic Ω F) =
        (Pic.push s (QuotientAddGroup.mk D1 : Pic Ω F) - (QuotientAddGroup.mk D1 : Pic Ω F)) +
          (Pic.push s (QuotientAddGroup.mk D2 : Pic Ω F) - (QuotientAddGroup.mk D2 : Pic Ω F)) := by
      rw [QuotientAddGroup.mk_add, map_add]; abel
    rw [e]; exact H.add_mem h1 h2
  | single Q n =>
    have e1 : Pic.push s (QuotientAddGroup.mk (Finsupp.single Q n) : Pic Ω F) =
        QuotientAddGroup.mk (Finsupp.single (HPlace.push s Q) n) := by
      change (QuotientAddGroup.mk (HDiv.push s (Finsupp.single Q n)) : Pic Ω F) = _
      simp [HDiv.push, Finsupp.mapDomain_single]
    have e2 : (QuotientAddGroup.mk (Finsupp.single (HPlace.push s Q) n) : Pic Ω F) -
        QuotientAddGroup.mk (Finsupp.single Q n) = n • df (HPlace.push s Q) Q := by
      rw [df, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, smul_sub, Finsupp.smul_single,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e1, e2]; exact H.zsmul_mem (h Q) n

theorem pointDifference_sub_pointDifference (Q Q' P P' : HPlace Ω F) : df P P' - df Q Q' = df P Q - df P' Q' := by
  simp only [df, ← QuotientAddGroup.mk_sub]
  congr 1
  abel
end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

theorem galois_action_preserves_integral_constants (b : ConstantFieldWithResidueMap l Ω κ) {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : ArtinSchreierPicard.Ac b.j k τ) {σ : Au l}
    (hσ : IsIsometryFixingField k σ) : ∀ c, ∃ c', (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O) := by
  intro c
  obtain ⟨c', h1, h2⟩ := hA.cst σ hσ c
  exact ⟨c', h1, by rw [b.ok.2.2.1 c, b.ok.2.2.1 c', h2, hσ.1]⟩

theorem componentResidueFieldEquiv_algebraMap (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : ArtinSchreierPicard.Ac b.j k τ)
    {σ : Au l} (hσk : IsIsometryFixingField k σ) (hI : IsInertiaElement₄ k' σ) (i : Fin M.n)
    (h : ∀ z, z ∈ M.V i ↔ (τ σ).σ.symm z ∈ M.V i) (c : κ) :
    ComponentResidueFieldEquiv M (τ σ).σ i i h (algebraMap κ _ c) = algebraMap κ _ c := by
  obtain ⟨c0, rfl⟩ := b.ok.2.1 c
  obtain ⟨c', h1, h2⟩ := hA.cst σ hσk c0.1
  have hc0 : ‖b.j c0.1‖ ≤ 1 := (b.ok.2.2.1 _).1 c0.2
  have hc'O : c' ∈ b.O := (b.ok.2.2.1 c').2 (by rw [h2, hI.1.1]; exact hc0)
  rw [componentResidueFieldEquiv_algebraMap_r M _ i i h c0 ⟨c', hc'O⟩ h1]
  congr 1
  have hcoe : (((⟨c', hc'O⟩ : b.O) - c0 : b.O) : Ω) = c' - c0.1 := rfl
  have hk := residue_eq_zero_of_norm_lt_one₂ b ((⟨c', hc'O⟩ : b.O) - c0) (by
    rw [hcoe, map_sub, h2]; exact hI.2 _ hc0)
  rw [map_sub, sub_eq_zero] at hk
  exact hk
end

theorem fixedPlaces_holds (hM3 : M3) : M9 := by
  intro l _ Ω κ F _ _ _ _ b M k τ hA
  have : IsAlgClosed κ := b.ok.1.2.1
  have hsep : ∀ p : Fin M.n × Fin M.n, ∃ x : F, p.1 ≠ p.2 → x ∈ M.V p.2 ∧ x ∉ M.V p.1 := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun h => absurd hp h⟩
    · have h0 : ¬ ∀ x ∈ M.V p.2, x ∈ M.V p.1 := fun h => hp (gaussPlace_eq_of_subset M h).symm
      push Not at h0
      obtain ⟨x, hx1, hx2⟩ := h0
      exact ⟨x, fun _ => ⟨hx1, hx2⟩⟩
  choose xs hxs using hsep
  have hlift : ∀ (i : Fin M.n) (y : M.Fb i), ∃ a : F, a ∈ M.V i ∧ M.red i a = y := fun i y => by
    obtain ⟨a, ha⟩ := (M.rd i).2.2.1 y
    exact ⟨a.1, a.2, by rw [GaussModel.red, dif_pos a.2]; exact ha⟩
  choose lf hlf using hlift
  have hgen : ∀ i : Fin M.n, ∃ G : Finset (M.Fb i), ∀ φ : M.Fb i →+* M.Fb i,
      (∀ c : κ, φ (algebraMap κ _ c) = algebraMap κ _ c) → (∀ y ∈ G, φ y = y) → ∀ y, φ y = y :=
    fun i => exists_finset_fixed_imp_eq_id (M.rd i).1
  choose G hG using hgen
  have hpl : ∀ w : M.SpecialFibrePlace, ∃ y g : M.Fb w.1, ∀ φ : M.Fb w.1 →+* M.Fb w.1,
      (∀ c : κ, ∃ c', φ (algebraMap κ _ c) = algebraMap κ _ c') → φ y = y → φ g = g →
        ∀ z, φ z ∈ w.2.1 ↔ z ∈ w.2.1 := fun w => exists_pair_fixed_imp_place_fixed (M.rd w.1).1 w.2
  choose yw gw hpw using hpl
  have hB := (hM3 l Ω κ F b M).1
  let X : Finset F := insert M.t ((Finset.univ.image xs) ∪ (Finset.univ.biUnion fun i => (G i).image (lf i)) ∪
    (hB.toFinset.biUnion fun w => {lf w.1 (yw w), lf w.1 (gw w)}))
  obtain ⟨k₀, hk₀, hX⟩ := exists_extension_fixing_finset hA X
  refine ⟨k₀, fun k' hk' => ?_⟩
  have hmono : ∀ σ, IsIsometryFixingField k' σ → IsIsometryFixingField k₀ σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hk' hc)⟩
  have hmonok : ∀ σ, IsIsometryFixingField k' σ → IsIsometryFixingField k σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hk' (hk₀ hc))⟩
  have hfx : ∀ σ, IsIsometryFixingField k' σ → ∀ x ∈ X, (τ σ).σ x = x := fun σ hσ => hX σ (hmono σ hσ)
  have ht : ∀ σ, IsIsometryFixingField k' σ → (τ σ).σ M.t = M.t := fun σ hσ => hfx σ hσ _ (Finset.mem_insert_self _ _)
  have he : ∀ σ (hσ : IsIsometryFixingField k' σ), PreservesIntegralConstants b M.t (τ σ).σ := fun σ hσ =>
    preservesIntegralConstants_of_kAut b M.t (τ σ) (galois_action_preserves_integral_constants b hA (hmonok σ hσ)) (ht σ hσ)
  have hVi : ∀ σ (hσ : IsIsometryFixingField k' σ) i, ∀ z, z ∈ M.V i ↔ (τ σ).σ.symm z ∈ M.V i := by
    intro σ hσ i
    obtain ⟨j0, hj0⟩ := exists_index_mem_V_iff_symm M (he σ hσ) i
    have hji : j0 = i := by
      by_contra hne
      have hxX : xs (i, j0) ∈ X := Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      have hfix := hfx σ hσ _ hxX
      have hsx : (τ σ).σ.symm (xs (i, j0)) = xs (i, j0) := by
        rw [RingEquiv.symm_apply_eq]; exact hfix.symm
      obtain ⟨h1, h2⟩ := hxs (i, j0) (fun h => hne h.symm)
      have h3 := (hj0 _).1 h1
      rw [hsx] at h3
      exact h2 h3
    subst hji; exact hj0
  have hidf : ∀ σ (hσ : IsIsometryFixingField k' σ), IsInertiaElement₄ k' σ → ∀ i y, ComponentResidueFieldEquiv M (τ σ).σ i i (hVi σ hσ i) y = y := by
    intro σ hσ hI i
    refine hG i (ComponentResidueFieldEquiv M (τ σ).σ i i (hVi σ hσ i)).toRingHom
      (componentResidueFieldEquiv_algebraMap b M hA (hmonok σ hσ) hI i (hVi σ hσ i)) (fun y hy => ?_)
    have hyX : lf i y ∈ X := Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩)))
    show ComponentResidueFieldEquiv M (τ σ).σ i i (hVi σ hσ i) y = y
    conv_lhs => rw [← (hlf i y).2]
    rw [← red_map_eq_componentResidueFieldEquiv M _ i i (hVi σ hσ i), hfx σ hσ _ hyX, (hlf i y).2]

  refine ⟨le_trans hk₀ hk', ⟨⟨⟨hA.ff.1, hA.ff.2.1, mem_range_embedding_of_mem_finite_ext b k'⟩,
    fun σ σ' hσ hσ' => hA.mul σ σ' (hmonok σ hσ) (hmonok σ' hσ'), fun σ hσ => hA.cst σ (hmonok σ hσ), hA.smooth₅⟩,
    fun σ hσ => ⟨ht σ hσ, fun i a => ?_, fun w hw a => ?_, fun hI i a => ?_⟩⟩, ?_⟩
  · have h1 := hVi σ hσ i ((τ σ).σ a)
    rwa [RingEquiv.symm_apply_apply] at h1
  · have hred := red_discTransport_mem_iff M (he σ hσ) w w.1 (hVi σ hσ w.1) a
    have hwB : w ∈ hB.toFinset := by rw [Set.Finite.mem_toFinset]; exact hw
    have hyX : lf w.1 (yw w) ∈ X := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨w, hwB, by simp⟩))
    have hgX : lf w.1 (gw w) ∈ X := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨w, hwB, by simp⟩))
    have hphfix : ∀ a0, (τ σ).σ a0 = a0 →
        ComponentResidueFieldEquiv M (τ σ).σ w.1 w.1 (hVi σ hσ w.1) (M.red w.1 a0) = M.red w.1 a0 := fun a0 h0 => by
      rw [← red_map_eq_componentResidueFieldEquiv M (τ σ).σ w.1 w.1 (hVi σ hσ w.1) a0, h0]
    have hsymm : ∀ z, ComponentResidueFieldEquiv M (τ σ).σ w.1 w.1 (hVi σ hσ w.1) z = z →
        (ComponentResidueFieldEquiv M (τ σ).σ w.1 w.1 (hVi σ hσ w.1)).symm z = z := fun z hz => by
      rw [RingEquiv.symm_apply_eq]; exact hz.symm
    have hP := hpw w (ComponentResidueFieldEquiv M (τ σ).σ w.1 w.1 (hVi σ hσ w.1)).symm.toRingHom
      (exists_componentResidueFieldEquiv_symm_algebraMap M (he σ hσ) w.1 w.1 (hVi σ hσ w.1))
      (hsymm _ (by rw [← (hlf w.1 (yw w)).2]; exact hphfix _ (hfx σ hσ _ hyX)))
      (hsymm _ (by rw [← (hlf w.1 (gw w)).2]; exact hphfix _ (hfx σ hσ _ hgX)))
    exact (hP _).symm.trans hred
  · rw [red_map_eq_componentResidueFieldEquiv M _ i i (hVi σ hσ i)]
    exact hidf σ hσ hI i _
  · intro hSr σ σ' x hσ'
    refine ⟨pic_push_sub_mem_of_point_differences (τ σ') M.SameComponentClasses (hSr σ' hσ') x, fun hI hx => ?_⟩
    have hσ := hI.1
    have htw : ∀ w : M.SpecialFibrePlace, DiscTransport M (he σ hσ) w w.1 (hVi σ hσ w.1) = w := by
      rintro ⟨i, W⟩
      show (⟨i, _⟩ : M.SpecialFibrePlace) = ⟨i, W⟩
      congr 1
      apply Subtype.ext
      ext z
      show (ComponentResidueFieldEquiv M (τ σ).σ i i (hVi σ hσ i)).symm z ∈ W.1 ↔ z ∈ W.1
      rw [(RingEquiv.symm_apply_eq _).2 (hidf σ hσ hI i z).symm]
    have hov : ∀ Q w, M.PlaceReducesTo₂ Q w → M.PlaceReducesTo₂ (HPlace.push (τ σ) Q) w := fun Q w hQ => by
      have h1 := ov_push_discTransport M (τ σ) (he σ hσ) w w.1 (hVi σ hσ w.1) Q hQ
      rwa [htw] at h1
    let f : Pic Ω F →+ Pic Ω F := Pic.push (τ σ) - AddMonoidHom.id _
    have hle : M.SameComponentClasses ≤ M.SameDiscClasses.comap f := by
      unfold GaussModel.SameComponentClasses
      rw [AddSubgroup.closure_le]
      rintro _ ⟨Q, Q', w, w', hw, hw', hQ, hQ', -, rfl⟩
      show Pic.push (τ σ) (df Q Q') - df Q Q' ∈ M.SameDiscClasses
      rw [push_df, pointDifference_sub_pointDifference]
      exact M.SameDiscClasses.sub_mem (AddSubgroup.subset_closure ⟨_, _, w, hw, hov Q w hQ, hQ, rfl⟩)
        (AddSubgroup.subset_closure ⟨_, _, w', hw', hov Q' w' hQ', hQ', rfl⟩)
    exact hle hx
end PadicSections.G.LocalCurveModels
