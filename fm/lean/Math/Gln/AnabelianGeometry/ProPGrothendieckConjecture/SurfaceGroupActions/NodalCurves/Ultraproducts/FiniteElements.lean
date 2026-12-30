import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.UltralimitField

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SeriesGrowthTranscendence Topology
section
variable {I C D : Type} [NormedField C] [NormedField D] {𝒰 : Ultrafilter I}
theorem li_comp_of_isometry_denseRange {C₀ : Type} [NormedField C₀] (j : C₀ →+* C) {l : (I → C) → D} {ν : I → ℕ} (hj : Isometry j) (hd : DenseRange j) (H : IsStandardPartMap 𝒰 l)
    (hν : Tendsto ν 𝒰 atTop) : IsStandardPartMap 𝒰 fun a : I → C₀ => l (j ∘ a) := by
  have hn : ∀ x, ‖j x‖ = ‖x‖ := hj.norm_map_of_map_zero (map_zero j)
  have hf : ∀ a : I → C₀, Fn 𝒰 (j ∘ a) ↔ Fn 𝒰 a := fun a => by simp only [Fn, Function.comp, hn]
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_, fun a ha => ?_, fun x => ?_⟩
  · rw [← H.add _ _ ((hf a).2 ha) ((hf b).2 hb)]; congr 1; funext i; simp
  · rw [← H.mul _ _ ((hf a).2 ha) ((hf b).2 hb)]; congr 1; funext i; simp
  · simpa only [Function.comp, hn] using H.nrm _ ((hf a).2 ha)
  · obtain ⟨a, ha, rfl⟩ := H.sur x
    have : ∀ i, ∃ b, dist (a i) (j b) < 1 / ((ν i : ℝ) + 1) := fun i => hd.exists_dist_lt (a i) Nat.one_div_pos_of_nat
    choose b hb using this
    have h0 : Tendsto (fun i => ‖(a - j ∘ b) i‖) 𝒰 (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun i => (dist_eq_norm _ _).symm.le.trans (hb i).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hν)
    have h1 : Fn 𝒰 (a - j ∘ b) := ⟨1, h0.eventually (eventually_le_nhds one_pos)⟩
    have h2 : Fn 𝒰 (j ∘ b) := by
      have : a - (a - j ∘ b) ∈ fnR C 𝒰 := sub_mem ha h1
      rwa [sub_sub_cancel] at this
    have h3 : l (a - j ∘ b) = 0 := norm_eq_zero.1 (tendsto_nhds_unique (H.nrm _ h1) h0)
    have h4 := H.add _ _ h1 h2
    rw [sub_add_cancel, h3, zero_add] at h4
    exact ⟨b, (hf b).1 h2, h4.symm⟩
theorem fn_congr_eventuallyEq {a b : I → C} (h : a =ᶠ[𝒰] b) (ha : Fn 𝒰 a) : Fn 𝒰 b := by
  obtain ⟨M, hM⟩ := ha
  exact ⟨M, (hM.and h).mono fun i hi => hi.2 ▸ hi.1⟩
def UltrapowerFiniteElements (C : Type) [NormedField C] (𝒰 : Ultrafilter I) : ValuationSubring (Germ (𝒰 : Filter I) C) where
  toSubring := (fnR C 𝒰).map (Germ.coeRingHom _)
  mem_or_inv_mem' x := by
    induction x using Germ.inductionOn with
    | h a =>
      rcases 𝒰.em fun i => ‖a i‖ ≤ 1 with h | h
      · exact .inl ⟨a, ⟨1, h⟩, rfl⟩
      · exact .inr ⟨a⁻¹, ⟨1, h.mono fun i hi => by rw [Pi.inv_apply, norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 hi).le⟩, rfl⟩
theorem germ_coe_mem_iff_fn (a : I → C) : (a : Germ (𝒰 : Filter I) C) ∈ UltrapowerFiniteElements C 𝒰 ↔ Fn 𝒰 a :=
  ⟨fun ⟨_, hb, e⟩ => fn_congr_eventuallyEq (Germ.coe_eq.1 e) hb, fun h => ⟨a, h, rfl⟩⟩
theorem germ_coeRingHom_surjective : Function.Surjective (Germ.coeRingHom (𝒰 : Filter I) : (I → C) →+* _) := fun x => by
  induction x using Germ.inductionOn with
  | h a => exact ⟨a, rfl⟩
theorem germ_isAlgClosed [IsAlgClosed C] : IsAlgClosed (Germ (𝒰 : Filter I) C) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨P, rfl, hd, hP⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ germ_coeRingHom_surjective p)) hp
  have hpos : 0 < P.natDegree := hd ▸ hi.natDegree_pos
  have hr : ∀ i, ∃ x, (P.map (Pi.evalRingHom (fun _ => C) i)).IsRoot x := fun i =>
    IsAlgClosed.exists_root _ (Polynomial.natDegree_pos_iff_degree_pos.1 (by rwa [hP.natDegree_map])).ne'
  choose x hx using hr
  have hy : P.eval x = 0 := by
    funext i
    have h1 : (P.map (Pi.evalRingHom (fun _ => C) i)).eval (Pi.evalRingHom (fun _ => C) i x) = 0 := hx i
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at h1
    exact h1
  exact ⟨Germ.coeRingHom _ x, by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]⟩
theorem li_apply_germ_representative {l : (I → C) → D} (H : IsStandardPartMap 𝒰 l) {a : I → C} (ha : Fn 𝒰 a) : l (germ_coeRingHom_surjective (𝒰 := 𝒰) (a : Germ _ C)).choose = l a :=
  (H.congr ha (Germ.coe_eq.1 (germ_coeRingHom_surjective (𝒰 := 𝒰) (a : Germ _ C)).choose_spec.symm)).symm
theorem rs_germ_of_li {l : (I → C) → D} (H : IsStandardPartMap 𝒰 l) : IsResidueMap₂ (UltrapowerFiniteElements C 𝒰) fun x => l (germ_coeRingHom_surjective x).choose := by
  refine ⟨?_, ?_, ?_, fun y => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (li_apply_germ_representative H (add_mem ha hb : a + b ∈ fnR C 𝒰)).trans ((H.add _ _ ha hb).trans (congrArg₂ _ (li_apply_germ_representative H ha).symm (li_apply_germ_representative H hb).symm))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (li_apply_germ_representative H (mul_mem ha hb : a * b ∈ fnR C 𝒰)).trans ((H.mul _ _ ha hb).trans (congrArg₂ _ (li_apply_germ_representative H ha).symm (li_apply_germ_representative H hb).symm))
  · rintro _ ⟨a, ha, rfl⟩
    change l (germ_coeRingHom_surjective (𝒰 := 𝒰) (a : Germ _ C)).choose = 0 ↔ (UltrapowerFiniteElements C 𝒰).valuation (a : Germ _ C) < 1
    rw [li_apply_germ_representative H ha, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← Germ.coe_inv, germ_coe_mem_iff_fn, ← Germ.coe_zero, Germ.coe_eq]
    constructor
    · intro h0
      rcases 𝒰.em fun i => a i = 0 with h | h
      · exact .inl h
      · refine .inr fun hi => ?_
        have e := H.mul _ _ ha hi
        rw [h0, zero_mul, ← H.congr (b := a * a⁻¹) (fn_const 𝒰 1) (h.mono fun i hi => (mul_inv_cancel₀ hi).symm)] at e
        exact one_ne_zero (H.one.symm.trans e)
    · rintro (h | h)
      · exact (H.congr ha h).trans H.zero
      · by_contra h0
        have h1 := (H.nrm a ha).inv₀ (norm_ne_zero_iff.2 h0)
        exact h ⟨_, (h1.eventually (eventually_le_nhds (lt_add_one _))).mono fun i hi => by rwa [Pi.inv_apply, norm_inv]⟩
  · obtain ⟨a, ha, rfl⟩ := H.sur y
    exact ⟨a, (germ_coe_mem_iff_fn a).2 ha, li_apply_germ_representative H ha⟩
end
theorem uk_holds₂ : FiniteElementsStatement := by
  intro I C₀ C D _ _ _ _ _ _ j 𝒰 l ν hj hd H hν
  have H' := li_comp_of_isometry_denseRange j hj hd H hν
  refine ⟨isAlgClosed_of_li H', Germ (𝒰 : Filter I) C₀, inferInstance, ?_, germ_isAlgClosed, Germ.coeRingHom _, UltrapowerFiniteElements C₀ 𝒰, _, ⟨germ_coeRingHom_surjective, fun a => Germ.coe_eq⟩, rs_germ_of_li H',
    fun a => ⟨germ_coe_mem_iff_fn a, fun ha => li_apply_germ_representative H' ha⟩⟩
  exact charZero_of_injective_ringHom ((Germ.coeRingHom (𝒰 : Filter I)).comp (Pi.constRingHom I C₀)).injective
end ProPGrothendieck.NodalCurveReduction
