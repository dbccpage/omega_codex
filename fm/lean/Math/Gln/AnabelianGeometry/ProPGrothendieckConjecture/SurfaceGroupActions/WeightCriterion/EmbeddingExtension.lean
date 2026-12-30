import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

section
variable {p : ℕ} [Fact p.Prime]
theorem exists_galois_eq_of_norm_eq (ι : Qb p →+* ℂ_[p]) (h : ∀ a, ‖ι a‖ = ‖a‖) : ∃ σ : padicAbsGaloisGroup p, ∀ a, ι a = (σ a : Qb p) := by
  have c : Continuous (ι.comp (algebraMap ℚ_[p] (Qb p))) := (AddMonoidHomClass.isometry_of_norm _ fun a => by simp [h]).continuous
  have c' : Continuous (algebraMap ℚ_[p] ℂ_[p]) := (AddMonoidHomClass.isometry_of_norm _ padicComplex_norm_algebraMap).continuous
  have e := (Padic.denseRange_ratCast p).equalizer c c' (funext fun q => by simp)
  let f : Qb p →ₐ[ℚ_[p]] ℂ_[p] := { ι with commutes' := congrFun e }
  exact ⟨f.restrictNormal' (Qb p), fun a => (f.restrictNormal_commutes (Qb p) a).symm⟩
variable {Y : ClosedProPSurfaceGroup p} (Z : Ac Y)
theorem exists_openSubgroup_kappa_mapsTo (O : OpenSubgroup Y.Q) : ∃ U : OpenSubgroup Z.E, ∀ e ∈ U, ∀ u ∈ O, Z.κ e u ∈ O := by
  have c : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := by
    rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
    simp only [Function.comp_def, fun e q => (Z.inn e q).1]
    have := Z.con.1
    fun_prop
  have := O.isClosed.isCompact.eventually_forall_of_forall_eventually (x₀ := (1 : Z.E)) (P := fun e u => Z.κ e u ∈ O)
    fun u hu => (O.isOpen.preimage c).mem_nhds (by simpa using hu)
  obtain ⟨T, h1, h2, h3⟩ := mem_nhds_iff.1 this
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h2 h3
  exact ⟨U.toOpenSubgroup, fun e he => h1 (hU he)⟩
omit Z in
theorem exists_zc_one_extend (O : OpenSubgroup Y.Q) (ψ : O → ℂ_[p]) (c : Continuous ψ) (a : ∀ u v, ψ (u * v) = ψ u + ψ v) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ ∀ u : O, l u = ψ u := by
  have e : ∀ u : O, Function.extend Subtype.val ψ 0 u.1 = ψ u := Subtype.val_injective.extend_apply _ _
  refine ⟨Function.extend Subtype.val ψ 0, ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 (c.congr fun u => (e u).symm), rfl, fun u hu v hv => ⟨by simp, ?_⟩⟩, e⟩
  simpa [← e] using a ⟨u, hu⟩ ⟨v, hv⟩
end

theorem lb_N2 : N2 := by
  intro p _ Y Z W K _ _ _ _ _ F D π cv pc ps pe hP hF hn V
  have ch := fun e => (cyclotomicCharacter_eq_padicCyclotomicChar_res W.X (W.π e) (π e).toRingEquiv (pe e)).trans (congrArg padicCyclotomicChar (pr_eq_res_pi W e).symm)
  have cy : ∀ e a, (constantsRingEquiv W.X K (Z.pr e a) : W.X.Ω) = π e (constantsRingEquiv W.X K a) := fun e a => by rw [constantsRingEquiv_coe, constantsRingEquiv_coe, pr_eq_res_pi W, c_res_eq_apply_c, pe]
  have de : ∀ e, e ∈ W.De V ↔ ∀ y, π e y ∈ V ↔ y ∈ V := fun e => by simp only [mem_de_iff_forall_mem_iff, pe]
  let A := MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p]
  have A1 : ∀ s (a : Qb p), A s a = (s a : Qb p) := padicAbsGalois_smul_coe
  have A2 : ∀ s a, A s (algebraMap ℚ_[p] _ a) = algebraMap ℚ_[p] _ a := padicAbsGalois_smul_algebraMap
  have A3 : ∀ s, Continuous (A s) := galoisExtendCompletion_continuous
  have A4 : ∀ s t x, A s (A t x) = A (s * t) x := fun s t x => by rw [map_mul]; rfl
  have A5 : ∀ s x, s • x = A s x := fun _ _ => rfl
  constructor
  · rintro ⟨ι, hι, H⟩ O l hl
    obtain ⟨s, hs⟩ := exists_galois_eq_of_norm_eq (ι.comp (constantsRingEquiv W.X K).toRingHom) fun a => (hι _).trans (hn _ a rfl)
    replace hs : ∀ a, ι (constantsRingEquiv W.X K a) = (s a : Qb p) := hs
    obtain ⟨U, hU⟩ := exists_openSubgroup_kappa_mapsTo Z O
    have := H O (MonoidHom.mk' (fun u => .ofAdd (A s (l u))) fun u v => by
      rw [← ofAdd_add, ← map_add]; congr 2; simpa using (hl.2.2.2 u u.2 v v.2).2)
      (continuous_ofAdd.comp ((A3 s).comp (continuousOn_iff_continuous_domRestrict.1 hl.2.1)))
    obtain ⟨m, hm, e⟩ : ∃ m ∈ Z.WeightHomSpan₂ (W.De V) O 0 ⊔ Z.WeightHomSpan₂ (W.De V) O 1, ∀ u : O, A s (m u) = A s (l u) := by
      refine Submodule.span_induction (p := fun ψ _ => ∃ m ∈ Z.WeightHomSpan₂ (W.De V) O 0 ⊔ Z.WeightHomSpan₂ (W.De V) O 1, ∀ u : O, A s (m u) = ψ u) ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ this
      · rintro ψ ⟨c, a, w, T, hw, k⟩
        obtain ⟨m, hm, e⟩ := exists_zc_one_extend O (fun u => A s⁻¹ (ψ u)) ((A3 _).comp c) fun u v => by rw [a, map_add]
        have : m ∈ Z.WeightHomSpan₂ (W.De V) O w := by
          refine Submodule.subset_span ⟨hm, U ⊓ T, fun x hx hT u hu => ⟨hU x hT.1 u hu, ?_⟩⟩
          have := k x hT.2 ((de x).1 hx) (A (s * Z.pr x * s⁻¹)) (Isometry.of_dist_eq (dist_padicAbsGalois_smul _))
            (fun a b h => by
              obtain ⟨a, rfl⟩ := (constantsRingEquiv W.X K).surjective a
              obtain rfl : b = _ := Subtype.ext (h.trans (cy x a).symm)
              rw [hs, hs, A1]; simp) ⟨u, hu⟩ ⟨_, hU x hT.1 u hu⟩ (Z.inn x u).1
          rw [e ⟨_, hU x hT.1 u hu⟩, e ⟨u, hu⟩, this, ch, map_mul, map_pow, A2, A5, A4, A4]
          simp only [mul_assoc, inv_mul_cancel_left]; rfl
        refine ⟨m, ?_, fun u => by rw [e, A4]; simp⟩
        interval_cases w
        exacts [Submodule.mem_sup_left this, Submodule.mem_sup_right this]
      · rintro _ _ - - ⟨m, hm, e⟩ ⟨n, hn, f⟩
        exact ⟨m + n, add_mem hm hn, fun u => by simp [e, f]⟩
      · rintro a _ - ⟨m, hm, e⟩
        exact ⟨A s⁻¹ a • m, Submodule.smul_mem _ _ hm, fun u => by rw [Pi.smul_apply, smul_eq_mul, map_mul, A4, e]; simp⟩
    have z : ∀ u ∈ O, (l - m) u = 0 := fun u hu => sub_eq_zero.2 ((A s).injective (e ⟨u, hu⟩)).symm
    rw [← sub_add_cancel l m]
    refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨⟨continuousOn_const, continuousOn_const.congr z, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
      U, fun x _ hx u hu => ⟨hU x hx u hu, ?_⟩⟩)) hm
    · rw [z a ha, z b hb, z _ (mul_mem ha hb)]; simp
    · rw [z u hu, z _ (hU x hx u hu), A5]; simp
  · intro H
    refine ⟨(algebraMap (Qb p) ℂ_[p]).comp (constantsRingEquiv W.X K).symm.toRingHom, fun c => (PadicComplex.norm_extends _ _).trans (hn c _ (constantsRingEquiv_symm W.X K c).symm).symm, fun O φ c => ?_⟩
    obtain ⟨l, hl, e⟩ := exists_zc_one_extend O (fun u => (φ u).toAdd) (continuous_toAdd.comp c) fun u v => by simp
    rw [← funext e]
    refine (Submodule.mem_comap (f := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : O → Y.Q)) (x := l)).1 ?_
    refine SetLike.le_def.1 ?_ (H O l hl)
    suffices h : ∀ w ≤ 1, Z.WeightHomSpan₂ (W.De V) O w ≤ _ from sup_le (h 0 zero_le_one) (h 1 le_rfl)
    refine fun w hw => Submodule.span_le.2 fun m ⟨hm, U, hU⟩ => Submodule.subset_span ⟨continuousOn_iff_continuous_domRestrict.1 hm.2.1,
      fun u v => by simpa using (hm.2.2.2 u u.2 v v.2).2, w, U, hw, fun x hx k σ hσ hh u v huv => ?_⟩
    have : ⇑σ = (Z.pr x • ·) := UniformSpace.Completion.ext hσ.continuous (galoisExtendCompletion_continuous _) fun a => by
      have := hh _ _ (cy x a)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] at this
      exact this.symm.trans (padicAbsGalois_smul_coe _ a).symm
    have e : v = Z.κ x u := Z.con.2.1 (huv.trans (Z.inn x u).1.symm)
    rw [this, ch]
    exact (congrArg m e).trans (hU x ((de x).2 k) hx u u.2).2
end ProPGrothendieck.SurfaceActionWeightCriterion
