import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Link.A.Space
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem cen (f : Form k) : ∃ η : (Ad k)ˣ →* ℂ, (∀ z g, f.φ (blockScalarDiagonal f.n z * g) = η z * f.φ g) ∧ ∀ χ, InCuspidalClass f χ → ∀ z g, χ (blockScalarDiagonal f.n z * g) = η z * χ g := by
  have b := s_converseTheoremPreliminaries_St_base
  obtain ⟨ηf, f1, f2, f3⟩ := (b.chr k).1 f
  refine ⟨ηf, f2, fun χ hχ => ?_⟩
  obtain ⟨hc, hs, -⟩ := hχ
  obtain ⟨η, h1, h2, h3⟩ := (b.chr k).1 ⟨f.n, f.pos, χ, hc⟩
  rw [← GeneralLinearForms.Proofs₂.InnerProductTranslation.char_eq adelic_analysis_weak_approximation h1 f1 (Filter.Eventually.mono hs fun v ⟨a, a1, a2⟩ => ⟨a.prod, (h3 v a a2).2, (h3 v a a2).1, (f3 v a a1).1⟩)]
  exact h2

theorem unit_ae {M : (Ad k)ˣ} (hM : IsModulus₂ Set.univ M) : ∀ᶠ v in cofinite, ‖pv v M.val‖ = 1 := by
  have h1 : {u : Pl k | ¬ ‖pv u (M⁻¹).val‖ ≤ 1}.Finite := (s_converseTheoremPreliminaries_St_base.bas k).ae (M⁻¹).val
  refine Filter.Eventually.mono (p := fun u => ‖pv u (M⁻¹).val‖ ≤ 1) h1 fun u m2 => ?_
  have m1 : ‖pv u M.val‖ ≤ 1 := hM.2.1 u
  have m3 : ‖pv u M.val‖ * ‖pv u (M⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
  have p1 := norm_nonneg (pv u M.val)
  have p2 := norm_nonneg (pv u (M⁻¹).val)
  nlinarith

theorem fix {n : ℕ} {M : (Ad k)ˣ} (hM : IsModulus₂ Set.univ M) {w : G k n → ℂ} (h : Lev Set.univ M w) {u : Pl k} (hu : ‖pv u M.val‖ = 1) :
    ∀ x ∈ KO u n, ∀ g, w (g * finitePlaceEmbedding u x) = w g :=
  right_invariant_maximalCompact_of_level s_converseTheoremPreliminaries_St_base (S := {v | ¬ ‖pv v M.val‖ = 1}) ⟨hM.1, hM.2.1, fun _ hv => not_not.1 hv⟩ h (not_not.2 hu)

theorem sub (f : Form k) {M : (Ad k)ˣ} (hM : IsModulus₂ Set.univ M) : ∃ W : Submodule ℂ (AdelicBoundedContinuous k f.n), IsClosed (W : Set (AdelicBoundedContinuous k f.n)) ∧ ∀ w, w ∈ W ↔ V f w ∧ Lev Set.univ M w := by
  have b := s_converseTheoremPreliminaries_St_base
  by_cases e : ∃ ψ, InCuspidalClass f ψ
  · obtain ⟨ψ, hψ⟩ := e
    obtain ⟨η, -, hη⟩ := cen f
    choose β _ hβ using fun u => archimedean_converse_aux_one k u f
    have ae : ∀ᶠ u in cofinite, Sat u f.φ (β u) ∧ ‖pv u M.val‖ = 1 := by
      refine Filter.Eventually.and (Filter.Eventually.mono hψ.2.1 fun u ⟨a, a1, a2⟩ => ?_) (unit_ae hM)
      rwa [← satake_parameters_unique k u f.n ψ a (β u) hψ.1.ne a2 (hβ u ψ hψ a2.2.1)]
    obtain ⟨⟨W, hc, hW⟩, -⟩ := smooth_vectors_aux_two k f.n η {u | ¬ (Sat u f.φ (β u) ∧ ‖pv u M.val‖ = 1)} Set.univ β M fun v hv => (not_not.1 hv).1.1
    refine ⟨W, hc, fun w => ⟨fun h => ⟨or_iff_not_imp_left.2 fun h0 => ?_, ((hW w).1 h).2⟩, fun h => ?_⟩⟩
    · obtain ⟨h1, h2⟩ := (hW w).1 h
      exact ⟨(b.cusp k f.n w).2 w.continuous h1.1 (fun z => ⟨_, h1.2.1 z⟩) ⟨_, w.norm_coe_le_norm⟩ h0,
        ae.mono fun v hv => ⟨β v, hv.1, h1.2.2 v (not_not.2 hv)⟩, M, hM, h2⟩
    · obtain ⟨h | h, hl⟩ := h
      · rw [show w = 0 from DFunLike.coe_injective h]; exact W.zero_mem
      · exact (hW w).2 ⟨⟨(b.cusp k f.n w).1 h.1, hη w h, fun u hu => hβ u w h (fix hM hl (not_not.1 hu).2)⟩, hl⟩
  · refine ⟨⊥, by simp, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [show w = 0 from h]; exact ⟨.inl rfl, fun _ _ _ => rfl⟩
    · exact DFunLike.coe_injective (h.1.resolve_right fun h' => e ⟨_, h'⟩)

theorem toB {f : Form k} {w : G k f.n → ℂ} (h : V f w) : ∃ (w' : AdelicBoundedContinuous k f.n) (M : (Ad k)ˣ), ⇑w' = w ∧ IsModulus₂ Set.univ M ∧ Lev Set.univ M w := by
  rcases h with rfl | ⟨hc, -, M, h⟩
  · exact ⟨0, 1, rfl, ⟨map_one _, fun v => by simp, fun v _ => by simp⟩, fun _ _ _ => rfl⟩
  · obtain ⟨w', e⟩ := exists_boundedContinuous_of_cuspForm hc
    exact ⟨w', M, e, h⟩

theorem lev_mul {n : ℕ} {M M' : (Ad k)ˣ} (h' : IsModulus₂ Set.univ M') {w : G k n → ℂ} (h : Lev Set.univ M w) : Lev Set.univ (M * M') w := fun y g hy =>
  h y g ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (h'.2.1 v))⟩⟩

end Space
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg Space

theorem s_space : St_space := by
  intro k _ _ _ f
  have b := s_converseTheoremPreliminaries_St_base
  refine ⟨fun c w w' h h' => ?_, fun M hM => ⟨?_, fun α w K h => ?_⟩⟩
  · obtain ⟨w, M, rfl, m1, m2⟩ := toB h
    obtain ⟨w', M', rfl, m3, m4⟩ := toB h'
    obtain ⟨W, -, hW⟩ := sub f (M := M * M') ⟨by rw [Units.val_mul, map_mul, m1.1, m3.1, one_mul], fun v => by
      rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (m1.2.1 v) (norm_nonneg _) (m3.2.1 v), fun v hv => absurd trivial hv⟩
    exact ((hW _).1 (W.add_mem (W.smul_mem c ((hW w).2 ⟨h, lev_mul m3 m2⟩)) ((hW w').2 ⟨h', mul_comm M' M ▸ lev_mul m1 m4⟩))).1
  · obtain ⟨W, hc, hW⟩ := sub f hM
    rwa [show (W : Set (AdelicBoundedContinuous k f.n)) = {w : AdelicBoundedContinuous k f.n | V f w ∧ Lev Set.univ M w} from Set.ext hW] at hc
  · obtain ⟨w, -, rfl, -⟩ := toB h
    obtain ⟨c1, c2, c3, -, -, c4⟩ := s_KernelsHeckeCharacters_St_cv1 k f.n M α w K w.continuous
    refine ⟨or_iff_not_imp_left.2 fun h0 => ?_, c2⟩
    obtain ⟨hc, hs, -⟩ := h.resolve_left fun e => h0 (by funext g; simp [ConverseTheoremPreliminaries.cv, e])
    refine ⟨(b.cusp k f.n _).2 c1 (c3 ((b.cusp k f.n _).1 hc)) (fun z => (hc.cen z).imp fun c hz g => ?_) ⟨_, (T K w).norm_coe_le_norm⟩ h0,
      (Filter.Eventually.and hs (unit_ae hM)).mono fun v ⟨⟨a, a1, a2⟩, hv⟩ => ⟨a, a1, a2.1, fix hM c2 hv, fun ϖ hϖ i hi g => ?_⟩, M, hM, c2⟩
    · exact cong' _ _ _ fun x _ => by rw [mul_assoc, hz]
    · exact (congrFun (c4 v ϖ hϖ i hi a2.2.1) g).symm.trans (cong' _ _ _ fun x _ => a2.2.2 ϖ hϖ i hi _)

end GeneralLinearForms.Link.A
