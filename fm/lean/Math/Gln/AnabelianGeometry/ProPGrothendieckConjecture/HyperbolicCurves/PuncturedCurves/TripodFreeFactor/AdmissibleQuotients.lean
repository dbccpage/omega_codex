import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.FiniteNormalLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.TwoDiscs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.NodalCurveReduction ProPGrothendieck.CurveFamilyReduction ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Classical
theorem admissible_quotient_induction (T : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], ValuationSubring K → Ω → K → Subgroup (Ω ≃ₐ[K] Ω) → Prop)
    (h : ∀ (K Ω k : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [Field k] [CharZero k] [IsAlgClosed k] (O : ValuationSubring K) (π : K → k) (ρ : K) (B : Finset K)
      (U : Subgroup (Ω ≃ₐ[K] Ω)) (M : CoordinatisedFunctionField K) (i : M.F →ₐ[K] Ω) (_ : Fa O π M (twoDiscsAboutZero ρ).c (twoDiscsAboutZero ρ).ρ), NodalCurveReduction.IsResidueMap₂ O π → IsTreeOfFinset O π (twoDiscsAboutZero ρ) B → M.IsEtaleOutside B → finiteNormalLevel (i M.x) U M i → T K Ω O (i M.x) ρ U) : djK T := by
  intro K Ω _ _ _ _ _ _ O x ρ B U n t a h0 h1 hz hB _ hA hU
  obtain ⟨k, _, π, hπ⟩ : ∃ (k : Type) (_ : Field k) (π : K → k), NodalCurveReduction.IsResidueMap₂ O π := ⟨_, _, _, isResidueMap_residue O⟩
  have := isAlgClosed_of_isResidueMap hπ
  have := charZero_of_isResidueMap hπ fun m => by
    rcases eq_or_ne m 0 with rfl | o
    · simp
    · rw [← O.valuation_le_one_iff, map_inv₀, n m o, inv_one]
  obtain ⟨M, i, L, et⟩ := exists_finiteNormalLevel_et (insert ρ B) U t hA fun P p c l => hU P p c fun b hb => l b (Finset.mem_insert.2 hb.symm)
  have tk := tk_twoDiscsAboutZero_insert hπ h0 h1 hz hB
  obtain ⟨Φ⟩ := gaussFamilyFirstStatement_holds K k O π hπ M Bool (twoDiscsAboutZero ρ).c (twoDiscsAboutZero ρ).ρ fun j => (tk.ne j).1
  obtain rfl := L.hx
  exact h K Ω k O π ρ _ U M i Φ hπ tk et L
theorem tripodPlaces_a : DJa := admissible_quotient_induction _ fun K Ω k _ _ _ _ _ _ _ _ O π ρ B U M i Φ hπ tk et L t Y R W hY g lt y => by
  obtain ⟨j, e, hY⟩ : ∃ j, t = (i M.x - algebraMap K Ω 0) / algebraMap K Ω (cond j 1 ρ) ∧ ∀ W', Y W' ↔ W'.comap (algebraMap K Ω) = O ∧ cond j (¬ W'.valuation t < 1) (t ∈ W') :=
    hY.elim (fun h => ⟨true, by simp [h.1], h.1 ▸ h.2⟩) fun h => ⟨false, by simp [h.1], h.2⟩
  obtain ⟨δ, hj, ab⟩ := exists_ab_of_gj_of_lt Φ i hπ L.int (j := j) (e ▸ g :) lt ((hY W).1 y).1
  have A : ∀ R W ε, Φ.i ε.1 = j → CurveFamilyReduction.LiesOverDirection Φ i R W ε → (Y W ↔ ¬ IsAnnulusDirection π (twoDiscsAboutZero ρ) (Φ.dw ε)) := fun R W ε h a => by
    obtain ⟨p, q⟩ := valuation_lt_one_iff_xp_and_mem_iff_xp a (t := t) (h ▸ e)
    rw [hY, Fa.dw, an_rd_twoDiscsAboutZero_iff hπ, and_iff_right (comap_eq_of_ab a), h, p, q]
    cases j <;> simp
  have na := (A _ _ _ hj ab).1 y
  have C : ∀ P : M.FunctionFieldPlace, In O π (twoDiscsAboutZero ρ) (Φ.dw δ) (CoordinatisedFunctionField.xp P) → ∃ V W', W' ≤ V ∧ Y W' ∧ ∀ f, (i f ∈ V ↔ f ∈ P.1) ∧ (i f ∈ W' ↔ f ∈ P.1 ∧ CoordinatisedFunctionField.ev P f ∈ O) := fun P hP => by
    obtain ⟨V, W', le, a⟩ := exists_valuationSubring_pair_extending (i : M.F →+* Ω) (isResidueMap_place_ev P) O
    refine ⟨V, W', le, (hY _).2 ⟨SetLike.ext fun c => ?_, ?_⟩, a⟩
    · rw [ValuationSubring.mem_comap, ← i.commutes]
      exact (a _).2.trans (by rw [place_ev_const]; exact and_iff_right (P.2.1 c))
    rw [Fa.dw, an_rd_twoDiscsAboutZero_iff hπ, hj] at na
    rw [Fa.dw, hj] at hP
    cases j
    · obtain ⟨ξ, s⟩ := Option.ne_none_iff_exists'.1 fun s => na (.inr ⟨rfl, s⟩)
      rw [s] at hP
      obtain ⟨c, u, m, -⟩ := cl_eq_some_iff.1 hP.1
      obtain ⟨xm, rfl⟩ := (xp_eq_some_iff_mem_and_ev_eq P c).1 u
      have r0 : CoordinatisedFunctionField.ev P (M.κ ρ) ≠ 0 := by rw [place_ev_const]; exact (tk.ne false).1
      have := (a (M.x / M.κ ρ)).2.2 ⟨by rw [div_eq_mul_inv]; exact mul_mem xm (inv_mem_place_of_ev_ne_zero P r0), by rwa [place_ev_div P xm r0, place_ev_const]⟩
      rw [RingHom.coe_coe, map_div₀, i.commutes] at this
      simpa [e] using this
    · intro l
      replace l : W'.valuation (i M.x) < 1 := by simpa [e] using l
      obtain ⟨xm, m⟩ := (a _).2.1 ((W'.valuation_le_one_iff _).1 l.le)
      have z := (hπ.ker _ m).2 ((valuation_map_lt_one_iff_residue (i : M.F →+* Ω) (isResidueMap_place_ev P) (fun f => (a f).2) xm).1 l)
      rw [(xp_eq_some_iff_mem_and_ev_eq P _).2 ⟨xm, rfl⟩] at hP
      rcases s : CoordinatisedFunctionField.xp δ.2 with _ | ξ <;> rw [s] at hP
      · rw [show rd π (twoDiscsAboutZero ρ) true none = none by simp [rd]] at hP
        exact cl_some_eq_none_iff₂.1 hP (by simpa using m)
      · obtain ⟨c, u, -, v⟩ := cl_eq_some_iff.1 hP.1
        obtain rfl := Option.some.inj u
        exact na (.inl ⟨rfl, s.trans (congrArg some (v.symm.trans (by simpa using z)))⟩)
  obtain ⟨c1, -, -⟩ := characterMultisetStatement_holds K k O π hπ _ B M Φ tk et
  obtain ⟨x0, ce⟩ := ((regionValuesAndResidues_holds K k O π hπ _ B tk).2 _).2.1 na
  obtain ⟨P, rfl, sp⟩ := exists_place_specialises_of_mem_region Φ functionAndNormValues_holds characterMultisetStatement_holds hπ tk et δ ce.2.1
  obtain ⟨V, W', le, y', a⟩ := C P sp.1
  have top : V ≠ ⊤ := fun e => P.2.2 (top_unique fun f _ => (a f).1.1 (e.ge (ValuationSubring.mem_top _)))
  have cV : ∀ c, algebraMap K Ω c ∈ V := fun c => i.commutes c ▸ (a _).1.2 (P.2.1 c)
  refine ⟨V, W', top, cV, le, y', fun f fx m => ?_, fun γ gx kR kW => ?_⟩
  · obtain ⟨f, rfl⟩ := L.fix f fx
    have b : f ∈ Φ.B (Φ.dw δ) := ⟨fun Q hQ => let ⟨_, _, _, s, u⟩ := C Q hQ; ((u f).2.1 (m _ s)).1, fun ε h => by
      obtain ⟨R₁, W₁, -, u⟩ := exists_le_ab Φ i ε
      exact ((u f).2.1 (m _ ((A _ _ _ ((congrArg Prod.fst (direction_end_eq_of_not_annulus Φ tk h.symm na)).symm.trans hj) u).2 (h ▸ na)))).1⟩
    refine (valuation_map_lt_one_iff_residue (i : M.F →+* Ω) (Φ.rs _) (fun f => (ab f).2) (b.2 δ rfl)).trans (Iff.trans ?_ (valuation_map_lt_one_iff_residue (i : M.F →+* Ω) (isResidueMap_place_ev P) (fun f => (a f).2) (b.1 P sp.1)).symm)
    rw [← place_ev_eq_zero_iff _ ((c1 _ f b).2 δ rfl), ← hπ.ker _ ((c1 _ f b).1 P sp.1), sp.2 f b]
    rfl
  · obtain ⟨θ, ov, th⟩ := L.res γ gx
    obtain ⟨Q, mp, -⟩ := ov.pl P
    obtain rfl := (reductionCountFormula_holds K k O π hπ _ B M Φ tk et).2.1 δ P Q ce (by simpa using ov.xp mp) sp
      (sp_of_md_of_mp hπ sg_twoDiscsAboutZero_refl ov (fun f b => (c1 _ f b).1 P sp.1) (md_of_ab_of_compatible ab ab rfl th kR kW) mp sp)
    obtain ⟨u, hu, ku⟩ := L.cj V (V.comap (γ : Ω →+* Ω)) fun f => show γ _ ∈ V ↔ _ by rw [← th, (a _).1, mp, (a _).1]
    exact ⟨u, hu, inertial_of_preserves_place i L.int top cV _ ku⟩
theorem tripodPlaces_n : DJn := admissible_quotient_induction _ fun K Ω k _ _ _ _ _ _ _ _ O π ρ B U M i Φ hπ tk et L H Y R W hY UH Hx y tr => by
  have e1 : i M.x = (i M.x - algebraMap K Ω 0) / algebraMap K Ω 1 := by simp
  obtain ⟨g, le, cm, lt⟩ := (hY _ _).1 y
  obtain ⟨ε, hj, ab⟩ := exists_ab_of_gj_of_lt Φ i hπ L.int (j := true) (e1 ▸ g :) (lt_of_le_of_ne le fun e => lt.ne (by subst e; simpa using g.2 0 O.zero_mem)) cm
  have cn := (reductionCountFormula_holds K k O π hπ _ B M Φ tk et).1
  have E : ∀ α β, α ≠ β → Φ.AreEdgeDirections α β → Φ.en α = (true, some 0) ∧ Φ.en β = (false, none) ∨ Φ.en β = (true, some 0) ∧ Φ.en α = (false, none) := fun α β n d => by
    have a := (an_rd_twoDiscsAboutZero_iff hπ).1 (annulus_of_partner_ne Φ reductionCountFormula_holds hπ tk et n d)
    have b := (an_rd_twoDiscsAboutZero_iff hπ).1 (annulus_of_partner_ne Φ reductionCountFormula_holds hπ tk et n.symm d.symm)
    have c := mt (cn α β · d) n
    rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ <;> simp [Fa.en, a, a', b, b'] at c ⊢
  obtain ⟨δ, ne, ed⟩ := exists_partner_ne_of_annulus Φ functionAndNormValues_holds regionValuesAndResidues_holds characterMultisetStatement_holds hπ tk et (δ := ε) ((an_rd_twoDiscsAboutZero_iff hπ).2 (.inl ⟨hj, (valuation_lt_one_iff_xp_and_mem_iff_xp ab (hj ▸ e1)).1.1 lt⟩))
  have en : Φ.en δ = (false, none) := ((E _ _ ne.symm ed).resolve_right fun h => by simp [Fa.en, hj] at h).2
  obtain ⟨R', hR⟩ := exists_valuationSubring_prolongation (i : M.F →+* Ω) (Φ.R δ.1)
  have C : ∀ (γ : Ω ≃ₐ[K] Ω) α β R₁ W₁, γ (i M.x) = i M.x → CurveFamilyReduction.LiesOverDirection Φ i R₁ W₁ α → Φ.i α.1 = true → (∀ z, γ z ∈ R ↔ z ∈ R₁) → (∀ z, γ z ∈ W ↔ z ∈ W₁) → Φ.AreEdgeDirections α β →
      Φ.en β = (false, none) → ∀ f, γ (i f) ∈ R' ↔ f ∈ Φ.R β.1 := fun γ α β R₁ W₁ gx a ia p q d b f => by
    obtain ⟨θ, ov, th⟩ := L.res γ gx
    obtain ⟨β', m, -⟩ := existsUnique_direction_md hπ sg_twoDiscsAboutZero_refl ov Φ β
    obtain rfl := cn β' δ ((Prod.ext m.1.1 (by simpa [Fa.en] using (xp_dw_ch_eq_of_md hπ sg_twoDiscsAboutZero_refl ov m).1) : Φ.en β' = Φ.en β).trans (b.trans en.symm))
      ((ed_of_md hπ sg_twoDiscsAboutZero_refl ov (md_of_ab_of_compatible a ab (hj.trans ia.symm) th p q) m d).symm.trans ed)
    rw [← th, ← m.1.2]
    exact hR _
  refine ⟨R', ?_, fun γ gx kR kW => ?_, fun S US hS h hH => ?_⟩
  · have := (gj_iff_ga_of_comap (T := twoDiscsAboutZero ρ) i _ hR).2 (Φ.ga δ.1)
    rw [show Φ.i δ.1 = false from congrArg Prod.fst en] at this
    simpa [CurveFamilyReduction.LiesOverDiscGaussPoint] using this
  · exact L.cj R' (R'.comap (γ : Ω →+* Ω)) fun f => (C γ ε δ R W gx ab hj kR kW ed en f).trans (hR f).symm
  let Z : (Ω ≃ₐ[K] Ω) → Φ.V → Prop := fun s v => ∀ f, s (i f) ∈ cond (Φ.i v) R R' ↔ f ∈ Φ.R v
  have key : ∀ v, ∀ h ∈ H, Z h v → (∃ s ∈ S, s ∈ H ∧ Z s v) → h ∈ S := fun v h hH zh ⟨s, sS, sH, zs⟩ => by
    obtain ⟨u, hu, ku⟩ := L.cj ((cond (Φ.i v) R R').comap (s : Ω →+* Ω)) ((cond (Φ.i v) R R').comap (h : Ω →+* Ω)) fun f => (zh f).trans (zs f).symm
    have kp : SurfaceActionWeightCriterion.PreservesValuationSubring₃ ⇑(h * u * s⁻¹) (cond (Φ.i v) R R') := fun z => (ku _).trans (iff_of_eq (congrArg (· ∈ cond (Φ.i v) R R') (s.apply_symm_apply z)))
    have := hS _ (mul_mem (mul_mem hH (UH hu)) (inv_mem sH)) (by
      generalize Φ.i v = j at kp
      cases j
      exacts [.inr kp, .inl kp])
    exact (mul_mem_cancel_right (US hu)).1 ((mul_mem_cancel_right (inv_mem sS)).1 this)
  have D : ∀ α β, Φ.AreEdgeDirections α β → Φ.en α = (true, some 0) → Φ.en β = (false, none) → ∃ h ∈ H, Z h α.1 ∧ Z h β.1 := fun α β d a b => by
    have ia : Φ.i α.1 = true := congrArg Prod.fst a
    obtain ⟨R₁, W₁, l, u⟩ := exists_le_ab Φ i α
    have g₁ := (gj_iff_ga_of_comap (T := twoDiscsAboutZero ρ) i _ fun f => (u f).1).2 (Φ.ga α.1)
    rw [ia] at g₁
    obtain ⟨h, hH, m⟩ := tr R₁ W₁ ((hY _ _).2 ⟨e1 ▸ g₁, l, comap_eq_of_ab u, (valuation_lt_one_iff_xp_and_mem_iff_xp u (ia ▸ e1)).1.2 (congrArg Prod.snd a)⟩)
    have p := ringEquiv_symm_mem_valuationSubring_iff h.toRingEquiv fun z => (m z).1
    refine ⟨h⁻¹, inv_mem hH, fun f => ?_, fun f => ?_⟩
    · rw [ia]; exact (p _).trans (u f).1
    · rw [show Φ.i β.1 = false from congrArg Prod.fst b]
      exact C h⁻¹ α β R₁ W₁ (Hx _ (inv_mem hH)) u ia p (ringEquiv_symm_mem_valuationSubring_iff h.toRingEquiv fun z => (m z).2) d b f
  obtain ⟨θ, ov, th⟩ := L.res h (Hx h hH)
  obtain ⟨v, mv, -⟩ := existsUnique_vertex_mv sg_twoDiscsAboutZero_refl ov.symm Φ ε.1
  refine key v h hH (fun f => ?_) (connectednessStatement_holds K k O π hπ _ B M Φ tk et (fun v => ∃ s ∈ S, s ∈ H ∧ Z s v) (fun α β d p => ?_) ε.1 v ⟨1, one_mem _, one_mem _, fun f => ?_⟩)
  · rw [mv.1, hj, ← th]
    exact (ab _).1.trans (mv.symm.2 f)
  · rcases eq_or_ne α β with rfl | n
    · exact p
    obtain ⟨s, sH, a, b⟩ : ∃ h ∈ H, Z h α.1 ∧ Z h β.1 := (E α β n d).elim (fun e => D α β d e.1 e.2) fun e => let ⟨s, sH, a, b⟩ := D β α d.symm e.1 e.2; ⟨s, sH, b, a⟩
    exact ⟨s, key _ s sH a p, sH, b⟩
  · rw [hj]; exact (ab f).1
end ProPGrothendieck.HyperbolicCurves
