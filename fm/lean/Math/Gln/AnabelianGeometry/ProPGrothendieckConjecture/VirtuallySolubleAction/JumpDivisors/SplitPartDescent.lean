import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.SplitPartDescentLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Matrix
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem splitPartDescent_half (pe : RisingFamiliesPersist) (sw : SplittingSymmetries) (cx : SplittingsReadOnFiniteRegularForms) (ft : FT) (p1 : P1) : ForAllGroupsAndSublayers fun p _ Q _ _ _ G U₀ U => ∀ O (h : IsOpenAbelianQuotient O U) (Y : ∀ U : Subgroup Q, Fa p U) m n S S' (ψ : Pt p U) (Ψ Ψ₀ : ContinuousCharacterPoint p O) g (x : _ → O) (θ : _ →* SurfacePowerSeriesRing p g), IsUniversalSurfaceCharacter x θ →
    jX (p := p) x → jP (p := p) x → IsPersistentOfRank G U₀ Y m → IsPersistentOfRank G U₀ (fun U => pp (Y U)) n → Tm G (Y O) → A2 G U₀ (Y U) → IsPrimeDivisorOfDisc S → IsGenericPointOf S ψ → IsPrimeDivisorOfDisc S' → IsGenericPointOf S' Ψ.1 → ψ.comp (jj h) = Ψ₀.1 → Ψ₀.1 ∈ S' →
    (∀ ζ : Pt p U, ζ.comp (jj h) = 1 → finrank ℂ_[p] (LargestSplitPart G (Y U) (ψ * ζ)) = n * U.relIndex U₀ + 1) → Ψ₀.1 ≠ 1 ∧ ∃ T, TwistedCoboundaries Ψ.1 ≤ jK x T Ψ ∧ LargestSplitPart G (Y O) Ψ.1 = jK x T Ψ ∧ up h.2.1 (LargestSplitPart G (Y U)) ψ = jK x T Ψ₀ ∧
      finrank ℂ_[p] (jK x T Ψ) = n * O.relIndex U₀ + 1 ∧ finrank ℂ_[p] (jK x T Ψ₀) = n * O.relIndex U₀ + 1 := by
  intro p _ Q _ _ _ _ _ _ g₀ a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op O h Y m n S S' ψ Ψ ⟨ψ₀, c₀⟩ g x θ uv X P pY pP tm a2 dS gψ dS' gΨ (rfl : _ = ψ₀) mS rk
  have le' := h.2.1.trans le
  obtain ⟨fU, fU2, nt, -⟩ := layer_fv_and_not_gp_and_exists_uv p Q g₀ a b G₀ h1 h2 h3 h4 h5 U op
  obtain ⟨fO, fO2, -⟩ := layer_fv_and_not_gp_and_exists_uv p Q g₀ a b G₀ h1 h2 h3 h4 h5 O h.1
  have ks := fun M => saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g₀ a b G₀ h1 h2 h3 h4 h5 O (uc p O) M h.1 fun _ _ => rfl
  have ke := fun W i V j o => (deepGroupProperties_holds p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 W h8 i V j o).2
  have sa := sa_holds p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op O h (jj h)
  replace pe := (((pe p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y).2 m pY).2 U le O h).2
  replace sw := sw p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O le' h.1
  replace cx := cx p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O le' h.1 g x θ
  replace p1 := p1 p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 O le' h.1 Y m pY tm
  have cψ := gψ.2.1
  obtain ⟨χ, g1⟩ := exists_genericPoint_fibre cψ fU fU
  replace ft := ft p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op O h Y m S _ pY a2 (.inl dS) (genericPoint_coprod_of_genericPoint_fibre fU fU gψ g1)
  obtain ⟨O₃, l₃, c₃⟩ := exists_characteristic_le_of_isProPSurfaceGroup h2 h3 O h.1
  generalize κ.range = G at *
  have := fU.1
  have := fO.1
  have := fO2.1
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ fO
  have n0 : ψ.comp (jj h) ≠ 1 := fun e => nt S ψ (mem_ch_of_comp_jj_eq_one h e) dS gψ
  obtain ⟨y, ny⟩ := DFunLike.ne_iff.1 n0
  have m2 := jM_comp_of_continuous fU2 (.inr U U) (by fun_prop : Continuous fun y : U => ((1 : U), y))
  have gχ := gp_map_of_jM m2 g1 (Set.mem_univ _) fun χ _ d => ⟨ψ.coprod χ, MonoidHom.coprod_comp_inl _ _, continuous_coprod_character cψ d, MonoidHom.coprod_comp_inr _ _⟩
  simp only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] at gχ ft
  have cχ := gχ.2.1
  have n1 := ne_zero_of_gp gχ (eval_sub_one_mem_bf (jj h y)) trivial cψ (sub_ne_zero.2 ny)
  have n1' {χ : Pt p U} (o : χ (jj h y) - 1 ≠ 0) : χ.comp (jj h) ≠ 1 := fun e => o (sub_eq_zero.2 (DFunLike.congr_fun e y))
  have n2 : ψ.comp (jj h) * χ.comp (jj h) ≠ 1 := n1' (χ := ψ * χ) (ne_zero_of_gp g1 (eval_sub_one_mem_bf (jj h y, jj h y)) (χ := ψ.coprod 1) (MonoidHom.coprod_comp_inl _ _) (continuous_coprod_character cψ continuous_const) (sub_ne_zero.2 ((mul_one _).trans_ne ny)))
  have fz (ω : Pt p O) : Module.Finite ℂ_[p] (ContinuousTwistedCocycles ω) := let ⟨_, _, _, _, x, _, _, _, d⟩ := fO; i1_fd x d ω
  obtain ⟨⟨sY, eY⟩, -⟩ := pY.1.2 O le' h.1
  obtain ⟨⟨sP, eP⟩, -⟩ := pP.1.2 O le' h.1
  obtain ⟨⟨-, O₂, d₂, c₂, eU⟩, -⟩ := pY.1.2 U le op
  obtain ⟨O₁, d₁, c₁, eO⟩ := ev_and₂ (ev_and₂ eY eP) (ev_and₂ p1 (ev_and₂ ft (ev_rr_le_upperBounds (Y := Y O) (ψ := Ψ.1) h9)))
  have cW := cr_inf₂ (cr_inf₂ c₁ c₂) c₃
  obtain ⟨⟨e1, e2⟩, e3, e4, e5⟩ := eO _ (inf_le_left.trans inf_le_left) _ (le_max_left d₁ d₂) cW
  replace eU := eU _ (inf_le_left.trans inf_le_right) _ (le_max_right d₁ d₂) cW
  obtain ⟨k1, k2, k3⟩ := ke U₀ h9 O le' h.1 _ (inf_le_right.trans l₃) cW
  obtain ⟨k4, -, k5⟩ := ke U₀ h9 U le op _ (inf_le_right.trans (l₃.trans h.2.1)) cW
  have rr {V : Subgroup Q} {Z : Fa p V} {ψ : Pt p V} {A} (o : jrS (rs (dr (HomologyTrivialStabilizer p G (O₁ ⊓ O₂ ⊓ O₃)) (max d₁ d₂)) V) Z ψ A) : A ≤ LargestSplitPart G Z ψ := le_rr_of_jrS cW (fun W l c => (ke _ cW _ le_rfl cW.1 W l c).1) o
  replace k1 := (dr_le_self (max d₁ d₂)).trans k1
  replace k4 := (dr_le_self (max d₁ d₂)).trans k4
  replace k2 := (k2 (max d₁ d₂)).1
  generalize dr (HomologyTrivialStabilizer p G (O₁ ⊓ O₂ ⊓ O₃)) (max d₁ d₂) = K at *
  clear eO eY eP ke p1 ft
  obtain ⟨r, r1, r2⟩ := k3 K k1
  obtain ⟨i1, i2, i3⟩ := rs_id_comp_mem_and_st r1 r2
  obtain ⟨-, -, i4⟩ := (k5 K k4).elim fun _ k => rs_id_comp_mem_and_st k.1 k.2
  have ix (k : ℕ) : k * U.relIndex U₀ * O.relIndex U = k * O.relIndex U₀ := by rw [mul_assoc, mul_comm _ (O.relIndex U), Subgroup.relIndex_mul_relIndex _ _ _ h.2.1 le]
  have rY : finrank ℂ_[p] (Y O (χ.comp (jj h))) = m * O.relIndex U₀ + 1 := by
    rw [← gχ.2.2 _ pe, sup_of_le_right (a := TwistedCoboundaries (χ.comp (jj h))) ((Submodule.span_singleton_le_iff_mem _ _).2 (map_restriction_le_inducedFamily h ⟨_, (eU χ cχ).1 (sub_one_mem_coboundaries₂ χ), rfl⟩)), ← ix]
    refine (finrank_induced_eq_mul_relIndex_add_one h cχ (n1' n1)).2 _ _ fun ζ e => ?_
    obtain ⟨t1, t2, -, t3⟩ := mul_finiteOrderCharacter_translation_inverse fU (mem_ch_of_comp_jj_eq_one h e)
    exact ⟨(eU _ (t1.2 χ cχ)).1, (eU _ (t1.2 χ cχ)).2.1, (gp_map_of_jM t1 gχ (Set.mem_univ _) fun ω _ d => ⟨_, trivial, t2.2 ω d, t3 ω⟩).2.2 _ (pY.2 U le op)⟩
  have cχ₀ : Continuous (χ.comp (jj h)) := cχ.comp (continuous_jj₃ h)
  replace cx := cx K (Y O) _ _ _ uv k1 sY e1 (fun _ => ⟨rfl, rfl⟩) (continuous_coprod_character c₀ cχ₀)
  simp only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] at cx
  obtain ⟨_, σ, φ, f1, f2, f3, f4⟩ := cx n0 (n1' n1) n2 (by rw [MonoidHom.coprod_comp_inr, rY]; exact pY.2 O le' h.1) (e4 _ _ rfl rfl)
  obtain ⟨φ, I, f2, C⟩ := exists_ne_zero_and_jC fO fO2 sY (fun ω c => ⟨e1 ω c, (i3 ω c).2⟩) (by rwa [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]) f1 f2 f3 fun ψ χ c d => by
    simpa only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] using (f4 _ (continuous_coprod_character c d)).2
  obtain ⟨ω₁, ω₂, g2, g3⟩ := regularPairing_of_jP fO fO2 P c₀ n0 (sw _ (by rintro _ ⟨k, i, j⟩; exact ⟨k, k1 i, j⟩)) (fun ω c => ⟨e1 ω c, e2 ω c, i3 ω c⟩)
    (holdsOffThinSubset_mono ((ks _ fun ω c => (e1 ω c).1).2.2.2 _ sY sY).2.1 fun _ _ _ o => o.2.2) e3
  obtain ⟨T, hT⟩ := commonKernel_ker fO fO2 (splitPartDescent_f fO) X C i1 i2 (fun ω c => (i3 ω c).1) sP e2 g2 (ne_zero_of_gp g2 C.1 trivial (continuous_coprod_character c₀ cχ₀) f2) g3
  clear cx f4 g2 g3 e3 e4 sw
  have sp (φ) (m : φ ∈ BoundedCharacterFunctions p O) : φ (ψ.comp (jj h)) ≠ 0 → φ Ψ.1 ≠ 0 := ne_zero_of_gp gΨ m mS c₀
  obtain ⟨q1, -⟩ := (hT Ψ).2 (by_contra fun o => f2 (fibreFunction_eq_zero_of_finiteOrderCharacters c₀ fO fO (Submodule.subset_span ⟨φ, C.1, rfl⟩) (fun ζ z => by_contra fun u => o ⟨ζ, z.continuous, sp _ ((jM_coprod fO z).1 φ C.1) u⟩) _ cχ₀))
  obtain ⟨⟨⟨q2, -⟩, -⟩, q3⟩ := (hT ⟨_, c₀⟩).2 ⟨_, cχ₀, f2⟩
  obtain ⟨W, w1, w2, w3, w4⟩ := splitting_comp_inclusion_of_ne_zero h C c₀ (h8.trans k2) (fun u => pY.1.1 O le' h.1 (jk h u) ((conj_mem_restrictions h u).imp fun _ => .imp_left (Subgroup.map_mono le ·))) q2 q3
  have bk (ζ : Pt p U) (e : ζ.comp (jj h) = 1) : jrS (rs K U) (Y U) (ψ * ζ) (ContinuousTwistedCocycles (ψ * ζ) ⊓ W.comap (restrictionToLayer h)) := by
    have c : Continuous (ψ * ζ) := cψ.mul (mem_ch_of_comp_jj_eq_one h e).continuous
    clear w1 q2 q3 w3
    rw [← mul_comp_inclusion_eq_of_comp_eq_one h e] at w2 w4 n0 f2
    exact jrS_cocycles_inf_comap h C fU fU2 fO c gχ n1 f2 r1 (fun k => (r2 k).2.1) (fun ω c => (i3 ω c).2) (i4 _ c).1 eU pe w2 w4 fun χ A B D d => sa K (le_inf k1 k4) _ χ A B D rfl c d n0
  have u1 : jK x T ⟨_, c₀⟩ ≤ up h.2.1 (LargestSplitPart G (Y U)) ψ := (w1.trans ((finrank_induced_eq_mul_relIndex_add_one h cψ n0).1 W w3)).trans (iSup₂_mono fun ζ e => Submodule.map_mono (rr (bk ζ e)))
  have u2 := (finrank_induced_eq_mul_relIndex_add_one h cψ n0).2 _ _ fun ζ e => ⟨(bk ζ e).1.1.trans (rr (bk ζ e)), rr_le_cocycles, rk ζ e⟩
  rw [ix] at u2
  have := Module.finite_of_finrank_eq_succ u2
  obtain ⟨_, u3, -⟩ := commonKernel_semicontinuity X (Ψ₀ := ⟨_, c₀⟩) sp T
  obtain ⟨W', -, -, -, -, v1⟩ := (ks _ fun ω c => (e2 ω c).1).2.1
  obtain ⟨v1, v2⟩ := v1 _ fun _ => Iff.rfl
  obtain ⟨_, -, -, v3, v4⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain v1 (pP.2 O le' h.1))
  have u4 := gΨ.2.2 _ (v2 S' dS')
  rw [sP] at v3 u4
  have u5 := Submodule.finrank_mono (hT Ψ).1
  have u6 := Submodule.finrank_mono u1
  beta_reduce at *
  exact ⟨n0, T, q1.1.1.1, (e5 _ q1.2).antisymm (rr q1.1), (Submodule.eq_of_le_of_finrank_le u1 (by omega)).symm, by omega, by omega⟩
theorem jumpDivisorsLayerProperty_of_splittingSymmetries (k : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (cx : SplittingsReadOnFiniteRegularForms) (ft : FT) (p1 : P1) : JumpDivisorsLayerProperty := by
  intro p _ Q _ _ _ _ _ _ g₀ a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m pY ym _ M _ _ a2 _ U le op O h S' ⟨dS', ψ', ω', g', e', nj⟩ S dS mS _
  have le' := h.2.1.trans le
  obtain ⟨fU, -, -, _, xU, _, -, -, PU⟩ := layer_fv_and_not_gp_and_exists_uv p Q g₀ a b G₀ h1 h2 h3 h4 h5 U op
  obtain ⟨fO, -, -, g, x, θ, uv, X, P⟩ := layer_fv_and_not_gp_and_exists_uv p Q g₀ a b G₀ h1 h2 h3 h4 h5 O h.1
  obtain ⟨n, pP⟩ := ((k.2.2.2.1 p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y).2 m pY).1
  have H := fun S S' ψ Ψ Ψ₀ => splitPartDescent_half k.2.2.2.1 k.2.2.2.2.1 cx ft p1 p Q g₀ a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op O h Y m n S S' ψ Ψ Ψ₀ g x θ uv X P pY pP (ym O le' h.1).1 (a2 U le op).1
  generalize κ.range = G at *
  obtain ⟨ψ, gψ⟩ : ∃ ψ, IsGenericPointOf S ψ := let ⟨_, _, f3, _, x, χ, f4, f5, f6⟩ := fU; (k.1 p U _ x χ f3 f4 f5 f6).2.2.2.1 S dS
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ fU
  by_contra! o
  have r (ζ η : Pt p U) (e : ζ.comp (jj h) = 1) (i : ψ * ζ * η = 1) : LargestSplitPart G (Y U) (ψ * ζ) ⊓ pq (ψ * ζ) (LargestSplitPart G (Y U) η) = TwistedCoboundaries (ψ * ζ) ∧ finrank ℂ_[p] (LargestSplitPart G (Y U) (ψ * ζ)) = n * U.relIndex U₀ + 1 ∧
      finrank ℂ_[p] (LargestSplitPart G (Y U) η) = n * U.relIndex U₀ + 1 := by
    obtain ⟨t1, t2, t3, t4⟩ := mul_finiteOrderCharacter_translation_inverse fU (mem_ch_of_comp_jj_eq_one h e)
    obtain ⟨u, v⟩ := pd_image_and_gp_image t1 t2 t3 t4 dS
    obtain ⟨w1, w2⟩ := not_not.1 fun w => o ζ e ⟨u, _, η, v ψ gψ, i, w⟩
    obtain ⟨_, -, -, w2, w3⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain w2 (pP.2 U le op))
    exact ⟨w1, w2.1.trans w3, w2.2.trans w3⟩
  have ii {V : Subgroup Q} (ψ : Pt p V) : inverseValuedCharacter (inverseValuedCharacter ψ) = ψ := MonoidHom.ext fun y => inv_inv _
  obtain rfl := mul_eq_one_iff_eq_jI.1 e'
  have c₀ : Continuous (ψ.comp (jj h)) := gψ.2.1.comp (continuous_jj₃ h)
  obtain ⟨d1, d2⟩ := pd_image_and_gp_image (jM_jI fU) (jM_jI fU) ii ii dS
  obtain ⟨d3, d4⟩ := pd_image_and_gp_image (jM_jI fO) (jM_jI fO) ii ii dS'
  obtain ⟨n1, T, b1, b2, b3, b4, -⟩ := H S S' ψ ⟨ψ', g'.2.1⟩ ⟨_, c₀⟩ dS gψ dS' g' rfl (mS ψ gψ.1) fun ζ e => (r ζ _ e (mul_eq_one_iff_eq_jI.2 rfl)).2.1
  obtain ⟨n2, T', -, s2, s3, s4, s5⟩ := H _ _ _ ⟨_, continuous_jI g'.2.1⟩ ⟨_, continuous_jI c₀⟩ d1 (d2 ψ gψ) d3 (d4 _ g') rfl ⟨_, mS ψ gψ.1, rfl⟩ fun ζ e =>
    (r (inverseValuedCharacter ζ) _ (MonoidHom.ext fun y => inv_eq_one.2 (DFunLike.congr_fun e y)) (by rw [mul_mul_mul_comm, mul_comm _ ζ, mul_eq_one_iff_eq_jI.2 rfl, mul_eq_one_iff_eq_jI.2 rfl, mul_one])).2.2
  refine nj ⟨?_, holdsOffThinSubset_mono (pP.2 O le' h.1) fun χ _ _ e => ⟨(b2 ▸ b4 :).trans e.symm, (s2 ▸ s4 :).trans e.symm⟩⟩
  have sp (φ) (m : φ ∈ BoundedCharacterFunctions p O) : φ (ψ.comp (jj h)) ≠ 0 → φ ψ' ≠ 0 := ne_zero_of_gp g' m (mS ψ gψ.1) c₀
  replace s5 := (commonKernel_semicontinuity X (Ψ := ⟨_, continuous_jI g'.2.1⟩) (Ψ₀ := ⟨_, continuous_jI c₀⟩) (fun φ m => sp _ ((jM_jI fO).1 φ m)) T').2.2 (s4.trans s5.symm)
  obtain ⟨κ', k1, k2⟩ := P
  replace k2 := fun (η : Pt p O) c => (k2 (inverseValuedCharacter η) η (continuous_jI c) c).2 ((mul_comm _ _).trans (mul_eq_one_iff_eq_jI.2 rfl))
  have := fO.1
  have ro (w : _ → Br p O) : ∃ t : _ → Br p O, ∀ (Ψ : ContinuousCharacterPoint p O) u, (vl Ψ ∘ t) ⬝ᵥ u = bilinearFormOfMatrix (fun i j => κ' i j ((inverseValuedCharacter Ψ.1).coprod Ψ.1)) (vl ⟨_, continuous_jI Ψ.2⟩ ∘ w) u := by
    choose φ f1 f2 using fun i => exists_boundedFunction_eq_value (w i)
    have mm := (jM_of_twisted_pullback fO (τ := fun η => (inverseValuedCharacter η).coprod η) (fun y => y.1⁻¹ * y.2) one_mem_ch (by fun_prop) fun η y => by rw [map_mul, map_inv]; exact (mul_one _).symm).1
    refine ⟨fun j => ∑ i, bq ((jM_jI fO).1 _ (f1 i)) * bq (mm _ (k1 i j)), fun Ψ u => ?_⟩
    simp only [jB_apply₂, dotProduct, Function.comp, map_sum, map_mul, vl_bq_eq_apply, Finset.sum_mul, ← f2]
    exact Finset.sum_comm
  choose t ht using ro
  obtain ⟨_, u1, -⟩ := commonKernel_semicontinuity X (Ψ := ⟨ψ', g'.2.1⟩) (Ψ₀ := ⟨_, c₀⟩) sp (T ∪ t '' {w | ∃ d ∈ jK x T' ⟨_, continuous_jI g'.2.1⟩, d ∘ x = vl ⟨_, continuous_jI g'.2.1⟩ ∘ w})
  have q {D c} := mem_pq_iff_of_mul_eq_one (D := D) (c := c) (DFunLike.congr_fun ((mul_comm _ _).trans e'))
  have l1 : LargestSplitPart G (Y O) ψ' ⊓ pq ψ' (LargestSplitPart G (Y O) (inverseValuedCharacter ψ')) ≤ jK x (T ∪ t '' {w | ∃ d ∈ jK x T' ⟨_, continuous_jI g'.2.1⟩, d ∘ x = vl ⟨_, continuous_jI g'.2.1⟩ ∘ w}) ⟨ψ', g'.2.1⟩ := fun c i => mem_commonKernel_iff_dotProduct_eq_zero.2 ⟨rr_le_cocycles i.1, by
    rintro _ (s | ⟨w, ⟨d, s, e⟩, rfl⟩)
    · exact (b2.le i.1).2 _ s
    · rw [ht, ← e]
      exact ((k2 _ g'.2.1).2.2 d s.1 c (rr_le_cocycles i.1)).1 ((q.1 i.2).2 d (s2.ge s))⟩
  have := Module.finite_of_finrank_eq_succ (finrank_coboundaries_eq_one n1)
  have := Submodule.finiteDimensional_of_le l1
  refine (Submodule.eq_of_le_of_finrank_le (le_inf (b1.trans b2.ge) fun c i => have j := q.1 ((k2 _ g'.2.1).1.ge i); q.2 ⟨j.1, fun v s => j.2 v (rr_le_cocycles s)⟩) (((Submodule.finrank_mono l1).trans u1).trans
    ((Submodule.finrank_mono fun c i => ?_).trans_eq ((finrank_coboundaries_eq_one n1).trans (finrank_coboundaries_eq_one (ne_one_of_gp g' (mS ψ gψ.1) c₀ n1)).symm)))).symm
  refine splitPartDescent_of_jP h PU gψ.2.1 (continuous_jI gψ.2.1) ((mul_comm _ _).trans (mul_eq_one_iff_eq_jI.2 rfl)) n2 (fun _ => rr_le_cocycles) (fun ζ η e j => (r ζ η e j).1) ((bilinearFormOfMatrix fun i j => κ' i j ((inverseValuedCharacter (ψ.comp (jj h))).coprod (ψ.comp (jj h)))).compl₁₂ (LinearMap.funLeft _ _ x) (LinearMap.funLeft _ _ x)) (k2 _ c₀).2.2 (k2 _ c₀).1
    (b3.ge ⟨i.1, fun s j => i.2 s (.inl j)⟩) fun v j => ?_
  refine (Submodule.span_le (p := LinearMap.ker ((bilinearFormOfMatrix fun i j => κ' i j ((inverseValuedCharacter (ψ.comp (jj h))).coprod (ψ.comp (jj h)))).flip (c ∘ x)))).2 ?_ (s5 v (s3.le j))
  rintro _ ⟨w, s, rfl⟩
  exact (ht w ⟨_, c₀⟩ _).symm.trans (i.2 _ (.inr ⟨w, s, rfl⟩))
end ProPGrothendieck.VirtuallySolubleAction
