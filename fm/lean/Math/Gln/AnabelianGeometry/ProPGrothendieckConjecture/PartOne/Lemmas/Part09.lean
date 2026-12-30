import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.CoverBase

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf IntermediateField
open PadicSections.G.ArtinSchreierPicard (OnK IsPrincipalDivisorOf)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {L : IntermediateField K F}
theorem isFunField_of_cv_empty (h : Cv L ∅) : IsFunField K L := by
  refine ⟨fg_top_iff.2 (essFiniteType_iff.2 h.1), exists_transcendental_isAlgebraic_adjoin (k := K) h.2.1, fun a o => ?_⟩
  have : a ∈ algebraicClosure K L := mem_algebraicClosure_iff.2 o
  rw [h.2.2.1] at this
  exact mem_bot.1 this
theorem map_mem_of_adjoin_eq_of_fix_generators {S : Finset F} (e : adjoin K (S : Set F) = L) (θ : F ≃+* F) (g : K ≃+* K) (h : ∀ x, θ (algebraMap K F x) = algebraMap K F (g x)) (f : ∀ z ∈ S, θ z = z) : ∀ z ∈ L, θ z ∈ L := by
  let N := (L.toSubfield.comap θ.toRingHom).toIntermediateField (K := K) fun c => show θ _ ∈ L from h c ▸ L.algebraMap_mem _
  intro z o
  exact (adjoin_le_iff (T := N)).2 (fun y w => show θ y ∈ L from (f y w).symm ▸ e ▸ subset_adjoin K _ w) (e.symm ▸ o)
theorem exists_restrict_aut_of_fix_generators {S : Finset F} (e : adjoin K (S : Set F) = L) (θ : F ≃+* F) (g : K ≃+* K) (h : ∀ x, θ (algebraMap K F x) = algebraMap K F (g x)) (f : ∀ z ∈ S, θ z = z) :
    ∃ s : ConstantPreservingAut₃ K L, OnK s g ∧ ∀ z : L, (s.σ z : F) = θ z := by
  have h' : ∀ x, θ.symm (algebraMap K F x) = algebraMap K F (g.symm x) := fun x => by rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply]
  have i := map_mem_of_adjoin_eq_of_fix_generators e θ g h f
  have j := map_mem_of_adjoin_eq_of_fix_generators e θ.symm g.symm h' fun z o => by rw [RingEquiv.symm_apply_eq, f z o]
  let σ : L ≃+* L := ⟨⟨fun z => ⟨θ z, i _ z.2⟩, fun z => ⟨θ.symm z, j _ z.2⟩, fun z => Subtype.ext (θ.symm_apply_apply z), fun z => Subtype.ext (θ.apply_symm_apply z)⟩,
    fun x y => Subtype.ext (map_mul θ x.1 y.1), fun x y => Subtype.ext (map_add θ x.1 y.1)⟩
  exact ⟨⟨σ, fun c => ⟨g c, Subtype.ext (h c)⟩, fun c => ⟨g.symm c, Subtype.ext (h' c)⟩⟩, fun c => Subtype.ext (h c), fun _ => rfl⟩
theorem exists_valuationSubring_extends {F E : Type} [Field F] [Field E] (e : F →+* E) (U : ValuationSubring F) : ∃ V : ValuationSubring E, ∀ z, e z ∈ V ↔ z ∈ U := by
  obtain ⟨V, h1, h2⟩ := (U.toLocalSubring.map e).exists_le_valuationSubring
  have h3 : ∀ z ∈ U, e z ∈ V := fun z hz => h1 ⟨z, hz, rfl⟩
  refine ⟨V, fun z => ⟨fun h => by_contra fun hz => ?_, h3 z⟩⟩
  have h4 : z⁻¹ ∈ U := (U.mem_or_inv_mem z).resolve_left hz
  have h0 : z ≠ 0 := by rintro rfl; exact hz U.zero_mem
  have h5 : IsUnit (Subring.inclusion h1 ⟨e z⁻¹, z⁻¹, h4, rfl⟩) :=
    IsUnit.of_mul_eq_one ⟨e z, h⟩ (Subtype.ext (by simp [h0]))
  obtain ⟨⟨_, w, hw, rfl⟩, h6⟩ := (isUnit_of_map_unit _ _ h5).exists_right_inv
  have h7 : z⁻¹ * w = 1 := e.injective (by simpa using congrArg Subtype.val h6)
  exact hz ((inv_mul_eq_one₀ h0).1 h7 ▸ hw)
theorem kk_of_forall_valuation_eq_pow [IsAlgClosed K] (ff : IsFunField K L) {n : ℕ} (n0 : n ≠ 0) {f : L} (f0 : f ≠ 0) (h : ∀ V, IsPlaceTrivialOnConstants K V → ∃ u ∈ L, V.valuation (f : F) = V.valuation u ^ n) : HasDivisibleDivisor₂ K n f := by
  obtain ⟨-, un, dv, -⟩ := curveLemma_CI1_Base K L ff
  obtain ⟨D, hD⟩ := dv f f0
  have d : ∀ Q, (n : ℤ) ∣ D Q := fun Q => by
    obtain ⟨V, hV⟩ := exists_valuationSubring_extends (algebraMap L F) Q.1
    obtain ⟨u, uL, e⟩ := h V ⟨fun o => Q.2.2 (eq_top_iff.2 fun z _ => (hV z).1 (o ▸ ValuationSubring.mem_top _)), fun x a => by
      obtain ⟨c, rfl⟩ := a.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := K) (IsAlgClosed.splits _)
      exact (hV (algebraMap K L c)).2 (Q.2.1 c)⟩
    have u0 : (⟨u, uL⟩ : L) ≠ 0 := fun o => by
      rw [show u = 0 from congrArg Subtype.val o, map_zero, zero_pow n0, map_eq_zero] at e
      exact f0 (Subtype.ext e)
    obtain ⟨D', hD'⟩ := dv _ u0
    obtain ⟨t, ht⟩ := un Q
    have q : Q.1.valuation f = Q.1.valuation ((⟨u, uL⟩ : L) ^ n) := (valuation_isEquiv_comap_of_mem_iff hV).val_eq.2 (by
      rw [Valuation.comap_apply, Valuation.comap_apply, map_pow, map_pow]; exact e)
    rw [hD Q t ht, map_pow, hD' Q t ht, ← zpow_natCast, ← zpow_mul] at q
    exact ⟨D' Q, (zpow_right_injective₀ (zero_lt_iff.2 (Voc_unif_ne_zero Q ht)) ht.1.ne q).trans (mul_comm _ _)⟩
  refine ⟨D.mapRange (· / (n : ℤ)) (Int.zero_ediv _), f0, ?_⟩
  rwa [show n • D.mapRange (· / (n : ℤ)) (Int.zero_ediv _) = D from Finsupp.ext fun Q => by
    rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]; exact Int.mul_ediv_cancel' (d Q)]
end
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : IntermediateField (Qb p) F} {v : AbsoluteValue F ℝ} {W : ValuationSubring F} {s : F}
theorem valuation_lt_one_of_pt_of_lt_one (h : CurveTowers.G.IsSpecialFibrePoint₂ p v W) {a : F} (l : v a < 1) : W.valuation a < 1 := by
  by_cases a0 : a = 0
  · simp [a0]
  refine (valuation_lt_one_iff_inv_notMem W a0).2 fun m => ?_
  have := h.1 _ m
  rw [map_inv₀, inv_le_one₀ (v.pos a0)] at this
  exact l.not_ge this
theorem abs_parameter_eq_one_of_pt (h : CurveTowers.G.IsSpecialFibrePoint₂ p v W) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (u : CurveTowers.G.IsParameterAt L W s) : v s = 1 := by
  refine le_antisymm (h.1 s ((W.valuation_le_one_iff _).1 u.2.1.le)) (not_lt.1 fun vs => ?_)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (p : ℝ)⁻¹ by simpa using hp.out.pos) vs
  have m0 : m ≠ 0 := by
    rintro rfl
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).not_gt (by simpa using hm)
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (Nat.pos_of_ne_zero m0)
  have e1 : v (algebraMap _ F c) ^ m = (p : ℝ)⁻¹ := by
    rw [hc, ← norm_pow, e, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
    exact (PadicAlgCl.norm_extends p _).trans Padic.norm_p
  have l1 : v s < v (algebraMap _ F c) := lt_of_pow_lt_pow_left₀ m (v.nonneg _) (e1 ▸ hm)
  have l2 : v (algebraMap _ F c) < 1 := (pow_lt_one_iff_of_nonneg (v.nonneg _) m0).1 (e1 ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have l3 := u.2.2 _ (L.algebraMap_mem c) (valuation_lt_one_of_pt_of_lt_one h l2)
  by_cases s0 : s = 0
  · rw [s0, map_zero, le_zero_iff, map_eq_zero] at l3
    rw [l3, map_zero] at l1
    exact l1.not_ge (v.nonneg _)
  have := h.1 (algebraMap _ F c / s) (by rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ l3 zero_le')
  rw [map_div₀, div_le_one₀ (v.pos s0)] at this
  exact l1.not_ge this
theorem exists_model_abs_sub_const_eq_max (cv : Cv L ∅) (gw : ProPGrothendieck.MotivicMarkedExtensions.T1.Z.SubfieldAbsoluteValueCondition p L v) (P : CurveTowers.G.IsSpecialFibrePoint₂ p v W) (un : CurveTowers.G.IsParameterAt L W s) :
    ∃ (κ : Type) (_ : Field κ) (b : ConstantFieldWithResidueMap p (Qb p) κ) (M : GaussModel b L) (w : M.SpecialFibrePlace), (∀ c, ‖b.j c‖ = ‖c‖) ∧ (∀ a : L, a ∈ M.V w.1 ↔ v (algebraMap L F a) ≤ 1) ∧
      (∀ a ∈ M.V w.1, (residueExtendedByZero₂ (M.V w.1) (M.R w.1) a ∈ w.2.1 ↔ a ∈ W.comap (algebraMap L F))) ∧ IsUnif w.2 (M.red w.1 ⟨s, un.1⟩) ∧ v s = 1 ∧
      ∀ c : Qb p, v ((M.t : F) - algebraMap _ F c) = max 1 ‖c‖ := by
  obtain ⟨na, vc, x, xL, gx⟩ := gw
  obtain ⟨κ, _, b, bj⟩ := exists_bs_j_eq_algebraMap p
  have nj : ∀ c, ‖b.j c‖ = ‖c‖ := fun c => by rw [bj]; exact PadicComplex.norm_extends p c
  have ff := isFunField_of_cv_empty cv
  have tx : Transcendental (Qb p) (⟨x, xL⟩ : L) := fun al => by
    obtain ⟨c, e⟩ := ff.2.2 _ al
    have := gx c
    rw [show algebraMap _ F c = x from congrArg Subtype.val e, sub_self, map_zero] at this
    exact (one_pos.trans_le (le_max_left _ _)).ne this
  obtain ⟨M, Mt, -⟩ := ((hM0 p (Qb p) L).2 κ b).2.2 ⟨x, xL⟩ ff tx
  have hO : ∀ c, c ∈ b.O ↔ ‖c‖ ≤ 1 := fun c => by rw [b.ok.2.2.1, nj]
  have h0 : ∀ a : L, a ∈ (absoluteValueValuationSubring₂ v na).comap (algebraMap L F) ↔ v (algebraMap L F a) ≤ 1 := fun _ => Iff.rfl
  obtain ⟨i, hi⟩ := (M.ff.2.2.2 _).1 (show LiesOverGaussPoint₂ b M.t ((absoluteValueValuationSubring₂ v na).comap (algebraMap L F)) from ⟨fun c => by rw [hO, h0, ← vc c]; rfl, fun c hc => by
    rw [valuation_eq_one_iff_abs_eq_one h0, Mt]; exact (gx c).trans (max_eq_left ((hO c).1 hc))⟩)
  have hm : ∀ a : L, a ∈ M.V i ↔ v (algebraMap L F a) ≤ 1 := fun a => hi ▸ h0 a
  have vs := abs_parameter_eq_one_of_pt P vc un
  have s0 : (⟨s, un.1⟩ : L) ≠ 0 := fun o => by rw [show s = 0 from congrArg Subtype.val o, map_zero] at vs; exact zero_ne_one vs
  have l : W.comap (algebraMap L F) ≤ M.V i := fun a o => (hm a).2 (P.1 _ o)
  have m : ∀ a, (M.V i).valuation a < 1 → a ∈ W.comap (algebraMap L F) := fun a o => P.2.1 _ ((valuation_lt_one_iff_abs_lt_one hm a).1 o)
  have sj := (M.rd i).2.2.1
  have hP := fun a (h : a ∈ M.V i) => residueExtendedByZero_mem_imageValuationSubring_iff sj l m h
  have us : (M.V i).valuation (⟨s, un.1⟩ : L) = 1 := (valuation_eq_one_iff_abs_eq_one hm _).2 vs
  have tr := valuation_isEquiv_comap_of_mem_iff (e := algebraMap L F) (U := W.comap (algebraMap L F)) (V := W) fun _ => Iff.rfl
  have lt : ∀ a : L, (W.comap (algebraMap L F)).valuation a < 1 ↔ W.valuation (a : F) < 1 := fun a => by
    by_cases a0 : a = 0
    · simp [a0]
    rw [valuation_lt_one_iff_inv_notMem _ a0, valuation_lt_one_iff_inv_notMem W (show (a : F) ≠ 0 from fun o => a0 (Subtype.ext o))]; rfl
  refine ⟨κ, _, b, M, ⟨i, ⟨imageValuationSubring sj l, fun c => ?_, fun o => ?_⟩⟩, nj, hm, hP,
    residue_uniformizer_of_uniformizer hP sj (M.rd i).2.1 us ((lt _).2 un.2.1) fun a o => (tr a _).2 (un.2.2 a a.2 ((lt a).1 o)), vs, fun c => Mt ▸ gx c⟩
  · obtain ⟨c', rfl⟩ := b.ok.2.1 c
    have hc : algebraMap (Qb p) L c'.1 ∈ M.V i := (hm _).2 ((vc c'.1).le.trans ((hO _).1 c'.2))
    rw [← (M.rd i).2.2.2 c' hc]
    exact ⟨⟨_, hc⟩, P.2.2.1 _ ((hO _).1 c'.2), rfl⟩
  · exact (valuation_lt_one_iff_inv_notMem _ s0).1 ((lt _).2 un.2.1) ((hP _ ((valuation_eq_one_iff_mem_and_inv_mem₃ _ s0).1 us).2).1 (o ▸ ValuationSubring.mem_top _))
end
end ProPGrothendieck.PlaceModelReduction.L
