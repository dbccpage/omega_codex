import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Directions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DirectionPoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.NodalCurveReduction ProPGrothendieck.CurveFamilyReduction ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Classical
theorem exists_valuationSubring_pair_extending {F L κ : Type} [Field F] [Field L] [Field κ] (e : F →+* L) {S : ValuationSubring F} {r : F → κ} (hs : IsResidueMap₂ S r) (P : ValuationSubring κ) :
    ∃ R W : ValuationSubring L, W ≤ R ∧ ∀ f, (e f ∈ R ↔ f ∈ S) ∧ (e f ∈ W ↔ f ∈ S ∧ r f ∈ P) := by
  obtain ⟨R, hR⟩ := exists_valuationSubring_prolongation e S
  obtain ⟨s, hr⟩ := exists_residue_allPlacesRational R
  obtain ⟨ψ, hψ⟩ := exists_residueField_hom_of_mem_iff hs hr hR
  obtain ⟨P', hP⟩ := exists_valuationSubring_prolongation ψ P
  obtain ⟨W, hW⟩ := exists_composite_valuationSubring₂ hr P'
  exact ⟨R, W, fun z h => ((hW z).1 h).1, fun f => ⟨hR f, (hW _).trans ((and_congr_left' (hR f)).trans (and_congr_right fun h => by rw [← hP, hψ f h]))⟩⟩
theorem valuation_map_lt_one_iff_residue {F L κ : Type} [Field F] [Field L] [Field κ] (e : F →+* L) {S : ValuationSubring F} {r : F → κ} (hs : IsResidueMap₂ S r) {P : ValuationSubring κ} {W : ValuationSubring L}
    (h : ∀ f, e f ∈ W ↔ f ∈ S ∧ r f ∈ P) {f : F} (m : f ∈ S) : W.valuation (e f) < 1 ↔ P.valuation (r f) < 1 := by
  rw [valuation_map_lt_one_iff_of_mem_iff₂ (U := W.comap e) fun _ => Iff.rfl]
  refine ⟨fun l => by_contra fun n => ?_, composite_valuation_lt_one_of_residue hs h m⟩
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at l n
  obtain ⟨a, b⟩ := hs.inv m fun e => n (.inl e)
  exact l.elim (fun e => n (.inl (e ▸ hs.zero))) fun l => n (.inr fun c => l ((h _).2 ⟨a, b ▸ c⟩))
section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K Ω] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ) (i : M.F →ₐ[K] Ω)
theorem gj_iff_ga_of_comap (j : T.I) {R : ValuationSubring Ω} {S : ValuationSubring M.F} (h : ∀ f, i f ∈ R ↔ f ∈ S) : LiesOverDiscGaussPoint O T (i M.x) j R ↔ IsGaussValuation₂ O M (T.c j) (T.ρ j) S := by
  have := gs_map_iff (e := (i : M.F →+* Ω)) h i.commutes O ((M.x - M.κ (T.c j)) / M.κ (T.ρ j))
  rw [map_div₀, map_sub, RingHom.coe_coe, i.commutes, i.commutes] at this
  exact this
theorem exists_le_ab (δ : Φ.GaussFamilyDirection) : ∃ R W, W ≤ R ∧ LiesOverDirection Φ i R W δ := exists_valuationSubring_pair_extending (i : M.F →+* Ω) (Φ.rs δ.1) δ.2.1
theorem exists_ab_of_gj_of_lt (hπ : IsResidueMap₂ O π) (hI : (i : M.F →+* Ω).IsIntegral) {j : T.I} {R W : ValuationSubring Ω} (hR : LiesOverDiscGaussPoint O T (i M.x) j R) (hW : W < R) (c : W.comap (algebraMap K Ω) = O) :
    ∃ δ, Φ.i δ.1 = j ∧ LiesOverDirection Φ i R W δ := by
  obtain ⟨v, ⟨hj, hv⟩, -⟩ := Φ.all j (R.comap i) ((gj_iff_ga_of_comap i j fun _ => Iff.rfl).1 hR)
  have h0 : ∀ f, (i : M.F →+* Ω) f ∈ R ↔ f ∈ Φ.R v := fun f => hv ▸ Iff.rfl
  obtain ⟨r, hr⟩ := exists_residue_allPlacesRational R
  obtain ⟨ψ, hJ, hψ⟩ := exists_integral_residueField_hom (Φ.rs v) hr h0 hI
  obtain ⟨P', hP⟩ := exists_residue_valuationSubring_of_le hr hW.le
  have h1 : ∀ a ∈ O, ψ ((Φ.F v).κ (π a)) = r (algebraMap K _ a) := fun a ha => by
    rw [← Φ.cs v a ha, hψ _ (((Φ.ga v).1 a).2 ha), RingHom.coe_coe, i.commutes]
  let P : (Φ.F v).FunctionFieldPlace := ⟨P'.comap ψ, fun b => by
    obtain ⟨a, ha, rfl⟩ := hπ.sur b
    exact (h1 a ha ▸ ((hP _).1 (c.ge ha)).2 : ψ _ ∈ P'), fun e => hW.not_ge fun z hz =>
      (hP z).2 ⟨hz, mem_of_isIntegral_of_range_le hJ (fun y => (e.ge (ValuationSubring.mem_top y) : y ∈ P'.comap ψ)) _⟩⟩
  exact ⟨⟨v, P⟩, hj, fun f => ⟨h0 f, (hP _).trans ((and_congr_left' (h0 f)).trans (and_congr_right fun h => by
    change _ ↔ ψ _ ∈ P'
    rw [hψ f h]; rfl))⟩⟩
variable {Φ i}
theorem comap_eq_of_ab {R W : ValuationSubring Ω} {δ : Φ.GaussFamilyDirection} (h : LiesOverDirection Φ i R W δ) : W.comap (algebraMap K Ω) = O := SetLike.ext fun a => by
  rw [ValuationSubring.mem_comap, ← i.commutes, (h _).2, ((Φ.ga δ.1).1 a)]
  exact and_iff_left_of_imp fun m => by rw [Φ.cs _ a m]; exact δ.2.2.1 _
theorem md_of_ab_of_compatible {R W R' W' : ValuationSubring Ω} {δ ε : Φ.GaussFamilyDirection} (h : LiesOverDirection Φ i R W δ) (h' : LiesOverDirection Φ i R' W' ε) (e : Φ.i ε.1 = Φ.i δ.1) {γ : Ω → Ω} {θ : M.F ≃+* M.F}
    (t : ∀ f, i (θ f) = γ (i f)) (a : ∀ z, γ z ∈ R' ↔ z ∈ R) (b : ∀ z, γ z ∈ W' ↔ z ∈ W) : MapsDirection θ δ ε := by
  have m : ∀ f, θ f ∈ Φ.R ε.1 ↔ f ∈ Φ.R δ.1 := fun f => by rw [← (h' _).1, t, a, (h _).1]
  refine ⟨⟨e, m⟩, fun f hf => ?_⟩
  have := (h' (θ f)).2
  rw [t, b, (h _).2, m] at this
  exact ((and_congr_right_iff.1 this) hf).symm
theorem valuation_lt_one_iff_xp_and_mem_iff_xp [CharZero k] [IsAlgClosed k] {R W : ValuationSubring Ω} {δ : Φ.GaussFamilyDirection} (h : LiesOverDirection Φ i R W δ) {t : Ω} (e : t = (i M.x - algebraMap K Ω (T.c (Φ.i δ.1))) / algebraMap K Ω (T.ρ (Φ.i δ.1))) :
    (W.valuation t < 1 ↔ CoordinatisedFunctionField.xp δ.2 = some 0) ∧ (t ∈ W ↔ CoordinatisedFunctionField.xp δ.2 ≠ none) := by
  rw [← i.commutes, ← i.commutes, ← map_sub, ← map_div₀] at e
  have m := (Φ.ga δ.1).2 0 O.zero_mem
  rw [map_zero, sub_zero] at m
  replace m := ((Φ.R _).valuation_le_one_iff _).1 m.le
  subst e
  refine ⟨(valuation_map_lt_one_iff_residue (i : M.F →+* Ω) (Φ.rs _) (fun f => (h f).2) m).trans ?_, (h _).2.trans ?_⟩
  · rw [Φ.tx, xp_eq_some_iff_mem_and_ev_eq, ← valuation_sub_const_lt_one_iff_ev, map_zero, sub_zero]
  · rw [Φ.tx, Ne, xp_eq_none_iff_x_not_mem, not_not]; exact and_iff_right m
end
abbrev twoDiscsAboutZero {K : Type} [Field K] (ρ : K) : DiscTree₂ K := { I := Bool, c := fun _ => 0, ρ := fun j => cond j 1 ρ, o := true, pa := fun _ => true }
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (hπ : IsResidueMap₂ O π) {ρ : K}
omit [Field k] in
theorem cl_eq_some_iff {c : K} {x : Option K} {ξ : k} : cl O π 0 c x = some ξ ↔ ∃ a, x = some a ∧ a / c ∈ O ∧ π (a / c) = ξ := by
  cases x <;> simp [cl]
omit [Field k] in
theorem cl_some_eq_none_iff₂ {c a : K} : cl O π 0 c (some a) = none ↔ a / c ∉ O := by simp [cl]
theorem sg_twoDiscsAboutZero_refl : NodalCurveReduction.PreservesTreeAndInducesResidue O π (twoDiscsAboutZero ρ) (.refl K) (.refl k) := ⟨fun _ => .rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => by simp⟩
include hπ
theorem rd_twoDiscsAboutZero_false_none : rd π (twoDiscsAboutZero ρ) false none = some (true, 0) := by simp [rd, hπ.zero]
theorem an_twoDiscsAboutZero_iff {w} : IsAnnulusDirection π (twoDiscsAboutZero ρ) w ↔ w = some (true, 0) := ⟨fun ⟨j, n, e⟩ => by
  obtain rfl := Bool.eq_false_iff.2 n
  rw [e, rd_twoDiscsAboutZero_false_none hπ], fun e => ⟨false, by simp, by rw [e, rd_twoDiscsAboutZero_false_none hπ]⟩⟩
theorem an_rd_twoDiscsAboutZero_iff {j ξ} : IsAnnulusDirection π (twoDiscsAboutZero ρ) (rd π (twoDiscsAboutZero ρ) j ξ) ↔ (j = true ∧ ξ = some 0) ∨ (j = false ∧ ξ = none) := by
  rw [an_twoDiscsAboutZero_iff hπ]
  cases j <;> cases ξ <;> simp [rd, hπ.zero]
theorem tk_twoDiscsAboutZero_insert {B : Finset K} (h0 : ρ ≠ 0) (h1 : O.valuation ρ < 1) (hz : 0 ∈ B) (hB : ∀ b ∈ B, b ∈ O ∧ ∀ b' ∈ B, O.valuation (b - b') < 1 → b = b') : IsTreeOfFinset O π (twoDiscsAboutZero ρ) (insert ρ B) := by
  have m : ∀ b ∈ insert ρ B, b ∈ O := fun b hb => (Finset.mem_insert.1 hb).elim (fun e => e ▸ (O.valuation_le_one_iff _).1 h1.le) fun h => (hB b h).1
  have s : ∀ b ∈ insert ρ B, O.valuation b < 1 → b = ρ ∨ b = 0 := fun b hb l => (Finset.mem_insert.1 hb).imp id fun h => (hB b h).2 0 hz (by rwa [sub_zero])
  have n : ∀ b ∈ insert ρ B, ¬ In O π (twoDiscsAboutZero ρ) none (some b) := fun b hb h => cl_some_eq_none_iff₂.1 h (by simpa using m b hb)
  refine ⟨fun j => ⟨by cases j <;> simp [h0], Finset.mem_insert_of_mem hz⟩, fun j hj => ?_, fun j l => ?_, fun b hb j => ?_, fun w b hb b' hb' h h' => ?_⟩
  · obtain rfl := Bool.eq_false_iff.2 hj
    simpa using h1
  · cases j <;> cases l <;> simp [rd]
  · cases j
    · rw [rd_twoDiscsAboutZero_false_none hπ]
      rintro ⟨h, h'⟩
      obtain ⟨a, e, -, u⟩ := cl_eq_some_iff.1 h
      obtain rfl := Option.some.inj e
      refine cl_some_eq_none_iff₂.1 (h' false (by simp) rfl) ?_
      rcases s b hb ((hπ.ker b (m b hb)).1 (by simpa using u)) with rfl | rfl <;> simp [h0]
    · simpa [rd] using n b hb
  · rcases w with _ | ⟨j, ξ⟩
    · exact (n b hb h).elim
    obtain ⟨a, e, p, u⟩ := cl_eq_some_iff.1 h.1
    obtain rfl := Option.some.inj e
    obtain ⟨a, e, p', u'⟩ := cl_eq_some_iff.1 h'.1
    obtain rfl := Option.some.inj e
    rw [← u'] at u
    cases j
    · have l : ∀ b, b / ρ ∈ O → O.valuation b < 1 := fun b p => by
        rw [← div_mul_cancel₀ b h0, map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 p)).trans_lt h1
      rcases s b hb (l _ p) with rfl | rfl <;> rcases s b' hb' (l _ p') with rfl | rfl <;> simp [h0, hπ.zero, hπ.one] at u ⊢
    · have q : ∀ b ∈ insert ρ B, In O π (twoDiscsAboutZero ρ) (some (true, ξ)) (some b) → b ∈ B := fun b hb h => (Finset.mem_insert.1 hb).resolve_left fun e =>
        cl_some_eq_none_iff₂.1 (h.2 false (by simp) rfl) (by simp [e, h0])
      exact (hB b (q b hb h)).2 b' (q b' hb' h') ((hπ.eq_iff (m b hb) (m b' hb')).1 (by simpa using u))
end
end ProPGrothendieck.HyperbolicCurves
