import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}
theorem dx_mem_place_of_unramified {P : M.FunctionFieldPlace} {a : k} (h : CoordinatisedFunctionField.xp P = some a) (he : CoordinatisedFunctionField.e P = 1) {f : M.F} (hf : f ∈ P.1) : dx k M.F f ∈ P.1 := by
  by_cases h0 : dx k M.F f = 0
  · rw [h0]; exact zero_mem _
  have h1 := ordw_dx_nonneg_of_mem P hf
  rw [ordw_eq_ord_add_ordw_one P h0, ordw_one_of_xp_eq_some h, he] at h1
  exact (mem_iff_ord P _).2 (by omega)
theorem ord_eq_one_of_ev_dx_ne_zero {P : M.FunctionFieldPlace} {a : k} (h : CoordinatisedFunctionField.xp P = some a) (he : CoordinatisedFunctionField.e P = 1) {f : M.F} (hf : f ∈ P.1) (h0 : CoordinatisedFunctionField.ev P f = 0)
    (h1 : CoordinatisedFunctionField.ev P (dx k M.F f) ≠ 0) : f ≠ 0 ∧ ord P f = 1 := by
  obtain ⟨d0, d1⟩ := (place_ev_ne_zero_iff P _).1 h1
  have f0 : f ≠ 0 := by rintro rfl; exact d0 (map_zero _)
  have h2 := ((val_lt_one_iff P f).1 ((place_ev_eq_zero_iff P hf).1 h0)).resolve_left f0
  have h3 := (ordw_dx_eq_ord_sub_one P (f := f) (by omega)).2
  rw [ordw_eq_ord_add_ordw_one P d0, ordw_one_of_xp_eq_some h, he, d1] at h3
  exact ⟨f0, by omega⟩
theorem div_x_sub_const_mem_of_unramified {P : M.FunctionFieldPlace} {a y : k} (h : CoordinatisedFunctionField.xp P = some a) (he : CoordinatisedFunctionField.e P = 1) {f : M.F} (hf : f ∈ P.1) (h0 : a = y → CoordinatisedFunctionField.ev P f = 0) :
    f / (M.x - M.κ y) ∈ P.1 := by
  by_cases e : a = y
  · subst e
    by_cases f0 : f = 0
    · rw [f0, zero_div]; exact zero_mem _
    have h2 := ((val_lt_one_iff P f).1 ((place_ev_eq_zero_iff P hf).1 (h0 rfl))).resolve_left f0
    rw [mem_iff_ord, ord_div P f0 (x_sub_const_ne_zero a), ← e_some h]
    omega
  · obtain ⟨h1, h2⟩ := (xp_eq_some_iff_mem_and_ev_eq P a).1 h
    rw [div_eq_mul_inv]
    refine mul_mem hf (inv_mem_place_of_ev_ne_zero P ?_)
    rw [place_ev_sub₂ P h1 (const_mem_place₂ P y), place_ev_const, h2]
    exact sub_ne_zero.2 e
end
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K}
theorem mem_direction_iff_residue_eq (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) {j : T.I} {ξ : k} (hA : ¬ IsAnnulusDirection π T (some (j, ξ))) (x : Option K) :
    In O π T (some (j, ξ)) x ↔ ∃ y, x = some y ∧ (y - T.c j) / T.ρ j ∈ O ∧ π ((y - T.c j) / T.ρ j) = ξ := by
  cases x with
  | none => simp [In, cl]
  | some y =>
    constructor
    · rintro ⟨h, -⟩
      simp only [cl] at h
      split_ifs at h with h1
      exact ⟨y, rfl, h1, Option.some.inj h⟩
    · rintro ⟨y', e, h1, h2⟩
      obtain rfl := Option.some.inj e
      refine ⟨by simp [cl, h1, h2], fun l hl hp => ?_⟩
      simp only [cl]
      rw [if_neg]
      intro h3
      obtain rfl : T.pa l = j := hp
      obtain ⟨u1, u2⟩ := hT.up l hl
      refine hA ⟨l, hl, ?_⟩
      simp only [rd, if_neg hl]
      rw [← h2, (hπ.eq_iff h1 u2).2]
      have : (y - T.c (T.pa l)) / T.ρ (T.pa l) - (T.c l - T.c (T.pa l)) / T.ρ (T.pa l) = (y - T.c l) / T.ρ l * (T.ρ l / T.ρ (T.pa l)) := by
        have := (hT.ne l).1
        field_simp
        ring
      rw [this, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 h3) zero_le u1
theorem mem_direction_iff_sub_div_small (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) {j : T.I} {ξ : k} (hA : ¬ IsAnnulusDirection π T (some (j, ξ))) {y : K} (hy : In O π T (some (j, ξ)) (some y)) (z : K) :
    In O π T (some (j, ξ)) (some z) ↔ sm O ((z - y) / T.ρ j) := by
  obtain ⟨y', e, h1, h2⟩ := (mem_direction_iff_residue_eq hπ hT hA _).1 hy
  obtain rfl := Option.some.inj e
  have q : (z - T.c j) / T.ρ j - (y - T.c j) / T.ρ j = (z - y) / T.ρ j := by ring
  rw [mem_direction_iff_residue_eq hπ hT hA]
  constructor
  · rintro ⟨z', e, h3, h4⟩
    obtain rfl := Option.some.inj e
    rw [← q]; exact (hπ.eq_iff h3 h1).1 (h4.trans h2.symm)
  · intro h
    have h3 : (z - T.c j) / T.ρ j ∈ O := by
      have := add_mem ((O.valuation_le_one_iff _).1 h.le) h1
      rwa [← q, sub_add_cancel] at this
    exact ⟨z, rfl, h3, ((hπ.eq_iff h3 h1).2 (q ▸ h)).trans h2⟩
end
theorem sheetsStatement_of_lrs : FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussFamilySecondStatement → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → LocalDegreeStatement → SheetsStatement := by
  intro hN hG1 hG3 hR hC hT hL K _ _ _ k _ _ _ O π hπ T B M Φ hk hE
  have ρ0 : ∀ j, T.ρ j ≠ 0 := fun j => (hk.ne j).1
  obtain ⟨-, g1, -⟩ := hG1 K k O π hπ M T.I T.c T.ρ Φ ρ0
  have g3 := hG3 K k O π hπ M T.I T.c T.ρ Φ ρ0
  obtain ⟨r1, r2⟩ := hR K k O π hπ T B hk
  obtain ⟨c1, c2, c3⟩ := hC K k O π hπ T B M Φ hk hE
  obtain ⟨n1, n2, -⟩ := hT K k O π hπ T B M Φ hk hE
  have lr := hL K k O π hπ T B M Φ hk hE
  have hfin : (insert none ({w | IsAnnulusDirection π T w} ∪ ⋃ b ∈ (B : Set K), {w | In O π T w (some b)} : Set (Option (T.I × k)))).Finite := by
    refine Set.Finite.insert _ (Set.Finite.union finite_setOf_An (B.finite_toSet.biUnion fun b _ => Set.Subsingleton.finite ?_))
    intro w h w' h'
    exact (r1 (some b)).unique h h'
  beta_reduce
  refine (finite_setOf_dw_mem Φ hN hfin).eventually_cofinite_notMem.mono ?_
  intro δ hδ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists, Finset.mem_coe] at hδ
  obtain ⟨d0, dA, dB⟩ := hδ
  obtain ⟨ξ, hξ⟩ : ∃ ξ, CoordinatisedFunctionField.xp δ.2 = some ξ := by
    cases e : CoordinatisedFunctionField.xp δ.2 with
    | some ξ => exact ⟨ξ, rfl⟩
    | none =>
      by_cases ho : Φ.i δ.1 = T.o
      · exact (d0 (by simp [Fa.dw, e, rd, ho])).elim
      · exact (dA ⟨_, ho, by rw [Fa.dw, e]⟩).elim
  have hw : Φ.dw δ = some (Φ.i δ.1, ξ) := by rw [Fa.dw, hξ]; rfl
  have dA' := hw ▸ dA
  have en : ∀ ε, Φ.dw ε = Φ.dw δ → Φ.en ε = Φ.en δ := fun ε h =>
    ((ends_of_region_of_rd_eq hk.sb h.symm).resolve_right fun h' => dA h'.1).symm
  have ei : ∀ ε, Φ.dw ε = Φ.dw δ → Φ.i ε.1 = Φ.i δ.1 := fun ε h => (Prod.mk.inj (en ε h)).1
  have p1 : ∀ ε, Φ.AreEdgeDirections ε δ → ε = δ := fun ε h => n1 ε δ (en ε h.1) h
  have xs : ∀ P : M.FunctionFieldPlace, In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp P) → CoordinatisedFunctionField.xp P = some (CoordinatisedFunctionField.ev P M.x) := fun P h => by
    obtain ⟨y, e, -⟩ := (mem_direction_iff_residue_eq hπ hk dA' _).1 (hw ▸ h)
    rw [e, ((xp_eq_some_iff_mem_and_ev_eq P y).1 e).2]
  have of : ∀ P : M.FunctionFieldPlace, In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp P) → CoordinatisedFunctionField.LiesOutside P B := fun P h =>
    ⟨((xp_eq_some_iff_mem_and_ev_eq P _).1 (xs P h)).1, fun hb => dB _ hb (xs P h ▸ h)⟩
  have uq : ∀ P Q : M.FunctionFieldPlace, Φ.SpecializesToDirection P δ → Φ.SpecializesToDirection Q δ → CoordinatisedFunctionField.xp Q = CoordinatisedFunctionField.xp P → P = Q := fun P Q hP hQ e =>
    n2 δ P Q ⟨dA, hP.1, fun h => (d0 h).elim, fun b hb h => (dB b hb h).elim⟩ e hP hQ
  obtain ⟨⟨u, hu, su⟩, c4⟩ := c3 δ
  have c5 : ∀ x, In O π T (Φ.dw δ) x → ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ), CoordinatisedFunctionField.e P = CoordinatisedFunctionField.e δ.2 := fun x hx => by
    have : ∀ ε, (Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ) = (ε = δ) := fun ε => propext ⟨fun h => p1 ε h.2, fun h => h ▸ ⟨rfl, ed_refl Φ _⟩⟩
    rw [c4 x hx]; simp only [this, finsum_cond_eq_left]
  have ex : ∀ x, In O π T (Φ.dw δ) x → ∃ P, CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ := fun x hx => by
    by_contra h
    have h1 := c5 x hx
    have h2 := one_le_ramificationIndex δ.2
    have : ∀ P, (CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ) = False := fun P => eq_false fun a => h ⟨P, a⟩
    simp [this] at h1
    omega
  obtain ⟨x0, hx0⟩ := (r2 (Φ.dw δ)).1
  obtain ⟨P0, e0, s0⟩ := ex x0 hx0
  have e1 : CoordinatisedFunctionField.e δ.2 = 1 := by
    have : ∀ P, (CoordinatisedFunctionField.xp P = x0 ∧ Φ.SpecializesToDirection P δ) = (P = P0) := fun P =>
      propext ⟨fun h => uq P P0 h.2 s0 (e0.trans h.1.symm), fun h => h ▸ ⟨e0, s0⟩⟩
    rw [← c5 x0 hx0]; simp only [this, finsum_cond_eq_left]
    exact hE _ (of _ s0.1)
  have vu : ∀ Q : M.FunctionFieldPlace, In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp Q) → π (CoordinatisedFunctionField.ev Q u) = if Φ.SpecializesToDirection Q δ then 1 else 0 := fun Q h => by
    obtain ⟨ε, a, b⟩ := c2 Q (Φ.i δ.1) (CoordinatisedFunctionField.xp δ.2) h
    have d : Φ.dw ε = Φ.dw δ := dw_eq_of_en_eq Φ a
    rw [b.2 u (d ▸ hu), su ε d]
    exact if_congr ⟨fun h => b.ed h, fun h => b.edge_of₂ r1 h⟩ rfl rfl
  have s1 : ∀ Q : M.FunctionFieldPlace, In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp Q) → (sm O (CoordinatisedFunctionField.ev Q u - 1) ↔ Φ.SpecializesToDirection Q δ) := fun Q h => by
    rw [sm, ← hπ.eq_iff ((c1 _ u hu).1 Q h) (one_mem _), hπ.one, vu Q h]
    simp
  have nr : ∀ P : M.FunctionFieldPlace, Φ.SpecializesToDirection P δ → ∀ z, In O π T (Φ.dw δ) (some z) ↔ sm O ((z - CoordinatisedFunctionField.ev P M.x) / T.ρ (Φ.i δ.1)) := fun P h z => by
    rw [hw]; exact mem_direction_iff_sub_div_small hπ hk dA' (hw ▸ xs P h.1 ▸ h.1) z
  refine ⟨p1, ⟨P0, s0⟩, fun f h1 h2 => ⟨fun P h => mul_mem (const_mem_place₂ P _) (h1 P (of P h)), fun ε h => ?_⟩, ⟨u, fun P hP => ?_⟩, fun f hf => ⟨⟨fun P h => ?_, fun ε h => ?_⟩, fun f0 f1 => ?_⟩⟩
  · have := h2 ε.1
    unfold Fa.fm at this ⊢
    rwa [ei ε h] at this
  · have hU : CoordinatisedFunctionField.U P (sm O) (sm O) (T.ρ (Φ.i δ.1)) u = {Q | Φ.SpecializesToDirection Q δ} := by
      ext Q
      constructor
      · rintro ⟨a, b, c⟩
        refine (s1 Q ?_).1 c
        rw [(xp_eq_some_iff_mem_and_ev_eq Q _).2 ⟨a, rfl⟩]
        exact (nr P hP _).2 b
      · intro h
        exact ⟨(of Q h.1).1, (nr P hP _).1 (xs Q h.1 ▸ h.1), (s1 Q h.1).2 h⟩
    refine ⟨⟨ρ0 _, hU ▸ hP, fun z hz => ?_⟩, hU⟩
    have hz' := (nr P hP z).2 hz
    refine ⟨fun hb => dB z hb hz', ?_, fun Q e => ⟨hu.1 Q (e ▸ hz'), ?_⟩⟩
    · obtain ⟨Q, a, b⟩ := ex _ hz'
      rw [hU]
      refine ⟨Q, ⟨b, ((xp_eq_some_iff_mem_and_ev_eq Q z).1 a).2⟩, fun Q' h => uq Q' Q h.1 b ?_⟩
      rw [a, xs Q' h.1.1, h.2]
    · have hQ : In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp Q) := e ▸ hz'
      by_cases h : Φ.SpecializesToDirection Q δ
      · exact .inr ((s1 Q hQ).2 h)
      · exact .inl ((hπ.ker _ ((c1 _ u hu).1 Q hQ)).1 (by rw [vu Q hQ, if_neg h]))
  · exact mul_mem (const_mem_place₂ P _) (dx_mem_place_of_unramified (xs P h) (hE P (of P h)) (hf.1 P h))
  · have := (g3 ε.1 f (hf.2 ε h)).1
    unfold Fa.fm
    rwa [ei ε h] at this
  obtain ⟨r0, o1⟩ := ord_eq_one_of_ev_dx_ne_zero hξ e1 ((c1 _ f hf).2 δ rfl) f0 f1
  have fz : f ≠ 0 := by rintro rfl; exact r0 (Φ.rs _).zero
  choose s hs using fun v => g1 v f fz
  have l1 := lr f (Function.update s δ.1 1) δ fun v => by
    by_cases e : v = δ.1
    · subst e
      rw [Function.update_self, map_one, one_mul]
      exact ((Φ.rs _).ne_zero_iff (hf.2 δ rfl)).1 r0
    · rw [Function.update_of_ne e]; exact hs v
  have : ∀ ε, Φ.AreEdgeDirections ε δ = (ε = δ) := fun ε => propext ⟨p1 ε, fun h => h ▸ ed_refl Φ _⟩
  simp only [this, finsum_cond_eq_left, Function.update_self, map_one, one_mul, o1] at l1
  obtain ⟨P, hP, o2⟩ : ∃ P, Φ.SpecializesToDirection P δ ∧ ord P f ≠ 0 := by
    by_contra h
    push Not at h
    rw [finsum_eq_zero_of_forall_eq_zero fun P => by by_cases a : Φ.SpecializesToDirection P δ <;> simp [a, h P]] at l1
    omega
  have v0 : CoordinatisedFunctionField.ev P f = 0 := by_contra fun h => o2 ((place_ev_ne_zero_iff P f).1 h).2
  refine ⟨P, hP, fun Q hQ => ?_⟩
  set y := CoordinatisedFunctionField.ev P M.x with hy
  set ρ := T.ρ (Φ.i δ.1) with hρ
  have iy : In O π T (Φ.dw δ) (some y) := xs P hP.1 ▸ hP.1
  obtain ⟨y', e, a1, a2⟩ := (mem_direction_iff_residue_eq hπ hk dA' _).1 (hw ▸ iy)
  obtain rfl := Option.some.inj e
  let S := (finite_places_over_point (M := M) (some y)).toFinset.erase P
  have hS : ∀ P', P' ∈ S ↔ P' ≠ P ∧ CoordinatisedFunctionField.xp P' = some y := fun P' => by simp [S]
  have iS : ∀ P' ∈ S, In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp P') := fun P' h => ((hS P').1 h).2 ▸ iy
  have m1 : ∀ P' ∈ S, u - M.κ (CoordinatisedFunctionField.ev P' u) ∈ Φ.RegionSubring (Φ.dw δ) := fun P' h =>
    sub_mem hu (const_mem_directionRing Φ _ ((c1 _ u hu).1 P' (iS P' h)))
  set g := ∏ P' ∈ S, (u - M.κ (CoordinatisedFunctionField.ev P' u)) with hg
  have mg : g ∈ Φ.B (Φ.dw δ) := (prod_mem m1 : g ∈ Φ.RegionSubring _)
  have eg : ∀ Q : M.FunctionFieldPlace, In O π T (Φ.dw δ) (CoordinatisedFunctionField.xp Q) → CoordinatisedFunctionField.ev Q g = ∏ P' ∈ S, (CoordinatisedFunctionField.ev Q u - CoordinatisedFunctionField.ev P' u) := fun Q h => by
    rw [hg, place_ev_prod₂ Q _ fun P' h' => (m1 P' h').1 Q h]
    exact Finset.prod_congr rfl fun P' _ => by rw [place_ev_sub₂ Q (hu.1 Q h) (const_mem_place₂ Q _), place_ev_const]
  have g1' : π (CoordinatisedFunctionField.ev Q g) = 1 := by
    rw [eg Q hQ.1, hπ.prod _ _ fun P' h => sub_mem ((c1 _ u hu).1 Q hQ.1) ((c1 _ u hu).1 P' (iS P' h))]
    refine Finset.prod_eq_one fun P' h => ?_
    rw [hπ.sub ((c1 _ u hu).1 Q hQ.1) ((c1 _ u hu).1 P' (iS P' h)), vu Q hQ.1, vu P' (iS P' h), if_pos hQ, if_neg, sub_zero]
    exact fun h' => ((hS P').1 h).1 (uq P' P h' hP ((xs P hP.1).trans ((hS P').1 h).2.symm))
  have mgf : g * f ∈ Φ.B (Φ.dw δ) := (mul_mem (S := Subring M.F) mg hf : g * f ∈ Φ.RegionSubring _)
  have κ0 : M.κ ρ ≠ 0 := (map_ne_zero _).2 (ρ0 _)
  have x0 := x_sub_const_ne_zero (M := M) y
  set t := (M.x - M.κ (T.c (Φ.i δ.1))) / M.κ ρ - M.κ ((y - T.c (Φ.i δ.1)) / ρ) with ht
  have et : t = (M.x - M.κ y) / M.κ ρ := by rw [ht, map_div₀, map_sub]; ring
  have vt : ∀ ε, Φ.dw ε = Φ.dw δ → (Φ.R ε.1).valuation t = 1 := fun ε h => by
    have := (Φ.ga ε.1).2 _ a1
    rwa [ei ε h] at this
  have mq : g * f / t ∈ Φ.B (Φ.dw δ) := by
    refine ⟨fun P' h => ?_, fun ε h => ?_⟩
    · rw [et, div_div_eq_mul_div, mul_div_right_comm]
      refine mul_mem (div_x_sub_const_mem_of_unramified (xs P' h) (hE _ (of _ h)) (mgf.1 P' h) fun e => ?_) (const_mem_place₂ _ _)
      rw [place_ev_mul₂ P' (mg.1 _ h) (hf.1 _ h)]
      by_cases e' : P' = P
      · rw [e', v0, mul_zero]
      · rw [eg P' h, Finset.prod_eq_zero ((hS P').2 ⟨e', e ▸ xs P' h⟩) (sub_self _), zero_mul]
    · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, vt ε h, div_one, ValuationSubring.valuation_le_one_iff]
      exact mgf.2 ε h
  have tR : t ∈ Φ.R δ.1 := (ValuationSubring.valuation_le_one_iff _ _).1 (vt δ rfl).le
  have cR := ((Φ.ga δ.1).1 _).2 a1
  have rt : Φ.r δ.1 t = (Φ.F δ.1).x - (Φ.F δ.1).κ ξ := by
    rw [ht, (Φ.rs _).sub (by simpa [ht, hρ] using add_mem tR cR) cR, Φ.tx, Φ.cs _ _ a1, a2]
  have q1 : π (CoordinatisedFunctionField.ev Q (g * f / t)) ≠ 0 := by
    have b := hQ.2 g mg
    rw [g1'] at b
    obtain ⟨b1, b2⟩ := (place_ev_ne_zero_iff δ.2 _).1 (b ▸ one_ne_zero : Φ.ch δ g ≠ 0)
    rw [hQ.2 _ mq, Fa.ch, ((Φ.rs _).div (mgf.2 δ rfl) tR (rt ▸ x_sub_const_ne_zero ξ)).2, (Φ.rs _).mul _ (mg.2 δ rfl) _ (hf.2 δ rfl), rt,
      place_ev_ne_zero_iff, ord_div _ (mul_ne_zero b1 r0) (x_sub_const_ne_zero ξ), ord_mul _ b1 r0, b2, o1, ← e_some hξ, e1]
    exact ⟨div_ne_zero (mul_ne_zero b1 r0) (x_sub_const_ne_zero ξ), rfl⟩
  have w1 := (hπ.ne_zero_iff ((c1 _ _ mq).1 Q hQ.1)).1 q1
  have w2 := (hπ.ne_zero_iff ((c1 _ _ mg).1 Q hQ.1)).1 (g1' ▸ one_ne_zero)
  have id : g * f / t * (M.x - M.κ y) = g * (M.κ ρ * f) := by rw [et]; field_simp
  have xQ := (of Q hQ.1).1
  have ev := congrArg (fun a => O.valuation (CoordinatisedFunctionField.ev Q a)) id
  rw [place_ev_mul₂ Q (mq.1 Q hQ.1) (sub_mem xQ (const_mem_place₂ _ _)), place_ev_mul₂ Q (mg.1 Q hQ.1) (mul_mem (const_mem_place₂ _ _) (hf.1 Q hQ.1)),
    place_ev_mul₂ Q (const_mem_place₂ _ _) (hf.1 Q hQ.1), place_ev_sub₂ Q xQ (const_mem_place₂ _ _), place_ev_const, place_ev_const, map_mul, map_mul _ (CoordinatisedFunctionField.ev Q g),
    w1, w2, one_mul, one_mul] at ev
  exact ev.symm
end ProPGrothendieck.NodalCurveReduction
