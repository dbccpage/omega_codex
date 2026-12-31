import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.CharacterSeparation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}
omit [CharZero k] [IsAlgClosed k] in
theorem chr_alg (p : k[X]) : algebraMap (RatFunc k) M.F (algebraMap k[X] _ p) = aeval M.x p := by
  unfold CoordinatisedFunctionField.x
  rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
theorem chr_aeval (P : M.FunctionFieldPlace) {f : M.F} (hf : f ∈ P.1) (p : k[X]) : aeval f p ∈ P.1 ∧ CoordinatisedFunctionField.ev P (aeval f p) = p.eval (CoordinatisedFunctionField.ev P f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, place_ev_add₂ P hp.1 hq.1, hp.2, hq.2, eval_add]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | monomial n a =>
    rw [aeval_monomial, place_ev_mul₂ P (const_mem_place₂ P a) (pow_mem hf n), place_ev_const, place_ev_pow₂ P hf, eval_monomial]
    exact ⟨mul_mem (const_mem_place₂ P a) (pow_mem hf n), rfl⟩
theorem eval_place_of_ratFuncHasValueAt (P : M.FunctionFieldPlace) {u : RatFunc k} {a : k} (h : RatFuncHasValueAt u (CoordinatisedFunctionField.xp P) a) : algebraMap _ M.F u ∈ P.1 ∧ CoordinatisedFunctionField.ev P (algebraMap _ M.F u) = a := by
  cases e : CoordinatisedFunctionField.xp P with
  | some x =>
    rw [e] at h
    obtain ⟨h1, h2⟩ := (xp_eq_some_iff_mem_and_ev_eq P x).1 e
    have n := chr_aeval P h1 u.num
    have d := chr_aeval P h1 u.denom
    rw [h2] at n d
    have := (isResidueMap_place_ev P).div n.1 d.1 (d.2 ▸ h.1)
    rw [n.2, d.2, ← chr_alg, ← chr_alg, ← map_div₀, RatFunc.num_div_denom] at this
    exact ⟨this.1, this.2.trans h.2.symm⟩
  | none =>
    rw [e] at h
    rw [← valuation_sub_const_lt_one_iff_ev, ← algebraMap_ratFunc_C_eq_const₂, ← map_sub]
    rcases h with h | h
    · simp [h]
    · generalize u - RatFunc.C a = w at h
      have w0 : w ≠ 0 := by rintro rfl; simp at h
      have hx : 1 < P.1.valuation M.x := (xp_eq_none_iff_liesOverInfty P).1 e
      have : P.1.valuation.IsTrivialOn k := ⟨fun a ha => place_valuation_const₂ P ha⟩
      rw [← RatFunc.num_div_denom w, map_div₀, chr_alg, chr_alg, map_div₀,
        valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ hx (RatFunc.num_ne_zero w0),
        valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X _ hx (RatFunc.denom_ne_zero w),
        div_lt_one₀ (pow_pos (zero_lt_one.trans hx) _)]
      exact pow_lt_pow_right₀ hx (by unfold RatFunc.intDegree at h; omega)
theorem prod_eq_of_ratFuncHasValueAt_prod (hN : FunctionAndNormValues₂) (M : CoordinatisedFunctionField k) {ι : Type} (s : Finset ι) (u : ι → RatFunc k) (a : ι → k) {x : Option k} {b : k} (h : ∀ i ∈ s, RatFuncHasValueAt (u i) x (a i))
    (hb : RatFuncHasValueAt (∏ i ∈ s, u i) x b) : ∏ i ∈ s, a i = b := by
  obtain ⟨P, rfl⟩ := exists_place_over_point₄ hN M x
  rw [← (eval_place_of_ratFuncHasValueAt P hb).2, map_prod, place_ev_prod₂ P s fun i hi => (eval_place_of_ratFuncHasValueAt P (h i hi)).1]
  exact Finset.prod_congr rfl fun i hi => (eval_place_of_ratFuncHasValueAt P (h i hi)).2.symm
def CoordinatisedFunctionField.placesOverPoint (M : CoordinatisedFunctionField k) (x : Option k) : Finset M.FunctionFieldPlace := (finite_places_over_point x).toFinset
theorem mem_placesOverPoint_iff {x : Option k} {P : M.FunctionFieldPlace} : P ∈ M.placesOverPoint x ↔ CoordinatisedFunctionField.xp P = x := by simp [CoordinatisedFunctionField.placesOverPoint]
theorem chr_nrm (hN : FunctionAndNormValues₂) {x : Option k} {f : M.F} (hf : ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → f ∈ P.1) :
    RatFuncHasValueAt (Algebra.norm (RatFunc k) f) x (∏ P ∈ M.placesOverPoint x, CoordinatisedFunctionField.ev P f ^ (CoordinatisedFunctionField.e P).toNat) := by
  have := (((hN k M).2 x).2.2 f).1 hf
  rw [finprod_cond_eq_prod_of_cond_iff (t := M.placesOverPoint x) _ fun _ => mem_placesOverPoint_iff.symm] at this
  convert this using 2 with P
  rw [← zpow_natCast, Int.toNat_of_nonneg (by have := one_le_ramificationIndex P; omega)]
theorem chr_reg (hN : FunctionAndNormValues₂) {V : Type} (F : V → CoordinatisedFunctionField k) (s : Finset V) (g : ∀ v, (F v).F) (x : Option k)
    (H : ∀ a, ∃ b, RatFuncHasValueAt (∏ v ∈ s, Algebra.norm (RatFunc k) (g v - (F v).κ a)) x b) : ∀ v ∈ s, ∀ P : (F v).FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → g v ∈ P.1 := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (s.biUnion fun v => ((F v).placesOverPoint x).image fun P => CoordinatisedFunctionField.ev P (g v))
  obtain ⟨b, hb⟩ := H a
  have h1 : ∀ v ∈ s, ∀ P : (F v).FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → g v - (F v).κ a ≠ 0 ∧ (g v - (F v).κ a)⁻¹ ∈ P.1 := fun v hv P hP => by
    by_cases e : g v ∈ P.1
    · have : CoordinatisedFunctionField.ev P (g v - (F v).κ a) ≠ 0 := by
        rw [place_ev_sub₂ P e (const_mem_place₂ P a), place_ev_const, sub_ne_zero]
        exact fun e' => ha (Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_image.2 ⟨P, mem_placesOverPoint_iff.2 hP, e'⟩⟩)
      exact ⟨fun z => this (z ▸ place_ev_zero₂ P), inv_mem_place_of_ev_ne_zero P this⟩
    · have : g v - (F v).κ a ∉ P.1 := fun z => e (by simpa using add_mem z (const_mem_place₂ P a))
      exact ⟨fun z => this (z ▸ zero_mem _), (P.1.mem_or_inv_mem _).resolve_left this⟩
  intro v hv P hP
  subst hP
  have h2 := fun w hw => eval_place_of_ratFuncHasValueAt P (chr_nrm hN fun Q hQ => (h1 w hw Q hQ).2)
  have h3 := eval_place_of_ratFuncHasValueAt P hb
  have h4 := place_ev_mul₂ P (prod_mem fun w hw => (h2 w hw).1) h3.1
  rw [place_ev_prod₂ P s fun w hw => (h2 w hw).1, ← map_prod, ← map_mul, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one (fun w hw => by
      obtain ⟨Q, hQ⟩ := exists_place_over_point₄ hN (F w) (CoordinatisedFunctionField.xp P)
      rw [← map_mul, inv_mul_cancel₀ (h1 w hw Q hQ).1, map_one]), map_one, place_ev_one] at h4
  have h5 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul_eq_one h4.symm) v hv
  rw [(h2 v hv).2] at h5
  have h6 := Finset.prod_ne_zero_iff.1 h5 P (mem_placesOverPoint_iff.2 rfl)
  have h7 := inv_mem_place_of_ev_ne_zero P (fun z => h6 (by rw [z]; exact zero_pow (by have := one_le_ramificationIndex P; omega)))
  simpa using add_mem h7 (const_mem_place₂ P a)
end
section
variable {K k : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field k] [CharZero k] [IsAlgClosed k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {M : CoordinatisedFunctionField K}
  (Φ : Fa O π M T.c T.ρ) {B : Finset K} (hN : FunctionAndNormValues₂) (h2 : GaussValuationsDefectless) (hR : RegionValuesAndResidues) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B)
include hN h2 hR hπ hT
theorem chr_key {w : Option (T.I × k)} {f : M.F} (hf : f ∈ Φ.B w) {a : K} (ha : a ∈ O) :
    ∃ b, (∀ j ξ, rd π T j ξ = w → RatFuncHasValueAt (∏ v with Φ.i v = j, Algebra.norm (RatFunc k) (Φ.r v f - (Φ.F v).κ (π a))) ξ b) ∧
      ∀ x, In O π T w x → ∏ P ∈ M.placesOverPoint x, (CoordinatisedFunctionField.ev P f - a) ^ (CoordinatisedFunctionField.e P).toNat ∈ O ∧ π (∏ P ∈ M.placesOverPoint x, (CoordinatisedFunctionField.ev P f - a) ^ (CoordinatisedFunctionField.e P).toNat) = b := by
  have hv : ∀ x, In O π T w x → RatFuncHasValueAt (Algebra.norm (RatFunc K) (f - M.κ a)) x (∏ P ∈ M.placesOverPoint x, (CoordinatisedFunctionField.ev P f - a) ^ (CoordinatisedFunctionField.e P).toNat) := fun x hx => by
    have := chr_nrm hN (x := x) (f := f - M.κ a) fun P hP => sub_mem (hf.1 P (hP ▸ hx)) (const_mem_place₂ P a)
    convert this using 2 with P hP
    rw [place_ev_sub₂ P (hf.1 P (mem_placesOverPoint_iff.1 hP ▸ hx)) (const_mem_place₂ P a), place_ev_const]
  obtain ⟨b, h1, h3⟩ := (((hR K k O π hπ T B hT).2 w).2.2 (Algebra.norm (RatFunc K) (f - M.κ a))
    fun j => ∏ v with Φ.i v = j, Algebra.norm (RatFunc k) (Φ.r v f - (Φ.F v).κ (π a))).1 (fun j ξ e => by
      have hm : ∀ v, Φ.i v = j → f ∈ Φ.R v := fun v hv => mem_R_of_mem_B_rd Φ hN (ξ := ξ) (by rw [hv, e]; exact hf)
      have hc : ∀ v, M.κ a ∈ Φ.R v := fun v => ((Φ.ga v).1 a).2 ha
      have := ((h2 K k O π hπ M T.I T.c T.ρ Φ (fun j => (hT.ne j).1) j).2.2.2 (f - M.κ a) fun v hv => sub_mem (hm v hv) (hc v)).1
      convert this using 2 with v hv
      rw [(Φ.rs v).sub (hm v (Finset.mem_filter.1 hv).2) (hc v), Φ.cs v a ha]) fun x hx => ⟨_, hv x hx⟩
  exact ⟨b, h1, fun x hx => h3 x _ hx (hv x hx)⟩
theorem chr_one {w : Option (T.I × k)} {f : M.F} (hf : f ∈ Φ.B w) {P : M.FunctionFieldPlace} (hP : In O π T w (CoordinatisedFunctionField.xp P)) : CoordinatisedFunctionField.ev P f ∈ O :=
  chr_int hπ (M.placesOverPoint (CoordinatisedFunctionField.xp P)) (fun Q => CoordinatisedFunctionField.ev Q f) (fun Q => (CoordinatisedFunctionField.e Q).toNat) (fun Q => by have := one_le_ramificationIndex Q; omega)
    (fun a ha => ((chr_key Φ hN h2 hR hπ hT hf ha).choose_spec.2 _ hP).1) P (mem_placesOverPoint_iff.2 rfl)
theorem chr_two {w : Option (T.I × k)} {f : M.F} (hf : f ∈ Φ.B w) {δ : Φ.GaussFamilyDirection} (hδ : Φ.dw δ = w) : Φ.r δ.1 f ∈ δ.2.1 :=
  chr_reg hN Φ.F (Finset.univ.filter fun v => Φ.i v = Φ.i δ.1) (fun v => Φ.r v f) (CoordinatisedFunctionField.xp δ.2) (fun y => by
    obtain ⟨a, ha, rfl⟩ := hπ.sur y
    exact ⟨_, (chr_key Φ hN h2 hR hπ hT hf ha).choose_spec.1 _ _ hδ⟩) δ.1 (by simp) δ.2 rfl
omit hN h2 hR hπ hT
def Fa.oe (j : T.I) (ξ : Option k) : Finset Φ.GaussFamilyDirection := (Finset.univ.filter fun v => Φ.i v = j).sigma fun v => (Φ.F v).placesOverPoint ξ
omit [CharZero K] [IsAlgClosed K] in
theorem mem_edgesOver_iff {j : T.I} {ξ : Option k} {δ : Φ.GaussFamilyDirection} : δ ∈ Φ.oe j ξ ↔ Φ.en δ = (j, ξ) := by simp [Fa.oe, Fa.en, mem_placesOverPoint_iff]
include hN h2 hR hπ hT
theorem chr_mult {j : T.I} {ξ : Option k} {f : M.F} (hf : f ∈ Φ.B (rd π T j ξ)) {x : Option K} (hx : In O π T (rd π T j ξ) x) (c : k) :
    ∑ P ∈ M.placesOverPoint x with π (CoordinatisedFunctionField.ev P f) = c, (CoordinatisedFunctionField.e P).toNat = ∑ δ ∈ Φ.oe j ξ with Φ.ch δ f = c, (CoordinatisedFunctionField.e δ.2).toNat := by
  refine chr_cnt _ _ _ _ _ _ (fun y => ?_) c
  obtain ⟨a, ha, rfl⟩ := hπ.sur y
  obtain ⟨b, h1, h3⟩ := chr_key Φ hN h2 hR hπ hT hf ha
  have hO : ∀ P ∈ M.placesOverPoint x, CoordinatisedFunctionField.ev P f ∈ O := fun P hP => chr_one Φ hN h2 hR hπ hT hf (mem_placesOverPoint_iff.1 hP ▸ hx)
  have h4 := (h3 x hx).2
  rw [hπ.prod _ _ fun P hP => pow_mem (sub_mem (hO P hP) ha) _] at h4
  have hr : ∀ v, Φ.i v = j → ∀ Q : (Φ.F v).FunctionFieldPlace, CoordinatisedFunctionField.xp Q = ξ → Φ.r v f ∈ Q.1 := fun v hv Q hQ =>
    chr_two Φ hN h2 hR hπ hT hf (δ := ⟨v, Q⟩) (by unfold Fa.dw; rw [hv, hQ])
  have h5 := prod_eq_of_ratFuncHasValueAt_prod hN ⟨RatFunc k⟩ _ _ _ (fun v hv => chr_nrm hN fun Q hQ => sub_mem (hr v (Finset.mem_filter.1 hv).2 Q hQ) (const_mem_place₂ Q (π a))) (h1 j ξ rfl)
  rw [Fa.oe, Finset.prod_sigma]
  convert h4.trans h5.symm using 2 with P hP v hv
  · rw [hπ.pow (sub_mem (hO P hP) ha), hπ.sub (hO P hP) ha]
  · refine Finset.prod_congr rfl fun Q hQ => ?_
    rw [place_ev_sub₂ Q (hr v (Finset.mem_filter.1 hv).2 Q (mem_placesOverPoint_iff.1 hQ)) (const_mem_place₂ Q _), place_ev_const]; rfl
theorem exists_indicator_of_character_on_places {w : Option (T.I × k)} {x : Option K} (hx : In O π T w x) (ψ : Φ.RegionSubring w →+* k) (hψ : ∀ a (ha : a ∈ O), ψ ⟨M.κ a, const_mem_directionRing Φ w ha⟩ = π a) :
    ∃ b : Φ.RegionSubring w, (∀ ε, Φ.dw ε = w → Φ.ch ε b = if ∀ f : Φ.RegionSubring w, Φ.ch ε f = ψ f then 1 else 0) ∧
      ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x → π (CoordinatisedFunctionField.ev P b) = if ∀ f : Φ.RegionSubring w, π (CoordinatisedFunctionField.ev P f) = ψ f then 1 else 0 := by
  have : Finite {ε // Φ.dw ε = w} := finite_dw_fibre Φ hN w
  have : Finite {P : M.FunctionFieldPlace // CoordinatisedFunctionField.xp P = x} := finite_places_over_point x
  obtain ⟨b, -, hb⟩ := chr_sep (ι := {ε // Φ.dw ε = w} ⊕ {P : M.FunctionFieldPlace // CoordinatisedFunctionField.xp P = x})
    (Sum.elim (fun ε => Φ.chH hN ε.1 ε.2 fun f hf => chr_two Φ hN h2 hR hπ hT hf ε.2)
      fun P => Φ.evH hN hπ P.1 (P.2.symm ▸ hx) fun f hf => chr_one Φ hN h2 hR hπ hT hf (P.2.symm ▸ hx)) ψ fun y => by
    obtain ⟨a, ha, rfl⟩ := hπ.sur y
    refine ⟨_, hψ a ha, ?_⟩
    rintro (ε | P)
    · exact ch_const_eq_residue Φ hN ε.1 ha
    · exact congrArg π (place_ev_const P.1 a)
  refine ⟨b, fun ε h => ?_, fun P h => ?_⟩
  · have := hb (.inl ⟨ε, h⟩)
    simp only [RingHom.ext_iff] at this
    convert this <;> rfl
  · have := hb (.inr ⟨P, h⟩)
    simp only [RingHom.ext_iff] at this
    convert this <;> rfl
theorem chr_sum {j : T.I} {ξ : Option k} {x : Option K} (hx : In O π T (rd π T j ξ) x) (ψ : Φ.RegionSubring (rd π T j ξ) →+* k) (hψ : ∀ a (ha : a ∈ O), ψ ⟨M.κ a, const_mem_directionRing Φ _ ha⟩ = π a) :
    ∑ P ∈ M.placesOverPoint x with ∀ f : Φ.RegionSubring (rd π T j ξ), π (CoordinatisedFunctionField.ev P f) = ψ f, CoordinatisedFunctionField.e P = ∑ δ ∈ Φ.oe j ξ with ∀ f : Φ.RegionSubring (rd π T j ξ), Φ.ch δ f = ψ f, CoordinatisedFunctionField.e δ.2 := by
  obtain ⟨b, h3, h4⟩ := exists_indicator_of_character_on_places Φ hN h2 hR hπ hT hx ψ hψ
  have := congrArg (Nat.cast : ℕ → ℤ) (chr_mult Φ hN h2 hR hπ hT b.2 hx 1)
  simp only [Nat.cast_sum, fun P : M.FunctionFieldPlace => Int.toNat_of_nonneg (zero_le_one.trans (one_le_ramificationIndex P)),
    fun δ : Φ.GaussFamilyDirection => Int.toNat_of_nonneg (zero_le_one.trans (one_le_ramificationIndex δ.2))] at this
  convert this using 2
  · exact Finset.filter_congr fun P hP => by rw [h4 P (mem_placesOverPoint_iff.1 hP)]; simp
  · exact Finset.filter_congr fun δ hδ => by rw [h3 δ (dw_eq_rd_of_en_eq Φ ((mem_edgesOver_iff Φ).1 hδ))]; simp
end
theorem chr_of_nrm_ga1_ga2_reg : FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussValuationsDefectless → RegionValuesAndResidues → CharacterMultisetStatement := by
  intro hN _ h2 hR K _ _ _ k _ _ _ O π hπ T B M Φ hT _
  refine ⟨fun w f hf => ⟨fun P hP => chr_one Φ hN h2 hR hπ hT hf hP, fun δ hδ => chr_two Φ hN h2 hR hπ hT hf hδ⟩, fun P j ξ hP => ?_, fun δ => ⟨?_, fun x hx => ?_⟩⟩
  · have := chr_sum Φ hN h2 hR hπ hT hP (Φ.evH hN hπ P hP fun f hf => chr_one Φ hN h2 hR hπ hT hf hP) fun a _ => congrArg π (place_ev_const P a)
    have h0 := this ▸ Finset.sum_pos (fun Q _ => zero_lt_one.trans_le (one_le_ramificationIndex Q)) ⟨P, Finset.mem_filter.2 ⟨mem_placesOverPoint_iff.2 rfl, fun _ => rfl⟩⟩
    obtain ⟨δ, hδ⟩ := Finset.nonempty_of_sum_ne_zero h0.ne'
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hδ
    have e := (mem_edgesOver_iff Φ).1 h3
    have e' := dw_eq_rd_of_en_eq Φ e
    exact ⟨δ, e, e' ▸ hP, fun f hf => (h4 ⟨f, e' ▸ hf⟩).symm⟩
  · obtain ⟨x, hx⟩ := ((hR K k O π hπ T B hT).2 (Φ.dw δ)).1
    obtain ⟨b, h3, -⟩ := exists_indicator_of_character_on_places Φ hN h2 hR hπ hT hx (Φ.chH hN δ rfl fun f hf => chr_two Φ hN h2 hR hπ hT hf rfl) fun a ha => ch_const_eq_residue Φ hN δ ha
    refine ⟨b, b.2, fun ε hε => (h3 ε hε).trans (if_congr ⟨fun h => ⟨hε, fun f hf => h ⟨f, hε ▸ hf⟩⟩, fun h f => (h.symm.2 f f.2).symm⟩ rfl rfl)⟩
  · have := chr_sum Φ hN h2 hR hπ hT (j := Φ.i δ.1) (ξ := CoordinatisedFunctionField.xp δ.2) hx (Φ.chH hN δ rfl fun f hf => chr_two Φ hN h2 hR hπ hT hf rfl) fun a ha => ch_const_eq_residue Φ hN δ ha
    refine (finsum_cond_eq_sum_of_cond_iff _ fun {P} _ => ?_).trans (this.trans (finsum_cond_eq_sum_of_cond_iff _ fun {ε} _ => ?_).symm)
    · rw [Finset.mem_filter, mem_placesOverPoint_iff]
      exact and_congr_right fun e => ⟨fun h f => h.2 f f.2, fun h => ⟨e ▸ hx, fun f hf => h ⟨f, hf⟩⟩⟩
    · rw [Finset.mem_filter, mem_edgesOver_iff]
      exact and_congr_right fun e => ⟨fun h f => h.2 f (h.1 ▸ f.2), fun h => ⟨dw_eq_of_en_eq Φ e, fun f hf => h ⟨f, (dw_eq_of_en_eq Φ e ▸ hf : f ∈ Φ.B (Φ.dw δ))⟩⟩⟩
end ProPGrothendieck.NodalCurveReduction
