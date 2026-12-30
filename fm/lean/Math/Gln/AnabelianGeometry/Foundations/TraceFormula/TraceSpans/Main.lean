import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceSpans.SmallTerms
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem key_eventually_mean_mem_traceSpan [Fact C.p.Prime] {j} (gr : Gram) (ho : OrthogonalityOnCurve) (xi : ConjugateInductionRestriction) (pr : VirtualProductForAll) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (am : ∀ S', S ⊆ S' → S'.Finite → PointsAndPlaces l ka C S' ∧ Mrg l C S')
    (hsq : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) (o2 : CuspFormOrthogonality l ka C S sq) (cl : CuspidalClosureProperties l ka S sq) (rs : RankinSelbergProperties₂ l ka C S j sq) (cp : CuspidalPointCount l ka C S j sq) {k}
    (ih : ∀ k' < k, ∀ B : Sat ka K (PadicAlgCl l), Cusp k' sq S B → eventuallyInPureSimpleTraceSpan C l (B.av C)) {A : Sat ka K (PadicAlgCl l)} (hA : Cusp k sq S A) :
    ∃ (S' : ValuationSubringSet K) (N : ℕ) (T : Fin N → Sys C l S'), S ⊆ S' ∧ S'.Finite ∧ IsSimplePureDistinctList T ∧ ∀ (io : PadicAlgCl l →+* ℂ) (F : Filter ℕ), F ≤ atTop →
      (∀ B : Sat ka K (PadicAlgCl l), Cusp k sq S B → ∀ ε, 0 < ε → ∀ᶠ n in F, hasSmallSquareSumOnSparseSets C S io B ε n) → ∀ᶠ n in F, A.av C n ∈ traceSpanOfDvdDegree T n := by
  obtain ⟨b, N, M, w, g, A₁, c₁, A₂, c₂, hb, hw, g1, -, g2, a1, a2, H⟩ := cp k A hA
  obtain ⟨S₁, N₁, R, Pp, F, p1, p2, p3, -, p4, -, p7⟩ := pr l ka K C S j 2 b g h hl hb g1 g2
  obtain rfl := p4 le_rfl
  have av := (am S subset_rfl h.2.2.2.2.1).1
  have av1 := (am S₁ p1 p2).1
  obtain ⟨S', N', T, s1, s2, hT, t1⟩ := exists_common_list_mem_traceSpanOfDvdDegree (fun S' x y => am S' (p1.trans x) y) p2 (ι := (Fin b × Fin N₁) ⊕ Fin M)
    (Sum.elim (fun r n x => (R r.2).tr n (th C r.1 x)) fun i => (A₂ i).av C) (by
      rintro (r | i)
      · obtain ⟨R', x, -, y⟩ := exists_simple_pure_tr_eq_tr_frobeniusTwist xi (admissible_of_subset_of_finite h p1 p2) hl av1 _ (p3.1 r.2) r.1
        exact eventuallyInPureSimpleTraceSpan_of_tr_eq p2 R' x _ y
      · obtain ⟨k', x, y⟩ := a2 i
        exact ih k' x _ y)
  have s0 := p1.trans s1
  have av' := (am S' s0 s2).1
  refine ⟨S', N', T, s0, s2, hT, fun io F hF sm => ?_⟩
  obtain ⟨Z, -, z2⟩ := exists_finset_rationalChartPoints_sdiff_subset (S' := S') h av s2
  have hc : ∀ i : Option (Fin N), Cusp k sq S (i.elim A A₁) := by rintro (_ | i); exacts [hA, (a1 i).1]
  filter_upwards [gram_coeff_eq_zero_of_sum_inv_trace_eq_zero gr h av hsq o2 cl rs (fun i : Option (Fin N) => i.elim A A₁) hc none (by rintro (_ | i) x; exacts [rfl, absurd x (a1 i).2]) io F hF fun i => sm _ (hc i),
    hF t1, hF (eventually_ge_atTop 1), hF (eventually_ge_atTop Z.card), hF (system_traces_independent_off_small_set ho (admissible_of_subset_of_finite h s0 s2) hl av' T hT io (2 * (N + 1)) 0)] with n b1 b2 hn b3 b4
  rcases b1 with b1 | b1
  · exact mem_traceSpanOfSystems_congr (zero_mem _) fun x hx => b1 x (XQ_antitone s0 hx)
  have w0 : (w : PadicAlgCl l) ≠ 0 := by exact_mod_cast (by omega : w ≠ 0)
  obtain ⟨φ, f1, f2⟩ : ∃ φ : ClosureCoordinateTuple C → ClosureCoordinateTuple C → PadicAlgCl l, (∀ y, φ y ∈ traceSpanOfDvdDegree T n) ∧ ∀ x ∈ RationalChartPoints C S' n, ∀ y ∈ RationalChartPoints C S' n, Prim C n y → Apart C x y →
      w * A.av C n x * A.inv.av C n y + ∑ i, c₁ i * (A₁ i).av C n x * (A₁ i).inv.av C n y = φ y x := by
    refine ⟨_, fun y => sub_mem (sum_mul_mem_traceSpanOfSystems Finset.univ (fun r : Fin b × (Fin 2 → Fin N₁) => j (exponentialPolynomialValue (Pp r.2) (n / Finset.univ.lcm fun i => (R (r.2 i)).c)) * (R (r.2 1)).tr n y) _
      fun r _ => b2 (.inl (r.1, r.2 0))) (sum_mul_mem_traceSpanOfSystems Finset.univ (fun i => ∑ i', c₂ n i i' * (A₂ i').inv.av C n y) _ fun i _ => b2 (.inr i)), fun x hx y hy d1 d2 => ?_⟩
    rw [← sub_eq_iff_eq_add.2 (H n hn x (XQ_antitone s0 hx) y (XQ_antitone s0 hy) d1 d2), Pi.sub_apply, Finset.sum_range, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [p7 n hn _ (by simp [frobeniusTwist_mem_rationalChartPoints av1 hn (XQ_antitone s1 hx), XQ_antitone s1 hy]) (by simp)]
      exact Finset.sum_congr rfl fun I _ => by simp; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun I _ => by simp; ring
  have loc : ∀ x₀ ∈ RationalChartPoints C S' n, ∃ ψ ∈ traceSpanOfDvdDegree T n, ∃ D : Finset (ClosureCoordinateTuple C), D.card ≤ (N + 1) * n ∧ x₀ ∉ D ∧ ∀ x ∈ RationalChartPoints C S' n, x ∉ D → A.av C n x = ψ x := by
    intro x₀ hx₀
    have := b1 ((rationalPointFinset C S n).filter fun y => ¬ (y ∈ RationalChartPoints C S' n ∧ Prim C n y ∧ Apart C y x₀ ∧ Apart C x₀ y)) (Finset.filter_subset _ _) (by
      have nb := card_filter_not_apart_le hn (rationalPointFinset C S n) (fun y hy => (mem_rationalPointFinset av hn).1 hy) x₀ ((mem_rationalPointFinset av hn).2 (XQ_antitone s0 hx₀))
      refine (Finset.card_le_card fun y hy => ?_).trans ((Finset.card_union_le Z _).trans ((add_le_add b3 nb).trans (by omega)))
      simp only [Finset.mem_filter, Finset.mem_union] at hy ⊢
      have := z2 n hn y ((mem_rationalPointFinset av hn).1 hy.1.1)
      tauto)
    obtain ⟨s, y, c, e1, e2, e3⟩ := exists_combination_eq_ite_card_le (fun (i : Option (Fin N)) y => (i.elim A A₁).inv.av C n y) none {y | y ∈ RationalChartPoints C S' n ∧ Prim C n y ∧ Apart C y x₀ ∧ Apart C x₀ y}
      fun u hu => this u fun y hy => hu y (by simp only [Finset.mem_sdiff, Finset.mem_filter] at hy; exact by_contra fun x => hy.2 ⟨hy.1, x⟩)
    refine ⟨_, sum_mul_mem_traceSpanOfSystems s (fun v => c v / (w : PadicAlgCl l)) _ fun v _ => f1 (y v), s.biUnion fun v => (rationalPointFinset C S' n).filter fun x => ¬ (Apart C (y v) x ∧ Apart C x (y v)),
      (Finset.card_biUnion_le_card_mul _ _ n fun v hv => card_filter_not_apart_le hn _ (fun y hy => (mem_rationalPointFinset av' hn).1 hy) _ ((mem_rationalPointFinset av' hn).2 (e2 v hv).1)).trans
        (Nat.mul_le_mul_right _ (by simpa using e1)), ?_, fun x hx hD => ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_filter]
      rintro ⟨v, hv, -, x⟩
      exact x (e2 v hv).2.2
    · have : ∀ v ∈ s, c v / w * φ (y v) x = A.av C n x * (c v * A.inv.av C n (y v)) + ∑ i, c₁ i / w * (A₁ i).av C n x * (c v * (A₁ i).inv.av C n (y v)) := fun v hv => by
        rw [← f2 x hx _ (e2 v hv).1 (e2 v hv).2.1 (by_contra fun z => hD (Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨(mem_rationalPointFinset av' hn).2 hx, fun u => z u.2⟩⟩)), mul_add, Finset.mul_sum]
        congr 1
        · field_simp
        · exact Finset.sum_congr rfl fun _ _ => by ring
      have u1 := e3 none
      have u2 := fun i => e3 (some i)
      simp only [Option.elim, if_true, reduceCtorEq, if_false] at u1 u2
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_comm]
      simp only [← Finset.mul_sum, u1, u2]; simp
  by_cases ne : ∃ x, x ∈ RationalChartPoints C S' n
  swap; · exact mem_traceSpanOfSystems_congr (zero_mem _) fun x hx => absurd ⟨x, hx⟩ ne
  obtain ⟨x₁, hx₁⟩ := ne
  obtain ⟨ψ, d1, D, d2, -, d3⟩ := loc x₁ hx₁
  refine mem_traceSpanOfSystems_congr d1 fun x hx => ?_
  obtain ⟨ψ', d1', D', d2', d4, d3'⟩ := loc x hx
  obtain ⟨μ, m1, m2⟩ := sub_mem d1' d1
  have := b4 (D ∪ D') ((Finset.card_union_le _ _).trans (by nlinarith)) μ fun y hy hD => by
    have hy := (mem_rationalPointFinset av' hn).1 hy
    rw [Finset.mem_union, not_or] at hD
    rw [← m2 y hy, Pi.sub_apply, ← d3 y hy hD.1, ← d3' y hy hD.2, sub_self]
  rw [d3' x hx d4, ← sub_eq_zero, ← Pi.sub_apply, m2 x hx]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  by_cases z : (T ρ).c ∣ n
  · simp [this ρ z]
  · simp [m1 ρ z]
theorem j4w_holds : J4w := by
  intro oc ke ks pr rs o2 cl cp l _ ka K _ _ _ C _ S j sq h hl hsq
  obtain ⟨e0⟩ := nonempty_padicAlgCl_ringEquiv_complex₂ oc j
  obtain ⟨-, -, -, -, -, nw, gr, -⟩ := ke
  obtain ⟨-, hav, hmg, xi, -, -, ho, -⟩ := ks
  have am : ∀ S', S ⊆ S' → S'.Finite → PointsAndPlaces l ka C S' ∧ Mrg l C S' := fun S' x y =>
    ⟨hav l ka K C S' j sq (admissible_of_subset_of_finite h x y) hl hsq, hmg l ka K C S' j sq (admissible_of_subset_of_finite h x y) hl hsq⟩
  have av := hav l ka K C S j sq h hl hsq
  have rs := rs l ka K C S j sq h hl hsq
  have o2 := o2 l ka K C S j sq h hl hsq
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have key := fun A hA => key_eventually_mean_mem_traceSpan (k := k) (A := A) gr ho xi pr h hl am hsq o2 (cl l ka K C S j sq h hl hsq) rs (cp l ka K C S j sq h hl hsq) (fun k' hk B hB => by
    obtain ⟨S', N, n₀, R, mu, -, a, b, -, c⟩ := ih k' hk B hB
    exact ⟨S', N, R, a, b.1, (eventually_ge_atTop n₀).mono fun n hn => ⟨mu n, by simp, c n hn⟩⟩) hA
  choose S' N T s1 s2 hT H using key
  have un : ∀ A hA (V : P ka K), V.1 ∉ S' A hA → ∀ a ∈ A V, ∀ io : PadicAlgCl l →+* ℂ, ‖io a‖ = 1 := by
    intro A hA V hV
    have av' := (am _ (s1 A hA) (s2 A hA)).1
    have hV' : V.1 ∉ S := fun x => hV (s1 A hA x)
    suffices x : ∀ io : PadicAlgCl l →+* ℂ, ∀ a ∈ A V, ‖io a‖ ≤ 1 by
      intro a ha io
      obtain ⟨u1, u2⟩ := rs.2.1 k A hA V hV'
      have : io a⁻¹ ∈ (A V).map fun a => conj (io a) := by rw [u2 io]; exact Multiset.mem_map_of_mem (fun a => io a⁻¹) ha
      obtain ⟨b, hb, e⟩ := Multiset.mem_map.1 this
      have y := x io b hb
      rw [← Complex.norm_conj, e, map_inv₀, norm_inv, inv_le_one₀ (by simpa using (u1 a ha).2)] at y
      exact le_antisymm (x io a ha) y
    intro io a ha
    obtain ⟨M, hM⟩ := exists_bound_coeff_of_trace_eq_sum ho h hl av av' (s1 A hA) (s2 A hA) hsq o2 hA _ (hT A hA) io
    obtain ⟨C', hC⟩ := nw k (∑ ρ, M * (T A hA ρ).d)
    obtain ⟨z, hz, s, z1, z2⟩ := av'.2.1 V hV
    have dg := FunctionFieldLFunctionRoots₂.one_le_place_deg h.2.2.2.1 V
    have nb : (atTop ⊓ 𝓟 {e : ℕ | e.Prime}).NeBot := frequently_mem_iff_neBot.1 (frequently_atTop.2 fun n => let ⟨p, a, b⟩ := Nat.exists_infinite_primes n; ⟨p, a, b⟩)
    have ev : ∀ i ∈ Finset.Icc 1 k, ∀ᶠ e in atTop ⊓ 𝓟 {e : ℕ | e.Prime}, ‖io (psm (A V) (i * e))‖ ≤ ∑ ρ, M * (T A hA ρ).d := by
      intro i hi
      have p : 1 ≤ V.deg * i := Nat.mul_pos dg (Finset.mem_Icc.1 hi).1
      have hF : map (V.deg * i * ·) (atTop ⊓ 𝓟 {e : ℕ | e.Prime}) ≤ atTop :=
        (tendsto_atTop_mono (fun e => Nat.le_mul_of_pos_left e p) tendsto_id).mono_left inf_le_left
      have := ((H A hA io _ hF fun B hB ε hε => eventually_prime_hasSmallSquareSumOnSparseSets av hsq rs hB io _ p ε hε).and (hF hM)).and (hF (eventually_ge_atTop 1))
      rw [eventually_map] at this
      filter_upwards [this] with e ⟨⟨⟨μ, m1, m2⟩, m3⟩, hn⟩
      have hz' : z ∈ RationalChartPoints C (S' A hA) (V.deg * i * e) := by rw [mul_assoc]; exact ((av'.1 _ dg).2 z hz).2.1 _
      have := m2 z hz'
      rw [av_eq_powerSum h _ _ z1 V z2, show V.deg * i * e / V.deg = i * e by rw [mul_assoc, Nat.mul_div_cancel_left _ dg]] at this
      rw [this, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
      rw [map_mul, norm_mul]
      exact mul_le_mul (m3 μ m1 m2 ρ) (norm_trace_le_rank_of_pure av' _ ((hT A hA).1 ρ).2 io hn hz') (norm_nonneg _) ((norm_nonneg _).trans (m3 μ m1 m2 ρ))
    by_contra! x
    obtain ⟨e, e1, e2⟩ := (((Finset.eventually_all _).2 ev).and (((tendsto_pow_atTop_atTop_of_one_lt x).eventually_gt_atTop C').filter_mono inf_le_left)).exists
    have := hC ((A V).map fun a => io a ^ e) (by simpa using card_satake_eq_of_cusp hA hV') (fun i i1 i2 => by
      simpa [psm, map_multiset_sum, ← pow_mul, mul_comm] using e1 i (Finset.mem_Icc.2 ⟨i1, i2⟩)) _ (Multiset.mem_map_of_mem _ ha)
    rw [norm_pow] at this
    linarith
  intro A hA
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 (H A hA e0 atTop le_rfl fun B hB ε hε => eventually_hasSmallSquareSumOnSparseSets_of_norm_eq_one h av hsq rs hB _ (s2 B hB) (fun V hV a ha => un B hB V hV a ha _) ε hε)
  choose! mu _ m2 using hn
  exact ⟨_, _, n₀, T A hA, mu, s1 A hA, s2 A hA, hT A hA, un A hA, m2⟩
end PadicSections.G.FunctionFieldLanglands
