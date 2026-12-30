import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2

theorem exists_addChar_ne_one_of_isAlgClosed (ka Om : Type) [Field ka] [Finite ka] [Field Om] [CharZero Om] [IsAlgClosed Om] : ∃ ψ : AddChar ka Om, ψ ≠ 1 := by
  have h : ringChar Om ≠ ringChar ka := by
    rw [ringChar.eq_zero]; exact (CharP.ringChar_ne_zero_of_finite ka).symm
  let c := AddChar.FiniteField.primitiveChar ka Om h
  have : FiniteDimensional Om (CyclotomicField c.n Om) := IsCyclotomicExtension.finiteDimensional {(c.n : ℕ)} Om _
  let f : CyclotomicField c.n Om →ₐ[Om] Om := IsAlgClosed.lift
  refine ⟨(f : CyclotomicField c.n Om →* Om).compAddChar c.char, fun e => c.prim one_ne_zero ?_⟩
  ext x
  have := DFunLike.congr_fun e x
  apply f.toRingHom.injective
  simpa using this

theorem mem_range_of_isIntegral_pow_mul {Om : Type} [Field Om] [CharZero Om] (j : HR.Qb →+* Om) {q : ℕ} (hq : q ≠ 0) {n : ℕ} {a : Om}
    (h : IsIntegral ℤ ((q : Om) ^ n * a)) : a ∈ j.range := by
  let _ := j.toAlgebra
  have h2 : IsIntegral HR.Qb ((q : Om) ^ n * a) := h.tower_top
  obtain ⟨b, hb⟩ := minpoly.mem_range_of_degree_eq_one HR.Qb _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h2))
  have hb' : j b = (q : Om) ^ n * a := hb
  have : (q : Om) ≠ 0 := Nat.cast_ne_zero.2 hq
  exact ⟨b / (q : HR.Qb) ^ n, by rw [map_div₀, hb', map_pow, map_natCast]; field_simp⟩

theorem exists_finiteDimensional_preimage {Om : Type} [Field Om] [CharZero Om] (j : HR.Qb →+* Om) (E : IntermediateField ℚ Om) [FiniteDimensional ℚ E] :
    ∃ E' : IntermediateField ℚ HR.Qb, FiniteDimensional ℚ E' ∧ ∀ x, j x ∈ E → x ∈ E' := by
  refine ⟨E.comap j.toRatAlgHom, ?_, fun x hx => hx⟩
  let f : E.comap j.toRatAlgHom →+ E := ⟨⟨fun x => ⟨j x.1, x.2⟩, Subtype.ext (by simp)⟩, fun x y => Subtype.ext (by simp)⟩
  exact FiniteDimensional.of_injective f.toRatLinearMap fun x y e => Subtype.ext (j.injective (congrArg Subtype.val e))

theorem finsum_eq_finsum_ncard_fiber_mul {Z Y : Type} (X : Set Z) (hX : X.Finite) (p : Z → Prop) (q : Y → Prop) (pl : Z → Y) (d : Y → ℕ) (F : Z → ℝ) (f : Y → ℝ)
    (h1 : ∀ z ∈ X, p z ↔ q (pl z)) (h2 : ∀ z ∈ X, F z = f (pl z)) (h3 : ∀ y, q y → d y ≠ 0 ∧ {z ∈ X | pl z = y}.ncard = d y) :
    ∑ᶠ z ∈ {z ∈ X | p z}, F z = ∑ᶠ (y) (_ : q y), (d y : ℝ) * f y := by
  lift X to Finset Z using hX
  have e1 : {z ∈ (X : Set Z) | p z} = ↑(X.filter p) := by ext; simp
  have e2 : ∀ y, q y ↔ y ∈ (X.filter p).image pl := fun y => by
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun h => ?_, fun ⟨z, hz, e⟩ => e ▸ (h1 z hz.1).1 hz.2⟩
    obtain ⟨z, hz, e⟩ := Set.nonempty_of_ncard_ne_zero ((h3 y h).2.trans_ne (h3 y h).1)
    exact ⟨z, ⟨hz, (h1 z hz).2 (e ▸ h)⟩, e⟩
  rw [e1, finsum_mem_coe_finset, finsum_cond_eq_sum_of_cond_iff _ (t := (X.filter p).image pl) fun _ => e2 _,
    Finset.sum_congr rfl fun z hz => h2 z (Finset.mem_filter.1 hz).1, Finset.sum_comp]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hq := (e2 y).2 hy
  rw [nsmul_eq_mul, ← (h3 y hq).2, ← Set.ncard_coe_finset]
  congr 3
  ext z
  simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (h1 z h.1).2 (h.2 ▸ hq)⟩, h.2⟩⟩

theorem rankin_selberg_implication_holds : RankinSelbergImplication := by
  intro wd r0 r3 js ms xp l _ ka K _ _ _ C _ S j sq ok hl hsq
  obtain ⟨⟨V₀, hV₀⟩, pl, hpl, hx⟩ := xp l ka K C S j sq ok hl hsq
  obtain ⟨hp, hc, hf, ff, hS, -⟩ := ok
  obtain ⟨g, K0, om, w⟩ := wd ka K ff
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one_of_isAlgClosed ka (PadicAlgCl l)
  have fr : IsGlobalCharacterFrame ka K (PadicAlgCl l) g K0 om ψ := ⟨hf, ff, inferInstance, inferInstance, w, hψ⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (P ka K), ∀ V, V ∈ T ↔ V.1 ∈ S :=
    ⟨(hS.preimage (f := fun V : P ka K => V.1) Subtype.val_injective.injOn).toFinset, fun V => Set.Finite.mem_toFinset _⟩
  have hs : ∀ V : P ka K, V.1 ∈ sS T ↔ V.1 ∈ S := fun V => ⟨fun ⟨z, a, b⟩ => b ▸ (hT z).1 a, fun h => ⟨V, (hT V).2 h, rfl⟩⟩
  have ne : T.Nonempty := ⟨V₀, (hT _).2 hV₀⟩
  rw [← hc] at hsq
  have hq : Nat.card ka ≠ 0 := Nat.card_pos.ne'
  have cu : ∀ {k A}, Cusp (ka := ka) k sq S A → Cusp k sq (sS T) A := fun ⟨a, φ, N, b, c, d⟩ => ⟨a, φ, N, b, c, fun V h => d V (mt (hs V).2 h)⟩
  refine ⟨fun k A h => ?_, fun k A h V hV => ?_, fun k k' A A' h h' => ?_, fun k A h io n₀ ε hn hε => ⟨fun V hV => ?_, ?_⟩⟩
  · obtain ⟨E, fd, hE⟩ := (r0 ka K _ g K0 om ψ k fr sq T A hsq ne (cu h)).2
    obtain ⟨E', fd', hE'⟩ := @exists_finiteDimensional_preimage _ _ _ j E fd
    refine ⟨E', C.f * k, fd', fun V hV => ?_⟩
    obtain ⟨-, b, c, -⟩ := hE V (mt (hT V).1 hV)
    have eA : A V = ((A V).map (Function.invFun j)).map j := by
      rw [Multiset.map_map]
      exact (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun a ha => (Function.invFun_eq (mem_range_of_isIntegral_pow_mul j hq (c a ha).1)).symm)
    generalize (A V).map (Function.invFun j) = A' at eA
    rw [eA] at b c
    refine ⟨A', eA, fun i => hE' _ ?_, fun a ha => ?_⟩
    · have : j (A'.esymm i) = (A'.map j).esymm i := by
        simp [Multiset.esymm, map_multiset_sum, map_multiset_prod, Multiset.powersetCard_map]
      rw [this]; exact b i
    · have := c _ (Multiset.mem_map_of_mem j ha)
      rw [hc, Nat.cast_pow, ← pow_mul, ← mul_assoc] at this
      exact ⟨(isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by simpa using this.1),
        (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by simpa using this.2)⟩
  · obtain ⟨E, -, hE⟩ := (r0 ka K _ g K0 om ψ k fr sq T A hsq ne (cu h)).2
    obtain ⟨o, -, c, d⟩ := hE V (mt (hT V).1 hV)
    exact ⟨fun a ha => ⟨mem_range_of_isIntegral_pow_mul j hq (c a ha).1, fun e => o.isUnit.ne_zero (Multiset.prod_eq_zero (e ▸ ha))⟩, d⟩
  · have := r3 ka K _ g K0 om ψ k fr sq T A hsq ne (cu h) k' A' (cu h')
    simp only [IsRankinSelbergRootsPoles, Sat.IsPartialLFunction₄, Sat.sn, hs] at this ⊢
    exact this
  · exact js ka K _ g K0 om ψ k fr sq T A hsq ne (cu h) io V (mt (hT V).1 hV)
  · obtain ⟨e₀, H⟩ := ms ka K _ g K0 om ψ k fr sq T A hsq ne (cu h) io n₀ ε hn hε
    refine ⟨e₀, fun e pe he => ?_⟩
    have H := H e pe he
    have hn : 1 ≤ n₀ * e := Nat.mul_pos hn pe.pos
    generalize n₀ * e = n at H hn ⊢
    obtain ⟨x1, x2, x3⟩ := hx n hn
    have nq : ‖io sq‖ ^ (2 * n) = (Nat.card ka : ℝ) ^ n := by
      rw [pow_mul, ← norm_pow, ← map_pow, hsq, map_natCast, Complex.norm_natCast]
    have av : ∀ z ∈ RationalChartPoints C S n, A.av C n z = psm (A (pl z)) (n / (pl z).deg) := fun z hz => by
      obtain ⟨⟨s, o, -⟩, -⟩ := hz
      have ex : ∃ V : P ka K, ∃ s, ValuationLiesOverPoint C s z ∧ HE.below s = V.1 := ⟨pl z, s, o, hpl z s o⟩
      obtain ⟨s', o', e'⟩ := ex.choose_spec
      have : ex.choose = pl z := Subtype.ext (e'.symm.trans (hpl z s' o'))
      rw [Sat.av, dif_pos ex, this]
    rw [nq]
    refine ⟨le_of_eq_of_le ?_ H.1, fun z hz => ?_⟩
    · refine finsum_eq_finsum_ncard_fiber_mul _ x1 _ _ pl (fun V => V.deg) _ (fun V => ‖io (psm (A V) (n / V.deg))‖ ^ 2) (fun z hz => ?_) (fun z hz => by rw [av z hz])
        fun V hV => ⟨(Nat.pos_of_dvd_of_pos hV.2.1 hn).ne', x3 V (mt (hT V).2 hV.1) hV.2.1⟩
      obtain ⟨a, b, c⟩ := x2 z hz
      exact ⟨fun h => ⟨mt (hT _).1 a, b, mt c.2 h⟩, fun h => mt c.1 h.2.2⟩
    · obtain ⟨a, -, c⟩ := x2 z hz
      split_ifs with hz'
      · have := H.2 (pl z) (mt (hT _).1 a) (c.1 hz')
        rw [av z hz, c.1 hz', Nat.div_self hn]
        rwa [c.1 hz'] at this
      · rw [mul_zero]; positivity
end PadicSections.G.FunctionFieldLanglands.B2
