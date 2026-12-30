import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.Extensions

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity NumberField IsDedekindDomain Filter Matrix

theorem map_subtype_topologicalClosure {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {Δ : Subgroup E}
    (h : IsClosed (Δ : Set E)) (x : Δ) :
    (Subgroup.zpowers x).topologicalClosure.map Δ.subtype = (Subgroup.zpowers (x : E)).topologicalClosure := by
  rw [show Subgroup.zpowers (x : E) = (Subgroup.zpowers x).map Δ.subtype from (MonoidHom.map_zpowers Δ.subtype x).symm]
  exact SetLike.coe_injective (h.isClosedEmbedding_subtypeVal.closure_image_eq _).symm

theorem Ext.isClosed_ker {K : Type} [Field K] (X : Ext K) : IsClosed (X.pr.toMonoidHom.ker : Set X.E) :=
  isClosed_singleton.preimage X.pr.continuous

theorem Ext.isHyperbolic_toLaw {K : Type} [Field K] (X : Ext K) (g : ℕ) (hg : 2 ≤ g) (h : X.HasType g 1) :
    X.toLaw.IsHyperbolic := by
  obtain ⟨a, b, c, h, hc⟩ := h
  refine ⟨⟨g, 1, by omega, a, b, c, h, hc.trans (Set.ext fun I => ⟨?_, ?_⟩)⟩, ?_⟩
  · rintro ⟨_, ⟨j, u, rfl⟩, rfl⟩
    exact ⟨j, u, map_subtype_topologicalClosure X.isClosed_ker _⟩
  · rintro ⟨j, u, rfl⟩
    exact ⟨_, ⟨j, u, rfl⟩, map_subtype_topologicalClosure X.isClosed_ker _⟩
  · rintro e x ⟨I, hI, hx⟩
    exact ⟨_, X.conj e I hI, x, hx, rfl⟩

theorem naturalDensityOne_univ (K : Type) [Field K] [NumberField K] : AnabelianReciprocityLaw.NaturalDensityOne (Set.univ : Set (AnabelianReciprocityLaw.Place K)) := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 K)
  let v : AnabelianReciprocityLaw.Place K := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)⟩
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop v.asIdeal.absNorm).mono fun x hx => ?_)
  have hf : {v : AnabelianReciprocityLaw.Place K | v.asIdeal.absNorm ≤ x}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le x).preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext
  have := (Set.ncard_pos hf).2 ⟨v, hx⟩
  simp only [Set.mem_univ, true_and]
  exact (div_self (by exact_mod_cast this.ne')).symm

theorem eq_of_forall_zmod {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {ℓ : ℕ} [Fact ℓ.Prime] {f : G → ℚ_[ℓ]}
    (hf : Continuous f) (hm : ∀ x y, f (x * y) = f x + f y) {x y : G}
    (h : ∀ (j : ℕ) (χ : G →* Multiplicative (ZMod (ℓ ^ j))), IsLocallyConstant χ → χ y = χ x) : f y = f x := by
  obtain ⟨R, hR⟩ := (isCompact_range hf).isBounded.exists_norm_le
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[ℓ] R
  have hb (g : G) : ‖f g‖ < ‖c‖ := (hR _ ⟨g, rfl⟩).trans_lt hc
  have h0 : 0 < ‖c‖ := (norm_nonneg _).trans_lt (hb 1)
  let φ (g : G) : ℤ_[ℓ] := ⟨f g / c, by rw [norm_div]; exact (div_le_one h0).2 (hb g).le⟩
  have hφ : Continuous φ := (hf.div_const c).subtype_mk _
  have : φ y = φ x := PadicInt.ext_of_toZModPow.1 fun j => by
    refine h j (MonoidHom.mk' (fun g => .ofAdd (PadicInt.toZModPow j (φ g))) fun a b => ?_) ?_
    · rw [show φ (a * b) = φ a + φ b from Subtype.ext (show f (a * b) / c = f a / c + f b / c by rw [hm, add_div]), map_add]
      rfl
    · refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨φ ⁻¹' Metric.ball (φ g) ((ℓ : ℝ) ^ (-j : ℤ)),
        Metric.isOpen_ball.preimage hφ, Metric.mem_ball_self (zpow_pos (by exact_mod_cast (Fact.out : ℓ.Prime).pos) _), fun g' hg' => ?_⟩
      refine congrArg Multiplicative.ofAdd (sub_eq_zero.1 ?_)
      rw [← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
      exact (mem_ball_iff_norm.1 hg').le
  exact (div_left_inj' (norm_pos_iff.1 h0)).1 (congrArg Subtype.val this)

theorem exists_mul_eq_integer {Ω : Type} [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] (V : ValuationSubring Ω)
    (hV : ∀ a : 𝓞 Ω, a.1 ∈ V) {p : ℕ} (hp : p ≠ 0) (hpV : (p : Ω) ∈ V.nonunits) {x : Ω} (hx : x ∈ V) :
    ∃ a s : 𝓞 Ω, V.valuation s.1 = 1 ∧ x * s.1 = a.1 := by
  let M := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField M := {}
  let i : 𝓞 M →+* V := ((algebraMap (𝓞 Ω) Ω).comp (algebraMap (𝓞 M) (𝓞 Ω))).codRestrict V fun a => hV _
  let v : HeightOneSpectrum (𝓞 M) := ⟨(IsLocalRing.maximalIdeal V).comap i, inferInstance, (Submodule.ne_bot_iff _).2
    ⟨p, by rw [Ideal.mem_comap, map_natCast, ← ValuationSubring.coe_mem_nonunits_iff]; exact hpV, by exact_mod_cast hp⟩⟩
  obtain ⟨n, d, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := M) ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have hd : V.valuation (i d) = 1 := le_antisymm (V.valuation_le_one _) (not_lt.1 fun h => d.2 ((V.valuation_lt_one_iff _).2 h))
  rcases h with h | h
  · exact ⟨algebraMap _ _ n, algebraMap _ _ d.1, hd, congrArg Subtype.val h⟩
  · have h' : x * i n = i d := congrArg Subtype.val h
    refine ⟨algebraMap _ _ d.1, algebraMap _ _ n, le_antisymm (V.valuation_le_one (i n)) ?_, h'⟩
    rw [← hd, ← h', map_mul]
    exact mul_le_of_le_one_left' ((V.valuation_le_one_iff x).2 hx)

theorem exists_valuationSubring_of_isInertia {L : Type} [Field L] [NumberField L] {w : AnabelianReciprocityLaw.Place L} {σ : Gal L}
    (h : AnabelianReciprocityLaw.IsInertia w σ) {p : ℕ} (hp : p ≠ 0) (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    ∃ V : ValuationSubring (AlgebraicClosure L), (p : AlgebraicClosure L) ∈ V.nonunits ∧ ∀ x ∈ V, σ x - x ∈ V.nonunits := by
  obtain ⟨P, hP, hl, h⟩ := h
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure L) := .trans ℚ L _
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (integralClosure ℤ (AlgebraicClosure L)).toSubring) P hP.ne_top
  have hV (a : 𝓞 (AlgebraicClosure L)) : a.1 ∈ V := h1 a.2
  have hpV : (p : AlgebraicClosure L) ∈ V.nonunits := by
    rw [hl.over, Ideal.mem_comap, map_natCast] at hw
    exact h2 ⟨_, hw, rfl⟩
  have hσ (a : 𝓞 (AlgebraicClosure L)) : V.valuation (σ a.1 - a.1) < 1 := V.mem_nonunits_iff.1 (h2 ⟨_, h a, rfl⟩)
  refine ⟨V, hpV, fun x hx => V.mem_nonunits_iff.2 ?_⟩
  obtain ⟨a, s, hs, e⟩ := exists_mul_eq_integer V hV hp hpV hx
  have hs' : V.valuation (σ s.1) = 1 := (V.valuation.map_eq_of_sub_lt (hs ▸ hσ s)).trans hs
  have : (σ x - x) * σ s.1 = (σ a.1 - a.1) - x * (σ s.1 - s.1) := by rw [← e, map_mul]; ring
  rw [← mul_one (V.valuation _), ← hs', ← map_mul, this, hs']
  refine V.valuation.map_sub_lt (hσ a) ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff x).2 hx)).trans_lt (hσ s)

theorem eventually_exists_prime (L : Type) [Field L] [NumberField L] (n : ℕ) :
    ∀ᶠ w : AnabelianReciprocityLaw.Place L in cofinite, ∃ p ≥ n, p.Prime ∧ (p : 𝓞 L) ∈ w.asIdeal := by
  have h0 : Ideal.span {(n.factorial : 𝓞 L)} ≠ 0 := by simpa using n.factorial_ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  have := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 L ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  obtain ⟨p, hc⟩ := CharP.exists (𝓞 L ⧸ w.asIdeal)
  have hp : p.Prime := CharP.char_is_prime (𝓞 L ⧸ w.asIdeal) p
  have hm : (p : 𝓞 L) ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast, CharP.cast_eq_zero])
  have hn : p ≤ n := le_of_not_ge fun h => hw ⟨p, h, hp, hm⟩
  exact Ideal.dvd_span_singleton.2 (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (hp.dvd_factorial.2 hn)) hm)

theorem Ext.finitelyRamified_toLaw {K : Type} [Field K] [NumberField K] (X : Ext K) (ℓ : ℕ) [Fact ℓ.Prime] (h : X.FinRam) :
    X.toLaw.FinitelyRamified ℓ := by
  intro Y V
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h ℓ Y.R.toSubgroup Fact.out Y.R.isOpen)
  refine (eventually_exists_prime Y.L n).mono fun w ⟨p, hpn, hp, hw⟩ σ hσ => ?_
  obtain ⟨r, rfl⟩ := Y.surjective σ
  obtain ⟨O, hO, hI⟩ := exists_valuationSubring_of_isInertia hσ hp.ne_zero hw
  have hc (z) : z ∈ (O.comap Y.τ.symm.toRingEquiv.toRingHom).nonunits ↔ Y.τ.symm z ∈ O.nonunits := by
    simp [ValuationSubring.mem_nonunits_iff_or]
  have ht := hn p hpn hp (O.comap Y.τ.symm.toRingEquiv.toRingHom) ((hc _).2 (by rwa [map_natCast])) r r.2
    (inertial_of_sub_mem fun x hx => (hc _).2 (by
      obtain ⟨x, rfl⟩ := Y.τ.surjective x
      rw [show X.pr r (Y.τ x) = Y.τ (Y.proj r x) from (Y.proj_apply r x).symm, ← map_sub, Y.τ.symm_apply_apply]
      exact hI x (by simpa using hx)))
  have hk (x : Y.R) : x ∈ Y.proj.ker ↔ x.1 ∈ X.pr.toMonoidHom.ker :=
    ⟨fun h => AlgEquiv.ext fun z => by
      obtain ⟨z, rfl⟩ := Y.τ.surjective z
      exact (Y.proj_apply x z).symm.trans (by rw [MonoidHom.mem_ker.1 h]; rfl),
    fun h => AlgEquiv.ext fun z => Y.τ.injective ((Y.proj_apply x z).trans (AlgEquiv.congr_fun (MonoidHom.mem_ker.1 h) _))⟩
  let u (x : ↥(Y.R.toSubgroup ⊓ X.pr.toMonoidHom.ker)) : Y.proj.ker := ⟨⟨x.1, x.2.1⟩, (hk _).2 x.2.2⟩
  have hu : Continuous u := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have : CompactSpace ↥(Y.R.toSubgroup ⊓ X.pr.toMonoidHom.ker) :=
    isCompact_iff_compactSpace.1 (Y.R.isClosed.inter X.isClosed_ker).isCompact
  have hb (i) (x : Y.proj.ker) : (V.basis i).1 (MulAut.conjNormal r x) = (V.basis i).1 x :=
    eq_of_forall_zmod (f := fun z => (V.basis i).1 (u z)) ((V.basis i).2.1.comp hu) (fun a b => (V.basis i).2.2.1 (u a) (u b))
      (x := ⟨x.1.1, x.1.2, (hk _).1 x.2⟩)
      (y := ⟨(MulAut.conjNormal r x).1.1, (MulAut.conjNormal r x).1.2, (hk _).1 (MulAut.conjNormal r x).2⟩)
      fun j χ hχ => ht j χ hχ _ _ rfl
  refine Units.ext (Matrix.ext fun i => Fintype.linearIndependent_iffₛ.1 V.basis.linearIndependent _ _ (Subtype.ext (funext fun x => ?_)))
  have := congrFun (V.conj r x) i
  rw [hb] at this
  simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using this.symm

end SectionsAndComplements.FunctionField₂
