import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.IntegralApproximation
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K} {x : P ka K}

theorem forall_pow_pow_eq_self_iff_dvd {F : Type} [Field F] {q m : ℕ} (hq : 2 ≤ q) (h : Nat.card F = q ^ m) (l : ℕ) :
    (∀ a : F, a ^ q ^ l = a) ↔ m ∣ l := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h
  constructor
  · intro h1
    have h0 : 1 ≤ q ^ l := Nat.one_le_pow _ _ (by omega)
    have h2 := (FiniteField.forall_pow_eq_one_iff F (q ^ l - 1)).1 fun u => Units.ext (by
      rw [Units.val_pow_eq_pow_val, pow_sub₀ _ u.ne_zero h0, h1]; simp)
    rw [h, Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one] at h2
    by_contra hn
    have := Nat.one_lt_pow (a := q) (fun e => hn (Nat.dvd_of_mod_eq_zero e)) (by omega)
    omega
  · rintro ⟨r, rfl⟩ a
    rw [pow_mul, ← h, FiniteField.pow_card_pow]

theorem forall_valuation_pow_pow_sub_lt_one_iff_dvd {F : Type} [Field F] (V : ValuationSubring F) {q m : ℕ} (hq : 2 ≤ q)
    (h : Nat.card (IsLocalRing.ResidueField V) = q ^ m) (l : ℕ) :
    (∀ a ∈ V, V.valuation (a ^ q ^ l - a) < 1) ↔ m ∣ l := by
  rw [← forall_pow_pow_eq_self_iff_dvd hq h, IsLocalRing.residue_surjective.forall, Subtype.forall]
  refine forall₂_congr fun a ha => ?_
  rw [← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
  rfl

theorem constantExtension_add_pow_card_pow (hX : X.IsValidConstantExtension) (l : ℕ) (a b : X.L) : (a + b) ^ Nat.card ka ^ l = a ^ Nat.card ka ^ l + b ^ Nat.card ka ^ l := by
  have := constantExtension_finite_base hX
  have := Fintype.ofFinite ka
  let _ : Algebra ka X.L := ((algebraMap K X.L).comp (algebraMap ka K)).toAlgebra
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, Nat.card_eq_fintype_card]
    exact map_add (FiniteField.frobeniusAlgHom ka X.L) _ _

theorem deg_mul_gcd_of_over (hX : X.IsValidConstantExtension) {V} (hV : liesOverPlace₄ X x V) : V.deg * Nat.gcd X.n x.deg = x.deg := by
  have := hX.1
  have := constantExtension_finite_base hX
  have hq := two_le_card_constantField hX
  have hx := forall_valuation_pow_pow_sub_lt_one_iff_dvd x.1 hq ((FunctionFieldLFunctionRoots.base_holds _ _ hX.2.1).2.2.2.2.2.2.1 x).2
  have hv := forall_valuation_pow_pow_sub_lt_one_iff_dvd V.1 hq (m := X.n * V.deg) (by
    rw [pow_mul, ← card_constants_eq_card_pow hX]; exact ((FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1).2.2.2.2.2.2.1 V).2)
  have h1 : x.deg ∣ X.n * V.deg := (hx _).1 fun a ha => (valuation_map_lt_one_iff_of_comap _ hV _).1 (by
    rw [map_sub, map_pow]; exact (hv _).2 dvd_rfl _ ((algebraMap_mem_iff_of_over hV a).2 ha))
  have h2 : X.n * V.deg ∣ Nat.lcm X.n x.deg := (hv _).1 fun a ha => by
    generalize hl : Nat.lcm X.n x.deg = l
    let W : Submodule X.kb X.L :=
      { carrier := {a | a ^ Nat.card ka ^ l - a ∈ V.max}
        add_mem' := fun {a b} h h' => by
          show _ ∈ V.max
          rw [constantExtension_add_pow_card_pow hX, add_sub_add_comm]; exact add_mem h h'
        zero_mem' := by
          show _ ∈ V.max
          rw [zero_pow (by positivity), sub_zero]; exact zero_mem _
        smul_mem' := fun c a h => by
          show _ ∈ V.max
          rw [smul_pow, (forall_pow_pow_eq_self_iff_dvd hq (card_constants_eq_card_pow hX) l).2 (hl ▸ Nat.dvd_lcm_left _ _), ← smul_sub]
          exact V.max.smul_mem c h }
    obtain ⟨b, hb, hb'⟩ := exists_integral_approximation hX x (fun U => if U = V then a else 0) fun U _ => by
      split_ifs with e
      · exact e ▸ ha
      · exact zero_mem _
    have h3 : b ∈ W := (Submodule.span_le (p := W)).2 (by
      rintro _ ⟨y, hy, rfl⟩
      show V.1.valuation _ < 1
      rw [← map_pow, ← map_sub]
      exact (valuation_map_lt_one_iff_of_comap _ hV _).2 ((hx l).2 (hl ▸ Nat.dvd_lcm_right _ _) y hy)) hb
    have h4 : b - a ∈ V.max := by simpa using hb' V hV
    have h5 : b - a ∈ W := V.max.sub_mem (show V.1.valuation _ < 1 by
      rw [map_pow]; exact pow_lt_one₀ zero_le h4 (by positivity)) h4
    have h6 := W.sub_mem h3 h5
    rw [sub_sub_cancel] at h6
    exact h6
  have h3 := Nat.dvd_antisymm h2 (Nat.lcm_dvd (dvd_mul_right _ _) h1)
  refine Nat.eq_of_mul_eq_mul_left (one_le_extensionDegree hX) ?_
  rw [← mul_assoc, h3, mul_comm, Nat.gcd_mul_lcm]

theorem sum_deg_placesAbove (hX : X.IsValidConstantExtension) (x : P ka K) : ∑ V ∈ (finite_placesAbove hX x).toFinset, V.deg = x.deg := by
  have := placeResidueFieldFinite_holds ka K hX.2.1 x
  have b : Module.Basis (Fin x.deg) ka (x.ring ⧸ x.max.comap x.ring.subtype) := Module.finBasis ka _
  choose β hβ using fun i => Submodule.Quotient.mk_surjective _ (b i)
  have e : ∀ (y : x.ring) (c : Fin x.deg → ka), x.1.valuation (∑ i, c i • (β i).1 - y.1) < 1 ↔
      ∑ i, c i • b i = Submodule.Quotient.mk y := fun y c => by
    have : ∑ i, c i • b i = Submodule.Quotient.mk (∑ i, c i • β i) := by
      simp only [← hβ, ← Submodule.mkQ_apply, map_sum, map_smul]
    rw [this, Submodule.Quotient.eq, Submodule.mem_comap]
    simp only [map_sub, map_sum, map_smul]
    rfl
  let S := {V // V ∈ (finite_placesAbove hX x).toFinset}
  have hS : ∀ V : S, liesOverPlace₄ X x V.1 := fun V => (finite_placesAbove hX x).mem_toFinset.1 V.2
  have : ∀ V : S, Module.Finite X.kb (V.1.ring ⧸ V.1.max.comap V.1.ring.subtype) := fun V => placeResidueFieldFinite_holds _ _ hX.2.2.1 V.1
  let ψ : (Fin x.deg → X.kb) →ₗ[X.kb] X.L := Fintype.linearCombination X.kb fun i => algebraMap K X.L (β i).1
  have hψ : ∀ (V : S) c, ψ c ∈ V.1.ring := fun V c => by
    rw [Fintype.linearCombination_apply]
    exact V.1.ring.sum_mem fun i _ => V.1.ring.smul_mem _ ((algebraMap_mem_iff_of_over (hS V) _).2 (β i).2)
  let φ : (Fin x.deg → X.kb) →ₗ[X.kb] ∀ V : S, V.1.ring ⧸ V.1.max.comap V.1.ring.subtype :=
    LinearMap.pi fun V => (Submodule.mkQ _).comp (ψ.codRestrict _ (hψ V))
  have hφ : ∀ c (V : S) (a : V.1.ring), φ c V = Submodule.Quotient.mk a ↔ ψ c - a.1 ∈ V.1.max := fun c V a =>
    Submodule.Quotient.eq _
  have h1 : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun c hc => by
    obtain ⟨V, hV⟩ := exists_place_above₂ hX x
    funext i
    refine eq_zero_of_trace_mul_eq_zero₂ hX _ fun d => ?_
    have h2 := trace_smul_mem_of_forall_pow_mem hX V.max (a := ψ c) (fun j _ => (valuation_map_lt_one_iff_of_comap _ (comap_theta_pow_eq_pl_iterate hX V j) _).2 (by
      have := (hφ c ⟨_, (finite_placesAbove hX x).mem_toFinset.2 (ov_pl_iterate_of_ok hX hV j)⟩ 0).1 (by rw [hc]; rfl)
      rw [ZeroMemClass.coe_zero, sub_zero] at this
      exact this)) d
    rw [Fintype.linearCombination_apply, constantExtensionTrace_smul_sum hX] at h2
    have h3 := (e 0 _).1 (by rw [ZeroMemClass.coe_zero, sub_zero]; exact (valuation_map_lt_one_iff_of_comap _ hV _).1 h2)
    exact Fintype.linearIndependent_iff.1 b.linearIndependent _ h3 i
  have h2 : Function.Surjective φ := fun w => by
    choose a ha using fun V : S => Submodule.Quotient.mk_surjective _ (w V)
    obtain ⟨z, hz, hz'⟩ := exists_integral_approximation hX x (fun U => if h : U ∈ (finite_placesAbove hX x).toFinset then (a ⟨U, h⟩).1 else 0) fun U _ => by
      split_ifs with h
      · exact (a ⟨U, h⟩).2
      · exact zero_mem _
    have : ∃ c, ∀ V : S, ψ c - z ∈ V.1.max := by
      clear hz'
      induction hz using Submodule.span_induction with
      | mem z h =>
        obtain ⟨y, hy, rfl⟩ := h
        refine ⟨fun i => algebraMap ka _ (b.repr (Submodule.Quotient.mk ⟨y, hy⟩) i), fun V => ?_⟩
        have := (valuation_map_lt_one_iff_of_comap _ (hS V) _).2 ((e ⟨y, hy⟩ _).2 (b.sum_repr _))
        simp only [map_sub, map_sum, Algebra.smul_def, map_mul, ← hX.2.2.2.2.1] at this
        simp only [ψ, Fintype.linearCombination_apply, Algebra.smul_def]
        exact this
      | zero => exact ⟨0, by simp⟩
      | add y z _ _ h h' =>
        obtain ⟨c, h⟩ := h
        obtain ⟨c', h'⟩ := h'
        exact ⟨c + c', fun V => by rw [map_add, add_sub_add_comm]; exact add_mem (h V) (h' V)⟩
      | smul r y _ h =>
        obtain ⟨c, h⟩ := h
        exact ⟨r • c, fun V => by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (h V)⟩
    obtain ⟨c, hc⟩ := this
    refine ⟨c, funext fun V => ?_⟩
    rw [← ha V, hφ]
    have := add_mem (hc V) (hz' V.1 (hS V))
    rwa [dif_pos V.2, sub_add_sub_cancel] at this
  have h3 := (LinearEquiv.ofBijective φ ⟨h1, h2⟩).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at h3
  rw [h3, ← Finset.sum_coe_sort]
  rfl

theorem ncard_placesAbove (hX : X.IsValidConstantExtension) (x : P ka K) : {V | liesOverPlace₄ X x V}.ncard = Nat.gcd X.n x.deg := by
  have := constantExtension_finite_base hX
  have h := congrArg (· * Nat.gcd X.n x.deg) (sum_deg_placesAbove hX x)
  simp only [Finset.sum_mul] at h
  rw [Finset.sum_congr rfl fun V hV => deg_mul_gcd_of_over hX ((finite_placesAbove hX x).mem_toFinset.1 hV), Finset.sum_const, smul_eq_mul,
    mul_comm] at h
  rw [Set.ncard_eq_toFinset_card _ (finite_placesAbove hX x)]
  exact Nat.eq_of_mul_eq_mul_left ((FunctionFieldLFunctionRoots.base_holds _ _ hX.2.1).2.2.2.2.2.2.1 x).1 h

theorem constant_extension_holds : E0 := fun _ _ _ _ _ _ _ _ _ _ hX _ =>
  ⟨trivial_extension_ok hX, one_le_extensionDegree hX, orderOf_frobenius_eq_degree hX, mem_range_of_frobenius_fixed₂ hX, linearIndependent_algebraMap_constant_extension hX,
    fun V => ⟨existsUnique_place_below hX V, pl_eq_comap_theta hX V⟩, fun x => ⟨ncard_placesAbove hX x,
      fun _ hV => ⟨deg_mul_gcd_of_over hX hV, isUnif_algebraMap_of_over hX hV, fun _ hW => (placesAbove_transitive hX hV hW).imp fun _ h => h.2⟩,
      integral_over_places_iff_mem_span hX x⟩⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
