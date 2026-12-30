import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.CMEmbeddings
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open scoped NumberField Classical Pointwise ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A Filter WithZero UnitaryTraceComparison.CMClassFieldTheory
open ClassFieldsTheory hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.PrescribedParities
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
theorem not_hermitian_totally_pos_odd_valuation_one_inert (hU : Unr K) (t : K) (h0 : t ≠ 0) (ht : star t = t) (u₀ : Pl K) (hu₀ : conjPlace K u₀ = u₀)
    (ho : Odd (log (u₀.valuation K t))) (he : ∀ u, conjPlace K u = u → u ≠ u₀ → Even (log (u.valuation K t)))
    (hp : ∀ φ : K →+* ℂ, 0 < (φ t).re) : False := by
  obtain ⟨k, L, _, _, i, j, H⟩ := ex_St (K := K)
  obtain ⟨ω, h1, h2, h3, -⟩ := H.art hU
  obtain ⟨ρ, hρ⟩ := H.rho
  obtain ⟨a, rfl⟩ := (H.hi t).1 ht
  let a' := Units.mk0 a fun e => h0 (by rw [e, map_zero])
  set v₀ := und i u₀
  have o₀ : PlaceLiesOverAlong₂ i v₀ u₀ := liesOver_placeBelow₂ i u₀
  let x := evI v₀ (principalIdele₄ k a')
  let b := principalIdele₄ k a' * (atI v₀ x)⁻¹
  have hb : ω b = 1 := by
    rw [omega_eq_neg_one_pow_card_mul_finite_part h1 h3 b ∅ fun v => ?_, Finset.card_empty, pow_zero, one_mul]
    · refine finite_part_eq_one_of_infinite_eq_one h1 fun v => ?_
      by_cases e : v = v₀
      · subst e; simp [b, x, B.finiteComponent_localIdele]
      · rw [show evI v b = evI v (principalIdele₄ k a') by simp [b, B.finiteComponent_localIdele_of_ne e]]
        obtain ⟨d, e', hd⟩ := h2 v
        rw [e']
        obtain rfl | rfl := Int.units_eq_one_or d
        · exact one_zpow _
        obtain ⟨u, o, f⟩ := hd.1 (by simp)
        have := he u f (fun h => e (by rw [← placeUnder_eq_of_liesOver₂ o, h]))
        rw [H.val hU o f, ← val_alg] at this
        exact this.neg.neg_one_zpow
    · have : (b.1.1 v : ℝ) = ((principalIdele₄ k a').1.1 v : ℝ) := by simp [b, B.localIdele_fst₂]
      rw [this]
      obtain ⟨φ, rfl⟩ : ∃ φ, ρ (.mk φ) = v := ⟨(ρ.symm v).embedding, by simp⟩
      have := hp φ
      rw [hρ] at this
      simp only [Finset.notMem_empty, if_false, mul_one]
      convert this using 1
      rfl
  have hx : ω (atI v₀ x) = -1 := by
    obtain ⟨d, e', hd⟩ := h2 v₀
    rw [e']
    obtain rfl : d = -1 := (Int.units_eq_one_or d).resolve_left fun h => (hd.2 ⟨u₀, o₀, hu₀⟩) h
    have := ho
    rw [H.val hU o₀ hu₀, ← val_alg] at this
    exact this.neg.neg_one_zpow
  have := hb
  rw [map_mul, h1.2, one_mul, map_inv, hx] at this
  exact absurd this (by decide)
lemma re_mul_of_star {x y : K} (hx : star x = x) (hy : star y = y) (φ : K →+* ℂ) :
    (φ (x * y)).re = (φ x).re * (φ y).re := by
  have h : ∀ z : K, star z = z → (φ z).im = 0 := fun z hz => by
    have := emb_star φ z
    rw [hz] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  rw [map_mul, Complex.mul_re, h x hx, h y hy, mul_zero, sub_zero]
theorem exA (hU : Unr K) (n : Pl K → ℤ) (hn : ∀ᶠ u in cofinite, n u = 0) (u₀ : Pl K) (hu₀ : conjPlace K u₀ = u₀) :
    ∃ t : Kˣ, star (t : K) = t ∧ (∀ φ : K →+* ℂ, 0 < (φ t).re) ∧
      ∀ u, conjPlace K u = u → u ≠ u₀ → Even (log (u.valuation K t) + n u) := by
  obtain ⟨φ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  let T : Finset (InfinitePlace K) := {InfinitePlace.mk φ₀}
  have hT : Odd T.card := by simp [T]
  have P := fun m hm => par_b hU m hm (fun _ => 1) (fun _ => one_ne_zero) (fun _ _ _ => rfl) T hT
  obtain ⟨t₁, η₁, s₁, h₁, p₁, q₁⟩ := P n hn
  rcases h₁ with rfl | rfl
  · exact ⟨t₁, s₁, fun φ => by simpa using q₁ φ, fun u hu _ => p₁ u hu⟩
  let n' : Pl K → ℤ := fun u => n u + if u = u₀ then 1 else 0
  have hn' : ∀ᶠ u in cofinite, n' u = 0 := (hn.and (eventually_cofinite_ne u₀)).mono fun u h => by
    simp [n', h.1, h.2]
  obtain ⟨t₂, η₂, s₂, h₂, p₂, q₂⟩ := P n' hn'
  rcases h₂ with rfl | rfl
  · exact ⟨t₂, s₂, fun φ => by simpa using q₂ φ, fun u hu e => by simpa [n', e] using p₂ u hu⟩
  exfalso
  have l : ∀ u : Pl K, log (u.valuation K ((t₁ * t₂ : Kˣ) : K)) = log (u.valuation K t₁) + log (u.valuation K t₂) :=
    fun u => by
      rw [Units.val_mul, map_mul, log_mul ((Valuation.ne_zero_iff _).2 t₁.ne_zero)
        ((Valuation.ne_zero_iff _).2 t₂.ne_zero)]
  refine not_hermitian_totally_pos_odd_valuation_one_inert hU ((t₁ * t₂ : Kˣ) : K) (t₁ * t₂).ne_zero (by simp [s₁, s₂]) u₀ hu₀ ?_ (fun u hu e => ?_)
    fun φ => ?_
  · have a := p₁ u₀ hu₀
    have b := p₂ u₀ hu₀
    simp only [n', if_true] at b
    rw [l]
    rcases a with ⟨x, hx⟩
    rcases b with ⟨y, hy⟩
    exact ⟨x + y - n u₀ - 1, by omega⟩
  · have a := p₁ u hu
    have b := p₂ u hu
    simp only [n', if_neg e, add_zero] at b
    rw [l]
    rcases a with ⟨x, hx⟩
    rcases b with ⟨y, hy⟩
    exact ⟨x + y - n u, by omega⟩
  · rw [Units.val_mul, re_mul_of_star s₁ s₂]
    have a := q₁ φ
    have b := q₂ φ
    simp only [mul_one] at a b
    split_ifs at a b
    · nlinarith
    · simp only [mul_one] at a b
      exact mul_pos a b
end HilbertGaloisRepresentation.PrescribedParities
end
end
section
open scoped NumberField Classical Pointwise
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup WithZero Polynomial
open HilbertGaloisRepresentation.A (CMQuaternionData)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.PrescribedParities
variable (d : CMQuaternionData)
theorem stH : UnitaryTraceComparison.CMClassFieldTheory.IsCMFieldIdentification d.K (algebraMap d.F d.K) (algebraMap d.K Qb) where
  hj _ := rfl
  hL z := ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
  hi x := by
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ha ▸ QuaternionJacquetLanglands.AdelicConjugation₂.star_alg a⟩
    by_contra hn
    push Not at hn
    have li : LinearIndependent d.F ![(1 : d.K), x] := by
      refine LinearIndependent.pair_iff.2 fun s t e => ?_
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at e
      by_cases ht : t = 0
      · subst ht
        simp only [map_zero, zero_mul, add_zero, map_eq_zero] at e
        exact ⟨e, rfl⟩
      · have hti : algebraMap d.F d.K t ≠ 0 := (_root_.map_ne_zero _).2 ht
        refine absurd ?_ (hn (-(s / t)))
        rw [map_neg, map_div₀, neg_div', eq_comm, eq_div_iff hti]
        linear_combination e
    have sp := li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact d.two.symm)
    refine IsCMField.complexConj_ne_one d.K (AlgEquiv.ext fun y => ?_)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun d.F).1 (sp ▸ Submodule.mem_top : y ∈ _)
    rw [← hc]
    change star _ = _
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, star_add,
      star_mul', QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, hx, star_one]
    rfl
variable {d}
theorem exists_base_uniformizer_of_inert (hU : UnitaryTraceComparison.CMClassFieldTheory.Unr d.K) {u : Pl d.K} (hu : conjPlace d.K u = u) :
    ∃ π : d.F, u.valuation d.K (algebraMap d.F d.K π) = exp (-1) := by
  obtain ⟨b, hb⟩ := hU u hu
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer d.K
  have hs : ∀ x : d.K, u.valuation d.K (star x) = u.valuation d.K x := fun x => (val_cPl u x).trans (by rw [hu])
  have : ∃ p : d.K, star p = p ∧ u.valuation d.K p = exp (-1) := by
    by_cases c : u.valuation d.K (π + star π) = exp (-1)
    · exact ⟨_, by simp [add_comm], c⟩
    have l : u.valuation d.K (π + star π) < exp (-1) :=
      lt_of_le_of_ne (Valuation.map_add_le _ hπ.le ((hs π).trans hπ).le) c
    refine ⟨π * b + star π * star (b : d.K), by simp [add_comm], ?_⟩
    have e1 : u.valuation d.K (-(π * (star (b : d.K) - b))) = exp (-1) := by
      rw [Valuation.map_neg, map_mul, hb, hπ, mul_one]
    rw [show π * b + star π * star (b : d.K) = -(π * (star (b : d.K) - b)) + (π + star π) * star (b : d.K) by ring,
      Valuation.map_add_eq_of_lt_left, e1]
    rw [e1, map_mul, hs]
    exact (mul_le_of_le_one_right' (u.valuation_le_one b)).trans_lt l
  obtain ⟨p, p1, p2⟩ := this
  obtain ⟨c, rfl⟩ := ((stH d).hi p).1 p1
  exact ⟨c, p2⟩
section res
attribute [local instance] Ideal.Quotient.field
theorem res_lift {k : Fld} [NumberField k] {P : Ideal Zb} [P.IsMaximal] {φ : G} (h : IsFrob k P φ) (y : Zb)
    (hy : φ • y = y) : ∃ x : 𝓞 k, y - algebraMap (𝓞 k) Zb x ∈ P := by
  set p := P.under (𝓞 k)
  have : Finite (𝓞 k ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)
  have : Fintype (𝓞 k ⧸ p) := Fintype.ofFinite _
  have : p.IsMaximal := Ideal.IsMaximal.under (𝓞 k) P
  let f : 𝓞 k ⧸ p →+* Zb ⧸ P := Ideal.quotientMap P (algebraMap (𝓞 k) Zb) le_rfl
  have fi : Function.Injective f := Ideal.quotientMap_injective
  set q := Nat.card (𝓞 k ⧸ p)
  have q1 : 1 < q := Finite.one_lt_card
  have root : ∀ z : Zb, φ • z = z → Ideal.Quotient.mk P z ^ q = Ideal.Quotient.mk P z := fun z hz => by
    have := h.2 z
    rw [hz, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at this
    rw [← map_pow]; exact this.symm
  by_contra hne
  push Not at hne
  have hZ : (Finset.univ.image f).card = q := by
    rw [Finset.card_image_of_injective _ fi, Finset.card_univ]; exact Nat.card_eq_fintype_card.symm
  have hy' : Ideal.Quotient.mk P y ∉ Finset.univ.image f := fun m => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 m
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hne x (Ideal.Quotient.eq.1 ha.symm)
  have := Polynomial.card_le_degree_of_subset_roots (p := (X ^ q - X : (Zb ⧸ P)[X]))
    (Z := insert (Ideal.Quotient.mk P y) (Finset.univ.image f)) fun z hz => ?_
  · rw [Finset.card_insert_of_notMem hy', hZ, FiniteField.X_pow_card_sub_X_natDegree_eq _ q1] at this
    omega
  · rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ q1), Polynomial.IsRoot, eval_sub, eval_pow,
      eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact root y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact root _ (RingOfIntegers.ext (mem_Gal.1 h.1 _ (x : k).2))
end res
lemma fin_ne {K : Type} [Field K] [NumberField K] (x : K) (h0 : x ≠ 0) : {u : Pl K | u.valuation K x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 K) x).union (HeightOneSpectrum.Support.finite (𝓞 K) x⁻¹)).subset
    fun u hu => ?_
  rcases lt_or_gt_of_ne hu with h | h
  · refine Or.inr ?_
    change 1 < u.valuation K x⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))).2 h
  · exact Or.inl h
lemma exG {w : Qb} {Δ : d.F} (hw : w ^ 2 = (Δ : Qb)) (wK : w ∉ d.K) :
    ∃ g ∈ Gal d.F, g ∉ Gal d.K ∧ g w = w := by
  have H := stH d
  obtain ⟨h, hh, hw'⟩ : ∃ h ∈ Gal d.K, h w ≠ w := by
    by_contra c
    push Not at c
    exact wK (mem_of_fixed c)
  have pm : ∀ g ∈ Gal d.F, g w = w ∨ g w = -w := fun g hg => by
    have : (g w) ^ 2 = w ^ 2 := by rw [← map_pow, hw, mem_Gal.1 hg _ Δ.2]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  have hhw : h w = -w := (pm h (Gal_anti d.le hh)).resolve_left hw'
  obtain ⟨δ, d0, dδ⟩ := UnitaryTraceComparison.CMClassFieldTheory.ex_delta (K := d.K)
  obtain ⟨c, cF, cδ⟩ : ∃ c ∈ Gal d.F, c δ ≠ δ := by
    by_contra c
    push Not at c
    have e : star δ = δ := (H.hi δ).2 ⟨⟨_, mem_of_fixed c⟩, rfl⟩
    rw [dδ] at e
    exact d0 (self_eq_neg.1 e.symm)
  have cK : c ∉ Gal d.K := fun m => cδ (mem_Gal.1 m _ δ.2)
  rcases pm c cF with e | e
  · exact ⟨c, cF, cK, e⟩
  · refine ⟨c * h, mul_mem cF (Gal_anti d.le hh), fun m => cK ((Subgroup.mul_mem_cancel_right _ hh).1 m), ?_⟩
    rw [AlgEquiv.mul_apply, hhw, map_neg, e, neg_neg]
lemma exP {w : Qb} {Δ : d.F} (hw : w ^ 2 = (Δ : Qb)) (wK : w ∉ d.K) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P) ∧ ∃ φ, IsFrob d.F P φ ∧ φ ∉ Gal d.K ∧ φ w = w := by
  have hC : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨g, gF, gK, gw⟩ := exG hw wK
  have wi : IsIntegral ℚ w := Algebra.IsIntegral.isIntegral w
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {w}) := IntermediateField.adjoin.finiteDimensional wi
  obtain ⟨N, fN, hKN, hN⟩ := CharactersWithLocalConditions.exists_normal (d.K ⊔ IntermediateField.adjoin ℚ {w})
  have wN : w ∈ N := hKN ((le_sup_right : _ ≤ d.K ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ w))
  obtain ⟨P, hP, hBP, -, φ, hF, hφ⟩ := hC d.F N fN ⟨d.le.trans (le_sup_left.trans hKN),
    fun g _ h hh => hN g h hh⟩ g gF B hB
  refine ⟨P, hP, hBP, φ, hF, fun m => gK ?_, ?_⟩
  · have := mul_mem m (Gal_anti (le_sup_left.trans hKN) hφ)
    rwa [mul_inv_cancel_left] at this
  · have e := mem_Gal.1 hφ w wN
    rw [AlgEquiv.mul_apply, gw] at e
    nth_rw 1 [← e]
    exact φ.apply_symm_apply w
lemma comap_eq_plc_asIdeal (P : Ideal Zb) [P.IsMaximal] :
    P.comap (RingOfIntegers.mapRingHom (algebraMap d.K Qb)) = (placeUnderMaximalIdeal₃ d.K P).asIdeal :=
  Ideal.ext fun _ => Iff.rfl
lemma val_lt {P : Ideal Zb} [P.IsMaximal] {x Δ : 𝓞 d.F} {W : Zb} (hw : W ^ 2 = algebraMap (𝓞 d.F) Zb Δ)
    (hx : W - algebraMap (𝓞 d.F) Zb x ∈ P) :
    (placeUnderMaximalIdeal₃ d.K P).valuation d.K (algebraMap d.F d.K ((x : d.F) ^ 2 - (Δ : d.F))) < 1 := by
  have e1 : RingOfIntegers.mapRingHom (algebraMap d.K Qb)
      (RingOfIntegers.mapRingHom (algebraMap d.F d.K) (x ^ 2 - Δ)) =
      (W - algebraMap (𝓞 d.F) Zb x) * (-(W + algebraMap (𝓞 d.F) Zb x)) := by
    have : RingOfIntegers.mapRingHom (algebraMap d.K Qb) (RingOfIntegers.mapRingHom (algebraMap d.F d.K) (x ^ 2 - Δ))
        = algebraMap (𝓞 d.F) Zb (x ^ 2 - Δ) := rfl
    rw [this, map_sub, map_pow, ← hw]; ring
  have := ((placeUnderMaximalIdeal₃ d.K P).valuation_lt_one_iff_mem (K := d.K) (RingOfIntegers.mapRingHom (algebraMap d.F d.K) (x ^ 2 - Δ))).2 (by
    rw [← comap_eq_plc_asIdeal, Ideal.mem_comap, e1]
    exact P.mul_mem_right _ hx)
  exact this
theorem chebotarev_exists_inert_place_sq_sub_lt_one (Δ : 𝓞 d.F) (h0 : (Δ : d.F) ≠ 0) (hΔ : ∀ y : d.K, y ^ 2 ≠ algebraMap d.F d.K Δ) :
    ∃ u : Pl d.K, conjPlace d.K u = u ∧ u.valuation d.K 2 = 1 ∧ u.valuation d.K (algebraMap d.F d.K Δ) = 1 ∧
      ∃ x : 𝓞 d.F, u.valuation d.K (algebraMap d.F d.K x) ≤ 1 ∧
        u.valuation d.K (algebraMap d.F d.K ((x : d.F) ^ 2 - (Δ : d.F))) < 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (((Δ : d.F)) : Qb) two_pos
  have wI : IsIntegral ℤ w := IsIntegral.of_pow two_pos (hw ▸ (algebraMap (𝓞 d.F) Zb Δ).2)
  have wK : w ∉ d.K := fun m => hΔ ⟨w, m⟩ (Subtype.ext ((SubmonoidClass.coe_pow _ 2).trans hw))
  have f2 : (2 : d.K) ≠ 0 := two_ne_zero
  have fΔ : algebraMap d.F d.K Δ ≠ 0 := (_root_.map_ne_zero _).2 h0
  obtain ⟨B, hB1, -, hB3⟩ := UnitarySimilitudeShimura.E.primes_of ((fin_ne _ f2).union (fin_ne _ fΔ)).toFinset ∅
  obtain ⟨P, hP, hBP, φ, hF, φK, φw⟩ := exP hw wK B hB1
  have := hP
  have nR := hB3 P hBP
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at nR
  let W : Zb := ⟨w, wI⟩
  obtain ⟨x, hx⟩ := res_lift hF W (RingOfIntegers.ext φw)
  exact ⟨placeUnderMaximalIdeal₃ d.K P, (stH d).fix (comap_eq_plc_asIdeal P) hF.1 φK (frob_Dec hF), nR.1, nR.2, x,
    (placeUnderMaximalIdeal₃ d.K P).valuation_le_one (RingOfIntegers.mapRingHom (algebraMap d.F d.K) x),
    val_lt (W := W) (RingOfIntegers.ext hw) hx⟩
lemma oddStep {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {X P D : K} (h2 : v 2 = 1) (hD : v D = 1) (hX : v X ≤ 1)
    (h : v (X ^ 2 - D) < 1) (hP : v P = exp (-1)) :
    Odd (log (v (X ^ 2 - D))) ∨ Odd (log (v ((X + P) ^ 2 - D))) := by
  by_cases ho : Odd (log (v (X ^ 2 - D)))
  · exact Or.inl ho
  refine Or.inr ?_
  have l1 : exp (-1 : ℤ) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
  have vX : v X = 1 := by
    by_contra c
    have c' : v X < 1 := lt_of_le_of_ne hX c
    have : v D < 1 := by
      rw [show D = X ^ 2 - (X ^ 2 - D) by ring]
      refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ h)
      rw [map_pow]
      exact pow_lt_one₀ zero_le c' two_ne_zero
    exact this.ne hD
  have ve : v (X ^ 2 - D) < exp (-1) := by
    by_cases z : v (X ^ 2 - D) = 0
    · rw [z]; exact zero_lt_iff.2 exp_ne_zero
    rw [← exp_log z] at h ⊢
    rw [← exp_zero, exp_lt_exp] at h
    refine exp_lt_exp.2 ?_
    have : log (v (X ^ 2 - D)) ≠ -1 := fun e => ho (by rw [e]; decide)
    omega
  have v1 : v (2 * X + P) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hP, map_mul, h2, vX, one_mul]; exact l1), map_mul, h2, vX, one_mul]
  have v2 : v ((X + P) ^ 2 - D) = exp (-1) := by
    rw [show (X + P) ^ 2 - D = P * (2 * X + P) + (X ^ 2 - D) by ring, Valuation.map_add_eq_of_lt_left _
      (by rw [map_mul, v1, mul_one, hP]; exact ve), map_mul, v1, mul_one, hP]
  rw [v2, log_exp]
  decide
theorem exists_inert_place_odd_norm_valuation (hU : UnitaryTraceComparison.CMClassFieldTheory.Unr d.K) (t n : d.F) (hΔ : ∀ y : d.K, y ^ 2 ≠ algebraMap d.F d.K (t ^ 2 - 4 * n)) :
    ∃ u : Pl d.K, conjPlace d.K u = u ∧ ∃ α β : d.F,
      Odd (log (u.valuation d.K (algebraMap d.F d.K (α ^ 2 + t * α * β + n * β ^ 2)))) := by
  set Δ := t ^ 2 - 4 * n
  have Δ0 : Δ ≠ 0 := fun e => hΔ 0 (by simp [e])
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 d.F) Δ
  have b0 : (b : d.F) ≠ 0 := fun e => nonZeroDivisors.ne_zero hb (RingOfIntegers.ext e)
  have e' : ((a * b : 𝓞 d.F) : d.F) = (b : d.F) ^ 2 * Δ := by
    rw [← e]
    change (a : d.F) * b = (b : d.F) ^ 2 * ((a : d.F) / b)
    field_simp
  have ib : algebraMap d.F d.K (b : d.F) ≠ 0 := (_root_.map_ne_zero _).2 b0
  obtain ⟨u, hu, v2, vD, x, vx, vl⟩ := chebotarev_exists_inert_place_sq_sub_lt_one (d := d) (a * b) (by rw [e']; exact mul_ne_zero (pow_ne_zero _ b0) Δ0)
    fun y hy => hΔ (y / algebraMap d.F d.K b) (by
      rw [e', map_mul, map_pow] at hy
      rw [div_pow, hy]; field_simp)
  obtain ⟨π, hπ⟩ := exists_base_uniformizer_of_inert hU hu
  refine ⟨u, hu, ?_⟩
  set D := ((a * b : 𝓞 d.F) : d.F)
  have key : ∃ z : d.F, Odd (log (u.valuation d.K (algebraMap d.F d.K (z ^ 2 - D)))) := by
    have := oddStep (u.valuation d.K) v2 vD vx (by simpa only [map_sub, map_pow] using vl) hπ
    simp only [← map_add, ← map_pow, ← map_sub] at this
    exact this.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨z, hz⟩ := key
  refine ⟨(z - t * b) / 2, b, ?_⟩
  have e2 : ((z - t * b) / 2) ^ 2 + t * ((z - t * b) / 2) * b + n * (b : d.F) ^ 2 = (z ^ 2 - D) / 2 ^ 2 := by
    rw [show D = (b : d.F) ^ 2 * Δ from e']
    simp only [Δ]
    field_simp
    ring
  rw [e2, map_div₀, map_div₀, map_pow, map_ofNat, map_pow, v2, one_pow, div_one]
  exact hz
end HilbertGaloisRepresentation.PrescribedParities
end
end
