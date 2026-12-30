import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.NumberFields.Landherr.UnimodularBinaryForms
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.SimultaneousDiagonalisation
section
open scoped NumberField TensorProduct ComplexOrder Classical ComplexConjugate symmDiff
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup UnitaryTraceComparison.LandherrPencil UnitaryTraceComparison.CMClassFieldTheory WeilDeligneTheory.F
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Ct
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {M : Type} [Field M] [NumberField M] [StarRing M]
theorem theta' (C : AdConj E) (w : Pl E) (hu : UnitaryTraceComparison.CMClassFieldTheory.Unr E) : ∃ θ : E, w.valuation E θ ≤ 1 ∧
    w.valuation E (star θ) ≤ 1 ∧ w.valuation E (star θ - θ) = 1 ∧ (conjPlace E w ≠ w → w.valuation E θ < 1) := by
  by_cases hw : conjPlace E w = w
  · obtain ⟨b, hb⟩ := hu w hw
    exact ⟨b, w.valuation_le_one b, by rw [v_star, hw]; exact w.valuation_le_one b, hb, fun h => absurd hw h⟩
  · exact theta C w fun h => absurd h hw
theorem hasse3 [Algebra E M] [StarModule E M] (C : AdConj E) (unr : UnitaryTraceComparison.CMClassFieldTheory.Unr E)
    {a : M} (ha : star a = a) (h0 : a ≠ 0) (hpos : ∀ φ : M →+* ℂ, 0 < φ a)
    (hval : ∀ (w : Pl E) (V : Valuation M ℤᵐ⁰) (e : ℕ), e ≠ 0 → conjPlace E w = w →
      (∀ x, V (algebraMap E M x) = w.valuation E x ^ e) → ∃ β : M, V a = V (β * star β)) :
    ∃ y : M, a = star y * y := by
  have hs : ∀ x, algebraMap E M (star x) = star (algebraMap E M x) := algebraMap_star_comm
  obtain ⟨δ, hδ⟩ : ∃ δ : M, star δ - δ ≠ 0 := by
    by_contra! h
    refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => (algebraMap E M).injective ?_)
    exact (hs e).trans (sub_eq_zero.1 (h _))
  obtain ⟨e, -, -⟩ := bas hδ
  have : Algebra.IsQuadraticExtension (fx M) M := ⟨by simpa using Module.finrank_eq_card_basis e⟩
  have : NumberField (fx M) := inferInstance
  refine (ClassFieldsTheory.hasseNorm (fx M) M inferInstance ⟨a, ha⟩ (fun h => h0 (congrArg Subtype.val h))
    (fun u => ?_) fun φ => ?_).elim fun y hy => ?_
  rotate_right
  · rw [(norm_represented_by_binaryForm hδ y).2] at hy
    exact ⟨y, by rw [mul_comm]; exact (congrArg Subtype.val hy).symm⟩
  · have := u.isMaximal
    obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) u.asIdeal
    let U : Pl M := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot P⟩
    obtain ⟨e₁, n₁, k₁⟩ := under (fx M) u U hl
    obtain ⟨e₂, n₂, k₂⟩ := under E (U.under (𝓞 E)) U ⟨rfl⟩
    set w := U.under (𝓞 E)
    set V := U.valuation M
    obtain ⟨t, t1, t2, t3, t4⟩ := theta' C w unr
    set θ := algebraMap E M t with hθ
    have a1 : V θ ≤ 1 := by rw [k₂]; exact pow_le_one' t1 _
    have a2 : V (star θ) ≤ 1 := by rw [← hs, k₂]; exact pow_le_one' t2 _
    have a3 : V (star θ - θ) = 1 := by rw [← hs, ← map_sub, k₂, t3, one_pow]
    have a4 : star θ - θ ≠ 0 := fun h => by simp [h] at a3
    have le : ∀ x : fx M, V x ≤ 1 → Valued.v (algebraMap _ (Ew (fx M) u) x) ≤ 1 := fun x h => by
      rw [v_alg, ← pow_le_one_iff n₁, ← k₁]; exact h
    have eq : ∀ x : fx M, V x = 1 → Valued.v (algebraMap _ (Ew (fx M) u) x) = 1 := fun x h => by
      rw [v_alg, ← pow_eq_one_iff_of_nonneg zero_le n₁, ← k₁]; exact h
    have hD := eq (tr θ ^ 2 - 4 * nm θ) (by
      rw [show ((tr θ ^ 2 - 4 * nm θ : fx M) : M) = (star θ - θ) ^ 2 by
        change (θ + star θ) ^ 2 - 4 * (θ * star θ) = _; ring, map_pow, a3, one_pow])
    rw [map_sub, map_pow, map_mul, map_ofNat] at hD
    have hcv := Valued.continuous_valuation_of_surjective (u.valuedAdicCompletion_surjective (fx M))
    suffices h : ∃ x y : Ew (fx M) u, x ^ 2 + algebraMap _ _ (tr θ) * x * y + algebraMap _ _ (nm θ) * y ^ 2 =
        algebraMap (fx M) _ ⟨a, ha⟩ by
      obtain ⟨x, y, h⟩ := h
      exact h ▸ exists_norm_tensor_eq_binaryForm a4 _ x y
    by_cases hw : conjPlace E w = w
    · obtain ⟨β, hβ⟩ := hval w V e₂ n₂ hw k₂
      have b0 : V (β * star β) ≠ 0 := by rw [← hβ]; simpa using h0
      have b1 : nm β ≠ 0 := fun h => b0 (by rw [show β * star β = 0 from congrArg Subtype.val h, map_zero])
      obtain ⟨x, y, h⟩ := unit_form (int_cpt u) hcv
        (Nat.finite_of_card_ne_zero ((card_res u).trans_ne (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)))
        (le (tr θ) (Valuation.map_add_le _ a1 a2)) (le (nm θ) (by
          change V (_ * _) ≤ 1; rw [map_mul]; exact mul_le_one' a1 a2)) hD
        (eq (⟨a, ha⟩ / nm β) (by change V (a / (β * star β)) = 1; rw [map_div₀, hβ, div_self b0]))
      obtain ⟨x', y', h'⟩ := (norm_represented_by_binaryForm a4 β).1
      have h'' := congrArg (algebraMap _ (Ew (fx M) u)) h'
      simp only [map_add, map_mul, map_pow] at h''
      rw [← div_mul_cancel₀ (⟨a, ha⟩ : fx M) b1, map_mul, ← h, ← h'']
      generalize algebraMap _ (Ew (fx M) u) x' = x'
      generalize algebraMap _ (Ew (fx M) u) y' = y'
      exact ⟨x * x' - algebraMap _ _ (nm θ) * y * y', x * y' + y * x' + algebraMap _ _ (tr θ) * y * y', by ring⟩
    · refine split_form (int_cpt u) hcv ?_ hD
      rw [v_alg, ← pow_lt_one_iff n₁, ← k₁]
      change V (_ * _) < 1
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (by rw [k₂]; exact pow_lt_one' (t4 hw) n₂) a2
  · let _ := φ.toAlgebra
    let _ := (Complex.ofRealHom.comp φ).toAlgebra
    let χ : M →ₐ[fx M] ℂ := IsAlgClosed.lift
    have h := hpos χ
    have e : (χ : M →+* ℂ) a = (φ ⟨a, ha⟩ : ℂ) := χ.commutes ⟨a, ha⟩
    rw [e, Complex.zero_lt_real] at h
    obtain ⟨z, hz⟩ := exists_norm_tensor_eq_binaryForm hδ ℝ √(φ ⟨a, ha⟩) 0
    exact ⟨z, by rw [hz]; simp [Real.sq_sqrt h.le]⟩

end
variable {K : Type} [Field K] [NumberField K] [IsCMField K] (C : AdConj K)
theorem even_log_valuation_norm (k : (Ad K)ˣ) {u : Pl K} (hu : conjPlace K u = u) : Even (log (Valued.v ((C.c k * k : Ad K) u))) := by
  obtain ⟨y0, -⟩ := FiniteAdeleRing.isUnit_iff.1 k.isUnit
  have : Valued.v (k.val u) ≠ 0 := by simpa using y0 u
  rw [ad_mul, c_apply C hu, map_mul, valuation_localConj, log_mul this this]
  exact ⟨_, rfl⟩
theorem ev_rat {a : K} {k : (Ad K)ˣ} (h : algebraMap K (Ad K) a = C.c k * k) {u : Pl K} (hu : conjPlace K u = u) :
    Even (log (u.valuation K a)) := by
  rw [← v_alg, show algebraMap K (Ew K u) a = algebraMap K (Ad K) a u from rfl, h]; exact even_log_valuation_norm C k hu
theorem re_mk (φ : K →+* ℂ) (a : K) : ((InfinitePlace.mk φ).embedding a).re = (φ a).re := by
  obtain h | h := InfinitePlace.embedding_mk_eq φ <;> rw [h]; simp
theorem im0 (φ : K →+* ℂ) {a : K} (h : star a = a) : (φ a).im = 0 :=
  Complex.conj_eq_iff_im.1 ((emb_star φ a).symm.trans (congrArg φ h))
theorem re0 (φ : K →+* ℂ) {a : K} (h : star a = a) (h0 : a ≠ 0) : (φ a).re ≠ 0 := fun e =>
  h0 (φ.injective (Complex.ext (by simp [e]) (by simp [im0 φ h])))
theorem hasse (hU : UnitaryTraceComparison.CMClassFieldTheory.Unr K) {a : K} (h : star a = a) (h0 : a ≠ 0) {k : (Ad K)ˣ}
    (hk : algebraMap K (Ad K) a = C.c k * k) (hp : ∀ W : InfinitePlace K, 0 < (W.embedding a).re) :
    ∃ y, a = star y * y := by
  refine hasse3 C hU h h0 (fun φ => Complex.pos_iff.2 ⟨re_mk φ a ▸ hp _, (im0 φ h).symm⟩) fun w V e _ hw hV => ?_
  obtain ⟨m, hm⟩ := ev_rat C hk hw
  obtain ⟨β, hβ⟩ := w.valuation_surjective K (exp m)
  refine ⟨β, (hV a).trans (Eq.trans ?_ (hV (β * star β)).symm)⟩
  rw [map_mul, v_star, hw, hβ, ← exp_add, ← hm, exp_log (by simpa using h0)]
theorem even_card_negative_places_of_adelic_norm (hU : UnitaryTraceComparison.CMClassFieldTheory.Unr K) {a : K} (h : star a = a) (h0 : a ≠ 0) {k : (Ad K)ˣ}
    (hk : algebraMap K (Ad K) a = C.c k * k) :
    Even (Finset.univ.filter fun W : InfinitePlace K => (W.embedding a).re < 0).card := by
  by_contra c
  refine par_a hU a h0 h (fun u => ev_rat C hk) _ (Nat.not_even_iff_odd.1 c) fun φ => ?_
  have := re0 φ h h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, re_mk]
  split_ifs with e
  · linarith
  · simpa using lt_of_le_of_ne (not_lt.1 e) this.symm
def PositiveSignPlaces (ε : InfinitePlace K → ℝ) (a : Kˣ) : Finset (InfinitePlace K) :=
  Finset.univ.filter fun W => 0 < (W.embedding a).re * ε W
def IsHermitianInAdelicClass (s : (Ad K)ˣ) (a : Kˣ) : Prop := star a.val = a ∧ ∃ k : (Ad K)ˣ, algebraMap K (Ad K) a = s * (C.c k * k)
theorem card_sd {α : Type} (A B : Finset α) : Even ((A ∆ B).card + (A.card + B.card)) := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [Finset.inter_comm] at h2
  exact ⟨A.card + B.card - (A ∩ B).card, by omega⟩
variable {C} {s : (Ad K)ˣ} {a a' : Kˣ} {ε : InfinitePlace K → ℝ}
theorem IsHermitianInAdelicClass.quo (h : IsHermitianInAdelicClass C s a) (h' : IsHermitianInAdelicClass C s a') : star (a * a').val = (a * a').val ∧
    ∃ k : (Ad K)ˣ, algebraMap K (Ad K) (a * a').val = C.c k * k := by
  obtain ⟨h1, k, hk⟩ := h
  obtain ⟨h2, k', hk'⟩ := h'
  have e : C.c (algebraMap K (Ad K) a) = algebraMap K _ a := (C.ext _).trans (congrArg _ h1)
  refine ⟨by rw [Units.val_mul, star_mul', h1, h2], Units.map (algebraMap K (Ad K)).toMonoidHom a * k⁻¹ * k', ?_⟩
  change _ = C.c (algebraMap K (Ad K) a * _ * _) * (algebraMap K (Ad K) a * _ * _)
  have i : C.c k * C.c (k⁻¹ : (Ad K)ˣ) = 1 := by rw [← map_mul]; simp
  rw [map_mul C.c, map_mul C.c, e, Units.val_mul, map_mul, hk']
  linear_combination (-(algebraMap K (Ad K) a * C.c k' * k' * C.c (k⁻¹ : (Ad K)ˣ) * (k⁻¹ : (Ad K)ˣ))) * hk -
    (algebraMap K (Ad K) a * C.c k' * k' * s) * (k * (k⁻¹ : (Ad K)ˣ) * i + k.mul_inv)
theorem neg_eq (e0 : ∀ W, ε W ≠ 0) (h : star a.val = a) (h' : star a'.val = a') :
    (Finset.univ.filter fun W : InfinitePlace K => (W.embedding (a * a').val).re < 0) = PositiveSignPlaces ε a ∆ PositiveSignPlaces ε a' := by
  ext W
  have h1 := mul_ne_zero (re0 W.embedding h a.ne_zero) (e0 W)
  have h2 := mul_ne_zero (re0 W.embedding h' a'.ne_zero) (e0 W)
  have h3 := mul_self_pos.2 (e0 W)
  simp only [PositiveSignPlaces, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mul, map_mul,
    Complex.mul_re, im0 _ h, zero_mul, sub_zero]
  rw [← mul_lt_mul_iff_of_pos_right h3, zero_mul, mul_mul_mul_comm, mul_neg_iff, not_lt, not_lt, h1.le_iff_lt, h2.le_iff_lt,
    and_comm (a := _ < (0 : ℝ))]
theorem key (hU : UnitaryTraceComparison.CMClassFieldTheory.Unr K) (e0 : ∀ W, ε W ≠ 0) (hs : C.c s = s) : ∃ m : ℕ,
    (∀ a, IsHermitianInAdelicClass C s a → Even ((PositiveSignPlaces ε a).card + m)) ∧ (∀ P : Finset _, Even (P.card + m) → ∃ a, IsHermitianInAdelicClass C s a ∧ PositiveSignPlaces ε a = P) ∧
    ∀ a a', IsHermitianInAdelicClass C s a → IsHermitianInAdelicClass C s a' → (PositiveSignPlaces ε a = PositiveSignPlaces ε a' ↔ ∃ y : Kˣ, a' = star y * a * y) := by
  have p1 : ∀ a a', IsHermitianInAdelicClass C s a → IsHermitianInAdelicClass C s a' → Even ((PositiveSignPlaces ε a).card + (PositiveSignPlaces ε a').card) := fun a a' h h' => by
    obtain ⟨h1, k, hk⟩ := h.quo h'
    have := even_card_negative_places_of_adelic_norm C hU h1 (Units.ne_zero _) hk
    rw [neg_eq e0 h.1 h'.1] at this
    exact (Nat.even_add.1 (card_sd _ _)).1 this
  let W₀ : InfinitePlace K := Classical.arbitrary _
  have p2 : ∀ P, ∃ a, IsHermitianInAdelicClass C s a ∧ (PositiveSignPlaces ε a = P ∨ PositiveSignPlaces ε a = P ∆ {W₀}) := fun P => by
    obtain ⟨s0, s1⟩ := FiniteAdeleRing.isUnit_iff.1 s.isUnit
    obtain ⟨t, η, t1, t2, t3, t4⟩ := par_b hU (fun u => log (Valued.v (s.val u)))
      (s1.mono fun u hu => by rw [hu, log_one]) (fun φ => ε (.mk φ) * if .mk φ ∈ P then 1 else -1)
      (fun φ => mul_ne_zero (e0 _) (by split_ifs <;> simp)) (fun _ _ h => by rw [h]) {W₀} (by simp)
    let t' := Units.map (algebraMap K (Ad K)).toMonoidHom t
    obtain ⟨k, hk⟩ := ad_norm C hU (t' * s) (by
      rw [Units.val_mul, map_mul, hs]; exact congrArg (· * _) ((C.ext _).trans (congrArg _ t1))) fun u hu => by
      rw [Units.val_mul, ad_mul, map_mul, show t'.val u = algebraMap K (Ew K u) t from rfl, v_alg,
        log_mul (by simp) ((Valuation.ne_zero_iff _).2 (s0 u))]
      exact t3 u hu
    refine ⟨t, ⟨t1, k * s⁻¹, ?_⟩, ?_⟩
    · have i : C.c (s⁻¹ : (Ad K)ˣ) * s = 1 := by rw [← hs, ← map_mul]; simp
      change algebraMap K (Ad K) t * s = _ at hk
      rw [Units.val_mul, map_mul]
      linear_combination (C.c (s⁻¹ : (Ad K)ˣ) * s * (s⁻¹ : (Ad K)ˣ)) * hk -
        algebraMap K (Ad K) t * (s * (s⁻¹ : (Ad K)ˣ) * i + s.mul_inv)
    · refine t2.imp (fun e => ?_) fun e => ?_ <;> ext W <;> have := t4 W.embedding <;>
        simp only [InfinitePlace.mk_embedding, e] at this <;>
        simp only [PositiveSignPlaces, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and] <;>
        split_ifs at this with h1 h2 <;> simp only [*, not_true, not_false_iff, and_true, and_false, false_and,
          true_and, or_false, false_or, iff_true, iff_false, not_lt, or_self] <;> linarith
  obtain ⟨a₀, h₀, -⟩ := p2 ∅
  refine ⟨_, fun a h => p1 a a₀ h h₀, fun P hP => ?_, fun a a' h h' => ⟨fun e => ?_, fun ⟨y, e⟩ => ?_⟩⟩
  · obtain ⟨a, h, e | e⟩ := p2 P
    · exact ⟨a, h, e⟩
    · have h1 := p1 a a₀ h h₀
      have h2 := card_sd P {W₀}
      rw [← e, Finset.card_singleton] at h2
      exfalso; grind
  · obtain ⟨h1, k, hk⟩ := h.quo h'
    have := neg_eq e0 h.1 h'.1
    rw [e, symmDiff_self] at this
    obtain ⟨y, hy⟩ := hasse C hU h1 (Units.ne_zero _) hk fun W => lt_of_le_of_ne
      (not_lt.1 (Finset.filter_eq_empty_iff.1 this (Finset.mem_univ W))) (re0 _ h1 (Units.ne_zero _)).symm
    have y0 : y ≠ 0 := by rintro rfl; simp at hy
    refine ⟨Units.mk0 y y0 * a⁻¹, Units.ext ?_⟩
    have := a.ne_zero
    simp only [Units.val_mul, Units.coe_star, star_mul', Units.val_inv_eq_inv_val, star_inv₀, h.1, Units.val_mk0] at hy ⊢
    field_simp
    linear_combination hy
  · ext W
    have : (W.embedding a').re = Complex.normSq (W.embedding y) * (W.embedding a).re := by
      rw [e, mul_right_comm, Units.val_mul, Units.val_mul, map_mul, map_mul, Units.coe_star, emb_star,
        ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]
    simp only [PositiveSignPlaces, Finset.mem_filter, this, mul_assoc]
    rw [mul_pos_iff_of_pos_left (Complex.normSq_pos.2 (by simp))]
end UnitaryBaseChange.Ct
end
end
section
open scoped NumberField TensorProduct Classical ComplexConjugate Matrix
open NumberField Matrix Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Ct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
section
variable {K : Type} [Field K] [NumberField K] [Algebra E K] (ι : K →ₐ[E] 𝔅) {g : K}
include A in
theorem mem_range_of_commute_generator (hN : 0 < N) (hg : Algebra.adjoin E {g} = ⊤) (hd : Module.finrank E K = N) {b : 𝔅}
    (hb : Commute b (ι g)) : b ∈ ι.range := by
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary _)
  let _ := (A.φ i).toAlgebra
  have := A.simple
  obtain ⟨Ψ, hΨ⟩ := exPsi A hN i
  obtain ⟨X⟩ := exEig A ι hN hg hd i
  let Z := (Subalgebra.centralizer E {ι g}).toSubmodule
  let e := Module.finBasis E Z
  have l1 := (Module.Flat.linearIndependent_one_tmul (S := ℂ)
    (e.linearIndependent.map' Z.subtype Z.ker_subtype)).map' Ψ.toLinearMap Ψ.toLinearEquiv.ker
  let L : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    .mulRight ℂ (X.V⁻¹).val ∘ₗ .mulLeft ℂ X.V.val ∘ₗ diagonalLinearMap _ ℂ ℂ
  have l2 : LinearIndependent ℂ fun k => ((X.V⁻¹).val * A.ψ i (e k).1 * X.V.val).diag := by
    refine .of_comp L (Eq.mpr (congrArg (LinearIndependent ℂ ·) ?_) l1)
    refine funext fun k => Eq.trans ?_ (hΨ (e k).1).symm
    change X.V.val * diagonal _ * _ = _
    rw [← diag_of X.ig]
    · simp [mul_assoc]
    · have := congrArg (A.ψ i) ((e k).2 _ rfl)
      rw [map_mul, map_mul] at this
      have d : diagonal (fun a => X.σ a g) = (X.V⁻¹).val * A.ψ i (ι g) * X.V.val := by rw [mul_assoc, X.dg]; simp
      simp only [d, mul_assoc, Units.mul_inv_cancel_left]
      rw [← mul_assoc (A.ψ i _), ← this, mul_assoc]
  have l3 := l2.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at l3
  have : LinearMap.range ι.toLinearMap = Z := Submodule.eq_of_le_of_finrank_le (by
    rintro _ ⟨y, rfl⟩ _ rfl; exact (map_mul ι _ _).symm.trans ((congrArg ι (mul_comm _ _)).trans (map_mul ι _ _)))
    (by rwa [LinearMap.finrank_range_of_inj ι.toRingHom.injective, hd])
  have hb : b ∈ Z := by rintro _ rfl; exact hb.symm
  rwa [← this] at hb
end
structure Tor (γ : 𝔅ˣ) where
  K : Type
  [f : Field K]
  [nf : NumberField K]
  [cm : IsCMField K]
  [al : Algebra E K]
  [sm : StarModule E K]
  ι : K →ₐ[E] 𝔅
  g : K
  hg : ι g = γ
  gen : Algebra.adjoin E {g} = ⊤
  dim : Module.finrank E K = N
  sg : star g * g = 1
attribute [instance] Tor.f Tor.nf Tor.cm Tor.al Tor.sm
theorem exTor (hN : 0 < N) {γ : 𝔅ˣ} (h : A.Good γ) : Nonempty (Tor (E := E) (N := N) γ) := by
  have := A.simple
  set p := minpoly E γ.val with hp
  have : Fact (Irreducible p) := ⟨h.1⟩
  let K := AdjoinRoot p
  let ι : K →ₐ[E] 𝔅 := Ideal.Quotient.liftₐ _ (aeval γ.val) fun a ha => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hp]
  let g : K := AdjoinRoot.root p
  have hg : ι g = γ := aeval_X _
  have : FiniteDimensional E K := (AdjoinRoot.powerBasis h.1.ne_zero).finite
  have : NumberField K := NumberField.of_module_finite E K
  have gen : Algebra.adjoin E {g} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  have n1 : ∀ φ : K →+* ℂ, conj (φ g) * φ g = 1 := fun φ => by
    have k : ∀ (φ : K →+* ℂ) i, φ.comp (algebraMap E K) = A.φ i → ‖φ g‖ = 1 := fun φ i e => by
      obtain ⟨v, v0, hv⟩ := exists_common_eigenvector_of_embedding A ι hN gen i φ e
      refine h.2.2 i _ ?_
      rw [IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
      exact ⟨v, v0, by rw [sub_mulVec, ← hg, hv, sub_eq_zero]; ext; simp [mulVec_diagonal]⟩
    obtain ⟨i, hi⟩ := A.bij.2 (.mk (φ.comp (algebraMap E K)))
    rw [Complex.conj_mul']
    obtain e | e := InfinitePlace.mk_eq_iff.1 hi.symm
    · simp [k φ i e]
    · have := k (ComplexEmbedding.conjugate φ) i e
      rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj] at this
      simp [this]
  have n2 : ∀ φ : K →+* ℂ, φ g⁻¹ = conj (φ g) := fun φ => by rw [map_inv₀]; exact (eq_inv_of_mul_eq_one_left (n1 φ)).symm
  have n3 : ∀ φ : K →+* ℂ, φ.comp ((algebraMap E K).comp (starRingEnd E)) = (starRingEnd ℂ).comp (φ.comp (algebraMap E K)) :=
    fun φ => RingHom.ext fun a => UnitaryTraceComparison.CMClassFieldTheory.emb_star (φ.comp (algebraMap E K)) a
  let φ₀ : K →+* ℂ := Classical.arbitrary _
  let τ : K →+* K := AdjoinRoot.lift ((algebraMap E K).comp (starRingEnd E)) g⁻¹ (φ₀.injective (by
    rw [hom_eval₂, n3, n2, ← hom_eval₂, ← hom_eval₂, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]; simp))
  have hτ : ∀ (φ : K →+* ℂ) y, φ (τ y) = conj (φ y) := fun φ => RingHom.congr_fun
    (show φ.comp τ = (starRingEnd ℂ).comp φ from AdjoinRoot.ringHom_ext (by
      refine Eq.trans ?_ (n3 φ); ext a; exact congrArg φ (AdjoinRoot.lift_of _)) (by
      exact (congrArg φ (AdjoinRoot.lift_root _)).trans (n2 φ)))
  have : IsCMField K := by
    let _ : StarRing K :=
      { star := τ
        star_involutive := fun y => φ₀.injective (by rw [hτ, hτ, Complex.conj_conj])
        star_mul := fun x y => (map_mul τ x y).trans (mul_comm _ _)
        star_add := map_add τ }
    exact UnitaryTraceComparison.CMClassFieldTheory.isCMField_of_map_star_eq_conj (E := E) hτ
  have : StarModule E K := ⟨fun a x => φ₀.injective (by
    rw [UnitaryTraceComparison.CMClassFieldTheory.emb_star, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, UnitaryTraceComparison.CMClassFieldTheory.emb_star]
    exact congrArg (· * _) (RingHom.congr_fun (n3 φ₀) a).symm)⟩
  exact ⟨{ K := K, ι := ι, g := g, hg := hg, gen := gen
           dim := (AdjoinRoot.powerBasis h.1.ne_zero).finrank.trans h.2.1
           sg := φ₀.injective (by rw [map_mul, UnitaryTraceComparison.CMClassFieldTheory.emb_star, n1, map_one]) }⟩
variable {γ : 𝔅ˣ} (T : Tor (E := E) (N := N) γ)
theorem Tor.bar {R : Type} [Ring R] [StarRing R] [Algebra E R] (f : 𝔅 →ₐ[E] R) (hf : ∀ b, f (star b) = star (f b))
    {z : R} (hz : star (f γ) * z * f γ = z) (y : T.K) : star (f (T.ι y)) * z = z * f (T.ι (star y)) := by
  have hy : y ∈ Algebra.adjoin E {T.g} := T.gen ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [hx, T.hg]
    conv_rhs => rw [← hz, ← T.hg, mul_assoc, ← map_mul, ← map_mul, mul_comm T.g, T.sg, map_one, map_one, mul_one, T.hg]
  | algebraMap r =>
    rw [UnitaryTraceComparison.CMClassFieldTheory.star_alg, T.ι.commutes, T.ι.commutes, ← hf, ← algebraMap_star_comm, f.commutes, Algebra.commutes]
  | add x y _ _ a b => simp only [map_add, star_add, a, b, add_mul, mul_add]
  | mul x y _ _ a b =>
    rw [map_mul, map_mul, star_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc, ← map_mul, ← map_mul, star_mul]
theorem sgn_prod {n : Type} [Fintype n] {l : n → ℝ} (hl : ∀ a, l a ≠ 0) :
    0 < (∏ a, l a) * (-1) ^ (Fintype.card n + (Finset.univ.filter fun a => 0 < l a).card) := by
  have := Finset.prod_pos (s := Finset.univ) (f := fun a => l a * -1 * if 0 < l a then -1 else 1) fun a _ => by
    split_ifs with c
    · linarith
    · have := lt_of_le_of_ne (not_lt.1 c) (hl a); linarith
  rwa [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    Finset.prod_const_one, mul_one, mul_assoc, ← pow_add] at this
def cN {I n X : Type} [Fintype n] (β : I × n ≃ X) (P : Finset X) (i : I) : ℕ :=
  (Finset.univ.filter fun a => β (i, a) ∈ P).card
theorem signMatrix_mul_self₃ (i : A.I) : A.S i * A.S i = 1 := by
  rw [Arc.S, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext a
  norm_cast; simp
theorem conjTranspose_mul_form_eq_form_mul_star (i : A.I) (b : 𝔅) : (A.ψ i b)ᴴ * A.S i = A.S i * A.ψ i (star b) := by
  rw [A.adj]; change _ = A.S i * (A.S i * _ * A.S i); rw [← mul_assoc, ← mul_assoc, signMatrix_mul_self₃, one_mul]
theorem sig (hN : 0 < N) {h : 𝔅ˣ} (hs : star h = h) (hz : star γ * h * γ = h) :
    ∃ (β : A.I × Fin N ≃ InfinitePlace T.K) (ε : InfinitePlace T.K → ℝ), (∀ W, ε W ≠ 0) ∧ ∀ a : T.Kˣ, star a.val = a →
      ∀ i, ((∃ y : GL (Fin N) ℂ, A.S i * A.ψ i (h * T.ι a) = y.valᴴ * A.S i * y.val) ↔ cN β (PositiveSignPlaces ε a) i = A.p i) ∧
        ∃ r : ℝ, (A.ψ i (h * T.ι a)).det = r ∧ 0 < r * (-1) ^ (cN β (PositiveSignPlaces ε a) i + A.p i) := by
  have X := fun i => Classical.choice (exEig A T.ι hN T.gen T.dim i)
  have cm : ∀ i a, (InfinitePlace.mk ((X i).σ a)).comap (algebraMap E T.K) = .mk (A.φ i) := fun i a => by
    rw [InfinitePlace.comap_mk, (X i).ov]
  let β : A.I × Fin N ≃ InfinitePlace T.K := .ofBijective (fun p => .mk ((X p.1).σ p.2)) ⟨fun ⟨i, a⟩ ⟨j, b⟩ e => by
    obtain rfl : i = j := A.bij.1 ((cm i a).symm.trans ((congrArg (InfinitePlace.comap · (algebraMap E T.K)) e).trans (cm j b)))
    exact congrArg _ ((X i).inj e), fun W => by
    obtain ⟨i, hi⟩ := A.bij.2 (W.comap (algebraMap E T.K))
    obtain ⟨a, ha⟩ := (X i).rng W hi.symm
    exact ⟨(i, a), ha⟩⟩
  let G := fun i => (X i).V.valᴴ * (A.S i * A.ψ i h) * (X i).V.val
  have g1 : ∀ i y, (X i).V.valᴴ * (A.S i * A.ψ i (h * T.ι y)) * (X i).V.val = G i * diagonal fun a => (X i).σ a y :=
    fun i y => by simp only [G, map_mul, mul_assoc, (X i).dg]
  have g2 : ∀ i, G i = diagonal (G i).diag := fun i => diag_of (X i).ig (by
    have := T.bar (AlgHom.id E 𝔅) (fun _ => rfl) (congrArg Units.val hz) (star T.g)
    simp only [AlgHom.id_apply, star_star] at this
    rw [← g1, ← this, map_mul, ← mul_assoc (A.S i), ← conjTranspose_mul_form_eq_form_mul_star, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul,
      (X i).dg, conjTranspose_mul, diagonal_conjTranspose]
    simp only [mul_assoc]
    congr 2; ext a; simp [UnitaryTraceComparison.CMClassFieldTheory.emb_star])
  have SH : ∀ i, (A.S i)ᴴ = A.S i := fun i => by rw [Arc.S, diagonal_conjTranspose]; congr 1; ext; simp
  have g3 : ∀ i a, G i a a = (G i a a).re := fun i a => by
    have : (G i)ᴴ = G i := by
      simp only [G, conjTranspose_mul, conjTranspose_conjTranspose, SH, conjTranspose_mul_form_eq_form_mul_star, mul_assoc]
      rw [show star h.val = h from congrArg Units.val hs]
    exact (Complex.conj_eq_iff_re.1 (congrFun (congrFun this a) a)).symm
  have dS : ∀ i, A.S i = diagonal fun a => (((A.sg i a : ℤ) : ℝ) : ℂ) := fun i => by simp [Arc.S]
  have g4 : ∀ i a, (G i a a).re ≠ 0 := fun i a e => by
    have u : IsUnit (G i) := (((X i).V.isUnit.star).mul
      ((IsUnit.of_mul_eq_one _ (signMatrix_mul_self₃ A i)).mul (h.isUnit.map (A.ψ i)))).mul (X i).V.isUnit
    rw [g2, isUnit_diagonal, Pi.isUnit_iff] at u
    exact (u a).ne_zero ((g3 i a).trans (by simp [e]))
  refine ⟨β, fun W => (G (β.symm W).1 (β.symm W).2 (β.symm W).2).re, fun W => g4 _ _, fun a ha i => ?_⟩
  let l := fun b => ((X i).σ b a).re * (G i b b).re
  have l0 : ∀ b, l b ≠ 0 := fun b => mul_ne_zero (re0 _ ha a.ne_zero) (g4 i b)
  have m0 : ∀ b, ((A.sg i b : ℤ) : ℝ) ≠ 0 := fun b => by simp
  have e : (X i).V.valᴴ * (A.S i * A.ψ i (h * T.ι a)) * (X i).V.val = diagonal fun b => (l b : ℂ) := by
    rw [g1, g2, diagonal_mul_diagonal]
    congr 1; ext b
    rw [diag_apply, g3, mul_comm, Complex.ofReal_mul]
    exact congrArg (· * _) (Complex.ext rfl (im0 _ ha))
  have c1 : cN β (PositiveSignPlaces (fun W => (G (β.symm W).1 (β.symm W).2 (β.symm W).2).re) a) i =
      (Finset.univ.filter fun b => 0 < l b).card := by
    refine congrArg _ (Finset.filter_congr fun b _ => ?_)
    simp only [PositiveSignPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact iff_of_eq (congrArg (0 < · * _) (re_mk _ _))
  have c2 : A.p i = (Finset.univ.filter fun b => 0 < ((A.sg i b : ℤ) : ℝ)).card :=
    congrArg _ (Finset.filter_congr fun b _ => by obtain e | e := Int.units_eq_one_or (A.sg i b) <;> simp [e])
  rw [c1, c2, ← sylvester_inertia_iff_card_pos_eq l0 m0, ← dS, ← e]
  refine ⟨⟨fun ⟨y, hy⟩ => ⟨y * (X i).V, by rw [hy]; simp [mul_assoc]⟩, fun ⟨y, hy⟩ => ⟨y * (X i).V⁻¹, ?_⟩⟩, ?_⟩
  · rw [Units.val_mul, conjTranspose_mul, mul_assoc _ y.valᴴ, mul_assoc, ← mul_assoc _ y.val, ← hy, mul_assoc,
      Units.mul_inv, mul_one, ← mul_assoc, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, one_mul]
  · have d := congrArg det e
    have v0 : Complex.normSq (X i).V.val.det ≠ 0 := by simpa using ((isUnit_iff_isUnit_det _).1 (X i).V.isUnit).ne_zero
    have s0 := Finset.prod_ne_zero_iff.2 fun b (_ : b ∈ Finset.univ) => m0 b
    rw [det_mul, det_mul, det_mul, det_conjTranspose, mul_right_comm, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, dS, det_diagonal, det_diagonal, ← Complex.ofReal_prod, ← Complex.ofReal_prod] at d
    refine ⟨(∏ b, l b) / (Complex.normSq (X i).V.val.det * ∏ b, ((A.sg i b : ℤ) : ℝ)), ?_, ?_⟩
    · rw [Complex.ofReal_div, ← d, Complex.ofReal_mul, ← mul_assoc, mul_div_cancel_left₀]
      exact_mod_cast mul_ne_zero v0 s0
    · have := mul_pos (sgn_prod l0) (sgn_prod m0)
      rw [mul_mul_mul_comm, ← pow_add, add_add_add_comm, pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at this
      refine (div_pos this (mul_pos (lt_of_le_of_ne (Complex.normSq_nonneg _) v0.symm) (mul_self_pos.2 s0))).trans_eq ?_
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero v0 (mul_ne_zero s0 s0)) (mul_ne_zero v0 s0)]; ring
end UnitaryBaseChange.Ct
end
end
section
open scoped NumberField TensorProduct Classical ComplexConjugate Matrix symmDiff
open NumberField Matrix AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Ct
theorem ncard_finsets_even_card_add {X : Type} [Fintype X] [Nonempty X] (m : ℕ) :
    {P : Finset X | Even (P.card + m)}.ncard = 2 ^ (Fintype.card X - 1) := by
  let x : X := Classical.arbitrary _
  have e : (fun P : Finset X => P.erase x) '' {P | Even (P.card + m)} = (Finset.univ.erase x).powerset := by
    ext Q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset, Finset.subset_erase, Finset.subset_univ, true_and]
    refine ⟨fun ⟨P, _, h⟩ => h ▸ Finset.notMem_erase _ _, fun h => ?_⟩
    by_cases c : Even (Q.card + m)
    · exact ⟨Q, c, Finset.erase_eq_of_notMem h⟩
    · exact ⟨insert x Q, by rw [Finset.card_insert_of_notMem h]; grind, Finset.erase_insert h⟩
  rw [← Set.InjOn.ncard_image (f := fun P : Finset X => P.erase x), e, Set.ncard_coe_finset, Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  intro P hP Q hQ h
  have hc := congrArg Finset.card h
  simp only [Set.mem_ofPred_eq, Finset.card_erase_eq_ite] at hP hQ hc h
  have k : x ∈ P ↔ x ∈ Q := by
    have p : ∀ R : Finset X, x ∈ R → 0 < R.card := fun R h => Finset.card_pos.2 ⟨x, h⟩
    have := p P; have := p Q
    grind
  ext y
  by_cases c : y = x
  · rw [c, k]
  · simpa [c] using congrArg (y ∈ ·) h
section
variable {I X : Type} [Fintype I] [DecidableEq I] {N : ℕ} (β : I × Fin N ≃ X)
theorem ncard_finsets_cN_eq_prod_choose (p : I → ℕ) : {P : Finset X | ∀ i, cN β P i = p i}.ncard = ∏ i, N.choose (p i) := by
  have : Fintype X := .ofEquiv _ β
  let f : Finset X → I → Finset (Fin N) := fun P i => Finset.univ.filter fun a => β (i, a) ∈ P
  have e : f '' {P | ∀ i, cN β P i = p i} = ↑(Fintype.piFinset fun i => Finset.powersetCard (p i) (Finset.univ : Finset (Fin N))) := by
    ext Q
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_powersetCard_univ]
    refine ⟨fun ⟨P, h, e⟩ => e ▸ h, fun h => ?_⟩
    have : f (Finset.univ.filter fun x => (β.symm x).2 ∈ Q (β.symm x).1) = Q := by ext; simp [f]
    exact ⟨_, fun i => (congrArg Finset.card (congrFun this i)).trans (h i), this⟩
  rw [← Set.InjOn.ncard_image (f := f), e, Set.ncard_coe_finset, Fintype.card_piFinset]
  · simp
  · intro P _ Q _ h
    ext x
    simpa [f] using congrArg ((β.symm x).2 ∈ ·) (congrFun h (β.symm x).1)
theorem sum_cN_eq_card (P : Finset X) : ∑ i, cN β P i = P.card := by
  simp only [cN, Finset.card_filter]
  rw [← Fintype.sum_prod_type' fun i a => if β (i, a) ∈ P then 1 else 0, ← Finset.card_filter]
  exact Finset.card_equiv β (by simp)
end
section nrm
variable {E B : Type} [Field E] [Ring B] [Algebra E B] {n : Type} [Fintype n] [DecidableEq n] (e : Module.Basis n E B)
  {R : Type} [CommRing R] [Algebra E R]
theorem lmm (x : R) (b : B) : Algebra.leftMulMatrix (e.baseChange R) (x ⊗ₜ b) =
    x • (Algebra.leftMulMatrix e b).map (algebraMap E R) := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def, mul_comm]
theorem det_ext [Infinite E] {M M' : n → Matrix n n E} (h : ∀ y : n → E, (∑ k, y k • M k).det = (∑ k, y k • M' k).det)
    (y : n → R) : (∑ k, y k • (M k).map (algebraMap E R)).det = (∑ k, y k • (M' k).map (algebraMap E R)).det := by
  have k : ∀ {S : Type} [CommRing S] [Algebra E S] (y : n → S) (M : n → Matrix n n E),
      MvPolynomial.aeval y (∑ k, (MvPolynomial.X k : MvPolynomial n E) • (M k).map MvPolynomial.C).det =
        (∑ k, y k • (M k).map (algebraMap E S)).det := fun y M => by
    rw [AlgHom.map_det]; congr 1; ext; simp [Matrix.sum_apply]
  rw [← k, ← k]
  refine congrArg _ (MvPolynomial.funext fun z => ?_)
  simpa [← MvPolynomial.aeval_eq_eval, k] using h z
end nrm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem norm_mat {K : Type} [Field K] {n : ℕ} (x : Matrix (Fin n) (Fin n) K) : Algebra.norm K x = x.det ^ n := by
  let e : Matrix (Fin n) (Fin n) K ≃ₗ[K] (Fin n → Fin n → K) := transposeLinearEquiv _ _ K K
  rw [Algebra.norm_apply, ← LinearMap.det_conj _ e]
  have := LinearMap.det_pi (R := K) (fun _ : Fin n => toLin' x)
  simp only [LinearMap.det_toLin', Finset.prod_const, Finset.card_fin] at this
  rw [← this]; congr 1
theorem norm_one {R : Type} [CommRing R] [Algebra E R] (b : 𝔅) :
    Algebra.norm R ((1 : R) ⊗ₜ[E] b) = algebraMap E R (Algebra.norm E b) := by
  let e := Module.finBasis E 𝔅
  rw [Algebra.norm_eq_matrix_det (e.baseChange R), lmm, one_smul, Algebra.norm_eq_matrix_det e, RingHom.map_det]; rfl
theorem norm_inf (hN : 0 < N) (i : A.I) (b : 𝔅) : A.φ i (Algebra.norm E b) = (A.ψ i b).det ^ N := by
  let _ := (A.φ i).toAlgebra
  obtain ⟨Ψ, hΨ⟩ := exPsi A hN i
  rw [← norm_mat, ← hΨ, Algebra.norm_eq_of_algEquiv, norm_one]; rfl
include A in
theorem norm_star (hN : 0 < N) (b : 𝔅) : Algebra.norm E (star b) = star (Algebra.norm E b) := by
  obtain ⟨i, -⟩ := A.bij.2 (Classical.arbitrary _)
  refine (A.φ i).injective ?_
  rw [UnitaryTraceComparison.CMClassFieldTheory.emb_star, norm_inf A hN, norm_inf A hN, map_pow]
  have := congrArg det (conjTranspose_mul_form_eq_form_mul_star A i b)
  rw [det_mul, det_mul, mul_comm, det_conjTranspose] at this
  rw [← mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ((det_mul _ _).symm.trans ((congrArg det (signMatrix_mul_self₃ A i)).trans det_one))) this]
  rfl
include A in
theorem norm_star_finiteAdelic (hN : 0 < N) (x : FiniteAdelicAlgebra E 𝔅) : Algebra.norm (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x) = star (Algebra.norm (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) := by
  let e := Module.finBasis E 𝔅
  have sa : ∀ a : E, star (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a) = algebraMap E _ (star a) := (UnitaryLift.cA E).ext
  rw [← (e.baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).sum_repr x]
  generalize (e.baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).repr x = y
  simp only [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, star_sum,
    TensorProduct.star_tmul, Algebra.norm_eq_matrix_det (e.baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), map_sum, lmm]
  rw [det_ext (M' := fun k => (Algebra.leftMulMatrix e (e k)).map star) fun z => ?_]
  · refine Eq.trans ?_ ((starRingEnd _).map_det _).symm
    congr 1; ext i j : 1
    simp only [Matrix.sum_apply, starRingEnd_apply, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, star_sum,
      star_mul', sa]
  · have := norm_star A hN (∑ k, star (z k) • e k)
    simp only [star_sum, star_smul, star_star, Algebra.norm_eq_matrix_det e, map_sum, map_smul] at this
    refine this.trans (((starRingEnd _).map_det _).trans ?_)
    congr 1; ext i j : 1; simp [Matrix.sum_apply, starRingEnd_apply]
theorem parity (hN : Odd N) (hU : UnitaryLift.Unr E) {h : 𝔅ˣ} (hs : star h = h) {x : FiniteAdelicUnits₃ E 𝔅} (hx : rat h = star x * x)
    {c : A.I → ℕ} (hc : ∀ i, ∃ r : ℝ, (A.ψ i h).det = r ∧ 0 < r * (-1) ^ c i) : Even (∑ i, c i) := by
  have e := congrArg (fun u : FiniteAdelicUnits₃ E 𝔅 => Algebra.norm (AutomorphicRepresentationsGL.FiniteAdeles₄ E) u.val) hx
  simp only [Units.val_mul, map_mul, Units.coe_star, norm_star_finiteAdelic A hN.pos] at e
  have := even_card_negative_places_of_adelic_norm (UnitaryLift.cA E) hU (a := Algebra.norm E h.val) (k := Units.map (Algebra.norm (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) x)
    (by rw [← norm_star A hN.pos]; exact congrArg (fun u : 𝔅ˣ => Algebra.norm E u.val) hs)
    (h.isUnit.map _).ne_zero ((norm_one _).symm.trans e)
  rw [Finset.even_sum_iff_even_card_odd]
  convert this using 1
  refine Finset.card_bijective _ A.bij fun i => ?_
  obtain ⟨r, h1, h2⟩ := hc i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, re_mk, norm_inf A hN.pos, h1]
  rw [← Complex.ofReal_pow, Complex.ofReal_re, hN.pow_neg_iff]
  obtain c | c := (c i).even_or_odd
  · rw [c.neg_one_pow, mul_one] at h2
    exact iff_of_false (Nat.not_odd_iff_even.2 c) h2.le.not_gt
  · rw [c.neg_one_pow] at h2
    simpa [c] using h2
theorem incl_star (b : 𝔅) : (Algebra.TensorProduct.includeRight (star b) : FiniteAdelicAlgebra E 𝔅) =
    star (Algebra.TensorProduct.includeRight b) := by simp
variable {γ : 𝔅ˣ} (T : Tor (E := E) (N := N) γ)
include A in
theorem exJ (hN : 0 < N) (C : AdConj T.K) : ∃ j : Ad T.K →+* FiniteAdelicAlgebra E 𝔅, Function.Injective j ∧
    (∀ y, j (algebraMap _ _ y) = 1 ⊗ₜ T.ι y) ∧ (∀ x, Commute x (1 ⊗ₜ γ.val) → x ∈ j.range) ∧
    ∀ z : FiniteAdelicAlgebra E 𝔅, star (1 ⊗ₜ γ.val) * z * 1 ⊗ₜ γ.val = z → ∀ s, star (j s) * z = z * j (C.c s) := by
  have := A.simple
  let Ψ := RingEquiv.ofBijective _ (UnitaryTraceComparison.CMClassFieldTheory.Ps_bij (E := E) (K := T.K))
  let J := Algebra.TensorProduct.map (AlgHom.id E (Ad E)) T.ι
  have hJ : Function.Injective J := Module.Flat.lTensor_preserves_injective_linearMap (M := Ad E) T.ι.toLinearMap
    T.ι.toRingHom.injective
  refine ⟨J.toRingHom.comp Ψ.symm.toRingHom, hJ.comp Ψ.symm.injective, fun y => ?_, fun x hx => ?_, fun z hz s => ?_⟩
  · have : Ψ (1 ⊗ₜ y) = algebraMap _ _ y := (UnitaryTraceComparison.CMClassFieldTheory.Ps_tmul 1 _).trans (by rw [map_one, one_mul])
    rw [← this]; exact congrArg J (Ψ.symm_apply_apply _)
  · have : x ∈ Subalgebra.centralizer E (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) '' {γ.val}) := by
      rintro _ ⟨_, rfl, rfl⟩; exact hx.symm
    rw [Subalgebra.centralizer_coe_image_includeRight_eq_center_tensorProduct] at this
    obtain ⟨w, rfl⟩ := this
    clear hx
    induction w with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a b =>
      obtain ⟨y, hy⟩ := mem_range_of_commute_generator A T.ι hN T.gen T.dim (b := b.1) (by rw [T.hg]; exact (b.2 _ rfl).symm)
      exact ⟨Ψ (a ⊗ₜ y), (congrArg J (Ψ.symm_apply_apply _)).trans (congrArg (a ⊗ₜ ·) hy)⟩
  · obtain ⟨s, rfl⟩ := Ψ.surjective s
    rw [show C.c (Ψ s) = Ψ _ from (UnitaryTraceComparison.CMClassFieldTheory.Ps_dag_eq_conj_Ps (UnitaryLift.cA E) C s).symm]
    change star (J (Ψ.symm _)) * z = z * J (Ψ.symm _)
    rw [Ψ.symm_apply_apply, Ψ.symm_apply_apply]
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, star_add, add_mul, mul_add, ha, hb]
    | tmul a y =>
      have := T.bar (R := FiniteAdelicAlgebra E 𝔅) Algebra.TensorProduct.includeRight incl_star hz y
      change star a ⊗ₜ star (T.ι y) * z = z * star a ⊗ₜ T.ι (star y)
      have s1 : ∀ b : 𝔅, star a ⊗ₜ[E] b = star a • (1 : Ad E) ⊗ₜ[E] b := fun b => by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have e : star ((1 : Ad E) ⊗ₜ[E] T.ι y) = 1 ⊗ₜ star (T.ι y) := by rw [TensorProduct.star_tmul, star_one]
      rw [s1, s1, smul_mul_assoc, mul_smul_comm, ← e]
      exact congrArg _ this
end UnitaryBaseChange.Ct
end
end
section
open scoped NumberField TensorProduct Classical ComplexConjugate Matrix
open NumberField Matrix AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Ct
section grp
variable {G : Type} [Group G] [StarMul G] {γ z z' d δ b : G}
def IsStarConjFixed (γ z : G) : Prop := star γ * z * γ = z
def Dm (γ d : G) : Prop := Commute d γ ∧ ∀ z, IsStarConjFixed γ z → star d * z * γ = z * d
def HasAbelianCentralizer (γ : G) : Prop := ∀ x y, Commute x γ → Commute y γ → Commute x y
theorem IsStarConjFixed.quo (h : IsStarConjFixed γ z) (h' : IsStarConjFixed γ z') : Commute (z⁻¹ * z') γ := by
  have : z⁻¹ * z' = γ⁻¹ * (z⁻¹ * z') * γ := by
    conv_lhs => rw [← h, ← h']
    group
  exact (congrArg (γ * ·) this).trans (by group) |>.symm
theorem IsStarConjFixed.mul (h : IsStarConjFixed γ z) (c : Commute d γ) : IsStarConjFixed γ (z * d) := by
  rw [IsStarConjFixed, ← mul_assoc, mul_assoc _ d, c.eq, ← mul_assoc, h]
theorem IsStarConjFixed.tr (h : IsStarConjFixed γ z) (x : G) : IsStarConjFixed (x⁻¹ * γ * x) (star x * z * x) := by
  conv_rhs => rw [← h]
  simp only [IsStarConjFixed, star_mul, star_inv]
  conv_rhs => rw [← h]
  group
theorem fx_of_star_mul_eq (h : star δ * γ = δ) : IsStarConjFixed γ δ := by
  have := congrArg star h
  rw [star_mul, star_star] at this
  rw [IsStarConjFixed, this, h]
theorem dm_of_hasAbelianCentralizer (a : HasAbelianCentralizer γ) (c : Commute d γ) (h : IsStarConjFixed γ z) (e : star d * z * γ = z * d) : Dm γ d := ⟨c, fun z' h' => by
  have c1 := h.quo h'
  calc _ = star d * z * (z⁻¹ * z' * γ) := by group
    _ = z * (d * (z⁻¹ * z')) := by rw [c1.eq, ← mul_assoc, e, mul_assoc]
    _ = _ := by rw [(a _ _ c c1).eq]; group⟩
theorem Dm.herm (h : Dm γ d) (e : star δ * γ = δ) : star (δ * d⁻¹) = δ * d⁻¹ ∧ IsStarConjFixed γ (δ * d⁻¹) := by
  refine ⟨?_, (fx_of_star_mul_eq e).mul h.1.inv_left⟩
  rw [star_mul, star_inv, inv_mul_eq_iff_eq_mul, eq_mul_inv_of_mul_eq e, mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc,
    h.1.inv_left.eq, ← mul_assoc, ← mul_assoc, h.2 _ (fx_of_star_mul_eq e), mul_inv_cancel_right]
theorem Dm.nrm (h : Dm γ d) (s : star z = z) (f : IsStarConjFixed γ z) : star (z * d) * γ = z * d := by rw [star_mul, s, h.2 _ f]
theorem nrm_tw (e : star δ * γ = δ) : star (star b * δ * b) * (b⁻¹ * γ * b) = star b * δ * b := by
  conv_rhs => rw [← e]
  simp only [star_mul, star_star]; group
theorem nrm_comm (e : star δ * γ = δ) (e' : star (star b * δ * b) * γ = star b * δ * b) : Commute b γ := by
  have := mul_left_cancel ((nrm_tw e).trans e'.symm)
  calc b * γ = b * (b⁻¹ * γ * b) := by rw [this]
    _ = γ * b := by group
end grp
theorem twistedNorm_eq_iff {R : Type} [Ring R] [StarRing R] {δ γ : Rˣ} : twistedNorm₂ δ = γ ↔ star δ * γ = δ := by
  rw [twistedNorm₂, inv_mul_eq_iff_eq_mul, eq_comm]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} {γ : 𝔅ˣ}
theorem rat_star (g : 𝔅ˣ) : rat (E := E) (star g) = star (rat g) := Units.ext (by simp [rat])
theorem IsStarConjFixed.rat {z : 𝔅ˣ} (h : IsStarConjFixed γ z) : IsStarConjFixed (rat (E := E) γ) (rat z) := by
  rw [IsStarConjFixed, ← rat_star, ← map_mul, ← map_mul, h]
theorem mp_conj (γ b : 𝔅ˣ) : minpoly E (b⁻¹ * γ * b).val = minpoly E γ.val := by
  simpa [ConjAct.units_smul_def] using
    minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv E 𝔅 (ConjAct.toConjAct b⁻¹)) γ.val
theorem good_conj (h : A.Good γ) (b : 𝔅ˣ) : A.Good (b⁻¹ * γ * b) := by
  rw [Arc.Good, mp_conj]
  refine ⟨h.1, h.2.1, fun i z hz => h.2.2 i z ?_⟩
  rw [Units.val_mul, map_mul, charpoly_mul_comm, ← map_mul, Units.val_mul, Units.mul_inv_cancel_left] at hz
  exact hz
section
variable (T : Tor (E := E) (N := N) γ)
def Tor.u : T.Kˣ →* 𝔅ˣ := Units.map T.ι.toRingHom.toMonoidHom
theorem unit_rng {K R : Type} [CommRing K] [Ring R] (j : K →+* R) (hj : Function.Injective j) {g : Rˣ}
    (h : ∀ x, Commute x g.val → x ∈ j.range) {x : Rˣ} (hx : Commute x g) : ∃ s : Kˣ, Units.map j.toMonoidHom s = x := by
  obtain ⟨s, hs⟩ := h _ hx.units_val
  obtain ⟨s', hs'⟩ := h _ hx.inv_left.units_val
  exact ⟨Units.mkOfMulEqOne s s' (hj (by rw [map_mul, hs, hs']; simp)), Units.ext hs⟩
include A
theorem Tor.cen (hN : 0 < N) {b : 𝔅ˣ} (hb : Commute b γ) : ∃ y, T.u y = b :=
  have := A.simple
  unit_rng T.ι.toRingHom T.ι.toRingHom.injective (fun _ hx => mem_range_of_commute_generator A T.ι hN T.gen T.dim (by rwa [T.hg])) hb
omit A
theorem Tor.comm (y : T.Kˣ) : Commute (T.u y) γ := Commute.units_of_val (by
  rw [← T.hg]; exact (Commute.all _ _).map T.ι)
theorem Tor.star_unit_mul_eq_mul_unit_star {z : 𝔅ˣ} (h : IsStarConjFixed γ z) (y : T.Kˣ) : star (T.u y) * z = z * T.u (star y) :=
  Units.ext (T.bar (AlgHom.id E 𝔅) (fun _ => rfl) (congrArg Units.val h) y)
end
theorem ab_A (hN : 0 < N) (h : A.Good γ) : HasAbelianCentralizer (rat (E := E) γ) := fun x y hx hy => by
  obtain ⟨T⟩ := exTor A hN h
  obtain ⟨j, -, -, h3, -⟩ := exJ A T hN (UnitaryLift.cA _)
  obtain ⟨s, hs⟩ := h3 _ hx.units_val
  obtain ⟨s', hs'⟩ := h3 _ hy.units_val
  exact Commute.units_of_val (by rw [← hs, ← hs']; exact (Commute.all _ _).map j)
theorem exists_dm_of_good (hN : 0 < N) (h : A.Good γ) : ∃ d, Dm γ d := by
  obtain ⟨T⟩ := exTor A hN h
  obtain ⟨a, ha⟩ : ∃ a : T.K, a + star a * T.g ≠ 0 := by
    by_contra! c
    obtain ⟨δ, d0, d⟩ := UnitaryTraceComparison.CMClassFieldTheory.ex_delta (K := T.K)
    have h1 := c 1
    have h2 := c δ
    rw [star_one] at h1
    rw [d] at h2
    exact mul_ne_zero two_ne_zero d0 (by linear_combination h2 + δ * h1)
  refine ⟨T.u (Units.mk0 _ ha), T.comm _, fun z hz => ?_⟩
  rw [T.star_unit_mul_eq_mul_unit_star hz, mul_assoc]
  refine congrArg _ (Units.ext ?_)
  change T.ι (star (a + _)) * γ.val = T.ι (a + _)
  rw [← T.hg, ← map_mul, star_add, star_mul', star_star, add_mul, mul_assoc, T.sg, mul_one, add_comm]
def RationalTwistedStabiliser (γ : 𝔅ˣ) (h : FiniteAdelicUnits₃ E 𝔅) : Subgroup (FiniteAdelicUnits₃ E 𝔅) := (Subgroup.centralizer {γ}).map rat ⊓ twC h
theorem mem_rationalTwistedStabiliser {h t : FiniteAdelicUnits₃ E 𝔅} : t ∈ RationalTwistedStabiliser γ h ↔ (∃ b, Commute b γ ∧ rat b = t) ∧ star t * h * t = h := by
  simp only [RationalTwistedStabiliser, Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff]; rfl
theorem dsc (hN : 0 < N) (S : SoftAt A) (g : A.Good γ) {h : FiniteAdelicUnits₃ E 𝔅} (f : IsStarConjFixed (rat γ) h) : MeetsCompactsFinitely (RationalTwistedStabiliser γ h) := fun Q hQ => by
  obtain ⟨T⟩ := exTor A hN g
  have := A.simple
  have X := fun i => Classical.choice (exEig A T.ι hN T.gen T.dim i)
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : A.I × Fin N × Fin N =>
    ∑ k, ‖(X p.1).V.val p.2.1 k‖ * ‖((X p.1).V⁻¹).val k p.2.2‖
  refine (((S.2.2.2.2.2.2.2.2.2 _ c (hQ.image Units.continuous_val)).preimage Units.val_injective.injOn).image
    rat).subset fun t ⟨h1, h2⟩ => ?_
  obtain ⟨⟨b, hb, rfl⟩, h2⟩ := mem_rationalTwistedStabiliser.1 h2
  obtain ⟨y, rfl⟩ := T.cen (A := A) hN hb
  refine ⟨_, ⟨⟨_, h1, rfl⟩, fun i a a' => le_trans ?_ (hc (i, a, a'))⟩, rfl⟩
  have e := T.bar (R := FiniteAdelicAlgebra E 𝔅) Algebra.TensorProduct.includeRight incl_star (congrArg Units.val f) y
  have e1 : rat (E := E) (T.u (star y * y)) = rat (T.u 1) := by
    rw [show star (rat (T.u y)) * h = h * rat (T.u (star y)) from Units.ext e, mul_assoc, ← map_mul, ← map_mul] at h2
    simpa using h2
  have e2 : star y.val * y = 1 := T.ι.toRingHom.injective (congrArg Units.val (S.2.2.2.2.2.2.1 e1))
  have e3 : ∀ σ : T.K →+* ℂ, ‖σ y‖ = 1 := fun σ => by
    have := congrArg (fun x => ‖σ x‖) e2
    simp only [map_mul, UnitaryTraceComparison.CMClassFieldTheory.emb_star, norm_mul, Complex.norm_conj, map_one, NormOneClass.norm_one] at this
    nlinarith [norm_nonneg (σ y)]
  rw [show A.ψ i (T.u y).val = (X i).V.val * diagonal (fun a => (X i).σ a y) * ((X i).V⁻¹).val by
    rw [← (X i).dg]; simp [Tor.u], mul_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [mul_diagonal, norm_mul, norm_mul, e3, mul_one]
def Sh (γ : 𝔅ˣ) (h : FiniteAdelicUnits₃ E 𝔅) : Set 𝔅ˣ :=
  {u | star u = u ∧ IsStarConjFixed γ u ∧ ∃ k, Commute k (rat γ) ∧ rat u = star k * h * k}
theorem core (hN : 0 < N) (hU : UnitaryLift.Unr E) (g : A.Good γ) {h₀ : 𝔅ˣ} (s0 : star h₀ = h₀) (f0 : IsStarConjFixed γ h₀) {h : FiniteAdelicUnits₃ E 𝔅}
    (s1 : star h = h) (f1 : IsStarConjFixed (rat γ) h) : ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (β : A.I × Fin N ≃ X) (m : ℕ)
    (P : 𝔅ˣ → Finset X), (∀ Q : Finset X, Even (Q.card + m) → ∃ u ∈ Sh γ h, P u = Q) ∧ ∀ u ∈ Sh γ h,
      Even ((P u).card + m) ∧ (∀ u' ∈ Sh γ h, P u = P u' ↔ ∃ b, Commute b γ ∧ u' = star b * u * b) ∧
      ∀ i, ((∃ y : GL (Fin N) ℂ, A.S i * A.ψ i u = y.valᴴ * A.S i * y.val) ↔ cN β (P u) i = A.p i) ∧
        ∃ r : ℝ, (A.ψ i u).det = r ∧ 0 < r * (-1) ^ (cN β (P u) i + A.p i) := by
  obtain ⟨T⟩ := exTor A hN g
  have := A.simple
  let C := UnitaryLift.cA T.K
  obtain ⟨j, j1, j2, j3, j4⟩ := exJ A T hN C
  let J : (Ad T.K)ˣ →* FiniteAdelicUnits₃ E 𝔅 := Units.map j.toMonoidHom
  have J1 : Function.Injective J := Units.map_injective j1
  have J3 : ∀ x, Commute x (rat γ) → ∃ s, J s = x := fun x => unit_rng j j1 j3
  have J4 : ∀ s, star (J s) * rat h₀ = rat h₀ * J (C.u s) := fun s => Units.ext (j4 _ (congrArg Units.val f0.rat) s)
  have Jc : ∀ s, Commute (J s) (rat γ) := fun s => Commute.units_of_val (by
    change Commute (j _) (1 ⊗ₜ _); rw [← T.hg, ← j2]; exact (Commute.all _ _).map j)
  let al : T.Kˣ →* (Ad T.K)ˣ := Units.map (algebraMap T.K (Ad T.K)).toMonoidHom
  have J2 : ∀ y, rat (T.u y) = J (al y) := fun y => Units.ext (j2 y).symm
  have ui : Function.Injective T.u := Units.map_injective T.ι.toRingHom.injective
  obtain ⟨s, hs⟩ := J3 _ (f0.rat.quo f1)
  obtain rfl : h = rat h₀ * J s := by rw [hs]; simp
  have hs : C.u s = s := by
    rw [star_mul, ← rat_star, s0, J4] at s1
    exact J1 (mul_left_cancel s1)
  obtain ⟨β, ε, e0, hε⟩ := sig A T hN s0 f0
  obtain ⟨m, k1, k2, k3⟩ := key (C := C) (UnitaryTraceComparison.CMClassFieldTheory.unr_up (E := E) hU) e0 (congrArg Units.val hs)
  have tw : ∀ k, star (J k) * (rat h₀ * J s) * J k = rat h₀ * J (s * (C.u k * k)) := fun k => by
    rw [← mul_assoc, J4, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_left_comm]
  have iff : ∀ a, h₀ * T.u a ∈ Sh γ (rat h₀ * J s) ↔ IsHermitianInAdelicClass C s a := fun a => by
    refine and_congr ?_ ⟨fun ⟨_, k, c, e⟩ => ?_, fun ⟨k, e⟩ => ⟨f0.mul (T.comm a), J k, Jc k, ?_⟩⟩
    · rw [star_mul, s0, T.star_unit_mul_eq_mul_unit_star f0, mul_right_inj, ui.eq_iff, Units.ext_iff]; rfl
    · obtain ⟨k, rfl⟩ := J3 k c
      rw [tw, map_mul, J2] at e
      exact ⟨k, congrArg Units.val (J1 (mul_left_cancel e))⟩
    · rw [tw, map_mul, J2]; exact congrArg (fun x => _ * J x) (Units.ext e)
  have inj : Function.Injective fun a => h₀ * T.u a := fun a b e => ui (mul_left_cancel e)
  let P := fun u => PositiveSignPlaces ε (Function.invFun (fun a => h₀ * T.u a) u)
  have hP : ∀ a, P (h₀ * T.u a) = PositiveSignPlaces ε a := fun a => congrArg (PositiveSignPlaces ε) (Function.leftInverse_invFun inj a)
  have ex : ∀ u ∈ Sh γ (rat h₀ * J s), ∃ a, u = h₀ * T.u a := fun u hu => by
    obtain ⟨a, ha⟩ := T.cen (A := A) hN (f0.quo hu.2.1)
    exact ⟨a, by rw [ha]; simp⟩
  refine ⟨_, inferInstance, inferInstance, β, m, P, fun Q hQ => ?_, fun u hu => ?_⟩
  · obtain ⟨a, h1, h2⟩ := k2 Q hQ
    exact ⟨_, (iff a).2 h1, (hP a).trans h2⟩
  obtain ⟨a, rfl⟩ := ex u hu
  have na := (iff a).1 hu
  rw [hP]
  refine ⟨k1 a na, fun u' hu' => ?_, hε a na.1⟩
  obtain ⟨a', rfl⟩ := ex u' hu'
  have t : ∀ y, star (T.u y) * (h₀ * T.u a) * T.u y = h₀ * T.u (star y * a * y) := fun y => by
    rw [← mul_assoc, T.star_unit_mul_eq_mul_unit_star f0]; simp only [map_mul, mul_assoc]
  rw [hP, k3 a a' na ((iff _).1 hu')]
  refine ⟨fun ⟨y, e⟩ => ⟨_, T.comm y, by rw [t, e]⟩, fun ⟨b, c, e⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := T.cen (A := A) hN c
  exact ⟨y, inj (e.trans (t y))⟩
end UnitaryBaseChange.Ct
end
end
section
open scoped NumberField TensorProduct Classical Matrix
open NumberField MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Ct
open SimpleTraceFormula
section ring
variable {R : Type} [Ring R] [StarRing R] {J : Subgroup Rˣ} {f : Rˣ → ℂ}
theorem phi_eq (L : Lev J f) {j g : Rˣ} (hj : j ∈ J) (hg : IsStarConjFixed g (star j * j)) :
    Phi J f (star j * j) g = f (j * g * j⁻¹) := by
  have e : ∃ j' ∈ J, star j * j = star j' * j' := ⟨j, hj, rfl⟩
  rw [Phi, dif_pos e]
  obtain ⟨h1, h2⟩ := e.choose_spec
  generalize e.choose = k at h1 h2
  rw [← L.2 (k * j⁻¹) (mul_mem h1 (inv_mem hj)) ?_ (j * g * j⁻¹) ?_]
  · congr 1; group
  · rw [star_mul, star_inv, mul_assoc, ← mul_assoc (star k), ← h2]; group
  · have := hg.tr j⁻¹
    simpa [IsStarConjFixed, mul_assoc] using this
theorem phi_J (L : Lev J f) {h g j : Rˣ} (hj : j ∈ J) (hg : IsStarConjFixed g h) :
    Phi J f (star j * h * j) (j⁻¹ * g * j) = Phi J f h g := by
  by_cases e : ∃ k ∈ J, h = star k * k
  · obtain ⟨k, hk, rfl⟩ := e
    have t := hg.tr j
    have : star j * (star k * k) * j = star (k * j) * (k * j) := by simp [mul_assoc]
    rw [this] at t ⊢
    rw [phi_eq L (mul_mem hk hj) t, phi_eq L hk hg]; congr 1; group
  · rw [Phi, Phi, dif_neg e, dif_neg]
    rintro ⟨k, hk, e'⟩
    refine e ⟨k * j⁻¹, mul_mem hk (inv_mem hj), ?_⟩
    rw [star_mul, star_inv, mul_assoc, ← mul_assoc (star k), ← e']; group
theorem phi_ne {h g : Rˣ} (e : Phi J f h g ≠ 0) : ∃ j ∈ J, h = star j * j := by_contra fun c => e (dif_neg c)
def TwistedOrbitalIntegrand (J : Subgroup Rˣ) (f : Rˣ → ℂ) (γ h x : Rˣ) : ℂ := Phi J f (star x * h * x) (x⁻¹ * γ * x)
theorem twistedOrbitalIntegrand_mul_left (γ h k x : Rˣ) : TwistedOrbitalIntegrand J f γ h (k * x) = TwistedOrbitalIntegrand J f (k⁻¹ * γ * k) (star k * h * k) x := by
  simp only [TwistedOrbitalIntegrand, star_mul, mul_inv_rev, mul_assoc]
theorem Ig_mul_right_of_mem_level (L : Lev J f) {γ h : Rˣ} (hg : IsStarConjFixed γ h) : ∀ j ∈ J, ∀ x, TwistedOrbitalIntegrand J f γ h (x * j) = TwistedOrbitalIntegrand J f γ h x := fun j hj x => by
  rw [twistedOrbitalIntegrand_mul_left]; exact phi_J L hj (hg.tr x)
end ring
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
theorem Ig_mul_left_of_mem_Tz {J : Subgroup (FiniteAdelicUnits₃ E 𝔅)} {f : FiniteAdelicUnits₃ E 𝔅 → ℂ} {γ : 𝔅ˣ} {h : FiniteAdelicUnits₃ E 𝔅} :
    ∀ t ∈ RationalTwistedStabiliser γ h, ∀ x, TwistedOrbitalIntegrand J f (rat γ) h (t * x) = TwistedOrbitalIntegrand J f (rat γ) h x := fun t ht x => by
  obtain ⟨⟨b, c, rfl⟩, e⟩ := mem_rationalTwistedStabiliser.1 ht
  rw [twistedOrbitalIntegrand_mul_left, e, mul_assoc, ← (c.map rat).eq, inv_mul_cancel_left]
variable (E 𝔅) in
def rel : Setoid (𝔅ˣ × FiniteAdelicUnits₃ E 𝔅) where
  r p p' := ∃ b x, p'.1 = b⁻¹ * p.1 * b ∧ rat p'.1 = x⁻¹ * rat p.1 * x ∧ p'.2 = star x * p.2 * x
  iseqv := ⟨fun p => ⟨1, 1, by simp⟩, fun ⟨b, x, h1, h2, h3⟩ =>
    ⟨b⁻¹, x⁻¹, by rw [h1]; group, by rw [h2]; group, by rw [h3, star_inv]; group⟩,
    fun ⟨b, x, h1, h2, h3⟩ ⟨b', x', h1', h2', h3'⟩ =>
    ⟨b * b', x * x', by rw [h1', h1]; group, by rw [h2', h2]; group, by rw [h3', h3, star_mul]; group⟩⟩
theorem rel_rat (γ b : 𝔅ˣ) (h : FiniteAdelicUnits₃ E 𝔅) : rel E 𝔅 (γ, h) (b⁻¹ * γ * b, star (rat b) * h * rat b) :=
  ⟨b, rat b, rfl, by simp, rfl⟩
theorem rel_same {γ : 𝔅ˣ} {h h' : FiniteAdelicUnits₃ E 𝔅} : rel E 𝔅 (γ, h) (γ, h') ↔ ∃ k, Commute k (rat γ) ∧ h' = star k * h * k :=
  ⟨fun ⟨_, x, _, h2, h3⟩ => ⟨x, by
    calc x * rat γ = x * (x⁻¹ * rat γ * x) := congrArg _ h2
      _ = _ := by group, h3⟩,
    fun ⟨k, c, e⟩ => ⟨1, k, by simp, by rw [mul_assoc, ← c.eq, inv_mul_cancel_left], e⟩⟩
def Cond (p : 𝔅ˣ × FiniteAdelicUnits₃ E 𝔅) : Prop :=
  A.Good p.1 ∧ (∃ h : 𝔅ˣ, star h = h ∧ IsStarConjFixed p.1 h) ∧ star p.2 = p.2 ∧ IsStarConjFixed (rat p.1) p.2
variable {A}
theorem Cond.rel {p p'} (c : Cond A p) (r : rel E 𝔅 p p') : Cond A p' := by
  obtain ⟨b, x, h1, h2, h3⟩ := r
  obtain ⟨c1, ⟨h, c2, c3⟩, c4, c5⟩ := c
  exact ⟨h1 ▸ good_conj c1 b, ⟨star b * h * b, by simp [c2, mul_assoc], h1 ▸ c3.tr b⟩,
    by simp [h3, c4, mul_assoc], h2 ▸ h3 ▸ c5.tr x⟩
variable (A) (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) (J : Subgroup (FiniteAdelicUnits₃ E 𝔅)) (f : FiniteAdelicUnits₃ E 𝔅 → ℂ) (χ : E[X] → ℂ)
def TwistedPairTerm (p : 𝔅ˣ × FiniteAdelicUnits₃ E 𝔅) : ℂ :=
  if Cond A p then χ (minpoly E p.1.val) * discreteQuotientIntegral (RationalTwistedStabiliser p.1 p.2) μ (TwistedOrbitalIntegrand J f (rat p.1) p.2) else 0
variable {A μ J f χ}
theorem cond_and_exists_norm_of_Fv_ne_zero {p} (h : TwistedPairTerm A μ J f χ p ≠ 0) : Cond A p ∧ ∃ x, p.2 = star x * x := by
  have c : Cond A p := by_contra fun c => h (if_neg c)
  rw [TwistedPairTerm, if_pos c] at h
  obtain ⟨x, hx⟩ : ∃ x, TwistedOrbitalIntegrand J f (rat p.1) p.2 x ≠ 0 := by
    by_contra! z
    exact h (by simp [discreteQuotientIntegral, z])
  obtain ⟨j, -, e⟩ := phi_ne hx
  exact ⟨c, j * x⁻¹, by rw [star_mul, star_inv, mul_assoc, ← mul_assoc (star j), ← e]; group⟩
variable [LG (FiniteAdelicUnits₃ E 𝔅)] [IsTwoSidedHaarMeasure μ] (hN : 0 < N) (S : SoftAt A) (L : Lev J f) (oJ : IsOpen (J : Set (FiniteAdelicUnits₃ E 𝔅)))
include hN S L oJ
theorem Fv_eq_of_rel {p p'} (c : Cond A p) (r : rel E 𝔅 p p') : TwistedPairTerm A μ J f χ p' = TwistedPairTerm A μ J f χ p := by
  rw [TwistedPairTerm, TwistedPairTerm, if_pos c, if_pos (c.rel r)]
  obtain ⟨b, x, h1, h2, h3⟩ := r
  rw [← (dsc hN S c.1 c.2.2.2).tr (T' := RationalTwistedStabiliser p'.1 p'.2) (x := x) (fun t => ?_)
    (lc_meas (lc_of oJ (Ig_mul_right_of_mem_level L c.2.2.2))) Ig_mul_left_of_mem_Tz]
  · simp only [twistedOrbitalIntegrand_mul_left, ← h2, ← h3]; rw [h1, mp_conj]
  have k : Commute (x * (rat b)⁻¹) (rat p.1) := by
    rw [h1, map_mul, map_mul, map_inv] at h2
    calc _ = x * ((rat b)⁻¹ * rat p.1 * rat b) * (rat b)⁻¹ := by group
      _ = _ := by rw [h2]; group
  have k' : ∀ a, Commute a p.1 → x * rat (b⁻¹ * a * b) * x⁻¹ = rat a := fun a ha => by
    have := (ab_A hN c.1 _ _ k (ha.map rat)).eq
    calc _ = x * (rat b)⁻¹ * rat a * (x * (rat b)⁻¹)⁻¹ := by simp only [map_mul, map_inv]; group
      _ = _ := by rw [this]; group
  rw [mem_rationalTwistedStabiliser, mem_rationalTwistedStabiliser, h3]
  refine and_congr ⟨fun ⟨a, ha, e⟩ => ?_, fun ⟨a, ha, e⟩ => ⟨b⁻¹ * a * b, ?_, ?_⟩⟩ ?_
  · have : Commute (b * a * b⁻¹) p.1 := by
      rw [h1] at ha
      calc _ = b * (a * (b⁻¹ * p.1 * b)) * b⁻¹ := by group
        _ = _ := by rw [ha.eq]; group
    exact ⟨_, this, by rw [← k' _ this, ← e]; congr 3; group⟩
  · rw [h1]
    calc _ = b⁻¹ * (a * p.1) * b := by group
      _ = _ := by rw [ha.eq]; group
  · rw [← k' a ha] at e; simpa using e
  · simp only [star_mul, star_inv]
    constructor <;> intro e
    · calc _ = (star x)⁻¹ * (star t * (star x * p.2 * x) * t) * x⁻¹ := by group
        _ = _ := by rw [e]; group
    · conv_rhs => rw [← e]
      group
theorem Fv_eq_unitary_orbitalIntegral [LG (FiniteAdelicUnitaryGroup₃ E 𝔅)] (ν : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅)) [IsTwoSidedHaarMeasure ν] (cJ : IsCompact (J : Set (FiniteAdelicUnits₃ E 𝔅))) {γ : UnitarySubgroupOfUnits 𝔅}
    (g : A.Good γ.1) : Cond A (γ.1, 1) ∧ ν.real {g | g.1 ∈ J} * TwistedPairTerm A μ J f χ (γ.1, 1) = μ.real J * (χ (minpoly E γ.1.val) *
      discreteQuotientIntegral ((Subgroup.centralizer {γ}).map rationalUnitaryInclusion) ν fun g => f (g⁻¹ * rationalUnitaryInclusion γ * g).1) := by
  have f0 : IsStarConjFixed γ.1 1 := (congrArg (· * _) (mul_one _)).trans γ.2
  have f1 : IsStarConjFixed (rat (E := E) γ.1) 1 := by simpa using f0.rat (E := E)
  have c : Cond A (γ.1, 1) := ⟨g, ⟨1, star_one _, f0⟩, star_one _, f1⟩
  have cs : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → _) := Units.continuous_iff.2
    ⟨S.2.1.comp Units.continuous_val, S.2.1.comp Units.continuous_coe_inv⟩
  refine ⟨c, ?_⟩
  rw [TwistedPairTerm, if_pos c, mul_left_comm, (dsc hN S g f1).sub ν (T := (Subgroup.centralizer {γ}).map rationalUnitaryInclusion) ?_ oJ cJ
    (isClosed_eq (cs.mul continuous_id) continuous_const) Ig_mul_left_of_mem_Tz (Ig_mul_right_of_mem_level L f1) fun x hx => ?_, mul_left_comm]
  · congr 3; ext x
    have e : star x.1 * 1 * x.1 = star 1 * 1 := by
      rw [mul_one, mul_one, star_one]; exact x.2
    have t := f1.tr x.1
    rw [e] at t
    rw [TwistedOrbitalIntegrand, e, phi_eq L (one_mem J) t]; simp [rationalUnitaryInclusion]
  · ext t
    rw [mem_rationalTwistedStabiliser, Subgroup.map_map]
    simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff, mul_one]
    refine ⟨fun ⟨⟨b, c, e⟩, u⟩ => ⟨⟨b, S.2.2.2.2.2.2.1 ?_⟩, Subtype.ext c, e⟩, fun ⟨b, c, e⟩ =>
      ⟨⟨b, congrArg Subtype.val c, e⟩, e ▸ (rationalUnitaryInclusion b).2⟩⟩
    rw [map_mul, rat_star, e, u, map_one]
  · obtain ⟨j, hj, e⟩ := phi_ne hx
    refine ⟨⟨x * j⁻¹, ?_⟩, j, hj, by simp⟩
    change star _ * _ = _
    rw [star_mul, star_inv, mul_assoc, ← mul_assoc (star x), ← mul_one (star x), e]; group
theorem Fv_eq_twisted_orbitalIntegral {φ : FiniteAdelicUnits₃ E 𝔅 → ℂ} {δ δ' γ : 𝔅ˣ} (tw : twS 𝔅 δ' δ) (n : star δ * γ = δ)
    (g : A.Good γ) {h : 𝔅ˣ} (s0 : star h = h) (f0 : IsStarConjFixed γ h) {d} (m : MatchingRealisedBy J f φ (rat γ) d) :
    Cond A (γ, rat δ * d⁻¹) ∧ A.Good (twistedNorm₂ δ') ∧ TwistedPairTerm A μ J f χ (γ, rat δ * d⁻¹) = χ (minpoly E (twistedNorm₂ δ').val) *
      discreteQuotientIntegral ((twC δ').map rat) μ fun x => φ (star x * rat δ' * x) := by
  have D : Dm (rat γ) d := dm_of_hasAbelianCentralizer (ab_A hN g) m.1 f0.rat (by
    have := (m.2 _ (by rw [← rat_star, s0]) f0.rat).1
    rwa [star_mul, ← rat_star, s0] at this)
  obtain ⟨h1, h2⟩ := D.herm (δ := rat δ) (by rw [← rat_star, ← map_mul, n])
  have c : Cond A (γ, rat δ * d⁻¹) := ⟨g, ⟨h, s0, f0⟩, h1, h2⟩
  obtain ⟨b, tw⟩ := (twS 𝔅).symm tw
  have n' : twistedNorm₂ δ' = b⁻¹ * γ * b := twistedNorm_eq_iff.2 (tw ▸ nrm_tw n)
  refine ⟨c, n' ▸ good_conj g b, ?_⟩
  rw [← Fv_eq_of_rel hN S L oJ c (rel_rat γ b _), TwistedPairTerm, if_pos (c.rel (rel_rat γ b _)), n']
  congr 2
  · ext t
    rw [mem_rationalTwistedStabiliser]
    have k : ∀ a, Commute a (b⁻¹ * γ * b) → (star (rat a) * (star (rat b) * (rat δ * d⁻¹) * rat b) * rat a =
        star (rat b) * (rat δ * d⁻¹) * rat b ↔ star a * δ' * a = δ') := fun a ha => by
      have : Commute (b * a * b⁻¹) γ := by
        calc _ = b * (a * (b⁻¹ * γ * b)) * b⁻¹ := by group
          _ = _ := by rw [ha.eq]; group
      have := (ab_A hN g _ _ m.1.inv_left (this.map rat)).eq
      rw [← S.2.2.2.2.2.2.1.eq_iff, tw]
      simp only [map_mul, map_inv, rat_star] at this ⊢
      have e : star (rat a) * (star (rat b) * (rat δ * d⁻¹) * rat b) * rat a =
          star (rat a) * (star (rat b) * rat δ * rat b) * rat a * ((rat b)⁻¹ * d⁻¹ * rat b) := by
        calc _ = star (rat a) * star (rat b) * rat δ * (d⁻¹ * (rat b * rat a * (rat b)⁻¹)) * rat b := by group
          _ = _ := by rw [this]; group
      rw [e, ← eq_mul_inv_iff_mul_eq]
      exact iff_of_eq (congrArg _ (by group))
    refine ⟨fun ⟨⟨a, c, e⟩, u⟩ => ⟨a, (k a c).1 (e ▸ u), e⟩, fun ⟨a, u, e⟩ => ?_⟩
    have u : star a * δ' * a = δ' := u
    have n'' := twistedNorm_eq_iff.1 n'
    have c := nrm_comm (b := a) n'' (by rwa [u])
    exact ⟨⟨a, c, e⟩, e ▸ (k a c).2 u⟩
  · ext x
    have := (m.2 _ h1 h2).2 (rat b * x)
    rw [inv_mul_cancel_right] at this
    simp only [map_mul, map_inv]
    rw [← twistedOrbitalIntegrand_mul_left, TwistedOrbitalIntegrand, ← this, tw]
    simp only [map_mul, rat_star, star_mul, mul_assoc]
end UnitaryBaseChange.Ct
end
end
section
open scoped NumberField TensorProduct Classical Matrix
open NumberField MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Ct
open SimpleTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N}
theorem ncard_unitary_classes_eq_prod_choose (hN : Odd N) (hU : UnitaryLift.Unr E) (hL : A.Land) {p : 𝔅ˣ × FiniteAdelicUnits₃ E 𝔅} (c : Cond A p) {x} (hx : p.2 = star x * x) :
    {q : ConjClasses (UnitarySubgroupOfUnits 𝔅) | A.Good q.out.1 ∧ rel E 𝔅 (q.out.1, 1) p}.ncard = ∏ i, N.choose (A.p i) := by
  obtain ⟨γ, h⟩ := p
  obtain ⟨g, ⟨h₀, s0, f0⟩, s1, f1⟩ := c
  obtain ⟨X, _, _, β, m, P, k1, k2⟩ := core hN.pos hU g s0 f0 s1 f1
  simp only at g hx
  let W := {b : 𝔅ˣ // star b * b ∈ Sh γ h}
  let F : W → ConjClasses (UnitarySubgroupOfUnits 𝔅) := fun b => ConjClasses.mk ⟨b * γ * b.1⁻¹, by
    change star _ * _ = _
    simpa [IsStarConjFixed, mul_assoc] using b.2.2.1.tr b.1⁻¹⟩
  have nA : ∀ u ∈ Sh γ h, ∃ y : FiniteAdelicUnits₃ E 𝔅, rat u = star y * y := fun u ⟨_, _, k, _, e⟩ =>
    ⟨x * k, by rw [e, hx, star_mul]; group⟩
  have par : Even (∑ i, A.p i + m) := by
    obtain ⟨u, hu, -⟩ : ∃ u ∈ Sh γ h, True := by
      obtain e | e := m.even_or_odd
      · exact (k1 ∅ (by simpa using e)).imp fun _ h => ⟨h.1, trivial⟩
      · exact (k1 {Classical.arbitrary _} (by rw [Finset.card_singleton]; exact odd_one.add_odd e)).imp
          fun _ h => ⟨h.1, trivial⟩
    obtain ⟨y, hy⟩ := nA u hu
    have h1 := parity A hN hU hu.1 hy fun i => ((k2 u hu).2.2 i).2
    rw [Finset.sum_add_distrib, sum_cN_eq_card] at h1
    have := (k2 u hu).1
    grind
  rw [← ncard_finsets_cN_eq_prod_choose β, show {Q | ∀ i, cN β Q i = A.p i} = (fun b : W => P (star b.1 * b.1)) '' Set.univ from ?_,
    ← ncard_eq _ F _ fun a _ b _ => ?_]
  · congr 1; ext q
    simp only [Set.image_univ, Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, b, y, e1, e2, e3⟩ => ⟨⟨b, by simp, ?_, y⁻¹ * rat b, ?_, ?_⟩, ?_⟩, fun ⟨b, e⟩ => ?_⟩
    · have := IsStarConjFixed.tr (γ := q.out.1) (z := 1) ((congrArg (· * _) (mul_one _)).trans q.out.2) b
      rwa [mul_one, ← show γ = b⁻¹ * q.out.1 * b from e1] at this
    · simp only at e1 e2
      have e4 := congrArg (rat (E := E)) e1
      simp only [map_mul, map_inv] at e4
      calc _ = y⁻¹ * rat b * ((rat b)⁻¹ * rat q.out.1 * rat b) := by rw [← e4]
        _ = y⁻¹ * rat q.out.1 * y * (y⁻¹ * rat b) := by group
        _ = _ := by rw [← e2]
    · rw [show h = _ from e3, map_mul, rat_star, star_mul, star_inv]; group
    · refine Eq.trans (congrArg ConjClasses.mk (Subtype.ext ?_)) q.out_eq
      simp only at e1 ⊢; rw [e1]; group
    · obtain ⟨u, hu⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (e.trans q.out_eq.symm))
      have hu : q.out.1 = (u.1 * b)⁻¹⁻¹ * γ * (u.1 * b)⁻¹ := by
        rw [← hu]; simp [mul_assoc]
      refine ⟨by rw [hu]; exact good_conj g _, (rel E 𝔅).symm ((rel E 𝔅).trans (rel_same.2 b.2.2.2) ?_)⟩
      convert rel_rat γ (u.1 * b)⁻¹ (rat (E := E) (star b.1 * b.1)) using 2
      · have : star u.1 * u.1 = 1 := u.2
        rw [← rat_star, ← map_mul, ← map_mul, star_inv, star_mul, eq_inv_of_mul_eq_one_left this, eq_comm]
        exact (congrArg rat (by group)).trans (map_one _)
  · rw [(k2 _ a.2).2.1 _ b.2, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨fun ⟨u, e⟩ => ⟨a.1⁻¹ * u.1⁻¹ * b, ?_, ?_⟩, fun ⟨c, e, e'⟩ => ⟨⟨b * c⁻¹ * a.1⁻¹, ?_⟩, Subtype.ext ?_⟩⟩
    · have e : u.1 * (a * γ * a.1⁻¹) * u.1⁻¹ = b * γ * b.1⁻¹ := congrArg Subtype.val e
      calc _ = a.1⁻¹ * u.1⁻¹ * (b * γ * b.1⁻¹) * b := by group
        _ = _ := by rw [← e]; group
    · have : star u.1 * u.1 = 1 := u.2
      simp only [star_mul, star_inv]
      rw [eq_inv_of_mul_eq_one_left this]; group
    · change star _ * _ = _
      simp only [star_mul, star_inv]
      calc _ = (star a.1)⁻¹ * (star c)⁻¹ * (star b.1 * b) * c⁻¹ * a.1⁻¹ := by group
        _ = _ := by rw [e']; group
    · change b * c⁻¹ * a.1⁻¹ * (a * γ * a.1⁻¹) * (b * c⁻¹ * a.1⁻¹)⁻¹ = b * γ * b.1⁻¹
      calc _ = b * c⁻¹ * (γ * c) * b.1⁻¹ := by group
        _ = _ := by rw [← e.eq]; group
  · ext Q
    simp only [Set.image_univ, Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun hQ => ?_, fun ⟨b, e⟩ i => e ▸ ((k2 _ b.2).2.2 i).1.1 ⟨Units.map (A.ψ i).toMonoidHom b, ?_⟩⟩
    · obtain ⟨u, hu, e⟩ := k1 Q (by rw [← sum_cN_eq_card β]; simpa only [hQ] using par)
      obtain ⟨b, rfl⟩ := hL u hu.1 (nA u hu) fun i => ((k2 u hu).2.2 i).1.2 (e ▸ hQ i)
      exact ⟨⟨b, hu⟩, e⟩
    · exact ((congrArg _ (map_mul _ _ _)).trans (mul_assoc _ _ _).symm).trans (congrArg (· * _) (conjTranspose_mul_form_eq_form_mul_star A i _).symm)
def rep (γ : 𝔅ˣ) : 𝔅ˣ := (ConjClasses.mk γ).out
theorem rep_conj (γ : 𝔅ˣ) : ∃ b, rep γ = b⁻¹ * γ * b := by
  obtain ⟨u, hu⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mk γ).out_eq.symm)
  exact ⟨u⁻¹, by rw [inv_inv, hu]; rfl⟩
theorem rep_eq (γ b : 𝔅ˣ) : rep (b⁻¹ * γ * b) = rep γ :=
  congrArg Quotient.out (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨b, by group⟩))
theorem rep_rep (γ : 𝔅ˣ) : rep (rep γ) = rep γ := by
  obtain ⟨b, e⟩ := rep_conj γ
  conv_lhs => rw [e, rep_eq]
variable (A) in
def TwistedClassRelation (d : 𝔅ˣ → FiniteAdelicUnits₃ E 𝔅) (q : Quotient (twS 𝔅)) (p : 𝔅ˣ × FiniteAdelicUnits₃ E 𝔅) : Prop := ∃ δ γ, ⟦δ⟧ = q ∧ star δ * γ = δ ∧
  A.Good γ ∧ rep γ = γ ∧ rel E 𝔅 (γ, rat δ * (d γ)⁻¹) p
theorem ex_h (hN : 0 < N) {δ γ : 𝔅ˣ} (g : A.Good γ) (n : star δ * γ = δ) : ∃ h, star h = h ∧ IsStarConjFixed γ h :=
  let ⟨_, D⟩ := exists_dm_of_good hN g; ⟨_, D.herm n⟩
variable {d : 𝔅ˣ → FiniteAdelicUnits₃ E 𝔅} (hN : 0 < N) (hd : ∀ γ, A.Good γ → (∃ h, star h = h ∧ IsStarConjFixed γ h) → Dm (rat γ) (d γ))
include hN hd
theorem fibreRelation_iff_rel (q p p') (h : TwistedClassRelation A d q p) : TwistedClassRelation A d q p' ↔ rel E 𝔅 p p' := by
  obtain ⟨δ, γ, rfl, n, g, r, e⟩ := h
  refine ⟨fun ⟨δ', γ', q, n', g', r', e'⟩ => ?_, fun e' => ⟨δ, γ, rfl, n, g, r, (rel E 𝔅).trans e e'⟩⟩
  obtain ⟨b, rfl⟩ := Quotient.exact q.symm
  obtain rfl : γ' = γ := by
    rw [← r', mul_left_cancel (n'.trans (nrm_tw n).symm), rep_eq, r]
  have c := (nrm_comm n n').map (rat (E := E))
  refine (rel E 𝔅).trans ((rel E 𝔅).symm e) ((rel E 𝔅).trans (rel_same.2 ⟨_, c, ?_⟩) e')
  have := (ab_A hN g _ _ c (hd _ g (ex_h hN g n)).1.inv_left).eq
  simp only [map_mul, rat_star, mul_assoc, this]
theorem ncard_twisted_classes_eq_two_pow (hU : UnitaryLift.Unr E) {p : 𝔅ˣ × FiniteAdelicUnits₃ E 𝔅} (c : Cond A p) :
    {q | TwistedClassRelation A d q p}.ncard = 2 ^ (N * Fintype.card A.I - 1) := by
  obtain ⟨b₀, hb⟩ := rep_conj p.1
  have r0 := rel_rat p.1 b₀ p.2
  rw [← hb] at r0
  obtain ⟨g, ⟨h₀, s0, f0⟩, s1, f1⟩ := c.rel r0
  have rr := rep_rep p.1
  generalize rep p.1 = γ at *
  generalize star (rat b₀) * p.2 * rat b₀ = h at *
  simp only at g f0 s1 f1
  have D := hd γ g ⟨h₀, s0, f0⟩
  obtain ⟨e, De⟩ := exists_dm_of_good hN g
  have ab := ab_A hN g
  have DE : Dm (rat γ) (rat (E := E) e) := dm_of_hasAbelianCentralizer ab (De.1.map rat) f0.rat (by
    rw [← rat_star, ← map_mul, ← map_mul, De.2 _ f0, map_mul])
  obtain ⟨s2, f2⟩ := DE.herm (D.nrm s1 f1)
  obtain ⟨X, _, _, β, m, P, k1, k2⟩ := core hN hU g s0 f0 s2 f2
  have t : ∀ δ k : FiniteAdelicUnits₃ E 𝔅, Commute k (rat γ) → (δ * (d γ)⁻¹ = star k * h * k ↔
      δ * (rat e)⁻¹ = star k * (h * d γ * (rat e)⁻¹) * k) := fun δ k c => by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc _ k, mul_assoc _ k, (ab _ _ c D.1).eq, (ab _ _ c DE.1).eq]
    exact iff_of_eq (congrArg _ (by group))
  rw [show N * Fintype.card A.I = Fintype.card X by rw [← Fintype.card_congr β]; simp [mul_comm], ← ncard_finsets_even_card_add m,
    show {Q : Finset X | Even (Q.card + m)} = P '' Sh γ (h * d γ * (rat e)⁻¹) from
      Set.ext fun Q => ⟨k1 Q, fun ⟨u, hu, e⟩ => e ▸ (k2 u hu).1⟩,
    ← ncard_eq _ (fun u => (⟦u * e⟧ : Quotient (twS 𝔅))) _ fun u hu u' hu' => ?_]
  · congr 1; ext q
    refine ⟨fun ⟨δ, γ', q, n, g', r', e'⟩ => ?_, fun ⟨u, ⟨h1, h2, k, c, h3⟩, q⟩ => ⟨_, γ, q, De.nrm h1 h2, g, rr,
      (rel E 𝔅).trans ((rel E 𝔅).symm (rel_same.2 ⟨k, c, (t _ k c).2 (by rw [← h3]; simp)⟩)) ((rel E 𝔅).symm r0)⟩⟩
    have r1 := (rel E 𝔅).trans e' r0
    obtain rfl : γ = γ' := by
      obtain ⟨b, -, h, -⟩ := r1
      rw [← r', ← rep_eq γ' b, ← rr]; exact congrArg rep h
    obtain ⟨k, c, h3⟩ := rel_same.1 ((rel E 𝔅).symm r1)
    exact ⟨δ * e⁻¹, ⟨(De.herm n).1, (De.herm n).2, k, c, by rw [← (t _ k c).1 h3]; simp⟩, by simpa using q⟩
  · rw [(k2 u hu).2.1 u' hu', Quotient.eq]
    have w : ∀ b, Commute b γ → (u' * e = star b * (u * e) * b ↔ u' = star b * u * b) := fun b c => by
      obtain ⟨T⟩ := exTor A hN g
      obtain ⟨y, rfl⟩ := T.cen (A := A) hN c
      obtain ⟨y', rfl⟩ := T.cen (A := A) hN De.1
      rw [mul_assoc, mul_assoc, ((Commute.all y' y).map T.u).eq, ← mul_assoc, ← mul_assoc, mul_left_inj]
    refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, c, hb⟩ => ⟨b, (w b c).2 hb⟩⟩
    have c := nrm_comm (De.nrm hu.1 hu.2.1) (hb ▸ De.nrm hu'.1 hu'.2.1)
    exact ⟨b, c, (w b c).1 hb⟩
end UnitaryBaseChange.Ct
namespace UnitaryBaseChange
open Ct SimpleTraceFormula
theorem count (hS : Soft) : Count := by
  intro E _ _ _ 𝔅 _ _ _ _ _ N A hN ho hU hL μ ν _ _ _ _ J f φ χ oJ cJ L _ _ _ _ hm
  have S := hS E 𝔅 N A hN
  have := S.2.2.1
  have := S.2.2.2.1
  have := IsTwoSidedHaarMeasure.of_right μ
  have := IsTwoSidedHaarMeasure.of_right ν
  choose! d hd using hm
  have D : ∀ γ, A.Good γ → (∃ h, star h = h ∧ IsStarConjFixed γ h) → Dm (rat γ) (d γ) := fun γ g ⟨h, s0, f0⟩ =>
    have m := hd γ g ⟨h, s0, f0⟩
    dm_of_hasAbelianCentralizer (ab_A hN g) m.1 f0.rat (by
      have := (m.2 _ (by rw [← rat_star, s0]) f0.rat).1
      rwa [star_mul, ← rat_star, s0] at this)
  have eH : A.TwistedGeometricSum μ χ φ = _ := fs (rel E 𝔅) (Ct.TwistedPairTerm A μ J f χ) _ (TwistedClassRelation A d) _ (by positivity) (fun q h => ?_)
    (fun q p ⟨δ, γ, q, n, g, r, e⟩ => ?_) (fibreRelation_iff_rel hN D) fun p h => ncard_twisted_classes_eq_two_pow hN D hU (cond_and_exists_norm_of_Fv_ne_zero h).1
  have eU := fs (rel E 𝔅) (fun p => ν.real {g | g.1 ∈ J} * Ct.TwistedPairTerm A μ J f χ p) (fun q : ConjClasses (UnitarySubgroupOfUnits 𝔅) => μ.real J *
      if A.Good q.out.1 then χ (minpoly E q.out.1.val) *
        discreteQuotientIntegral ((Subgroup.centralizer {q.out}).map rationalUnitaryInclusion) ν fun g => f (g⁻¹ * rationalUnitaryInclusion q.out * g).1 else 0)
    (fun q p => A.Good q.out.1 ∧ rel E 𝔅 (q.out.1, 1) p) (∏ i, N.choose (A.p i))
    (Finset.prod_pos fun i _ => Nat.choose_pos ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)))
    (fun q h => ⟨_, by_contra fun c => h (by rw [if_neg c, mul_zero]), (rel E 𝔅).refl _⟩)
    (fun q p ⟨g, r⟩ => by
      obtain ⟨c, e⟩ := Fv_eq_unitary_orbitalIntegral (χ := χ) (μ := μ) hN S L oJ ν cJ g
      rw [if_pos g, Fv_eq_of_rel hN S L oJ c r, e])
    (fun q p p' h => ⟨fun h' => (rel E 𝔅).trans ((rel E 𝔅).symm h.2) h'.2, fun r => ⟨h.1, (rel E 𝔅).trans h.2 r⟩⟩)
    fun p h => let ⟨c, _, e⟩ := cond_and_exists_norm_of_Fv_ne_zero (right_ne_zero_of_mul h); ncard_unitary_classes_eq_prod_choose ho hU hL c e
  · rw [← mul_finsum, ← mul_finsum] at eU
    rw [mul_assoc, Arc.UnitaryGeometricSum, eU, eH]
    push_cast; ring
  · have g : A.Good (twistedNorm₂ q.out) := by_contra fun c => h (if_neg c)
    obtain ⟨b, hb⟩ := rep_conj (twistedNorm₂ q.out)
    exact ⟨_, star b * q.out * b, rep (twistedNorm₂ q.out), (Quotient.sound (s := twS 𝔅) (show ∃ _, _ from ⟨b, rfl⟩)).symm.trans q.out_eq,
      hb ▸ nrm_tw (twistedNorm_eq_iff.1 rfl), hb ▸ good_conj g b, rep_rep _, (rel E 𝔅).refl _⟩
  · subst q
    obtain ⟨h, s0, f0⟩ := ex_h hN g n
    obtain ⟨c, g', e'⟩ := Fv_eq_twisted_orbitalIntegral (χ := χ) (μ := μ) hN S L oJ (Quotient.mk_out δ) n g s0 f0 (hd γ g ⟨h, s0, f0⟩)
    rw [if_pos g', Fv_eq_of_rel hN S L oJ c e, e']
end UnitaryBaseChange
end
end
