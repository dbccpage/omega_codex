import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Expansion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

namespace ArtinSchreier
open KaehlerDifferential

variable {p e : ℕ} [Fact p.Prime] {κ R : Type} [Field κ] [Field R] [Algebra κ R] [CharP R p] {x y : R}

theorem exists_solution {i : ℕ} (h : y ^ p - y = x ^ (p ^ i * e)) : ∃ y : R, y ^ p - y = x ^ e := by
  induction i generalizing y with
  | zero => exact ⟨y, by simpa using h⟩
  | succ i ih =>
    refine ih (y := y - x ^ (p ^ i * e)) ?_
    rw [sub_pow_char]
    linear_combination h

omit [Fact p.Prime] in
theorem derivation_solution {M : Type} [AddCommGroup M] [Module κ M] [Module R M]
    (d : Derivation κ R M) (h : y ^ p - y = x ^ e) : d y = -(e * x ^ (e - 1)) • d x := by
  have := congrArg d h
  simp only [map_sub, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero,
    zero_mul, zero_smul, zero_sub, smul_smul] at this
  rw [neg_smul, ← this, neg_neg]

theorem exists_eq_smul_of_pole (hp : 5 ≤ p) (he : 2 ≤ e) (hpe : ¬ p ∣ e) (h : y ^ p - y = x ^ e)
    {w : ValuationSubring R} (hy : 1 < w.valuation y) :
    ∃ u ∈ w, ∃ t ∈ w, y • D κ R x = u • D κ R t := by
  have hlt : w.valuation y < w.valuation y ^ p := lt_self_pow₀ hy (by omega)
  have hxy : w.valuation x ^ e = w.valuation y ^ p := by
    rw [← map_pow, ← h, Valuation.map_sub_eq_of_lt_left _ (by rwa [map_pow]), map_pow]
  have hy₀ : y ≠ 0 := by rintro rfl; simp at hy
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp [← hxy, zero_pow (show e ≠ 0 by omega)] at hlt
  obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpe).symm (by omega)
  obtain ⟨a, hab⟩ : ∃ a, e * b = p * a + 1 := ⟨e * b / p, by rw [← hb, Nat.div_add_mod]⟩
  obtain ⟨q, hq⟩ : ∃ q, q = w.valuation y ^ b / w.valuation x ^ a := ⟨_, rfl⟩
  have hqx : w.valuation x = q ^ p := by
    rw [hq, div_pow, pow_right_comm _ b, ← hxy, ← pow_mul, ← pow_mul', hab, pow_succ,
      mul_div_cancel_left₀ _ (by simp [hx₀])]
  have hqy : w.valuation y = q ^ e := by
    rw [hq, div_pow, pow_right_comm _ a, hxy, ← pow_mul', ← pow_mul, hab, pow_succ,
      mul_div_cancel_left₀ _ (by simp [hy₀])]
  have hq₁ : 1 ≤ q := le_of_not_gt fun h' => (pow_le_one₀ zero_le h'.le).not_gt (hqy ▸ hy)
  have hs : w.valuation (a * y + x ^ e) = q ^ (p * e) := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, hqx, pow_mul]
    rw [map_pow, hxy, map_mul]
    exact (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (natCast_mem w a))).trans_lt hlt
  have hs₀ : a * y + x ^ e ≠ 0 :=
    w.valuation.ne_zero_iff.1 (hs ▸ pow_ne_zero _ (zero_lt_one.trans_le hq₁).ne')
  refine ⟨x * y ^ 2 * (y ^ b / x ^ a) / (a * y + x ^ e), ?_, x ^ a / y ^ b, ?_, ?_⟩
  · rw [← w.valuation_le_one_iff]
    simp only [map_div₀, map_mul, map_pow]
    rw [← hq, hs, hqx, hqy, ← pow_mul, ← pow_add, ← pow_succ]
    exact div_le_one_of_le₀ (pow_le_pow_right₀ hq₁ (by nlinarith)) zero_le
  · rw [← w.valuation_le_one_iff, map_div₀, map_pow, map_pow, ← inv_div, ← hq]
    exact inv_le_one_of_one_le₀ hq₁
  · have heb : (e * b : R) = 1 := by rw [← Nat.cast_mul, hab]; simp
    have key {f : R} (hf : f ≠ 0) (n : ℕ) : n * f ^ (n - 1) = n * f ^ n / f := by
      cases n <;> simp [pow_succ, ← mul_assoc, hf]
    have hpow {f : R} (hf : f ≠ 0) (n : ℕ) : D κ R (f ^ n) = (n * f ^ n / f) • D κ R f := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, smul_smul, key hf]
    rw [Derivation.leibniz_div, hpow hx₀, hpow hy₀, derivation_solution (D κ R) h, key hx₀]
    simp only [smul_smul, ← sub_smul]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff hs₀]
    field_simp
    linear_combination (-x ^ e) * heb

theorem mem_regular (hp : 5 ≤ p) (he : 2 ≤ e) (hpe : ¬ p ∣ e) (h : y ^ p - y = x ^ e) {i : ℕ}
    (hi : i ≤ 1) : y ^ i • D κ R x ∈ regular κ R := by
  simp only [regular, Submodule.mem_iInf]
  refine fun w _ => Submodule.subset_span ?_
  rcases le_or_gt (w.valuation y) 1 with hy | hy
  · rw [w.valuation_le_one_iff] at hy
    refine ⟨y ^ i, pow_mem hy i, x, ?_, rfl⟩
    rw [← w.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le (show e ≠ 0 by omega),
      ← map_pow, w.valuation_le_one_iff, ← h]
    exact sub_mem (pow_mem hy _) hy
  · obtain ⟨u, hu, t, ht, hut⟩ := exists_eq_smul_of_pole (κ := κ) hp he hpe h hy
    have hy₀ : y ≠ 0 := by rintro rfl; simp at hy
    refine ⟨y ^ i / y * u, mul_mem ?_ hu, t, ht, by rw [mul_smul, ← hut, smul_smul, div_mul_cancel₀ _ hy₀]⟩
    rw [← w.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ ((pow_le_pow_right₀ hy.le hi).trans (pow_one _).le) zero_le

theorem two_le_genus (hp : 5 ≤ p) (he : 2 ≤ e) (hpe : ¬ p ∣ e) (h : y ^ p - y = x ^ e)
    (d : Derivation κ R R) (hd : d x = 1) : 2 ≤ genus κ R := by
  have hx₀ : x ≠ 0 := by rintro rfl; simp at hd
  have hdy : d y ≠ 0 := by simp [derivation_solution d h, hd, hx₀, CharP.cast_eq_zero_iff R p, hpe]
  have hind : LinearIndependent κ ![(⟨_, mem_regular hp he hpe h zero_le_one⟩ : regular κ R),
      ⟨_, mem_regular hp he hpe h le_rfl⟩] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h₁ : a • (1 : R) + b • y = 0 := by
      simpa [hd] using congrArg (fun ω : regular κ R => d.liftKaehlerDifferential ω.1) hab
    have hb : b = 0 := by simpa [hdy] using congrArg d h₁
    exact ⟨by simpa [hb] using h₁, hb⟩
  exact (Cardinal.mk_fin 2).ge.trans hind.cardinal_le_rank

variable (p) in
include p in
theorem exists_derivation {O : Type} [CommRing O] (r : O →+* R) (hr : Function.Surjective r)
    (δ : O →+ O) (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) (h : ∀ a, r a = 0 → r (δ a) = 0) :
    ∃ d : Derivation (algebraicClosure (⊥ : Subfield R) R) R R, ∀ a, d (r a) = r (δ a) := by
  obtain ⟨d, hd⟩ : ∃ d : R →+ R, ∀ a, d (r a) = r (δ a) :=
    ⟨r.toAddMonoidHom.liftOfSurjective hr ⟨r.toAddMonoidHom.comp δ, fun a => h a⟩,
      r.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
  have hmul : ∀ a b, d (a * b) = a * d b + b * d a :=
    hr.forall₂.2 fun a b => by rw [← map_mul, hd, hd, hd, hδ, map_add, map_mul, map_mul]
  have := Subfield.fintypeBot R p
  have : PerfectField (algebraicClosure (⊥ : Subfield R) R) :=
    Algebra.IsAlgebraic.perfectField (K := (⊥ : Subfield R))
  have hconst (c : algebraicClosure (⊥ : Subfield R) R) : d c = 0 := by
    obtain ⟨c, rfl⟩ := surjective_frobenius _ p c
    exact ((Derivation.mk' d.toIntLinearMap hmul).leibniz_pow (c : R) p).trans (by simp)
  exact ⟨.mk' ⟨d, fun c a => by simp [Algebra.smul_def, hmul, hconst]⟩ hmul, hd⟩

end ArtinSchreier

open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z : X.Cover} {v : ValuationSubring X.Ω} {t b : X.Ω}

theorem two_le_genusAt (hp : 5 ≤ p) (hv : X.IsPadic v) (ht : Transcendental X.k t) (htZ : t ∈ Z)
    (hbZ : b ∈ Z) (htv : t ∈ v) (hbv : b ∈ v)
    (hd : ∀ f ∈ Z, v.valuation (derivation t f) ≤ v.valuation f) {e : ℕ} (he₀ : e ≠ 0)
    (he : ∀ i, e ≠ p ^ i) (h : b ^ p - b - t ^ e ∈ v.nonunits) : 2 ≤ X.genusAt Z v := by
  let O := v.comap (algebraMap Z X.Ω)
  have hres (a : O) : residue O a = 0 ↔ (a.1 : X.Ω) ∈ v.nonunits := by
    rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or]
    exact or_congr Subtype.ext_iff Iff.rfl
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <|
    (map_natCast (residue O) p).symm.trans ((hres _).2 (hv.natCast_mem_nonunits.2 dvd_rfl))
  let δ : O →+ O := .mk' (fun a => ⟨⟨derivation t a.1, derivation_mem htZ a.1.2⟩,
    (v.valuation_le_one_iff _).1 ((hd _ a.1.2).trans ((v.valuation_le_one_iff _).2 a.2))⟩)
    fun a b => Subtype.ext (Subtype.ext ((derivation t).map_add a.1 b.1))
  obtain ⟨d, hδ⟩ := ArtinSchreier.exists_derivation p (residue O) residue_surjective δ
    (fun a b => Subtype.ext (Subtype.ext ((derivation t).leibniz a.1 b.1)))
    fun a ha => (hres _).2 ((hd _ a.1.2).trans_lt ((hres a).1 ha))
  let x : O := ⟨⟨t, htZ⟩, htv⟩
  have hx : δ x = 1 := Subtype.ext (Subtype.ext (derivation_self ht))
  have hxy := (hres (⟨⟨b, hbZ⟩, hbv⟩ ^ p - ⟨⟨b, hbZ⟩, hbv⟩ - x ^ e)).2 h
  rw [map_sub, map_sub, map_pow, map_pow, sub_eq_zero] at hxy
  obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd he₀ p (by omega)
  obtain ⟨y, hy⟩ := ArtinSchreier.exists_solution hxy
  refine ArtinSchreier.two_le_genus hp ?_ hm hy d (by rw [hδ, hx, map_one])
  exact (Nat.two_le_iff m).2 ⟨right_ne_zero_of_mul he₀, fun h₁ => he i (by rw [h₁, mul_one])⟩

end MainClauses.AnabelianReciprocity.PadicSection.Forms
