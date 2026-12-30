import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part57

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.R ProPGrothendieck.AbsoluteGenusZero AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.O (exists_algebraic_norm_sub_lt_norm norm_p_padicComplex_eq_inv)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}
theorem norm_p_Qb_eq_inv : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
  rw [← norm_p_padicComplex_eq_inv (p := p), ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_natCast]
theorem norm_sub_one_lt_one_of_pow_prime_pow₇ {a : Qb p} {k : ℕ} (a1 : ‖a‖ = 1) (h : ‖a ^ p ^ k - 1‖ < 1) : ‖a - 1‖ < 1 := by
  have b1 : ‖a - 1‖ ≤ 1 := r2_sub a1.le norm_one.le
  obtain ⟨r, r1, e⟩ := r2_frob b1 norm_one.le k
  have p1 : ‖(p : Qb p) * (a - 1) * 1 * r‖ < 1 := (r2_mul (r2_mul (r2_mul le_rfl b1) norm_one.le) r1).trans_lt (norm_p_Qb_eq_inv (p := p) ▸ inv_lt_one_of_one_lt₀ r2_p1)
  have := norm_sub_lt_of_lt_of_lt₂ h p1
  rw [show a ^ p ^ k - 1 - p * (a - 1) * 1 * r = (a - 1) ^ p ^ k by rw [sub_add_cancel, one_pow] at e; rw [e]; ring, norm_pow] at this
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.1.ne_zero)).1 this
theorem exists_isPrimitiveRoot_norm_div_sub_lt_one (hT : ∀ a, PadicElementCondition a → a ∈ K) (τ : Qb p ≃ₐ[K] Qb p) {δ ω c : Qb p} {n i k : ℕ} (pn : p.Coprime n) (hω : IsPrimitiveRoot ω n) (δ0 : δ ≠ 0) (hδ : τ δ = ω * δ)
    (e : ‖c ^ p ^ k‖ = ‖δ ^ p ^ i‖) : ∃ η, IsPrimitiveRoot η n ∧ ‖τ c / c - η‖ < 1 := by
  have n0 : n ≠ 0 := by rintro rfl; exact hp.1.one_lt.ne' (by simpa using pn)
  have d0 := pow_ne_zero (p ^ i) δ0
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.1.ne_zero), norm_zero] at e
    exact d0 (norm_eq_zero.1 e.symm)
  obtain ⟨f, hf⟩ : ∃ f, n.totient = f + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.totient_pos.2 (Nat.pos_of_ne_zero n0))).symm⟩
  have hη := hω.pow_of_coprime (p ^ (i + f * k)) (pn.pow_left _)
  have e1 : (ω ^ p ^ (i + f * k)) ^ p ^ k = ω ^ p ^ i := by
    rw [← pow_mul, show p ^ (i + f * k) * p ^ k = p ^ i * (p ^ n.totient) ^ k by rw [hf]; ring]
    exact pow_eq_pow_of_modEq (by simpa using ((Nat.ModEq.pow_totient pn).pow k).mul_left (p ^ i)) hω.pow_eq_one
  generalize ω ^ p ^ (i + f * k) = η at hη e1
  have η1 := r2_n1 n0 hη.pow_eq_one
  have η0 := hη.ne_zero n0
  have ω0 := hω.ne_zero n0
  have u1 : ‖c ^ p ^ k / δ ^ p ^ i‖ = 1 := by rw [norm_div, e, div_self (norm_ne_zero_iff.2 d0)]
  have l := norm_galois_sub_lt_one_of_Te_mem hT τ u1.le
  rw [show τ (c ^ p ^ k / δ ^ p ^ i) - c ^ p ^ k / δ ^ p ^ i = ((τ c / c / η) ^ p ^ k - 1) * (c ^ p ^ k / δ ^ p ^ i) by
    rw [map_div₀, map_pow, map_pow, hδ, div_pow, div_pow, e1, mul_pow]; field_simp, norm_mul, u1, mul_one] at l
  have := norm_sub_one_lt_one_of_pow_prime_pow₇ (by rw [norm_div, norm_div, norm_algEquiv_apply_padicAlgCl, div_self (norm_ne_zero_iff.2 c0), η1, div_one]) l
  exact ⟨η, hη, by rwa [div_sub_one η0, norm_div, η1, div_one] at this⟩
theorem auxiliary_map_property (g : padicAbsGaloisGroup p) {c : ℂ_[p]} {b η : Qb p} (h : ‖c - b‖ < ‖c‖) (e : ‖b‖ = ‖c‖) (l : ‖g b / b - η‖ < 1) : ‖g • c / c - η‖ < 1 := by
  have c1 : 0 < ‖c‖ := (norm_nonneg _).trans_lt h
  have c0 := norm_pos_iff.1 c1
  have e' : ‖(b : ℂ_[p])‖ = ‖c‖ := by rwa [PadicComplex.norm_extends]
  have b0 : (b : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (e' ▸ c1)
  rw [show g • c / c - η = g • (c - b) / c + (-(g • (b : ℂ_[p]) / b * ((c - b) / c)) + ((g b / b - η : Qb p) : ℂ_[p])) by
    simp only [padicAbsGalois_smul_def]; rw [map_sub, galoisExtendCompletion_coe]; simp only [PadicComplex.coe_eq, map_sub, map_div₀] at b0 ⊢; field_simp; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)))
  · rwa [norm_div, norm_padicAbsGalois_smul, div_lt_one c1]
  · rwa [norm_neg, norm_mul, norm_div, norm_div, norm_padicAbsGalois_smul, div_self (norm_ne_zero_iff.2 b0), one_mul, div_lt_one c1]
  · rwa [PadicComplex.norm_extends]
end
theorem inertiaFixedTameClass_of (c4 : ProPGrothendieck.CurveTowers.A.P.C4) : ProPGrothendieck.CurveTowers.A.P.ConjugationAuxStatement := by
  intro p hp Y T v D x fl na vc mx dx ζ O gd vq hζ N W s md oy co
  have p1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.1.one_lt
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) p1
  have l0 : l ≠ 0 := by rintro rfl; exact hp.1.ne_zero (by exact_mod_cast ((zero_pow p1.ne').symm.trans hl).symm)
  obtain ⟨K₁, hK, e, h⟩ := c4 p Y T v D x fl na vc mx dx ζ O gd vq hζ N {s} {W} ℚ_[p]⟮l⟯ md oy (by simpa using ⟨s, co⟩)
    (adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral l))
  obtain ⟨K, ϖ, Z, r, ⟨k1, ba, -⟩, zp, h⟩ := h 0
  generalize e * p ^ 0 = E at ba
  refine ⟨E, ba.2.1, fun n cn => ?_⟩
  have lK : l ∈ K := k1 (hK (mem_adjoin_simple_self _ l))
  obtain ⟨m, hm⟩ := ba.2.2.2.2.2 l lK l0
  have E1 : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ba.2.1
  have e1 : ((p - 1 : ℕ) * m : ℤ) = E := by
    have := eq_of_hasValuationEq_of_norm_eq (hasValuationEq_pow hm (p - 1)) (c := p) (s := 1) (by rw [HasValuationEq, norm_p_Qb_eq_inv, Real.rpow_neg_one]) (by rw [hl])
    field_simp at this
    exact_mod_cast this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (a := m) (nonneg_of_mul_nonneg_right (e1 ▸ Int.natCast_nonneg E) (by exact_mod_cast p1))
  have pn : p.Coprime n := (Nat.Coprime.coprime_mul_right_right cn).symm
  have n0 : n ≠ 0 := by rintro rfl; exact hp.1.one_lt.ne' (by simpa using pn)
  have mn : m.Coprime n := ((Nat.Coprime.coprime_mul_left_right cn).symm).coprime_dvd_left (Dvd.intro_left (p - 1) (by exact_mod_cast e1))
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq l (Nat.pos_of_ne_zero n0)
  obtain ⟨χ, h1, -, _, ⟨σ, rfl⟩, h2⟩ := r2_char ba zp lK (n := m) (d := n) (by exact_mod_cast hm) (by rw [mn, mul_one]) (hp.1.coprime_iff_not_dvd.1 pn) hδ
  obtain ⟨a1, a2, a3, a4, a5⟩ := h σ
  refine ⟨σ, a1, a4 W (by simp), a3 s (by simp), (r σ).restrictScalars _, a5, a2, fun c i k hc => ?_⟩
  have c0 : c ≠ 0 := by
    rintro rfl
    have := r2_p1 (p := p)
    rw [norm_zero, zero_pow (by have := hp.1.pos; positivity)] at hc
    exact absurd hc (ne_of_lt (by positivity))
  obtain ⟨b, b1, b2⟩ := exists_algebraic_norm_sub_lt_norm c0
  obtain ⟨η, hη, o⟩ := exists_isPrimitiveRoot_norm_div_sub_lt_one ba.2.2.1 (r σ) (c := b) (i := i) (k := k) pn (IsPrimitiveRoot.coe_units_iff.2 h2) (by rintro rfl; exact l0 (by rw [← hδ, zero_pow n0])) (h1 _) (by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (mul_ne_zero n0 p1.ne')).1 ?_
    rw [← norm_pow (δ ^ _), pow_right_comm δ, pow_mul δ, hδ, hl, norm_pow, norm_pow, norm_p_Qb_eq_inv, inv_pow, ← hc, b2, ← pow_mul]
    congr 1; ring)
  exact ⟨η, hη.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective, auxiliary_map_property _ b1 b2 o⟩
end ProPGrothendieck.CurveTowers.A.P
