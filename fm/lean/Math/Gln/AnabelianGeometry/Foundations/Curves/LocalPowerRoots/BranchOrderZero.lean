import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.BranchOrderBound
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem transcendental_sub_algebraMap₂ {t : F} (ht : Transcendental Ω t) (c : Ω) :
    Transcendental Ω (t - algebraMap Ω F c) := by
  intro h; apply ht
  have : IsIntegral Ω (t - algebraMap Ω F c + algebraMap Ω F c) :=
    h.isIntegral.add isIntegral_algebraMap
  simpa using this.isAlgebraic

theorem transcendental_affine {t : F} (ht : Transcendental Ω t) {c : Ω} (hc : c ≠ 0) (d : Ω) :
    Transcendental Ω (algebraMap Ω F c * (t - algebraMap Ω F d)) := by
  intro h; apply transcendental_sub_algebraMap₂ ht d
  have : IsIntegral Ω (algebraMap Ω F c⁻¹ * (algebraMap Ω F c * (t - algebraMap Ω F d))) :=
    isIntegral_algebraMap.mul h.isIntegral
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ hc', one_mul] at this
  exact this.isAlgebraic

theorem adjoin_simple_sub_algebraMap_eq (t : F) (d : Ω) : Ω⟮t - algebraMap Ω F d⟯ = Ω⟮t⟯ := by
  have := adjoin_simple_affine_eq (K := Ω) t (c := 1) d one_ne_zero
  simpa using this

theorem valuation_sub_const_eq_one_at_place (hB : PadicSections.V.CurveBasicProperties.{0}) [IsAlgClosed Ω] (hF : IsFunField Ω F) {t : F}
    (ht : Transcendental Ω t) [FiniteDimensional Ω⟮t⟯ F] {p N : ℕ} (hp : p.Prime)
    (hlt : Module.finrank Ω⟮t⟯ F < p) {f : F} (hKk : HasDivisibleDivisor₂ Ω p f) (q : Ω) {j : ℤ}
    (hpj : ¬ (p : ℤ) ∣ j) (Q : HPlace Ω F)
    (hrel : Q.1.valuation f ^ N = Q.1.valuation (t - algebraMap Ω F q) ^ j) :
    Q.1.valuation (t - algebraMap Ω F q) = 1 := by
  obtain ⟨π, hπ⟩ := (hB Ω F hF).2.1 Q
  have hπ0 := valuation_ne_zero_of_isUnif₄ hπ
  have hu0 : t - algebraMap Ω F q ≠ 0 := fun h => (transcendental_sub_algebraMap₂ ht q) (by rw [h]; exact isAlgebraic_zero)
  obtain ⟨D, hD⟩ := (hB Ω F hF).2.2.1 _ hu0
  obtain ⟨E, -, hE⟩ := hKk
  have hf := hE Q π hπ
  rw [Finsupp.smul_apply, nsmul_eq_mul] at hf
  have he := adjoin_simple_sub_algebraMap_eq t q
  have : FiniteDimensional Ω⟮t - algebraMap Ω F q⟯ F := by rw [he]; infer_instance
  have h0 := order_eq_zero_of_finrank_lt Q.1 Q.2.1 hπ.1 hπ0 (transcendental_sub_algebraMap₂ ht q) hp (hD Q π hπ) hf hrel hpj
    (by rw [he]; exact hlt)
  rw [hD Q π hπ, h0, zpow_zero]

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem zpow_mem_and_red_zpow {i : Fin M.n} {a : F} (ha : a ∈ M.V i) (ha' : a⁻¹ ∈ M.V i) (h0 : a ≠ 0)
    (j : ℤ) : a ^ j ∈ M.V i ∧ M.red i (a ^ j) = M.red i a ^ j := by
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast]; exact ⟨pow_mem ha k, red_pow_of_mem M ha k⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have h1 : (a ^ k)⁻¹ ∈ M.V i := by rw [← inv_pow]; exact pow_mem ha' k
    refine ⟨h1, ?_⟩
    rw [red_inv_of_mem M (pow_mem ha k) h1 (pow_ne_zero _ h0), red_pow_of_mem M ha k]

theorem valuation_eq_one_of_mem_of_inv_mem₁₇ (V : ValuationSubring F) {x : F} (hx : x ∈ V) (hx' : x⁻¹ ∈ V) (h0 : x ≠ 0) :
    V.valuation x = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 hx
  have h2 := (V.valuation_le_one_iff _).2 hx'
  rw [map_inv₀] at h2
  have hne : V.valuation x ≠ 0 := by rw [Valuation.ne_zero_iff]; exact h0
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)

theorem red_eq_one_of_valuation_sub_one_lt {i : Fin M.n} {z : F} (hz : (M.V i).valuation (z - 1) < 1) :
    (M.V i).valuation z = 1 ∧ M.red i z = 1 := by
  have hv : (M.V i).valuation z = 1 := by
    rw [show z = 1 + (z - 1) by ring, Valuation.map_add_eq_of_lt_left, map_one]; rw [map_one]; exact hz
  refine ⟨hv, ?_⟩
  have hm : z - 1 ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 hz.le
  have h0 : M.red i (z - 1) = 0 := by
    by_contra hne
    rw [red_eq_residue_of_mem₂ M hm] at hne
    have hu : IsUnit (⟨z - 1, hm⟩ : M.V i) :=
      (M.rd i).2.1.map_nonunit _ (isUnit_iff_ne_zero.2 hne)
    have := ((M.V i).valuation_eq_one_iff _).1 hu
    exact (ne_of_lt hz) this
  have h1 : M.red i (1 + (z - 1)) = M.red i 1 + M.red i (z - 1) :=
    red_add_of_mem M (one_mem _) hm
  rw [show 1 + (z - 1) = z by ring, h0, add_zero, gaussModel_red_one₂] at h1
  exact h1

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem branch_valuation_red_eq_one (hB : PadicSections.V.CurveBasicProperties.{0}) (w0 : M.SpecialFibrePlace) {p N : ℕ} (hp : p.Prime)
    {f E g1 u : F} {c0 c1 q1 : Ω} (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hq1 : q1 ≠ 0) {j : ℤ}
    (hpj : ¬ (p : ℤ) ∣ j) (hf : f ≠ 0) (hu : u ≠ 0)
    (hE : E = f ^ N * algebraMap Ω F c0 / (algebraMap Ω F q1 * u ^ j))
    (hEm : E ∈ M.V w0.1) (hEm' : E⁻¹ ∈ M.V w0.1) (hEv : Val w0.2 (M.red w0.1 E) 1)
    (hg1 : g1 = algebraMap Ω F c1 * u) (hg1v : (M.V w0.1).valuation g1 = 1)
    (hpw : ∃ h ≠ 0, (M.V w0.1).valuation (h ^ p / f - 1) < 1)
    [FiniteDimensional Ω⟮g1⟯ F] (hlt : Module.finrank Ω⟮g1⟯ F < p) :
    w0.2.1.valuation (M.red w0.1 g1) = 1 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨hg1m, hg1m'⟩ := mem_and_inv_mem_of_valuation_eq_one₄ _ hg1v
  have hg10 : g1 ≠ 0 := by intro h0; rw [h0, map_zero] at hg1v; exact zero_ne_one hg1v
  have hri := red_inv_of_mem M hg1m hg1m' hg10
  have hub0 : M.red w0.1 g1 ≠ 0 := by
    intro h0
    have h1 := red_mul_of_mem₃ M hg1m hg1m'
    rw [mul_inv_cancel₀ hg10, gaussModel_red_one₂, h0, zero_mul] at h1
    exact one_ne_zero h1
  by_cases hk : M.red w0.1 g1 ∈ Set.range (algebraMap κ (M.Fb w0.1))
  · obtain ⟨d, hd⟩ := hk
    have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero] at hd; exact hub0 hd.symm
    rw [← hd]; exact valuation_algebraMap_eq_one_of_const_mem w0.2.1 w0.2.2.1 hd0
  have htr : Transcendental κ (M.red w0.1 g1) := fun h => hk ((M.rd w0.1).1.2.2 _ h)
  obtain ⟨hh, hh0, hz⟩ := hpw
  obtain ⟨hzv, hrz⟩ := red_eq_one_of_valuation_sub_one_lt M hz
  obtain ⟨hzm, hzm'⟩ := mem_and_inv_mem_of_valuation_eq_one₄ _ hzv
  obtain ⟨d, hd⟩ := LtL_holds M w0.1 hh hh0
  have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero, zero_mul, map_zero] at hd; exact zero_ne_one hd
  obtain ⟨hy1m, hy1m'⟩ := mem_and_inv_mem_of_valuation_eq_one₄ _ hd
  set y1 := algebraMap Ω F d * hh with hy1
  set z := hh ^ p / f with hzdef
  have hy10 : y1 ≠ 0 := by intro h0; rw [h0, map_zero] at hd; exact zero_ne_one hd
  have hz0 : z ≠ 0 := by intro h0; rw [h0, map_zero] at hzv; exact zero_ne_one hzv
  have hE0 : E ≠ 0 := by
    rw [hE]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hf) ((_root_.map_ne_zero _).2 hc0))
      (mul_ne_zero ((_root_.map_ne_zero _).2 hq1) (zpow_ne_zero _ hu))
  set K : Ω := q1 * d ^ (p * N) / (c0 * c1 ^ j) with hK
  have hid : E * z ^ N * g1 ^ j * algebraMap Ω F K = y1 ^ (p * N) := by
    have hc0' : algebraMap Ω F c0 ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have hc1' : algebraMap Ω F c1 ^ j ≠ 0 := zpow_ne_zero _ ((_root_.map_ne_zero _).2 hc1)
    have hq1' : algebraMap Ω F q1 ≠ 0 := (_root_.map_ne_zero _).2 hq1
    have huj : u ^ j ≠ 0 := zpow_ne_zero _ hu
    rw [hE, hzdef, hg1, hy1, hK, mul_zpow, map_div₀, map_mul, map_mul, map_pow, map_zpow₀]
    field_simp
    have hfN : f ^ N * f⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hf, one_pow]
    linear_combination (hh ^ (N * p) * (algebraMap Ω F) d ^ (N * p)) * hfN
  have hKv : (M.V w0.1).valuation (algebraMap Ω F K) = 1 := by
    have h1 := congrArg (M.V w0.1).valuation hid
    rw [map_mul, map_mul, map_mul, map_pow, map_zpow₀, map_pow, valuation_eq_one_of_mem_of_inv_mem₁₇ _ hEm hEm' hE0, hzv,
      hg1v, hd] at h1
    simpa using h1
  obtain ⟨hKm, hKm'⟩ := mem_and_inv_mem_of_valuation_eq_one₄ _ hKv
  have hKO : K ∈ b.O := (algebraMap_mem_V_iff₂ M w0.1 K).1 hKm
  have hKO' : K⁻¹ ∈ b.O := (algebraMap_mem_V_iff₂ M w0.1 K⁻¹).1 (by rw [map_inv₀]; exact hKm')
  have hrK : b.r ⟨K, hKO⟩ ≠ 0 := by
    intro h0
    have h1 : b.r (⟨K, hKO⟩ * ⟨K⁻¹, hKO'⟩) = 1 := by
      have hK0 : K ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hKv; exact zero_ne_one hKv
      rw [show (⟨K, hKO⟩ * ⟨K⁻¹, hKO'⟩ : b.O) = 1 from Subtype.ext (mul_inv_cancel₀ hK0), map_one]
    rw [map_mul, h0, zero_mul] at h1; exact zero_ne_one h1
  have hzN := zpow_mem_and_red_zpow M hg1m hg1m' hg10 j
  have hred := congrArg (M.red w0.1) hid
  rw [red_mul_of_mem₃ M (mul_mem (mul_mem hEm (pow_mem hzm N)) hzN.1) hKm,
    red_mul_of_mem₃ M (mul_mem hEm (pow_mem hzm N)) hzN.1,
    red_mul_of_mem₃ M hEm (pow_mem hzm N), red_pow_of_mem M hzm, hrz, hzN.2,
    show K = ((⟨K, hKO⟩ : b.O) : Ω) from rfl, red_algebraMap_const, red_pow_of_mem M hy1m] at hred
  have hval := congrArg w0.2.1.valuation hred
  rw [map_mul, map_mul, map_mul, one_pow, map_one, mul_one, valuation_eq_one_of_val_one hEv, one_mul,
    valuation_algebraMap_eq_one_of_const_mem w0.2.1 w0.2.2.1 hrK, mul_one, map_zpow₀, map_pow] at hval
  obtain ⟨π, hπ⟩ := (hB κ (M.Fb w0.1) (M.rd w0.1).1).2.1 w0.2
  have hπ0 := valuation_ne_zero_of_isUnif₄ hπ
  obtain ⟨Dg, hDg⟩ := (hB κ (M.Fb w0.1) (M.rd w0.1).1).2.2.1 _ hub0
  have hry0 : M.red w0.1 y1 ≠ 0 := by
    intro h0
    have h1 := red_mul_of_mem₃ M hy1m hy1m'
    rw [mul_inv_cancel₀ hy10, gaussModel_red_one₂, h0, zero_mul] at h1
    exact one_ne_zero h1
  obtain ⟨Dy, hDy⟩ := (hB κ (M.Fb w0.1) (M.rd w0.1).1).2.2.1 _ hry0
  have h0 := order_eq_zero_of_order_lt w0.2.1 hπ.1 hπ0 hp (y := M.red w0.1 y1 ^ p) (N := N) (j := j)
    (hDg w0.2 π hπ) (m := Dy w0.2)
    (by rw [map_pow, hDy w0.2 π hπ, ← zpow_natCast, ← zpow_mul, mul_comm])
    (by rw [map_pow, ← pow_mul, hval]) hpj
    (fun k hk => lt_of_le_of_lt (branch_order_le_finrank M hg1m hg1m' hg10 htr w0.2 hπ.1 hπ0 k
      (by rwa [map_inv₀] at hk ⊢)) hlt)
  rw [hDg w0.2 π hπ, h0, zpow_zero]

end
end PadicSections.G.LocalCurveModels
