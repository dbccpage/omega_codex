import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.EtaleModelOfBase
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.Theta

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale

open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing.L Two.Dyadic

variable {ι : ℂ →+* ℂ_[2]} {K₀ K : IntermediateField ℚ ℂ} {n g l N M c e : ℕ} {Φ : Raw K₀ n g} {Y : Sc K n}
  {y₀ : Fin n → ℂ} {R : Subring (BaseFunction Φ)}

theorem exists_two_pow_mul_baseDeriv_const_mem (hF : Φ.Fam l) {a : ℂ} (h : cst Φ a ∈ away R) :
    ∃ k : ℕ, ∀ β, 2 ^ (k + M * β.degree) * dy Φ β (cst Φ a) ∈ R := by
  refine h.imp fun k hk β => ?_
  rcases eq_or_ne β 0 with rfl | ne
  · simpa [coordDeriv_index_zero hF] using hk
  · simp [coordDeriv_const_of_ne_zero hF ne]

def boundedRing (hF : Φ.Fam l) (R : Subring (BaseFunction Φ)) (M : ℕ) : Subring (BaseFunction Φ) where
  carrier := {f | f ∈ AnalyticFunctionRing hF ∧ ∃ k : ℕ, ∀ β, 2 ^ (k + M * β.degree) * dy Φ β f ∈ R}
  mul_mem' := by
    rintro f f' ⟨an, k, h⟩ ⟨an', k', h'⟩
    refine ⟨mul_mem an an', k + k', fun β => ?_⟩
    rw [coordDeriv_mul_leibniz hF β an an', Finset.mul_sum]
    refine sum_mem fun x hx => ?_
    rw [mul_smul_comm]
    refine nsmul_mem ?_ _
    convert mul_mem (h x.1) (h' x.2) using 1
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, map_add]
    ring
  one_mem' := ⟨one_mem _, exists_two_pow_mul_baseDeriv_const_mem hF (a := 1) (one_mem _)⟩
  add_mem' := by
    rintro f f' ⟨an, k, h⟩ ⟨an', k', h'⟩
    refine ⟨add_mem an an', k + k', fun β => ?_⟩
    rw [coordDeriv_add hF β an an', mul_add]
    exact add_mem (pow_mul_mem_of_le (h β) (by omega)) (pow_mul_mem_of_le (h' β) (by omega))
  zero_mem' := ⟨zero_mem _, exists_two_pow_mul_baseDeriv_const_mem hF (a := 0) (zero_mem _)⟩
  neg_mem' := fun ⟨an, k, h⟩ => ⟨neg_mem an, k, fun β => by simpa [coordDeriv_neg hF] using h β⟩

theorem IsCentred.rescaledBase_le_of_const_of_regularFunctions_le (hY : IsCentred ι Φ Y l N y₀) (hF : Φ.Fam l) (hR : RegK Φ K₀ ≤ away (rescaledBase Φ Y))
    {A : Subring (BaseFunction Φ)} (const : ∀ a, cst Φ a ∈ away (rescaledBase Φ Y) → cst Φ a ∈ A) (old : RegK Φ K₀ ≤ A) :
    rescaledBase Φ Y ≤ A := by
  have integer (a) (h : a ∈ IntegersAwayFrom₂ K Y.b) := const a (le_away (const_mem_rescaledBase h))
  refine Rescale.rescaledBase_le_of_generators_mem integer (fun i => ?_) (mul_mem (integer _ (integersAway_one_le _ hY.κ_mem)) (old a_mem)) ?_
  · refine mul_mem (const Y.s⁻¹ ⟨N, mem_eq (one_mem _) fun τ => by simp [hY.s_eq, constFunction_apply_eq]⟩)
      (sub_mem (old (twistedConjugate_mem i)) (const (Y.y₀ i) ?_))
    exact mem_eq (sub_mem (hR (twistedConjugate_mem i)) (le_away (mul_mem (pow_mem (ofNat_mem _ 2) N) (coord_mem_rescaledBase i))))
      fun τ => by simp [hY.s_eq, constFunction_apply_eq, yy]
  · obtain ⟨a, -, ne, eq⟩ := hY.adm.d_eq
    refine mem_eq (mul_mem (const a⁻¹ ?_) (old (inv_denominator_mem_regular hF.b_dvd.2.1))) fun τ => by rw [eq, mul_inv]; rfl
    refine mem_eq (mul_mem (le_away (inv_discriminant_mem_rescaledBase hY.adm.b_ne)) (hR (aeval_mem_regularFunctions Φ.d))) fun τ => ?_
    rw [Pi.mul_apply, eq, mul_inv, inv_mul_cancel_right₀ (hF.dom.2.2 τ τ.2), constFunction_apply_eq]

theorem IsCentred.inv_four_pow_mul_baseDeriv_rescale (hY : IsCentred ι Φ Y l (M + 2) y₀) (t : ℂ) (β) (f : BaseFunction Φ) (τ : Φ.T) :
    (4 ^ β.degree)⁻¹ * dy (rescale Φ Y t) β f τ = 2 ^ (M * β.degree) * dy Φ β f τ := by
  rw [baseDeriv_rescale, hY.s_eq, pow_add, mul_pow, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num]
  field_simp

theorem isOverconvergent_rescale (hF : Φ.Fam l) (hY : IsCentred ι Φ Y l (M + 2) y₀)
    (model : IsModel (rescale Φ Y (2 ^ e)) l) (hR : RegK Φ K₀ ≤ away R) (le : R ≤ rescaledBase Φ Y)
    (inv : cst Φ (l : ℂ)⁻¹ ∈ R) (bound : BoundsDerivatives Φ R c) {k : ℕ}
    (hk : ∀ β, 2 ^ (k + c * β.degree) * dy Φ β (fun τ => Φ.a τ) ∈ R) (he : c ≤ e) (hM : k + c ≤ M) :
    IsOverconvergent (rescale Φ Y (2 ^ e)) l := by
  have hc : c ≤ M := by omega
  refine ⟨model, hY.adm.fin, fun (f : BaseFunction Φ) hf => ?_, fun β => ?_, fun ν m (i : Φ.ι) α β => ?_⟩
  · obtain ⟨-, r, h⟩ := hY.rescaledBase_le_of_const_of_regularFunctions_le hF (hR.trans (away_mono le)) (A := boundedRing hF (rescaledBase Φ Y) M)
      (fun a h => ⟨const_mem_analyticSubring hF a, exists_two_pow_mul_baseDeriv_const_mem hF h⟩)
      (fun f h => ⟨regularSubring_le_analyticSubring hF h, (bound.base f h).imp fun r h β =>
        pow_mul_mem_of_le (le (h β)) (by gcongr)⟩) hf
    refine ⟨r, fun β => mem_eq (A := rescaledBase Φ Y) (h β) fun τ => ?_⟩
    change 2 ^ r / 4 ^ β.degree * dy (rescale Φ Y (2 ^ e)) β f τ = 2 ^ (r + M * β.degree) * dy Φ β f τ
    rw [div_eq_mul_inv, mul_assoc, hY.inv_four_pow_mul_baseDeriv_rescale, pow_add, mul_assoc]
  · have : 2 ^ (M * β.degree) * dy Φ β (cst Φ Y.κ * fun τ : Φ.T => Φ.a τ) ∈ rescaledBase Φ Y := by
      rcases eq_or_ne β 0 with rfl | ne
      · rw [coordDeriv_index_zero hF]
        exact mul_mem (pow_mem (ofNat_mem _ 2) _) scaled_primitive_mem_rescaledBase
      · have : 0 < β.degree := Nat.pos_of_ne_zero (mt β.degree_eq_zero_iff.1 ne)
        rw [coordDeriv_const_mul hF, mul_left_comm]
        exact mul_mem (const_mem_rescaledBase (integersAway_one_le _ hY.κ_mem)) (pow_mul_mem_of_le (le (hk β)) (by nlinarith))
    exact mem_eq (A := rescaledBase Φ Y) this (hY.inv_four_pow_mul_baseDeriv_rescale _ β _)
  · have old := bound.jets (l ^ ν) hF.b_dvd.1.pow
      (by rw [Nat.cast_pow, ← inv_pow, map_pow]; exact pow_mem inv ν) m i α β
    have new : _ ∈ (integralClosure (rescaledBase Φ Y) (BaseFunction Φ)).toSubring :=
      old.map_of_comp_eq (Subring.inclusion le) (.id _) rfl
    rw [torsionThetaJet_rescale (by simp)]
    refine mem_eq (pow_mul_mem_of_le (m := e + e * α.degree + M * β.degree) new (by nlinarith))
      fun τ => (hY.inv_four_pow_mul_baseDeriv_rescale _ β _ τ).trans ?_
    simp only [coordDeriv_const_mul hF, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply, constFunction_apply_eq]
    ring

theorem good_rescale (hY : IsCentred ι Φ Y l N y₀) (odd : Odd l) (le : R ≤ rescaledBase Φ Y)
    (bound : BoundsDerivatives Φ R c) (hN : c + 1 ≤ N) {t : ℂ} {v : Fin n → ℂ} (hv : v ∈ Φ.T)
    (small : ∀ i, ‖ι ((rescale Φ Y t).y v i)‖ < 1) : (rescale Φ Y t).Good ι v := by
  rw [← hY.b_eq] at odd
  obtain ⟨A, -, -, monic, -, root⟩ := hY.adm.etale
  have integral (β : Fin n →₀ ℕ) (i j) :
      Y.s ^ β.degree * (Φ.ser v fun y => (Φ.per y * (Φ.per v)⁻¹) i j).coeff β ∈ W ι := by
    have derivative : 2 ^ (c * β.degree) * ((∏ i, (β i).factorial : ℕ) *
        (Φ.ser v fun y => (Φ.per y * (Φ.per v)⁻¹) i j).coeff β) ∈ W ι :=
      regularFunctions_apply_mem_integers (Φ := rescale Φ Y t) (τ := ⟨v, hv⟩) odd monic (root v hv) (fun i => (small i).le)
        (hY.norm_d _ small) (le (bound.frame β i j))
    have legendre := prod_mem (t := .univ) fun i _ => pow_div_factorial_mem (ι := ι) (β i)
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ← Nat.cast_prod]
      at legendre
    have ne : ((∏ i, (β i).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    rw [hY.s_eq, ← pow_mul]
    refine pow_mul_mem_of_le (k := c * β.degree + β.degree) ?_ (by nlinarith)
    convert mul_mem derivative legendre using 1
    rw [pow_add]
    field_simp
  choose a ha using exists_frame_rescale Φ Y t
  obtain ⟨C, hC⟩ := (eventually_all.2 fun i => eventually_all.2 fun j =>
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop ‖ι (a i j)‖).exists
  refine ⟨odd.not_two_dvd_nat, fun i => (small i).le, hY.norm_d _ small, C, fun β i j => ?_⟩
  simp only [ha]
  rw [coeff_taylorSeriesAt_rescale, mul_assoc, map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (integral β i j)).trans ((hC i j).trans (by gcongr; simp))

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale
