import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.TorsionTower
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.TrivialInertiaOnSheet

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover

open MumfordTateTateForms.LG Two.Dyadic Matrix
open scoped NNReal
open MumfordTateTateForms (rq zc IntMatrixBilinearForm)

variable {K₀ K : IntermediateField ℚ ℂ} {n g l b N : ℕ} {Φ : Raw K₀ n g}

theorem isAlgebraic_of_mem [FiniteDimensional ℚ K] {c : ℂ} (hc : c ∈ K) : IsAlgebraic ℤ c :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 ((Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : K)).algHom K.val)

theorem exists_isIntegral_mul {R S : Subring ℂ} (le : R ≤ S) (hb : b ≠ 0) (inv : (b : ℂ)⁻¹ ∈ S)
    (clear : ∀ x ∈ S, ∃ k : ℕ, b ^ k * x ∈ R) {c : ℂ} (int : IsIntegral S c) :
    ∃ k : ℕ, IsIntegral R (b ^ k * c) := by
  let := (Subring.inclusion le).toAlgebra
  have : IsScalarTower R S ℂ := .of_algebraMap_eq fun _ => rfl
  have : IsLocalization.Away (b : R) S :=
    .mk _ (.of_mul_eq_one ⟨_, inv⟩ (Subtype.ext (mul_inv_cancel₀ (a := (b : ℂ)) (mod_cast hb))))
      (fun x => (clear x x.2).imp fun _ h => ⟨⟨_, h⟩, Subtype.ext (mul_comm _ _)⟩)
      fun _ _ e => ⟨0, congrArg _ (Subring.inclusion_injective _ e)⟩
  obtain ⟨⟨_, k, rfl⟩, h⟩ := int.exists_multiple_integral_of_isLocalization (.powers (b : R))
  exact ⟨k, h⟩

theorem mem_localizedIntegers_of_isIntegral (hb : b ≠ 0) {c : ℂ} (hc : c ∈ K) (int : IsIntegral (IntegersAwayFrom₂ K b) c) : c ∈ IntegersAwayFrom₂ K b := by
  obtain ⟨k, h⟩ := exists_isIntegral_mul (integersAway_one_le b) hb (inv_natCast_mem_localizedIntegers b)
    (fun _ m => (exists_pow_mul_mem_integers₄ hb le_rfl m).imp fun k h => h k le_rfl) int
  have m : b ^ k * c ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.2 ⟨mul_mem (pow_mem (natCast_mem K b) k) hc,
    map_mem_of_isIntegral (R := IntegersAwayFrom₂ K 1) (isIntegrallyClosedIn_integralClosure ℤ ℂ) (.id _)
      (fun r => (mem_localizedIntegers_one_iff.1 r.2).2) h⟩
  simpa [hb] using mul_mem (pow_mem (inv_natCast_mem_localizedIntegers b) k) (integersAway_one_le b m)

section

variable (v : Valuation ℂ ℝ≥0) (two : v 2 < 1)
include two

theorem map_natCast_odd (odd : Odd b) : v b = 1 := map_odd v two (m := b) (mod_cast odd)

theorem localizedIntegers_le_valuation_integer (odd : Odd b) : IntegersAwayFrom₂ K b ≤ v.integer :=
  Subring.closure_le.2 (Set.insert_subset (by simp [v.mem_integer_iff, map_natCast_odd v two odd])
    fun _ h => le_one_of_isIntegral v h.2)

theorem exists_inverse [FiniteDimensional ℚ K] {c : ℂ} (hc : c ∈ K) (one : v c = 1) :
    ∃ s ∈ IntegersAwayFrom₂ K 1, ∃ t ∈ IntegersAwayFrom₂ K 1, v t < 1 ∧ s * c + t = 1 := by
  let w := v.comap (algebraMap K ℂ)
  let R := integralClosure ℤ K
  have mem (x : R) : x.1.1 ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.2 ⟨x.1.2, x.2.map (algebraMap K ℂ).toIntAlgHom⟩
  obtain ⟨s, hs, unit, m⟩ := exists_denominator w (isIntegrallyClosedIn_integralClosure ℤ K)
    (fun _ => le_one_of_isIntegral w) two two_ne_zero.isUnit (I := ⊥) (by simp) (f := ⟨c, hc⟩)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic _)) one.le
  let I := centre (w.comap R.val.toRingHom) fun x => le_one_of_isIntegral w x.2
  have : IsDedekindDomain R := integralClosure.isDedekindDomain ℤ ℚ K
  have max : I.IsMaximal := (isPrime_valuation_centre _ _).isMaximal (I.ne_bot_iff.2 ⟨2, two, two_ne_zero⟩)
  obtain ⟨x, t, lt, e⟩ := max.exists_inv (x := ⟨_, m⟩)
    (Eq.not_lt ((w.map_mul _ _).trans (by rw [unit, one_mul]; exact one)))
  exact ⟨_, mul_mem (mem x) (mem ⟨s, hs⟩), _, mem t, lt, by rw [mul_assoc]; exact congrArg (·.1.1) e⟩

theorem IsInertial.apply_root {ρ : ℂ ≃+* ℂ} (h : IsInertial v ρ) (odd : Odd N) {ζ : ℂ} (root : ζ ^ N = 1) :
    ρ ζ = ζ := by
  have unit {x : ℂ} (e : x ^ N = 1) : v x = 1 :=
    (pow_eq_one_iff_left odd.pos.ne').1 (by rw [← map_pow, e, map_one])
  have ne : ζ ≠ 0 := (IsUnit.of_pow_eq_one root odd.pos.ne').ne_zero
  have e : (ρ ζ / ζ) ^ N = 1 := by rw [div_pow, ← map_pow, root, map_one, div_one]
  have lt : v (ρ ζ / ζ - 1) < 1 := by
    rw [div_sub_one ne, map_div₀, unit root, div_one]
    exact h ζ (.of_pow odd.pos (root ▸ isAlgebraic_one)) (unit root).le
  exact eq_of_div_eq_one (congrArg Subtype.val (root_one (N := N) (x := ⟨_, (unit e).le⟩)
    (Ideal.Quotient.mk (prime v))
    ((Valuation.integer.integers v).isUnit_of_one' (map_natCast_odd v two odd)) (Subtype.ext e)
    ((Ideal.Quotient.eq (y := 1)).2 lt)))

end

theorem torsionThetaValue_eq_of_labels_congr_mod_sq (h : Φ.Fam l) (hN : N ≠ 0) {m m' : Fin (g + g) → ℤ}
    (same : ∀ s, (m s : ZMod (N * N)) = m' s) (i) (τ) : dz Φ N m' i 0 τ = dz Φ N m i 0 τ := by
  choose u hu using fun s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (same s)
  have ne : (N : ℂ) ≠ 0 := mod_cast hN
  have e : rq N (8 • m') = rq N (8 • m) + zc (8 • fun s => N * u s) := by
    ext s
    simp only [rq, zc, Pi.add_apply, Pi.smul_apply, eq_add_of_sub_eq' (hu s)]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
  simp only [thetaJet_zero, Raw.Y]
  rw [e, psi_per h _ _ _ τ.2, Complex.exp_eq_one_iff.2 ⟨∑ s, ∑ t, 32 * m s * Φ.E s t * u t, ?_⟩, one_mul]
  simp only [IntMatrixBilinearForm, rq, zc, Pi.smul_apply, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [nsmul_eq_mul]
  push_cast
  field_simp
  ring

variable [Fact l.Prime]

theorem apply_torsionThetaValue_of_trivial_on_tateModule (h : MumfordTateTateForms.LG.Std Φ K l) (τ : Φ.T) (ρ : ℂ ≃+* ℂ) (fix : ∀ f ∈ RegK Φ K, ρ (f τ) = f τ)
    (sends : Φ.Sends (fun F => ρ (F τ)) (fun F => F τ) (1 : Mx g ℤ_[l])) (ν m i) :
    ρ (dz Φ (l ^ ν) m i 0 τ) = dz Φ (l ^ ν) m i 0 τ := by
  obtain ⟨U, -, law, -⟩ := law_at h (level_pow_ne_zero h (ν + ν)) τ ρ fix
  obtain ⟨c, hc⟩ := sends (ν + ν) m m (by simp)
  have same s := (congr_of_map_levelThetaJet_proportional h (ν + ν) (value _ τ) (m := U *ᵥ m) (m' := m) (a := c)
    (fun i => (law m i).symm.trans (show _ = c * dz Φ _ m i 0 τ by rw [thetaJet_zero]; exact hc i)) s).symm
  rw [pow_add] at law same
  have e := law (((l ^ ν : ℕ) : ℤ) • m) i
  rw [mulVec_smul, thetaJet_mul_level (level_pow_ne_zero h ν), thetaJet_mul_level (level_pow_ne_zero h ν)] at e
  exact e.trans (torsionThetaValue_eq_of_labels_congr_mod_sq h.fam (level_pow_ne_zero h ν) same i τ)

def place (ι : ℂ ≃+* ℂ_[2]) : Valuation ℂ ℝ≥0 := NormedField.valuation.comap ι.toRingHom

theorem place_two (ι : ℂ ≃+* ℂ_[2]) : place ι 2 < 1 := by
  change ‖ι 2‖ < 1
  rw [map_ofNat, ← map_ofNat (algebraMap ℚ_[2] ℂ_[2]), norm_algebraMap']
  exact Padic.norm_p_lt_one (p := 2)

variable {ι : ℂ ≃+* ℂ_[2]} {z : Fin n → ℂ} (m : IsModel Φ l) (u : IsUnramifiedOrigin ι Φ l z)
include u

theorem value_mem {f} (hf : f ∈ RegK (invertTwo Φ) K₀) : f ⟨z, u.mem⟩ ∈ K₀ := by
  refine regularFunctions_le_of_generators_mem (Φ := invertTwo Φ) (S := K₀.toSubring.comap (Pi.evalRingHom _ (⟨z, u.mem⟩ : Φ.T)))
    (fun _ => mem_field_of_mem_localizedIntegers₂) (K₀.inv_mem (natCast_mem _ _))
    (fun i => show Φ.y z i ∈ K₀ by simp [u.y_eq]) u.a_mem (K₀.inv_mem ?_) hf
  rw [show (invertTwo Φ).y z = 0 from u.y_eq, MvPolynomial.aeval_zero]
  exact mem_field_of_mem_localizedIntegers₂ (Subtype.prop _)

include m in
theorem primitive_mem_localizedIntegers : Φ.a z ∈ IntegersAwayFrom₂ K₀ Φ.b := by
  obtain ⟨P, _, _, monic, -, root⟩ := m.etale
  refine mem_localizedIntegers_of_isIntegral m.odd.pos.ne' u.a_mem ⟨P.map MvPolynomial.constantCoeff, monic.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← root z u.mem, u.y_eq]
  exact congrArg (P.eval₂ · _) (RingHom.ext fun p => (MvPolynomial.aeval_zero p).symm)

theorem isOrigin (h : MumfordTateTateForms.LG.Std (invertTwo Φ) K₀ l) (ν : ℕ) :
    (tower m h ν).IsOrigin (place ι) (value (Φ := invertTwo Φ) _ ⟨z, u.mem⟩) where
  two := place_two ι
  y_eq := congrFun u.y_eq
  injective _ e := Subtype.ext e
  a_eq := ⟨⟨_, primitive_mem_localizedIntegers m u⟩, rfl⟩
  a_lt := u.norm_a
  const_le c := localizedIntegers_le_valuation_integer _ (place_two ι) m.odd c.2
  inv_le := show ‖ι (MvPolynomial.aeval (Φ.y z) Φ.d)⁻¹‖ ≤ 1 by rw [map_inv₀, norm_inv, u.norm_d, inv_one]
  place c (lt : place ι c < 1) := by
    obtain ⟨j, hj⟩ := exists_pow_mul_mem_integers₄ m.odd.pos.ne' le_rfl c.2
    obtain ⟨k, hk⟩ := u.place _ (hj j le_rfl) (show place ι (Φ.b ^ j * c) < 1 by
      rwa [map_mul, map_pow, map_natCast_odd _ (place_two ι) m.odd, one_pow, one_mul])
    have mem := mul_mem (pow_mem (pow_mem bi_mem j) k) hk
    refine ⟨k, ⟨_, regularFunctions_le_levelRing m ν mem⟩, mem, value_ext fun τ => ?_⟩
    change c.1 ^ k = 2 * (((Φ.b : ℂ)⁻¹ ^ j) ^ k * ((Φ.b ^ j * c) ^ k / 2))
    rw [mul_left_comm, mul_div_cancel₀ _ two_ne_zero, ← mul_pow]
    simp [m.odd.pos.ne']
  exists_inverse f fixed one := by
    have := h.fin
    obtain ⟨s, hs, t, ht, k⟩ := exists_inverse _ (place_two ι)
      (value_mem u (mem_regularFunctions_of_fixed h ν fixed)) one
    exact ⟨⟨s, integersAway_one_le _ hs⟩, ⟨t, integersAway_one_le _ ht⟩, k⟩
  unramified ρ inert const := by
    have := h.fin
    have fix c (hc : c ∈ K₀) : ρ c = c := by
      obtain ⟨k, ne, int⟩ := (isAlgebraic_of_mem hc).exists_integral_multiple
      have e : ρ (k • c) = k • c := const ⟨_, integersAway_one_le _ (mem_localizedIntegers_one_iff.2 ⟨zsmul_mem hc k, int⟩)⟩
      simpa [ne] using e
    have base f hf := fix _ (value_mem u (f := f) hf)
    exact levelRing_induction (fun f => base f.1)
      (inert.apply_root _ (place_two ι) (odd_level_pow h ν) (by rw [← map_pow, (isPrimitiveRoot_levelRootOfUnity h ν).1, map_one]))
      (apply_torsionThetaValue_of_trivial_on_tateModule h ⟨z, u.mem⟩ ρ base (u.unramified ρ fix inert) ν)
      (fun _ _ e e' => by rw [map_add, map_add, e, e']) fun _ _ e e' => by rw [map_mul, map_mul, e, e']

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover
