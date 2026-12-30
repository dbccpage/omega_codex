import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.FiniteOrbit
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R]

def FiniteExtensionCompositum (k k' : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨k.1 ⊔ k'.1, by have := k.2; have := k'.2; infer_instance⟩

theorem Gk_left_of_compositum {k k' : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField (FiniteExtensionCompositum k k') σ) : IsIsometryFixingField k σ :=
  ⟨h.1, fun a ha => h.2 a (le_sup_left (a := k.1) ha)⟩

theorem Gk_right_of_compositum {k k' : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField (FiniteExtensionCompositum k k') σ) : IsIsometryFixingField k' σ :=
  ⟨h.1, fun a ha => h.2 a (le_sup_right (a := k.1) ha)⟩

theorem theta_eq_zero_of_pow_mul_ac_eq (hT : Tate) (P : HeightTwoPeriodRing k ρ f R) (K : FinitePadicSubfield l) (hK : ∀ σ, IsIsometryFixingField K σ → IsIsometryFixingField k σ) (i : ℕ) (hi : 0 < i)
    (y : R) (hy : ∀ σ, IsIsometryFixingField K σ → P.u σ ^ i * P.ac σ y = y) : P.θ y = 0 := by
  have hb : P.b ≠ 0 := P.ul.2.2.2.2.2.2.2.1
  have ht : P.θ y / P.b ^ i = 0 := by
    refine hT l (i : ℤ) _ (by exact_mod_cast hi.ne') ⟨K, fun σ hσ => ?_⟩
    have hσk := hK σ hσ
    have hσb : σ P.b ≠ 0 := (map_ne_zero σ).mpr hb
    have h2 := (P.ga σ hσk).2.1
    have hu : P.θ (P.u σ) = chi σ * P.b / σ P.b := (eq_div_iff hσb).mpr h2
    have e : P.θ (P.u σ) ^ i * σ (P.θ y) = P.θ y := by
      have := congrArg P.θ (hy σ hσ)
      rwa [map_mul, map_pow, ((P.ga σ hσk).2.2.2.2 y).1] at this
    show chi σ ^ (i : ℤ) * σ (P.θ y / P.b ^ i) = P.θ y / P.b ^ i
    rw [zpow_natCast, map_div₀, map_pow]
    conv_rhs => rw [← e, hu]
    rw [div_pow, mul_pow]
    field_simp
    try ring
  rcases div_eq_zero_iff.mp ht with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff hi.ne' |>.mp h) hb

theorem exists_eq_X_pow_mul_of_fixed_of_theta_eq_zero (hT : Tate) (P : HeightTwoPeriodRing k ρ f R) (K : FinitePadicSubfield l) (hK : ∀ σ, IsIsometryFixingField K σ → IsIsometryFixingField k σ) (y : R)
    (hfix : ∀ σ, IsIsometryFixingField K σ → P.ac σ y = y) (h0 : P.θ y = 0) :
    ∀ i : ℕ, ∃ z, y = P.X ^ i * z ∧ ∀ σ, IsIsometryFixingField K σ → P.u σ ^ i * P.ac σ z = z := by
  intro i
  induction i with
  | zero => exact ⟨y, by simp, fun σ h => by simp [hfix σ h]⟩
  | succ n ih =>
    obtain ⟨z, hz, hzf⟩ := ih
    have hθ : P.θ z = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rwa [hz, pow_zero, one_mul] at h0
      · exact theta_eq_zero_of_pow_mul_ac_eq hT P K hK n hn z hzf
    obtain ⟨z', hz'⟩ := ((P.nm.1 z).2.2.2.2.1).mp hθ
    refine ⟨z', by rw [hz, hz', pow_succ, mul_assoc], fun σ hσ => ?_⟩
    have h1 := hzf σ hσ
    rw [hz', map_mul, (P.ga σ (hK σ hσ)).1] at h1
    refine sub_eq_zero.mp ((P.nm.1 (P.u σ ^ (n + 1) * P.ac σ z' - z')).2.2.2.1 ?_)
    linear_combination h1

theorem eq_zero_of_fixed_of_theta_eq_zero (hT : Tate) (P : HeightTwoPeriodRing k ρ f R) (K : FinitePadicSubfield l) (hK : ∀ σ, IsIsometryFixingField K σ → IsIsometryFixingField k σ) (y : R)
    (hy : y ∈ P.Φ.range) (hfix : ∀ σ, IsIsometryFixingField K σ → P.ac σ y = y) (h0 : P.θ y = 0) : y = 0 := by
  obtain ⟨z, rfl⟩ := hy
  refine (P.nm.1 z).2.2.2.2.2 fun i => ?_
  obtain ⟨c, hc, -⟩ := exists_eq_X_pow_mul_of_fixed_of_theta_eq_zero hT P K hK _ hfix h0 i
  exact ⟨c, hc⟩

theorem Kz_of_Ax_Tate (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) (hT : Tate) : PeriodRangeStatement := by
  intro l f _ k ρ R _ P w hw hev hlim
  obtain ⟨k', hk'⟩ := hev
  set K := FiniteExtensionCompositum k k'
  have hK : ∀ σ, IsIsometryFixingField K σ → IsIsometryFixingField k σ := fun σ h => Gk_left_of_compositum h
  have hfix : ∀ σ, IsIsometryFixingField K σ → P.ac σ w = w := fun σ h => hk' σ (Gk_right_of_compositum h)
  have hθK : P.θ w ∈ K.1 := PadicSections.G.FixedCoefficientsMem.mem_of_fixed hAx K _ fun σ h => by
    rw [← ((P.ga σ (hK σ h)).2.2.2.2 w).1, hfix σ h]
  have : FiniteDimensional ℚ_[l] K.1 := K.2
  have hint : IsIntegral ℚ_[l] (P.θ w) :=
    IntermediateField.isIntegral_iff.mp (Algebra.IsIntegral.isIntegral (⟨P.θ w, hθK⟩ : K.1))
  set p := minpoly ℚ_[l] (P.θ w)
  set g : ℚ_[l] →+* R := P.al.comp (algebraMap ℚ_[l] k.1)
  have hgΦ : P.Φ.comp g = g := RingHom.ext fun c => (P.cs _).2.1
  have hgθ : P.θ.comp g = algebraMap ℚ_[l] ℂ_[l] := RingHom.ext fun c => (P.cs _).1
  have hgac : ∀ σ, IsIsometryFixingField K σ → (P.ac σ).comp g = g := fun σ h => RingHom.ext fun c => (P.ga σ (hK σ h)).2.2.1 _
  have hv0 : p.eval₂ g w = 0 := by
    apply eq_zero_of_fixed_of_theta_eq_zero hT P K hK
    · obtain ⟨z, rfl⟩ := hw
      exact ⟨p.eval₂ g z, by rw [Polynomial.hom_eval₂, hgΦ]⟩
    · intro σ h
      rw [Polynomial.hom_eval₂, hgac σ h, hfix σ h]
    · rw [Polynomial.hom_eval₂, hgθ, ← Polynomial.aeval_def]
      exact minpoly.aeval ℚ_[l] _
  have hn : ∀ n, p.eval₂ g (P.Φ^[n] w) = 0 := by
    intro n
    induction n with
    | zero => simpa using hv0
    | succ n ih =>
      have := Polynomial.hom_eval₂ p g P.Φ (P.Φ^[n] w)
      rw [hgΦ, ih, map_zero] at this
      rw [Function.iterate_succ_apply']
      exact this.symm
  have hlim2 : Tendsto (fun n => p.eval₂ g (P.Φ^[n] w)) atTop (nhds (p.eval₂ g 0)) :=
    ((Polynomial.continuous_eval₂ p g).tendsto 0).comp hlim
  have h00 : p.eval₂ g 0 = 0 :=
    tendsto_nhds_unique hlim2 (by simp only [hn]; exact tendsto_const_nhds)
  rw [Polynomial.eval₂_at_zero] at h00
  by_cases h1 : ‖(1 : R)‖ = 0
  · have h1' : (1 : R) = 0 := norm_eq_zero.mp h1
    calc w = w * 1 := (mul_one w).symm
      _ = 0 := by rw [h1', mul_zero]
  have hn1 := (P.cs (algebraMap ℚ_[l] k.1 (p.coeff 0))).2.2.1 1
  rw [mul_one] at hn1
  have hc : P.al (algebraMap ℚ_[l] k.1 (p.coeff 0)) = 0 := h00
  rw [hc, norm_zero] at hn1
  have hz : ((algebraMap ℚ_[l] k.1 (p.coeff 0) : k.1) : ℂ_[l]) = 0 :=
    norm_eq_zero.mp ((mul_eq_zero.mp hn1.symm).resolve_right h1)
  have hz' : algebraMap ℚ_[l] ℂ_[l] (p.coeff 0) = 0 := hz
  have hc0 : p.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℚ_[l] ℂ_[l]).injective).mp hz'
  have hθ0 : P.θ w = 0 := (minpoly.coeff_zero_eq_zero hint).mp hc0
  exact eq_zero_of_fixed_of_theta_eq_zero hT P K hK w hw hfix hθ0

end PadicSections.G.LocalCurveModels
