import Gln.ForMathlib.GroupTheory.FiniteAbelian.Characters
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Density.SplitPrimes
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.RayLSeries.LimitAtOne

noncomputable section
namespace ClassFieldTheory
open NumberField Filter Topology AlgebraicNumberTheory GroupIndex
open scoped Classical IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

section
variable {G : Type} [CommGroup G] [Finite G]

def InClass (m : Ideal (𝓞 K)) (φ : NonzeroPrime K → G) (g : G) (v : NonzeroPrime K) : Prop := ¬ v.asIdeal ∣ m ∧ φ v = g

variable (m : Ideal (𝓞 K)) (φ : NonzeroPrime K → G)

theorem card_mul_primeSum_inClass (g : G) (s : ℝ) (hs : 1 < s) :
    (Nat.card G : ℂ) * primeSum (primeIndicator (InClass m φ g)) s = ∑ ψ : G →* ℂˣ, ((ψ g⁻¹ : ℂˣ) : ℂ) * primeSum (zeroExtension m (ψ ∘ φ)) s := by
  rw [← primeSum_sum _ _ _ (fun ψ : G →* ℂˣ => norm_zeroExtension_le m (ψ ∘ φ) fun v _ => norm_character_apply ψ (φ v)) s hs, ← primeSum_const_mul]
  congr 1
  funext v
  by_cases h : v.asIdeal ∣ m
  · simp [zeroExtension, primeIndicator_apply, InClass, h]
  · simp only [zeroExtension, if_neg h, Function.comp_apply, sum_character_inv_mul]
    by_cases hg : φ v = g <;> simp [primeIndicator_apply, InClass, h, hg]

theorem boundedNearOne_primeSum_one_sub_logPole (hm : m ≠ ⊥) : BoundedNearOne fun s => primeSum (zeroExtension m 1) s - (logPole s : ℂ) := by
  have h : HasBoundedErrorDensity (fun v : NonzeroPrime K => ¬ v.asIdeal ∣ m) 1 :=
    HasBoundedErrorDensity.congr _ _ 1 ((eventually_cofinite_not_asIdeal_dvd m hm).mono fun v hv => by simp [hv]) hasBoundedErrorDensity_true
  rw [zeroExtension_one]
  simpa [HasBoundedErrorDensity] using h

theorem re_primeSum_zeroExtension_bounds (hm : m ≠ ⊥) (hP : rayIdeals m ≤ (idealLift φ).ker) (honto : (coprimeIdeals m).map (idealLift φ) = ⊤)
    (ψ : G →* ℂˣ) (hψ : ψ ≠ 1) :
    (∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), (primeSum (zeroExtension m (ψ ∘ φ)) s).re ≤ C) ∧
    ((∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), C ≤ (primeSum (zeroExtension m (ψ ∘ φ)) s).re) → BoundedNearOne (primeSum (zeroExtension m (ψ ∘ φ)))) := by
  have hl := (comp_idealLift ψ φ).symm
  have hray : IsRayCharacter m (ψ ∘ φ) := fun d hd => by
    rw [MonoidHom.mem_ker, hl, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hP hd), map_one]
  have hne : ¬ coprimeIdeals m ≤ (idealLift (ψ ∘ φ)).ker := fun hle => hψ (by
    ext g
    obtain ⟨d, hd, rfl⟩ : g ∈ (coprimeIdeals m).map (idealLift φ) := by rw [honto]; trivial
    have h1 := hle hd
    rw [MonoidHom.mem_ker, hl, MonoidHom.comp_apply] at h1
    simp [h1])
  obtain ⟨G₁, hGc, hGe, hGb⟩ := exists_log_rayLSeries m (ψ ∘ φ) (fun v _ => norm_character_apply ψ (φ v))
  obtain ⟨l, hlim⟩ := exists_tendsto_rayLSeries m hm _ hray hne
  obtain ⟨B, hB⟩ := BoundedNearOne.exists_abs_re_le hGb
  have hexp : ∀ᶠ s in 𝓝[>] (1 : ℝ), Real.exp (G₁ s).re = ‖rayLSeries m (ψ ∘ φ) s‖ :=
    eventually_mem_nhdsWithin.mono fun s hs => by rw [← hGe s hs, Complex.norm_exp]
  constructor
  · refine ⟨Real.log (‖l‖ + 1) + B, ?_⟩
    filter_upwards [hexp, hB, hlim.norm.eventually (eventually_lt_nhds (lt_add_one ‖l‖))] with s h1 h2 h3
    have h4 : (G₁ s).re ≤ Real.log (‖l‖ + 1) := by
      rw [Real.le_log_iff_exp_le (by positivity), h1]; exact h3.le
    rw [Complex.sub_re, abs_le] at h2
    linarith
  · rintro ⟨C, hC⟩
    have hl0 : l ≠ 0 := by
      rintro rfl
      obtain ⟨s, h1, h2, h3, h4⟩ := (hexp.and (hB.and (hC.and
        ((hlim.norm.eventually (eventually_lt_nhds (by rw [norm_zero]; exact Real.exp_pos (C - B))))))))
        |>.exists
      rw [← h1, Real.exp_lt_exp] at h4
      rw [Complex.sub_re, abs_le] at h2
      linarith
    exact BoundedNearOne.congr (BoundedNearOne.sub (boundedNearOne_of_exp_tendsto G₁ _ hGc hGe l hl0 hlim) hGb) fun s _ => by ring

theorem card_mul_re_primeSum_le_logPole_add (hm : m ≠ ⊥) (hP : rayIdeals m ≤ (idealLift φ).ker) (honto : (coprimeIdeals m).map (idealLift φ) = ⊤) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), (Nat.card G : ℝ) * (primeSum (primeIndicator (InClass m φ 1)) s).re ≤ logPole s + C := by
  choose! C hC using fun (ψ : G →* ℂˣ) (h : ψ ≠ 1) => (re_primeSum_zeroExtension_bounds m φ hm hP honto ψ h).1
  obtain ⟨B, hB⟩ := BoundedNearOne.exists_abs_re_le (boundedNearOne_primeSum_one_sub_logPole m hm)
  refine ⟨B + ∑ ψ ∈ Finset.univ.erase (1 : G →* ℂˣ), C ψ, ?_⟩
  have hall := (Finset.univ.erase (1 : G →* ℂˣ)).eventually_all.mpr
    fun ψ hψ => hC ψ (Finset.ne_of_mem_erase hψ)
  filter_upwards [self_mem_nhdsWithin, hB, hall] with s hs h1 h2
  have h := congrArg Complex.re (card_mul_primeSum_inClass m φ 1 s hs)
  simp only [inv_one, map_one, Units.val_one, one_mul, Complex.re_sum] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G →* ℂˣ)), show ⇑(1 : G →* ℂˣ) ∘ φ = 1 from rfl] at h
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h1
  have := Finset.sum_le_sum h2
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  linarith

theorem hasBoundedErrorDensity_inClass (hm : m ≠ ⊥) (hP : rayIdeals m ≤ (idealLift φ).ker) (honto : (coprimeIdeals m).map (idealLift φ) = ⊤)
    (h1 : HasBoundedErrorDensity (InClass m φ 1) (1 / Nat.card G)) (g : G) : HasBoundedErrorDensity (InClass m φ g) (1 / Nat.card G) := by
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsum : BoundedNearOne fun s => ∑ ψ ∈ Finset.univ.erase (1 : G →* ℂˣ), primeSum (zeroExtension m (ψ ∘ φ)) s := by
    refine BoundedNearOne.congr (BoundedNearOne.sub (BoundedNearOne.const_mul (Nat.card G : ℂ) h1) (boundedNearOne_primeSum_one_sub_logPole m hm)) fun s hs => ?_
    have h := card_mul_primeSum_inClass m φ 1 s hs
    simp only [inv_one, map_one, Units.val_one, one_mul] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G →* ℂˣ)), show ⇑(1 : G →* ℂˣ) ∘ φ = 1 from rfl] at h
    push_cast
    field_simp
    linear_combination h
  choose! C hC using fun (ψ : G →* ℂˣ) (h : ψ ≠ 1) => (re_primeSum_zeroExtension_bounds m φ hm hP honto ψ h).1
  obtain ⟨B, hB⟩ := BoundedNearOne.exists_abs_re_le hsum
  have hbd : ∀ ψ : G →* ℂˣ, ψ ≠ 1 → BoundedNearOne (primeSum (zeroExtension m (ψ ∘ φ))) := fun ψ hψ => by
    refine (re_primeSum_zeroExtension_bounds m φ hm hP honto ψ hψ).2
      ⟨-B - ∑ x ∈ (Finset.univ.erase (1 : G →* ℂˣ)).erase ψ, C x, ?_⟩
    have hall := ((Finset.univ.erase (1 : G →* ℂˣ)).erase ψ).eventually_all.mpr
      fun x hx => hC x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
    filter_upwards [hB, hall] with s h1 h2
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ ψ⟩), abs_le] at h1
    have := Finset.sum_le_sum h2
    linarith
  refine BoundedNearOne.congr (BoundedNearOne.const_mul (Nat.card G : ℂ)⁻¹ (BoundedNearOne.add (boundedNearOne_primeSum_one_sub_logPole m hm) (boundedNearOne_sum
    (Finset.univ.erase (1 : G →* ℂˣ)) (fun ψ s => ((ψ g⁻¹ : ℂˣ) : ℂ) * primeSum (zeroExtension m (ψ ∘ φ)) s)
    fun ψ hψ => BoundedNearOne.const_mul _ (hbd ψ (Finset.ne_of_mem_erase hψ))))) fun s hs => ?_
  have h := card_mul_primeSum_inClass m φ g s hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G →* ℂˣ)), MonoidHom.one_apply, Units.val_one, one_mul,
    show ⇑(1 : G →* ℂˣ) ∘ φ = 1 from rfl] at h
  push_cast
  field_simp
  linear_combination -h

end

theorem hasBoundedErrorDensity_of_rayIdeals_le_ker [IsAbelianGalois K L] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hr : UnramifiedOutside L m) (h : rayIdeals m ≤ (artinMap L).ker)
    (σ : Gal(L/K)) : HasBoundedErrorDensity (fun v : NonzeroPrime K => Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v σ) (1 / Module.finrank K L) := by
  have hn : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hev : ∀ g : Gal(L/K), ∀ᶠ v : NonzeroPrime K in cofinite, (Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v g) ↔ InClass m (frobeniusElement L) g v :=
    fun g => (eventually_cofinite_not_asIdeal_dvd m hm).mono fun v hv => by
      simp [InClass, hv, hr v hv, isFrobeniusAbove_iff_frobeniusElement_eq v (hr v hv)]
  have h1 : HasBoundedErrorDensity (InClass m (frobeniusElement L (K := K)) 1) (1 / Nat.card Gal(L/K)) := by
    rw [hn]; exact HasBoundedErrorDensity.congr _ _ _ (hev 1) hasBoundedErrorDensity_split
  have h2 := hasBoundedErrorDensity_inClass m (frobeniusElement L (K := K)) hm h (map_artinMap_coprimeIdeals m hm) h1 σ
  rw [hn] at h2
  exact HasBoundedErrorDensity.congr _ _ _ ((hev σ).mono fun v hv => hv.symm) h2

end ClassFieldTheory
