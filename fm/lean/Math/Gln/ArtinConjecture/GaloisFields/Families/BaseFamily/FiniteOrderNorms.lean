import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
set_option autoImplicit false
noncomputable section
open Filter Topology ArtinSoluble ArtinSoluble.Iwasawa
namespace ArtinGaloisProofs.SliceBaseFamily

section
variable {R L : Type} [CommRing R] [NormedField L] [IsUltrametricDist L]

def small (f : R →+* L) (h : ∀ u, ‖f u‖ ≤ 1) : Ideal R where
  carrier := {u | ‖f u‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖f (a + b)‖ < 1
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' r a ha := by
    show ‖f (r * a)‖ < 1
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h r)).trans_lt ha

variable {S : Type} [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

theorem le_one_of_integral (x : S →+* L) (h : ∀ u : R, ‖x (algebraMap R S u)‖ ≤ 1) (y : S) : ‖x y‖ ≤ 1 := by
  obtain ⟨P, hm, hP⟩ := Algebra.IsIntegral.isIntegral (R := R) y
  by_contra! hy
  have h0 : (Polynomial.map ((x.comp (algebraMap R S))) P).eval (x y) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hP, map_zero]
  set Q := Polynomial.map (x.comp (algebraMap R S)) P
  have hQ : Q.Monic := hm.map _
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hQ.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg] at h0
  have hlt : ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * x y ^ i‖ < ‖x y‖ ^ Q.natDegree := by
    obtain ⟨C, hC, hC'⟩ : ∃ C, C < ‖x y‖ ^ Q.natDegree ∧ ∀ i ∈ Finset.range Q.natDegree, ‖Q.coeff i * x y ^ i‖ ≤ C ∧ 0 ≤ C := by
      refine ⟨‖x y‖ ^ Q.natDegree / ‖x y‖, div_lt_self (pow_pos (zero_lt_one.trans hy) _) hy, fun i hi => ⟨?_, by positivity⟩⟩
      rw [norm_mul, norm_pow, le_div_iff₀ (zero_lt_one.trans hy)]
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) ?_) (norm_nonneg _)).trans ?_
      · rw [Polynomial.coeff_map]; exact h _
      · rw [← pow_succ]; exact pow_le_pow_right₀ hy.le (Finset.mem_range.1 hi)
    rcases Finset.eq_empty_or_nonempty (Finset.range Q.natDegree) with he | ⟨i₀, hi₀⟩
    · rw [he, Finset.sum_empty, norm_zero]; exact pow_pos (zero_lt_one.trans hy) _
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (hC' i₀ hi₀).2 fun i hi => (hC' i hi).1).trans_lt hC
  rw [h0, norm_neg, norm_pow] at hlt
  exact lt_irrefl _ hlt

theorem lt_one_of_local [IsLocalRing R] [IsLocalRing S] (x : S →+* L) (h : ∀ u : R, ‖x (algebraMap R S u)‖ ≤ 1)
    (h' : ∀ u : R, ¬IsUnit u → ‖x (algebraMap R S u)‖ < 1) {y : S} (hy : ¬IsUnit y) : ‖x y‖ < 1 := by
  let J := small x (le_one_of_integral x h)
  have hp : J.IsPrime := ⟨fun e => by
      have : (1 : S) ∈ J := e ▸ Submodule.mem_top
      exact absurd (show ‖x 1‖ < 1 from this) (by simp), fun {a b} hab => by
      by_contra! hc
      have ha : ¬ ‖x a‖ < 1 := hc.1
      have hb : ¬ ‖x b‖ < 1 := hc.2
      have : ‖x (a * b)‖ < 1 := hab
      rw [map_mul, norm_mul] at this
      nlinarith [not_lt.1 ha, not_lt.1 hb]⟩
  have hc : J.comap (algebraMap R S) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal fun e => ?_) fun u hu => h' u hu
    exact hp.ne_top (Ideal.comap_eq_top_iff.1 e)
  have : (J.comap (algebraMap R S)).IsMaximal := hc ▸ inferInstance
  have hJ : J.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap J this
  have : y ∈ J := by rw [IsLocalRing.eq_maximalIdeal hJ]; exact hy
  exact this

end

section
variable {p : ℕ} [Fact p.Prime] {A G L : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]
  [NormedField L] [IsUltrametricDist L] [PComplete p A] {d : ℕ} (e : G ≃ₜ* Multiplicative (Fin d → ℤ_[p]))
  (f : Iwasawa A G →+* L) (hA : ∀ a, ‖f (algebraMap A _ a)‖ ≤ 1) (hf : ∀ g, IsOfFinOrder (f (of A g)))
include e hA hf

theorem exists_open : ∃ U : OpenSubgroup G, ∀ g ∈ U, f (of A g) = 1 := by
  obtain ⟨M, hM, h⟩ := ArtinGaloisProofs.F8_zero.exists_pow_eq_one e f hf
  let χ : G →* Lˣ := (f.toMonoidHom.comp (of A)).toHomUnits
  have hχ : χ ^ M = 1 := MonoidHom.ext fun g => Units.ext (by simp [χ, h g])
  refine ⟨ArtinGaloisProofs.F8_zero.kerOpenSubgroup χ (ArtinGaloisProofs.F8_zero.isOpen_ker_of_pow e hM χ hχ), fun g hg => ?_⟩
  have : χ g = 1 := hg
  simpa [χ] using congrArg Units.val this

theorem le_one (u : Iwasawa A G) : ‖f u‖ ≤ 1 := by
  have := ArtinGaloisProofs.F8_zero.zpFinite e
  obtain ⟨U, hU⟩ := exists_open e f hA hf
  have hk : RingHom.ker (proj (A := A) U) ≤ RingHom.ker f := by
    rw [ker_proj, augIdeal, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    simp [RingHom.mem_ker, hU g hg]
  have hrep : ∀ y : Level A U, ∃ z, proj U z = y ∧ ‖f z‖ ≤ 1 := by
    intro y
    induction y using Level.induction with
    | single g a =>
      refine ⟨algebraMap A _ a * of A g, by simp, ?_⟩
      rw [map_mul, norm_mul]
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (hf g)
      have h2 : ‖f (of A g)‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 (by rw [← norm_pow, h1, norm_one])
      rw [h2, mul_one]; exact hA a
    | add x y hx hy =>
      obtain ⟨z, hz, hz'⟩ := hx
      obtain ⟨w, hw, hw'⟩ := hy
      exact ⟨z + w, by simp [hz, hw], by
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz' hw')⟩
  obtain ⟨z, hz, hz'⟩ := hrep (proj U u)
  have := hk (show u - z ∈ RingHom.ker (proj (A := A) U) by simp [RingHom.mem_ker, hz])
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  rwa [this]

theorem lt_one (hp : ‖(p : L)‖ < 1) (hA' : ∀ a, ¬IsUnit a → ‖f (algebraMap A _ a)‖ < 1)
    {u : Iwasawa A G} (hu : ¬IsUnit u) : ‖f u‖ < 1 := by
  have := ArtinGaloisProofs.F8_zero.zpFinite e
  let J := small f (le_one e f hA hf)
  obtain ⟨U, hU⟩ := exists_open e f hA hf
  have hγ : ∀ i, of A (e.symm (.ofAdd (Pi.single i 1))) - 1 ∈ J := fun i => by
    set γ := e.symm (.ofAdd (Pi.single i (1 : ℤ_[p])))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, γ ^ p ^ k ∈ U := by
      have h1 : Tendsto (fun k : ℕ => γ ^ p ^ k) atTop (𝓝 1) := by
        have h2 : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt))
        have h3 := ((continuous_single (A := fun _ : Fin d => ℤ_[p]) i).tendsto 0).comp h2
        have h4 := (e.symm.continuous.comp continuous_ofAdd).tendsto (0 : Fin d → ℤ_[p])
        rw [Pi.single_zero] at h3
        have h5 := h4.comp h3
        simp only [Function.comp_def, ofAdd_zero] at h5
        rw [show e.symm.toHomeomorph (1 : Multiplicative (Fin d → ℤ_[p])) = (1 : G) from map_one e.symm] at h5
        refine h5.congr fun k => ?_
        rw [show γ = e.symm (.ofAdd (Pi.single i (1 : ℤ_[p]))) from rfl, ← map_pow, ← ofAdd_nsmul]
        show e.symm _ = _
        refine congrArg (fun z => e.symm (Multiplicative.ofAdd z)) ?_
        ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
      exact (h1.eventually_mem (U.isOpen.mem_nhds (one_mem U))).exists
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (of A γ - 1) 1 k
    rw [sub_add_cancel, ← map_pow, one_pow] at hr
    have h2 := congrArg f hr
    rw [hU _ hk] at h2
    simp only [map_add, map_mul, map_pow, map_natCast, map_one] at h2
    have h3 : f (of A γ - 1) ^ p ^ k = -((p : L) * f (of A γ - 1) * f r) := by linear_combination -h2
    by_contra hc
    have hc : 1 ≤ ‖f (of A γ - 1)‖ := not_lt.1 hc
    have h4 := congrArg norm h3
    rw [norm_pow, norm_neg, norm_mul, norm_mul] at h4
    have h5 : ‖(p : L)‖ * ‖f (of A γ - 1)‖ * ‖f r‖ ≤ ‖(p : L)‖ * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_one e f hA hf _) (norm_nonneg _)) (le_one e f hA hf r)
        (norm_nonneg _) (by positivity)
    linarith [one_le_pow₀ hc (n := p ^ k)]
  have ha : ¬IsUnit (aug A G u) := fun ha => hu (by
    rw [← MulEquiv.isUnit_map (coords A e).toMulEquiv]
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (by rwa [show (coords A e).toMulEquiv u = coords A e u from rfl, constantCoeff_coords]))
  have h1 : algebraMap A _ (aug A G u) ∈ J := hA' _ ha
  have h2 : u - algebraMap A _ (aug A G u) ∈ J := by
    refine (Ideal.span_le.2 ?_) (ArtinGaloisProofs.F8_zero.sub_algebraMap_aug_mem e u)
    rintro _ ⟨i, rfl⟩; exact hγ i
  have := J.add_mem h2 h1
  rw [sub_add_cancel] at this
  exact this

end
end ArtinGaloisProofs.SliceBaseFamily
