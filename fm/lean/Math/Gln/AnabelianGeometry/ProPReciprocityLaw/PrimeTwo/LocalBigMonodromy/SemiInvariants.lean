import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform.MomentFunctionals

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torus
open Filter Topology PowerSeries Laplace Descent Submodule Function

section vectors
variable {E ι G : Type} [Field E] (F : Subfield E) (W : Submodule E (ι → E))

def IsDefinedOver : Prop := ∀ π : E →ₗ[F] F, ∀ v ∈ W, (fun i => (π (v i) : E)) ∈ W

variable {F W}

theorem coe_apply_mul (π : E →ₗ[F] F) (x : E) {y : E} (hy : y ∈ F) : (π (x * y) : E) = π x * y := by
  rw [mul_comm, mul_comm _ y]
  exact congrArg Subtype.val (π.map_smul ⟨y, hy⟩ x)

theorem isDefinedOver_span {v : G → ι → E} (h : ∀ g i, v g i ∈ F) : IsDefinedOver F (span E (.range v)) := by
  intro π u hu
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hu
  convert sum_mem fun g (_ : g ∈ c.support) => (span E (.range v)).smul_mem (π (c g) : E) (subset_span ⟨g, rfl⟩)
  simp [Finsupp.sum, coe_apply_mul π _ (h _ _)]

theorem le_span_minimal [Finite ι] :
    W ≤ span E {v ∈ W | ∃ i, v i = 1 ∧ ∀ u ∈ W, (∀ j, v j = 0 → u j = 0) → u = u i • v} := by
  intro v
  induction v using (InvImage.wf (support (ι := ι) (M := E)) wellFounded_lt).induction with | _ v ih
  intro hv
  have smaller {u i} (hu : u ∈ W) (le : ∀ j, v j = 0 → u j = 0) (hi : v i ≠ 0) (zero : u i = 0) :=
    ih u ⟨fun j => mt (le j), fun h => h hi zero⟩ hu
  obtain rfl | ne := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨i, hi : v i ≠ 0⟩ := ne_iff.1 ne
  by_cases! min : ∀ u ∈ W, (∀ j, v j = 0 → u j = 0) → u i = 0 → u = 0
  · refine (smul_mem_iff _ (inv_ne_zero hi)).1 (subset_span ⟨W.smul_mem _ hv, i, by simp [hi], fun u hu le => ?_⟩)
    exact sub_eq_zero.1 (min _ (sub_mem hu (W.smul_mem _ (W.smul_mem _ hv))) (fun j h => by simp [h, le j]) (by simp [hi]))
  obtain ⟨u, hu, le, zero, ne⟩ := min
  obtain ⟨j, hj : u j ≠ 0⟩ := ne_iff.1 ne
  refine (sub_mem_iff_left _ (smul_mem _ (v j / u j) (smaller hu le hi zero))).1 ?_
  exact smaller (sub_mem hv (W.smul_mem _ hu)) (fun k h => by simp [h, le k]) (mt (le j) hj) (by simp [hj])

theorem IsDefinedOver.le_span [Finite ι] (h : IsDefinedOver F W) {l : Filter G} {σ : G → E →+* E} {w : ι → G → E}
    {A : Type} {d : ι → A} (stable : ∀ v ∈ W, ∀ᶠ g in l, (fun i => w i g * σ g (v i)) ∈ W)
    (separate : ∀ i j, ∀ f ∈ F, f ≠ 0 → (∀ᶠ g in l, w j g * σ g f = w i g * f) → d j = d i) :
    W ≤ span E {v ∈ W | ∃ i, ∀ j, v j ≠ 0 → d j = d i} := by
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero' E)
  refine le_span_minimal.trans (span_mono fun v ⟨hv, i, one, min⟩ => ⟨hv, i, fun j hj => separate i j _ ?_ hj ?_⟩)
  · have : π (v j) = v j := by simpa [one, hπ] using congrFun (min _ (h π v hv) (by simp +contextual)) j
    exact this ▸ (π _).2
  · filter_upwards [stable v hv] with g hg
    simpa [one] using congrFun (min _ hg (by simp +contextual)) j

end vectors

section series
variable {p : ℕ} [Fact p.Prime] {D : GaussPointField p}

theorem coeff_series (g : D.G) (n : ℕ) (f : D.K⟦X⟧) :
    coeff n (D.series g f) = algebraMap _ D.K (cyclotomicValue (D.res g)) ^ n * g • coeff n f := by
  simp [GaussPointField.series]

theorem series_series_inv (g : D.G) (f : D.K⟦X⟧) : D.series g (D.series g⁻¹ f) = f := by
  ext n
  simp only [coeff_series, smul_mul', smul_pow', D.smul_algebraMap, cyclotomicValue, AnabelianReciprocityLaw.DeRham.act_algebraMap, ← mul_assoc,
    ← mul_pow, ← map_mul, ← AnabelianReciprocityLaw.DeRham.cyclotomic_mul]
  simp

theorem series_injective (g : D.G) : Injective (D.series g) :=
  LeftInverse.injective (g := D.series g⁻¹) fun f => by simpa using series_series_inv g⁻¹ f

theorem series_X (g : D.G) : D.series g X = C (algebraMap _ D.K (cyclotomicValue (D.res g))) * X := by
  simp [GaussPointField.series]

theorem cyclotomicValue_ne_zero (σ : AnabelianReciprocityLaw.DeRham.LocalGroup p) : cyclotomicValue σ ≠ 0 :=
  (map_ne_zero _).2 (AnabelianReciprocityLaw.DeRham.cyclotomic_ne_zero _)

theorem derivative_series (g : D.G) (f : D.K⟦X⟧) :
    derivative (D.series g f) = C (algebraMap _ D.K (cyclotomicValue (D.res g))) * D.series g (derivative f) := by
  ext n
  have : g • (n : D.K) = n := map_natCast (MulSemiringAction.toRingHom _ D.K g) n
  simp only [coeff_derivative, coeff_series, coeff_C_mul, smul_mul', smul_add, smul_one, this]
  ring

theorem derivative_exp (a : D.K) : derivative (expSeries a) = C a * expSeries a := by
  ext n
  have := congrArg (coeff n) (PowerSeries.derivative_exp D.K)
  simp only [coeff_derivative, expSeries, coeff_rescale, coeff_C_mul] at this ⊢
  linear_combination a ^ (n + 1) * this

theorem exists_eq_exp {v : D.K⟦X⟧} (hv : IsUnit v) {c : D.G → D.K}
    (h : ∀ᶠ g in 𝓝 1, ∃ u, expSeries (c g) * D.series g v = C u * v) :
    ∃ a b, v = C a * expSeries b ∧ ∀ᶠ g in D.geometric, c g + g • b = b := by
  obtain ⟨f, hf⟩ := hv.dvd (a := derivative v)
  have log : ∀ᶠ g in 𝓝 1, C (c g) + C (algebraMap _ D.K (cyclotomicValue (D.res g))) * D.series g f = f := by
    filter_upwards [h] with g ⟨u, h⟩
    have := congrArg derivative h
    simp only [Derivation.leibniz, derivative_series, derivative_exp, hf, derivative_C, map_mul, smul_eq_mul] at this
    exact mul_left_cancel₀ (mul_ne_zero (expSeries_ne_zero_series (c g)) (hv.map (D.series g)).ne_zero) (by linear_combination this - f * h)
  obtain ⟨b, rfl⟩ : ∃ b, f = C b := by
    refine ⟨coeff 0 f, ext fun | 0 => by simp | n + 1 => ?_⟩
    rw [coeff_succ_C]
    refine D.twist (n + 2) _ (by omega) (log.mono fun g h => ?_)
    have := congrArg (coeff (n + 1)) h
    rw [map_add, coeff_succ_C, coeff_C_mul, coeff_series] at this
    rw [Algebra.smul_def, map_pow]
    linear_combination this
  refine ⟨coeff 0 v, b, ext fun n => ?_, eventually_inf_principal.2 (log.mono fun g h (one : D.res g = 1) => ?_)⟩
  · induction n with
    | zero => simp [expSeries, -coeff_zero_eq_constantCoeff]
    | succ n ih =>
      have e := congrArg (coeff n) (derivative_exp b)
      replace hf := congrArg (coeff n) hf
      simp only [coeff_derivative, coeff_C_mul, coeff_mul_C] at e hf ih ⊢
      exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) (by linear_combination hf + b * ih - coeff 0 v * e)
  · simpa [coeff_series, one, cyclotomicValue, -coeff_zero_eq_constantCoeff] using congrArg (coeff 0) h

theorem exists_mul_eq_exp_mul {f f' : D.K⟦X⟧} (hf : f ≠ 0) (hf' : f' ≠ 0) {c : D.G → D.K}
    (h : ∀ᶠ g in 𝓝 1, ∃ u, expSeries (c g) * D.series g f * f' = C u * f * D.series g f') :
    ∃ (m n : ℕ) (a b : D.K), X ^ n * f = expSeries b * (C a * X ^ m * f') ∧ ∀ᶠ g in D.geometric, c g + g • b = b := by
  obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf X_irreducible
  obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf' X_irreducible
  obtain ⟨v, rfl⟩ := mul_right_surjective w v
  obtain ⟨a, b, eq, hb⟩ := exists_eq_exp v.isUnit (c := c) <| h.mono fun g ⟨u, h⟩ => by
    simp only [Units.val_mul, map_mul, map_pow, series_X] at h
    have ne := (map_ne_zero (algebraMap _ D.K)).2 (cyclotomicValue_ne_zero (D.res g))
    generalize algebraMap _ D.K (cyclotomicValue (D.res g)) = x at h ne
    obtain ⟨u, rfl⟩ := (ne.isUnit.pow m).dvd (a := u)
    refine ⟨u * x ^ n, mul_left_cancel₀ (a := C x ^ m * w.val * D.series g w * X ^ (m + n)) ?_ ?_⟩
    · simp [ne, (w.isUnit.map (D.series g)).ne_zero, X_ne_zero]
    · simp only [map_mul, map_pow] at h ⊢
      linear_combination h
  exact ⟨m, n, a, b, by rw [Units.val_mul, eq]; ring, hb⟩

end series
end MainClauses.AnabelianReciprocity.ProP.Two.Torus
