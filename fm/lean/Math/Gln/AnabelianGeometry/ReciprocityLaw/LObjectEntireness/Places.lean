import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Constants
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.PartialLemmas

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter Topology Polynomial LFunctions LFunctions.Partial

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {v : Place K}

theorem Above.under_eq (w : Above L v) : w.1.under (𝓞 K) = v :=
  IsDedekindDomain.HeightOneSpectrum.ext w.2.over.symm

theorem Above.inertiaDeg_pos (w : Above L v) : 0 < w.1.asIdeal.inertiaDeg (𝓞 K) :=
  Ideal.inertiaDeg_pos ..

theorem Above.absNorm_pow (w : Above L v) :
    v.asIdeal.absNorm ^ w.1.asIdeal.inertiaDeg (𝓞 K) = w.1.asIdeal.absNorm :=
  have := w.2
  Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal

theorem Above.cpow_pow (w : Above L v) (s : ℂ) :
    ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ w.1.asIdeal.inertiaDeg (𝓞 K) =
      (w.1.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [← w.absNorm_pow, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

variable (L) in
theorem exists_finset_above (S : Finset (Place K)) :
    ∃ S' : Finset (Place L), ∀ w, w ∈ S' ↔ w.under (𝓞 K) ∈ S := by
  simpa using (eventually_cofinite.1
    ((Constants.tendsto_under K L).eventually S.eventually_cofinite_notMem)).exists_finset

variable (L v) in
theorem finite_above : Finite (Above L v) := by
  obtain ⟨S, hS⟩ := exists_finset_above L {v}
  exact S.finite_toSet.subset fun w hw => (hS w).2 (Finset.mem_singleton.2 (Above.under_eq ⟨w, hw⟩))

variable (K) in
theorem eventually_above {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above L v, P w.1 := by
  filter_upwards [((eventually_cofinite.1 h).image (·.under (𝓞 K))).eventually_cofinite_notMem]
    with v hv w using by_contra fun hw => hv ⟨w.1, hw, w.under_eq⟩

theorem hasProd_above {S : Finset (Place K)} {S' : Finset (Place L)}
    (hS : ∀ w, w ∈ S' ↔ w.under (𝓞 K) ∈ S) (F : Place L → ℂ) {z : ℂ}
    (h : HasProd (fun w : {w // w ∉ S'} => F w.1) z) :
    HasProd (fun v : {v // v ∉ S} => ∏ᶠ w : Above L v.1, F w.1) z := by
  let e : (Σ v : {v // v ∉ S}, Above L v.1) ≃ {w // w ∉ S'} :=
    { toFun x := ⟨x.2.1, by rw [hS, x.2.under_eq]; exact x.1.2⟩
      invFun w := ⟨⟨w.1.under (𝓞 K), mt (hS _).2 w.2⟩, w.1, ⟨rfl⟩⟩
      left_inv x := Sigma.subtype_ext (Subtype.ext x.2.under_eq) rfl }
  refine (e.hasProd_iff.2 h).sigma fun v => ?_
  let _ := @Fintype.ofFinite _ (finite_above L v.1)
  rw [finprod_eq_prod_of_fintype]
  exact hasProd_fintype _

variable {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)

theorem eulerFactor_induced (Q : Above L v → ℚ_[p][X]) (s : ℂ) :
    eulerFactor ι v (induced Q) s = ∏ᶠ w : Above L v, eulerFactor ι w.1 (Q w) s := by
  let _ := @Fintype.ofFinite _ (finite_above L v)
  simp only [eulerFactor, induced, finprod_eq_prod_of_fintype, eval₂_finsetProd, eval₂_comp,
    eval₂_X_pow, Above.cpow_pow, Finset.prod_inv_distrib]

variable (v) in
theorem isInverseFactor_eulerFactor {P : ℚ_[p][X]} (hP : P.coeff 0 = 1) :
    IsInverseFactor fun s => (eulerFactor ι v P s)⁻¹ := by
  have hq := NumberField.HeightOneSpectrum.one_lt_absNorm v
  simp only [eulerFactor, inv_inv, ← eval_map]
  have h : Tendsto (fun s : ℂ => (v.asIdeal.absNorm : ℂ) ^ (-s)) (comap Complex.re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hq), Complex.neg_re]
    exact (tendsto_rpow_atBot_of_base_gt_one _ (Nat.one_lt_cast.2 hq)).comp
      (tendsto_neg_atTop_atBot.comp tendsto_comap)
  let Q := P.map (ι.toRingHom.comp (algebraMap ℚ_[p] _))
  exact ⟨Q.differentiable.comp (differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 hq.ne_bot))),
    ((Q.continuous.tendsto 0).comp h).eventually_ne (by simp [Q, ← coeff_zero_eq_eval_zero, hP])⟩

theorem exists_hasProd_of_subset {S T : Finset (Place K)} (hST : S ⊆ T) {P : Place K → ℚ_[p][X]}
    (hP : ∀ v ∉ S, (P v).coeff 0 = 1) {c : ℝ} {f : ℂ → ℂ}
    (hf : ∀ s : ℂ, c < s.re → HasProd (fun v : {v // v ∉ S} => eulerFactor ι v.1 (P v.1) s) (f s)) :
    ∃ (c' : ℝ) (E : ℂ → ℂ), Differentiable ℂ E ∧ ∀ s : ℂ, c' < s.re →
      HasProd (fun v : {v // v ∉ T} => eulerFactor ι v.1 (P v.1) s) (f s * E s) := by
  let F (U : Finset (Place K)) (s : ℂ) := {v | v ∉ U}.mulIndicator fun v => eulerFactor ι v (P v) s
  obtain ⟨hE, hne⟩ := IsInverseFactor.prod (F := fun v s => (F S s v)⁻¹) T fun v => by
    by_cases hv : v ∈ S
    · simpa [F, hv] using IsInverseFactor.one
    · simpa [F, hv] using isInverseFactor_eulerFactor v ι (hP v hv)
  obtain ⟨c', hc'⟩ := eventually_atTop.1 (eventually_comap.1 hne)
  refine ⟨max c c', _, hE, fun s hs => ?_⟩
  rw [max_lt_iff] at hs
  have h : HasProd (F S s) (f s) := hasProd_subtype_iff_mulIndicator.1 (hf s hs.1)
  replace h := h.congr_cofinite₀ (g := F T s) (s := T)
    (fun v hv => mt inv_eq_zero.2 (Finset.prod_ne_zero_iff.1 (hc' _ hs.2.le s rfl) v hv))
    fun v hv => by simp [F, hv, Finset.notMem_mono hST hv]
  rw [Finset.prod_eq_one (f := F T s) fun v hv => by simp [F, hv], one_div,
    ← Finset.prod_inv_distrib] at h
  exact hasProd_subtype_iff_mulIndicator.2 h

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
