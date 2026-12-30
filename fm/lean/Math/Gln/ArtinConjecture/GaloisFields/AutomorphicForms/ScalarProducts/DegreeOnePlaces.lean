import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s1
open LocalCorrespondence (lf WD Ext)

section glob
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable (w : RamanujanSelberg.Pl K)

theorem approx (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hf : w.asIdeal.inertiaDeg (𝓞 F) = 1)
    (z : 𝓞 K) (n : ℕ) : ∃ a : 𝓞 F, z - algebraMap (𝓞 F) (𝓞 K) a ∈ w.asIdeal ^ n := by
  have := w.isMaximal
  have := (w.under (𝓞 F)).isMaximal
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have res : ∀ c : 𝓞 K, ∃ a : 𝓞 F, c - algebraMap (𝓞 F) (𝓞 K) a ∈ w.asIdeal := by
    have h1 : Module.finrank (𝓞 F ⧸ (w.under (𝓞 F)).asIdeal) (𝓞 K ⧸ w.asIdeal) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal, hf]
    intro c
    let _ : Field (𝓞 F ⧸ (w.under (𝓞 F)).asIdeal) := Ideal.Quotient.field _
    have := Subalgebra.bot_eq_top_of_finrank_eq_one h1
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 (this.symm ▸ Algebra.mem_top (x := Ideal.Quotient.mk w.asIdeal c))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨a, Ideal.Quotient.eq.1 ha.symm⟩
  obtain ⟨p, hp, hp2⟩ : ∃ p ∈ (w.under (𝓞 F)).asIdeal, algebraMap (𝓞 F) (𝓞 K) p ∉ w.asIdeal ^ 2 := by
    by_contra! h
    have h2 : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) (w.under (𝓞 F)).asIdeal ≤ w.asIdeal ^ 2 :=
      Ideal.map_le_iff_le_comap.2 h
    have hle := h2.trans (Ideal.pow_le_self two_ne_zero)
    refine (Ideal.ramificationIdx'_ne_one_iff hle).2 h2 ?_
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 F)).ne_bot, he]
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    set π := algebraMap (𝓞 F) (𝓞 K) p
    have hπ : π ∈ w.asIdeal := hp
    have hn : π ^ n ∈ w.asIdeal ^ n := Ideal.pow_mem_pow hπ n
    have hn' : π ^ n ∉ w.asIdeal ^ (n + 1) := by
      intro h
      have hP : Prime w.asIdeal := w.prime
      rw [← Ideal.dvd_span_singleton] at h hπ
      rw [← Ideal.span_singleton_pow] at h
      obtain ⟨J, hJ⟩ := hπ
      rw [hJ, mul_pow, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hP.ne_zero)] at h
      have := hP.dvd_of_dvd_pow h
      exact hp2 (by
        rw [← Ideal.dvd_span_singleton, hJ, pow_two]
        exact mul_dvd_mul_left _ this)
    obtain ⟨d, t, ht, e⟩ := Ideal.exists_mul_add_mem_pow_succ w.ne_bot _ _ hn hn' ha
    obtain ⟨b, hb⟩ := res d
    refine ⟨a + p ^ n * b, ?_⟩
    have : z - algebraMap (𝓞 F) (𝓞 K) (a + p ^ n * b) = π ^ n * (d - algebraMap (𝓞 F) (𝓞 K) b) + t := by
      rw [map_add, map_mul, map_pow, ← sub_sub, ← e]; ring
    rw [this]
    exact add_mem (by rw [pow_succ]; exact Ideal.mul_mem_mul hn hb) ht

theorem surj (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hf : w.asIdeal.inertiaDeg (𝓞 F) = 1)
    (e : Ext (lf (w.under (𝓞 F))) (lf w)) (ho : e.Over) : Function.Surjective e.f := by
  let _ : Algebra ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K) := e.f.toAlgebra
  have : ContinuousSMul ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K) :=
    ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
  have : IsScalarTower F ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun a => ((ho a).trans
      (IsScalarTower.algebraMap_apply F K (w.adicCompletion K) a).symm).symm
  have hc : IsClosed (Set.range e.f) :=
    ((Algebra.linearMap ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K)).range).closed_of_finiteDimensional
  have hz : ∀ z : 𝓞 K, algebraMap K (w.adicCompletion K) (z : K) ∈ Set.range e.f := by
    intro z
    choose a ha using approx w he hf z
    refine hc.mem_of_tendsto (f := fun n => algebraMap K (w.adicCompletion K)
      (algebraMap (𝓞 F) (𝓞 K) (a n) : 𝓞 K)) (b := atTop) ?_
      (Eventually.of_forall fun n => ⟨algebraMap F _ (a n : F), ho _⟩)
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((Ideal.absNorm w.asIdeal : ℝ))⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w)))
    rw [← norm_neg, neg_sub, ← map_sub]
    have e2 := FinitePlace.norm_embedding_int (R := 𝓞 K) K w (z - algebraMap (𝓞 F) (𝓞 K) (a n))
    rw [map_sub] at e2
    refine (le_of_eq e2).trans ?_
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone
      ((w.intValuation_le_pow_iff_mem _ n).2 (ha n))
    refine le_trans (NNReal.coe_le_coe.2 this) (le_of_eq ?_)
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp
    show (Ideal.absNorm w.asIdeal : ℝ) ^ (-(n : ℤ)) = _
    simp
  intro y
  refine (hc.closure_eq.symm ▸ ?_ : y ∈ Set.range e.f)
  refine closure_mono ?_ ((w.denseRange_algebraMap K) y)
  rintro _ ⟨k, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) k
  obtain ⟨x, hx⟩ := hz a
  obtain ⟨x', hx'⟩ := hz b
  exact ⟨x / x', by rw [map_div₀, map_div₀, hx, hx']⟩

end glob

section unit
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem norm_one_image {E E' : Type*} [NormedField E] [NormedField E'] (f : E →+* E') (hc : Continuous f) {z : E}
    (h : ‖f z‖ = 1) : ‖z‖ = 1 := by
  rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
  · have := ((hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz)).norm
    simp [h] at this
  · exact hz
  · have hi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
    have := ((hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hi)).norm
    simp [h] at this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem units_iff (w : RamanujanSelberg.Pl K) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hf : w.asIdeal.inertiaDeg (𝓞 F) = 1)
    (e : Ext (lf (w.under (𝓞 F))) (lf w)) (ho : e.Over) (z : (lf (w.under (𝓞 F))).K) :
    (‖e.f z‖ = 1 ↔ ‖z‖ = 1) ∧
      (letI := e.f.toAlgebra; Algebra.norm (lf (w.under (𝓞 F))).K (e.f z) = z) := by
  let _ : Algebra ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K) := e.f.toAlgebra
  have : ContinuousSMul ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K) :=
    ⟨(e.cont.comp continuous_fst).mul continuous_snd⟩
  let L := LinearEquiv.ofBijective (Algebra.linearMap ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K))
    ⟨e.f.injective, surj w he hf e ho⟩
  have : FiniteDimensional ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K) := L.finiteDimensional
  have hc : Continuous (RingEquiv.ofBijective e.f ⟨e.f.injective, surj w he hf e ho⟩).symm := by
    have h1 := L.symm.toLinearMap.continuous_of_finiteDimensional
    convert h1 using 1
    funext u
    obtain ⟨t, rfl⟩ := surj w he hf e ho u
    exact ((RingEquiv.ofBijective e.f _).symm_apply_apply t).trans (L.symm_apply_apply t).symm
  refine ⟨⟨fun h => norm_one_image e.f e.cont h, fun h => norm_one_image
    (RingEquiv.ofBijective e.f ⟨e.f.injective, surj w he hf e ho⟩).symm.toRingHom hc ?_⟩, ?_⟩
  · exact (congrArg norm ((RingEquiv.ofBijective e.f _).symm_apply_apply z)).trans h
  · refine (Algebra.norm_algebraMap z).trans ?_
    rw [← L.finrank_eq, Module.finrank_self, pow_one]

end unit
end ArtinGaloisProofs.e_s1
