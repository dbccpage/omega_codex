import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.FieldTowers
open DworkFamily.St (Fld)

theorem split_local (K M L : Fld) [NumberField K] [NumberField M] [NumberField L] (hKM : K ≤ M) (hML : M ≤ L)
    (p : ℕ) (hs : SplitsCompletely p L) (w : RamanujanSelberg.Pl M) (hw : (p : 𝓞 M) ∈ w.asIdeal) :
    (letI := ArtinGalois.alg hKM; w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1) := by
  let _ := ArtinGalois.alg hKM
  let _ := ArtinGalois.alg hML
  have := w.isMaximal
  obtain ⟨Q, hQm, hQo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.asIdeal
  have hpQ : (p : 𝓞 L) ∈ Q := by
    have h2 : (p : 𝓞 M) ∈ Q.under (𝓞 M) := hQo.over ▸ hw
    rw [Ideal.under, Ideal.mem_comap, map_natCast] at h2
    exact h2
  have hQ0 : Q ≠ ⊥ := by
    intro hb
    apply w.ne_bot
    rw [hQo.over, hb]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  let P : RamanujanSelberg.Pl L := ⟨Q, hQm.isPrime, hQ0⟩
  obtain ⟨he, hf⟩ := hs P hpQ
  have hwv : w.asIdeal.LiesOver (w.asIdeal.under (𝓞 K)) := ⟨rfl⟩
  have e1 := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 M) (T := 𝓞 L) w.asIdeal Q
  have e2 := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 M) (w.asIdeal.under (𝓞 K)) w.asIdeal
  have f1 := Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 M) (T := 𝓞 L) w.asIdeal Q
  have f2 := Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 M) (w.asIdeal.under (𝓞 K)) w.asIdeal
  change Q.ramificationIdx ℤ = 1 at he
  change Q.inertiaDeg ℤ = 1 at hf
  rw [he] at e1; rw [hf] at f1
  have a1 : w.asIdeal.ramificationIdx ℤ = 1 := Nat.eq_one_of_mul_eq_one_right e1.symm
  have b1 : w.asIdeal.inertiaDeg ℤ = 1 := Nat.eq_one_of_mul_eq_one_right f1.symm
  rw [a1] at e2; rw [b1] at f2
  exact ⟨Nat.eq_one_of_mul_eq_one_left e2.symm, Nat.eq_one_of_mul_eq_one_left f2.symm⟩

section loc
open LocalCorrespondence (lf)

theorem norm_lt_of_ext {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (a : x.K) (h : ‖a‖ < 1) : ‖e.f a‖ < 1 := by
  have t1 : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  have t2 : Tendsto (fun n : ℕ => e.f a ^ n) atTop (𝓝 0) := by
    have := (e.cont.tendsto 0).comp t1
    simpa [Function.comp_def, map_pow] using this
  by_contra hc
  push Not at hc
  have t3 := (continuous_norm.tendsto 0).comp t2
  simp only [Function.comp_def, norm_pow, norm_zero] at t3
  have : ∀ n : ℕ, 1 ≤ ‖e.f a‖ ^ n := fun n => one_le_pow₀ hc
  have := ge_of_tendsto t3 (Eventually.of_forall this)
  linarith

theorem norm_one_of_ext {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (z : x.K) (h : ‖e.f z‖ = 1) : ‖z‖ = 1 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have h1 : ¬ ‖z‖ < 1 := fun hl => by have := norm_lt_of_ext e z hl; linarith
  have h2 : ¬ ‖z⁻¹‖ < 1 := fun hl => by
    have := norm_lt_of_ext e z⁻¹ hl
    rw [map_inv₀, norm_inv, h] at this; norm_num at this
  rw [norm_inv] at h2
  push Not at h1 h2
  have : ‖z‖ ≤ 1 := by
    by_contra hc; push Not at hc
    have := inv_lt_one_of_one_lt₀ hc; linarith
  linarith

theorem deg_one {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) (u : y.K) : ∃ z : x.K, e.f z = u ∧ e.nm u = z := by
  let _ := e.f.toAlgebra
  have hb : (⊥ : Subalgebra x.K y.K) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  have hu : u ∈ (⊥ : Subalgebra x.K y.K) := by rw [hb]; trivial
  obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 hu
  refine ⟨z, rfl, ?_⟩
  show Algebra.norm x.K (algebraMap x.K y.K z) = z
  rw [Algebra.norm_algebraMap]
  have : Module.finrank x.K y.K = 1 := h
  rw [this, pow_one]

end loc

section r1
open LocalCorrespondence (lf)
variable (hR1 : ArtinGalois.EL.R1)
include hR1

theorem loc_ne {F : Type} [Field F] [NumberField F] (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) (v : RamanujanSelberg.Pl F)
    (y : (lf v).Kˣ) : ArtinGalois.EL.loc χ v y ≠ 0 := by
  intro h
  have := ((hR1 F F).1 χ v hn).2.2.1 y
  rw [h, norm_zero] at this; norm_num at this

theorem loc_triv (htw : ArtinGalois.InducedDatumApproximation.Tw) {F : Type} [Field F] [NumberField F] (χ : RamanujanSelberg.Form F) (hn : χ.n = 1)
    (hae : EqAtAlmostAllPlaces (cuspFormDatum χ) 1) (v : RamanujanSelberg.Pl F) (y : (lf v).Kˣ) : ArtinGalois.EL.loc χ v y = 1 := by
  obtain ⟨o, ho, hoae⟩ := (htw F).2.2
  have h1 : EqAtAlmostAllPlaces (cuspFormDatum χ) (cuspFormDatum χ * cuspFormDatum o) := by
    filter_upwards [hae, hoae] with w h1 h2 m hm
    simp [Pi.mul_apply, h1 m hm, h2 m hm]
  have h2 : EqAtAlmostAllPlaces (cuspFormDatum o) (cuspFormDatum χ * cuspFormDatum o) := by
    filter_upwards [hae, hoae] with w h1 h2 m hm
    simp [Pi.mul_apply, h1 m hm, h2 m hm]
  have e1 := (hR1 F F).2.1 χ o χ hn ho.1 hn h1 v y
  have e2 := (hR1 F F).2.1 χ o o hn ho.1 ho.1 h2 v y
  have hχ := loc_ne hR1 χ hn v y
  have ho1 : ArtinGalois.EL.loc o v y = 1 := by
    have : ArtinGalois.EL.loc χ v y * 1 = ArtinGalois.EL.loc χ v y * ArtinGalois.EL.loc o v y := by rw [mul_one]; exact e1
    exact (mul_left_cancel₀ hχ this).symm
  rw [ho1, mul_one] at e2
  exact e2.symm

theorem unramified_baseChange_of_degree_one (hdeg : ArtinGalois.AbelianUnramifiedComparison.Deg) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (χ : RamanujanSelberg.Form F) (χ' : RamanujanSelberg.Form K) (hn : χ.n = 1) (hn' : χ'.n = 1) (hae : EqAtAlmostAllPlaces (cuspFormDatum χ') (res K (cuspFormDatum χ)))
    (w : RamanujanSelberg.Pl K) (hloc : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 1)
    (hv : Unr (w.under (𝓞 F)) χ.φ) : Unr w χ'.φ := by
  rw [((hR1 K K).1 χ' w hn').1]
  intro u hu
  obtain ⟨e, he⟩ := (hdeg F K w).1
  have hd : e.deg = 1 := by rw [((hdeg F K w).2 e he).1, hloc]
  obtain ⟨z, hz, hnm⟩ := deg_one e hd (u : (lf w).K)
  have hz1 : ‖z‖ = 1 := norm_one_of_ext e z (by rw [hz]; exact hu)
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
  have e3 := (hR1 F K).2.2.1 χ χ' hn hn' hae (w.under (𝓞 F)) w e he u (Units.mk0 z hz0) hnm.symm
  rw [e3]
  exact ((hR1 F F).1 χ _ hn).1.mp hv _ hz1

theorem dual_unr (htw : ArtinGalois.InducedDatumApproximation.Tw) {F : Type} [Field F] [NumberField F] (η gb : RamanujanSelberg.Form F) (hη : ArtinGalois.InducedDatumApproximation.FinChar η)
    (hgbn : gb.n = 1) (hae : EqAtAlmostAllPlaces (cuspFormDatum gb) (star (cuspFormDatum η))) (v : RamanujanSelberg.Pl F) (hv : Unr v η.φ) : Unr v gb.φ := by
  obtain ⟨o, ho, hoae⟩ := (htw F).2.2
  obtain ⟨m, hm, hpow⟩ := hη.2.2
  have h1 : EqAtAlmostAllPlaces (cuspFormDatum o) (cuspFormDatum η * cuspFormDatum gb) := by
    filter_upwards [hoae, hae, hpow] with w h1 h2 h3 k hk
    have e3 := h3 k hk
    simp only [Pi.pow_apply, Pi.one_apply] at e3
    have hn : ‖cuspFormDatum η w k‖ = 1 := by
      have := congrArg norm e3
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this
    rw [h1 k hk]
    show (1 : ℂ) = cuspFormDatum η w k * cuspFormDatum gb w k
    rw [h2 k hk]
    show (1 : ℂ) = cuspFormDatum η w k * star (cuspFormDatum η w k)
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    simp
  rw [((hR1 F F).1 gb v hgbn).1]
  intro u hu
  have e := (hR1 F F).2.1 η gb o hη.1 hgbn ho.1 h1 v u
  rw [loc_triv hR1 htw o ho.1 hoae v u, ((hR1 F F).1 η v hη.1).1.mp hv u hu, one_mul] at e
  exact e.symm

theorem unramified_of_trivial_baseChange (hdeg : ArtinGalois.AbelianUnramifiedComparison.Deg) (htw : ArtinGalois.InducedDatumApproximation.Tw) {F K : Type} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] (χ : RamanujanSelberg.Form F) (χ' : RamanujanSelberg.Form K) (hn : χ.n = 1) (hn' : χ'.n = 1)
    (hae : EqAtAlmostAllPlaces (cuspFormDatum χ') (res K (cuspFormDatum χ))) (h1 : EqAtAlmostAllPlaces (cuspFormDatum χ') 1) (w : RamanujanSelberg.Pl K)
    (hloc : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 1) : Unr (w.under (𝓞 F)) χ.φ := by
  rw [((hR1 F F).1 χ _ hn).1]
  intro z hz
  obtain ⟨e, he⟩ := (hdeg F K w).1
  have hd : e.deg = 1 := by rw [((hdeg F K w).2 e he).1, hloc]
  have hz0 : (z : (lf (w.under (𝓞 F))).K) ≠ 0 := z.ne_zero
  have hu0 : e.f (z : (lf (w.under (𝓞 F))).K) ≠ 0 := (map_ne_zero _).2 hz0
  obtain ⟨z', hz', hnm⟩ := deg_one e hd (e.f z)
  have hzz : z' = z := e.f.injective hz'
  have e3 := (hR1 F K).2.2.1 χ χ' hn hn' hae (w.under (𝓞 F)) w e he (Units.mk0 _ hu0) z
    (by rw [Units.val_mk0]; exact (hnm.trans hzz).symm)
  rw [← e3]
  exact loc_triv hR1 htw χ' hn' h1 w _

end r1

end ArtinGaloisProofs.e_s3
