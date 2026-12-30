import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.Integration
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.ImaginaryQuadraticField
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Level
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.C.Zeta.MixedLevelCochains (Setup DividesAt)
open ComplexEmbedding (conjugate)
variable {E K J : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [Fintype J] {O U : Set (J → Af E)}
  {p r : ℕ} [hp : Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {V : Set (Pl K)}

theorem near_trans {a b c : ℂ_[p]} {ε} (h : ‖a - b‖ ≤ ε) (k : ‖b - c‖ ≤ ε) : ‖a - c‖ ≤ ε :=
  sub_add_sub_cancel a b c ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

theorem tendsto_moment {m : ArtinSoluble.Z.K.AdelicDistribution E p J} (d : ArtinSoluble.Z.K.IsDist m) (t : IsTest O U) {g : _ → ℂ_[p]} (c : Continuous g) (one : ∀ y ∈ U, ‖g y‖ = 1) :
    Tendsto (fun j : ℕ => m (U.indicator (g · ^ (j.factorial - 1)))) atTop (𝓝 (m (U.indicator fun y => (g y)⁻¹))) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_
  have ne (y h) := norm_ne_zero_iff.1 ((one y h).trans_ne one_ne_zero)
  have (y) (h : y ∈ U) : ∀ᶠ z : ℕ × _ in atTop ×ˢ 𝓝 y, ‖g z.2 ^ z.1.factorial - 1‖ ≤ ε := by
    refine (((tendsto_iff_norm_sub_tendsto_zero.1 (ArtinSoluble.C.Rec.tendsto_pow_factorial (one y h))).eventually_le_const pos).prod_mk
      (((tendsto_iff_norm_sub_tendsto_zero.1 (c.tendsto y)).eventually_le_const pos).and (t.2.eventually_mem h))).mono fun z ⟨a, b, c⟩ => near_trans ?_ a
    rw [← geom_sum₂_mul]
    exact (norm_mul_le_of_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by simp [one _ h, one _ c]) b).trans (one_mul _).le
  refine (Eventually.curry (t.1.mem_prod_nhdsSet_of_forall this)).mono fun j h =>
    mem_closedBall_iff_norm.2 (meas_le d t (c.pow _).continuousOn (c.continuousOn.inv₀ ne) pos.le fun y hy => ?_)
  rw [Pi.pow_apply, Pi.inv_apply, pow_sub₀ _ (ne y hy) (n := 1) j.factorial_pos, pow_one, ← sub_one_mul]
  simpa [one y hy] using h.self_of_nhdsSet y hy

variable (E) in
theorem eventually_weight : ∀ᶠ j : ℕ in atTop, ∃ w ≥ 2, 2 * Units.torsionOrder E ∣ w + 1 ∧ j ! = w + 1 := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (2 * Units.torsionOrder E)] with j a b
  have := j.self_le_factorial
  obtain ⟨w, e⟩ := Nat.exists_eq_add_one.2 j.factorial_pos
  exact ⟨w, by omega, e ▸ Nat.dvd_factorial (mul_pos two_pos (Units.torsionOrder_pos E)) b, e⟩

theorem norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := norm_nat.2 dvd_rfl

theorem norm_near {a b : ℂ_[p]} (h : ‖a - b‖ ≤ ‖(p : ℂ_[p])‖) (k : ‖b‖ = 1) : ‖a‖ = 1 := by
  have := (h.trans_lt norm_p_lt).trans_eq k.symm
  rw [← sub_add_cancel a b, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, k]

open ArtinSoluble.P in
theorem norm_padicLog_div_sub_one_le (odd : p ≠ 2) : ‖padicLogarithm (1 + p : ℂ_[p]) / p - 1‖ ≤ ‖(p : ℂ_[p])‖ := by
  have t := ((AddMonoidHomClass.isometry_of_norm _ (norm_toCp_eq (p := p))).continuous.tendsto _).comp
    (tendsto_padicLogarithm (x := 1 + p) (Log.norm_eq_one (by simpa using Log.norm_p_lt)))
  simp only [Function.comp_def, map_div₀, _root_.map_sub, _root_.map_pow, _root_.map_one, _root_.map_add, _root_.map_natCast] at t
  refine le_of_tendsto' (((tendsto_nhds_limUnder ⟨_, t⟩).div_const (p : ℂ_[p])).sub_const 1).norm fun j => ?_
  obtain ⟨k, a, na, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd j.factorial_ne_zero p hp.1.ne_one
  obtain ⟨x, hx⟩ := sq_dvd_add_pow_sub_sub (p : ℤ) 1 a
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (p : ℤ)) hp.1 dvd_rfl
    (pow_three' (p : ℤ) ▸ pow_dvd_pow _ (hp.1.two_le.lt_of_ne' odd)) (a + p * x) k
  rw [show 1 + p * (a + p * x) = (1 + p : ℤ) ^ a by simp only [one_pow] at hx; linear_combination -hx, ← pow_mul'] at hy
  replace hy := congrArg (Int.cast (R := ℂ_[p])) hy
  have p0 := NeZero.ne (p : ℂ_[p])
  have a0 : (a : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun e => na (e ▸ dvd_zero _)
  refine le_of_eq_of_le (congrArg norm ?_) ((norm_mul_le_of_le le_rfl (IsUltrametricDist.norm_intCast_le_one ℂ_[p] (x + y))).trans (mul_one ‖(p / a : ℂ_[p])‖).le) |>.trans
    (by simp [ArtinSoluble.C.Zeta.MixedLevelCochains.norm_coprime na])
  rw [e]; push_cast at hy ⊢; rw [hy]; field_simp; ring

variable (q : IsQuad X χ)
include q

theorem exists_setup (hV : ∀ v, v ∈ V ↔ v.under (𝓞 E) ∈ X.conn) (hr : Module.finrank E K = r + 1) : Nonempty (Setup X r V ∅) := by
  have mem (τ : E →+* ℂ) : τ ∈ X.Φ ↔ τ = sg X := by simp [Φ_eq q.rank]
  obtain ⟨σ, inj, hσ⟩ : ∃ σ : Fin (r + 1) → K →+* ℂ, σ.Injective ∧ ∀ i, (σ i).comp (algebraMap E K) ∈ X.Φ := by
    let := (sg X).toAlgebra
    have e := (Fintype.equivFinOfCardEq ((AlgHom.card E K ℂ).trans hr)).symm
    exact ⟨fun i => e i, AlgHom.coe_ringHom_injective.comp e.injective, fun i => (mem _).2 (e i).comp_algebraMap⟩
  choose pl ind uq using fun τ : K →+* ℂ => existsUnique_induces X.ι τ
  have un (τ : K →+* ℂ) : Induces X.ι (τ.comp (algebraMap E K)) ((pl τ).under (𝓞 E)) := fun x => ind τ (algebraMap _ _ x)
  have iff (τ : K →+* ℂ) : pl τ ∈ V ↔ τ.comp (algebraMap E K) ∈ X.Φ :=
    (hV _).trans ⟨fun m => by_contra fun n => q.split.subset ⟨m, _, n, un τ⟩, fun m => ⟨_, m, un τ⟩⟩
  have onto (v : Pl K) {τ} (h : Induces X.ι τ (v.under (𝓞 E))) : ∃ τ, v = pl τ :=
    ((exists_induces X.ι v).2 (_root_.map_natCast (algebraMap (𝓞 E) (𝓞 K)) p ▸ (exists_induces X.ι _).1 ⟨_, h⟩)).imp fun τ => uq τ v
  refine ⟨σ, hσ, (Fintype.bijective_iff_injective_and_card _).2 ⟨inj.sumElim (star_injective.comp inj) fun i j e =>
    (X.type _).1 (show (conjugate (σ j)).comp (algebraMap E K) ∈ X.Φ from e ▸ hσ i) (hσ j), ?_⟩, pl, fun τ x y => ?_,
    fun v => ⟨fun m => ?_, fun ⟨τ, m, e⟩ => e ▸ (iff τ).2 m⟩, fun τ n m => n ((iff τ).1 m), fun τ v e => ?_⟩
  · rw [Embeddings.card, ← Module.finrank_mul_finrank ℚ E K, q.rank, hr]; simp [two_mul]
  · exact le_iff_of_one _ (X.ι.comp τ) (norm_le_one (ind τ)) x y
  · obtain ⟨_, -, i⟩ := (hV v).1 m
    obtain ⟨τ, rfl⟩ := onto v i
    exact ⟨τ, (iff τ).1 m, rfl⟩
  replace e : v.under (𝓞 E) = (pl τ).under (𝓞 E) := IsDedekindDomain.HeightOneSpectrum.ext e
  obtain ⟨τ', rfl⟩ := onto v (e ▸ un τ)
  have := iff τ'
  rw [hV, e, ← hV, iff] at this
  refine ⟨τ', ?_, rfl⟩
  by_cases m : τ.comp (algebraMap E K) ∈ X.Φ
  · rw [(mem _).1 m, (mem _).1 (this.1 m)]
  · exact star_injective (((mem _).1 ((X.type _).2 (this.not.1 m))).trans ((mem _).1 ((X.type _).2 m)).symm)

theorem vol_conn : ArtinSoluble.C.Zeta.vol X.conn = 1 - (p : ℝ)⁻¹ := by
  have : ¬ (pr X).asIdeal ∣ differentIdeal ℤ (𝓞 E) := fun d => X.unr <| Padic.norm_intCast_lt_one_iff.1 <| by
    rw [← norm_algebraMap' ℂ_[p], _root_.map_intCast]
    simpa using (induces_prime X _).1 (Ideal.le_of_dvd d (discr_mem_differentIdeal E (𝓞 E)))
  rw [ArtinSoluble.C.Zeta.vol, conn_eq q.rank, finprod_mem_singleton, multiplicity_eq_zero_of_not_dvd this, absNorm_prime₂ q.rank q.split]; simp

theorem dvd_conn_iff_norm_le {c x : E} : DividesAt X.conn c x ↔ ‖X.ι (sg X x)‖ ≤ ‖X.ι (sg X c)‖ := by
  simp only [← ArtinSoluble.Z.K.Katz.padicEmbHom_algebraMap, norm_pe_le_iff_val_le, DividesAt, conn_eq q.rank, Set.mem_singleton_iff, forall_eq, val_alg]

theorem exists_digit {x : E} (h : DividesAt X.conn 1 x) : ∃ a < p, ‖X.ι (sg X x) - a‖ ≤ ‖(p : ℂ_[p])‖ := by
  obtain ⟨t, ht⟩ := ArtinSoluble.C.Zeta.MixedLevelCochains.exists_int (NeZero.ne (p : E)) h
  have card : Nat.card (𝓞 E ⧸ (pr X).asIdeal) = p := absNorm_prime₂ q.rank q.split
  have := Nat.finite_of_card_ne_zero (card.trans_ne hp.1.ne_zero)
  have := Fintype.ofFinite (𝓞 E ⧸ (pr X).asIdeal)
  obtain ⟨a, e⟩ := (ZMod.ringEquivOfPrime _ hp.1 (Fintype.card_eq_nat_card.trans card)).surjective (Ideal.Quotient.mk _ t)
  rw [← a.natCast_zmod_val, _root_.map_natCast] at e
  have lt := (induces_prime X (t - a.val)).1 (Ideal.Quotient.eq.1 e.symm)
  refine ⟨a.val, a.val_lt, near_trans (b := X.ι (sg X t)) (by rw [norm_sub_rev]; simpa using (dvd_conn_iff_norm_le q).1 ht) ?_⟩
  suffices ∀ z : E, ‖X.ι (sg X z)‖ < 1 → ‖X.ι (sg X z)‖ ≤ ‖(p : ℂ_[p])‖ by simpa [-ZMod.natCast_val] using this _ lt
  intro z
  obtain rfl | z0 := eq_or_ne z 0
  · simp
  obtain ⟨n, e⟩ := mk_zpow z0 (pr X)
  have one : (1 : ℝ) < p := mod_cast hp.1.one_lt
  rw [← finitePlace_mk_prime q.rank q.split, e, absNorm_prime₂ q.rank q.split, norm_p, ← _root_.zpow_neg_one, zpow_lt_one_iff_right₀ one, zpow_le_zpow_iff_right₀ one]; omega

end ArtinAllFields.Kron.KroneckerKatzMeasure
