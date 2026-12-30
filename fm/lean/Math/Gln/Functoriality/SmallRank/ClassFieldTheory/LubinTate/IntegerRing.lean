import Gln.Functoriality.SmallRank.ClassFieldTheory.LubinTate.FundamentalLemma
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain PowerSeries WithZero
noncomputable section
namespace ClassFieldsTheory.LT
abbrev O (x : Pt) : Type := x.v.adicCompletionIntegers x.k
variable {x : Pt}
def inO (x : Pt) : O x →+* x.K := (x.v.adicCompletionIntegers x.k).subtype
lemma integerInclusion_injective : Function.Injective (inO x) := Subtype.val_injective
lemma valued_integerInclusion_le_one (r : O x) : Valued.v (inO x r) ≤ 1 := r.2
lemma exO {a : x.K} (h : Valued.v a ≤ 1) : ∃ r, inO x r = a := ⟨⟨a, h⟩, rfl⟩
lemma dvd_iff {r s : O x} : r ∣ s ↔ Valued.v (inO x s) ≤ Valued.v (inO x r) :=
  ((HeightOneSpectrum.adicCompletionIntegers.integers x.k x.v).le_iff_dvd).symm
lemma unit_iff {r : O x} : IsUnit r ↔ Valued.v (inO x r) = 1 :=
  (HeightOneSpectrum.adicCompletionIntegers.integers x.k x.v).isUnit_iff_valuation_eq_one
lemma unif_le {π : x.K} (h : x.Unif π) : Valued.v π ≤ 1 := by
  rw [h, ← exp_zero, exp_le_exp]; omega
lemma pow_dvd_iff {p s : O x} (h : x.Unif (inO x p)) (n : ℕ) :
    p ^ n ∣ s ↔ Valued.v (inO x s) ≤ exp (-(n : ℤ)) := by
  rw [dvd_iff, map_pow, map_pow, h, ← WithZero.exp_nsmul]; simp
lemma dvd_iff_nu {p s : O x} (h : x.Unif (inO x p)) : p ∣ s ↔ ¬ IsUnit s := by
  rw [dvd_iff, h, unit_iff, ← lt_mul_exp_iff_le exp_ne_zero, ← exp_add]
  simpa using ⟨fun a => a.ne, (valued_integerInclusion_le_one s).lt_of_ne⟩
lemma card_q (x : Pt) : Nat.card (IsLocalRing.ResidueField (O x)) = x.q := by
  rw [card_res, Pt.q, GaloisComparison.qq, x.ov, Ideal.absNorm_apply, Submodule.cardQuot_apply]
lemma two_le (x : Pt) : 2 ≤ x.q := one_lt_residueCard₁₃ _ _
lemma dvd_iff_res {p s : O x} (h : x.Unif (inO x p)) : p ∣ s ↔ IsLocalRing.residue _ s = 0 := by
  rw [dvd_iff_nu h, IsLocalRing.residue_eq_zero_iff]; rfl
theorem lr {p : O x} (h : x.Unif (inO x p)) : LR p x.q := by
  have : Finite (IsLocalRing.ResidueField (O x)) :=
    Nat.finite_of_card_ne_zero (by rw [card_q]; have := two_le x; omega)
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField (O x))
  have hq := card_q x
  rw [Nat.card_eq_fintype_card] at hq
  refine ⟨two_le x, fun r e => (mul_eq_zero.1 e).resolve_left ?_, fun i a b => ?_, fun r => ?_,
    fun r => (em _).imp_right (dvd_iff_nu h).2, (dvd_iff_nu h).1 dvd_rfl⟩
  · rintro rfl
    exact exp_ne_zero (h.symm.trans (by simp))
  · obtain ⟨l, hl, n, h1, h2⟩ := FiniteField.card' (IsLocalRing.ResidueField (O x))
    rw [dvd_iff_res h, map_natCast, CharP.cast_eq_zero_iff _ l, ← hq, h2]
    exact h1.dvd_choose_pow a.ne' (by rw [← h2, hq]; omega)
  · rw [dvd_iff_res h, map_sub, map_pow, ← hq, FiniteField.pow_card, sub_self]
lemma isBr_inO_iff_exists_map_eq {p a : O x} {c : PowerSeries x.K} :
    IsLubinTateSeries x (inO x p) (inO x a) c ↔ ∃ c', Br p x.q a c' ∧ c'.map (inO x) = c := by
  refine ⟨fun h => ?_, ?_⟩
  · choose r hr using fun n => exO (h.1 n)
    have : (mk r).map (inO x) = c := by ext n; simp [hr]
    exact ⟨_, .of_map integerInclusion_injective (two_le x) (this ▸ h.2), this⟩
  · rintro ⟨c, h, rfl⟩
    exact ⟨fun n => by simpa using valued_integerInclusion_le_one _, h.map _ (two_le x)⟩
lemma IsLubinTateSeries₂.le {π a : x.K} {c} (h : IsLubinTateSeries x π a c) : Valued.v a ≤ 1 := h.2.2.1 ▸ h.1 1
theorem ltEx : T.LubinTateSeriesExistsUnique := fun x π a hπ ha => by
  obtain ⟨p, rfl⟩ := exO (unif_le hπ)
  obtain ⟨a, rfl⟩ := exO ha
  obtain ⟨c, hc⟩ := (lr hπ).ex a
  refine ⟨_, isBr_inO_iff_exists_map_eq.2 ⟨c, hc, rfl⟩, fun d hd => ?_⟩
  replace hd := isBr_inO_iff_exists_map_eq.1 hd
  obtain ⟨d, hd, rfl⟩ := hd
  rw [hd.uniq (lr hπ) hc]

variable {l : ℕ} [Fact l.Prime]
abbrev cC (l : ℕ) [Fact l.Prime] : Ql l →+* ℂ_[l] := UniformSpace.Completion.coeRingHom
lemma cC_norm (a : Ql l) : ‖cC l a‖ = ‖a‖ := PadicComplex.norm_extends l a
def io (τ : x.K →+* Ql l) : O x →+* ℂ_[l] := ((cC l).comp τ).comp (inO x)
variable {τ : x.K →+* Ql l}
lemma norm_integerEmbedding_le_one (h : Continuous τ) (r : O x) : ‖io τ r‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := ((compact_O x.v).image h).isBounded.exists_norm_le
  by_contra! hn
  obtain ⟨n, e⟩ := pow_unbounded_of_one_lt C hn
  have := hC _ ⟨_, valued_integerInclusion_le_one (r ^ n), rfl⟩
  rw [← cC_norm] at this
  rw [← norm_pow, ← map_pow] at e
  exact e.not_ge this
lemma norm_io_lt_one_of_unif (h : Continuous τ) {p : O x} (hp : x.Unif (inO x p)) : ‖io τ p‖ < 1 := by
  have : Valued.v (inO x p) < 1 := by rw [hp, ← exp_zero, exp_lt_exp]; omega
  have t := (h.tendsto' 0 0 (map_zero _)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Valued.toNormedField.norm_lt_one_iff.2 this))
  change ‖cC l _‖ < 1
  rw [cC_norm]
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (t.congr fun n => by simp)
lemma ev_eq (h : Continuous τ) (c : PowerSeries (O x)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    ev τ (c.map (inO x)) z = E (norm_integerEmbedding_le_one h) hz c := tsum_congr fun n => by rw [coeff_map]; rfl
theorem ltEv : T.LubinTateSeriesEval := fun l _ x τ π a c z h hπ hc hz => by
  obtain ⟨p, rfl⟩ := exO (unif_le hπ)
  obtain ⟨a, rfl⟩ := exO (IsLubinTateSeries₂.le hc)
  replace hc := isBr_inO_iff_exists_map_eq.1 hc
  obtain ⟨c, hc, rfl⟩ := hc
  have e := eval_lubinTateSeries (π := p) (q := x.q) (norm_integerEmbedding_le_one h) hz
  refine ⟨(summable_norm_coeff_mul_pow₄ (norm_integerEmbedding_le_one h) hz c).of_norm.congr fun n => by rw [coeff_map]; rfl, ?_, fun b d e hd he => ?_⟩
  · have := E_lt (norm_integerEmbedding_le_one h) hz (X_dvd_lubinTateSeries p (two_le x))
    rw [e] at this
    rw [ev_eq h c hz]
    exact (ev_eq h c this).trans (hc.ev_f (norm_integerEmbedding_le_one h) (two_le x) hz this rfl)
  · obtain ⟨b, rfl⟩ := exO (IsLubinTateSeries₂.le hd)
    replace hd := isBr_inO_iff_exists_map_eq.1 hd
    obtain ⟨d, hd, rfl⟩ := hd
    rw [← map_mul] at he
    replace he := isBr_inO_iff_exists_map_eq.1 he
    obtain ⟨e, he, rfl⟩ := he
    rw [ev_eq h _ hz, ev_eq h _ hz, ev_eq h _ (E_lt _ hz hd.dvd), hc.ev_mul _ (lr hπ) hd he]
lemma tow {p : O x} {t : ℕ → Ql l} (h : IsTow τ (inO x p) t) : Tow (io τ p) x.q fun n => cC l (t n) :=
  ⟨by simp [h.1], by simpa using h.2.1, fun n => by
    beta_reduce
    rw [← h.2.2 n, map_add, map_mul, map_pow]; rfl⟩
theorem ltInj : T.LubinTateTorsionPoints := fun l _ x τ π a b c d t n h hπ ht hc hd _ _ => by
  obtain ⟨p, rfl⟩ := exO (unif_le hπ)
  obtain ⟨a, rfl⟩ := exO (IsLubinTateSeries₂.le hc)
  replace hc := isBr_inO_iff_exists_map_eq.1 hc
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨b, rfl⟩ := exO (IsLubinTateSeries₂.le hd)
  replace hd := isBr_inO_iff_exists_map_eq.1 hd
  obtain ⟨d, hd, rfl⟩ := hd
  have hz := (tow ht).lt (norm_io_lt_one_of_unif h hπ) (two_le x)
  rw [← map_sub, ← pow_dvd_iff hπ, ← (tow ht).inj (norm_integerEmbedding_le_one h) (lr hπ) hz n hc hd, ← ev_eq h, ← ev_eq h]
  rfl
end ClassFieldsTheory.LT
