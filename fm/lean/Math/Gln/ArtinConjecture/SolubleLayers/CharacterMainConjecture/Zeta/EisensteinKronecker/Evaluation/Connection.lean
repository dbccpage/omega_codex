import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Basic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Lattice
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.LegendreRelation
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.IntegralThetaNorm

open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) (n : Type) [Fintype n] [DecidableEq n]

namespace Conn
open WeilPairingLegendre (der)
variable {X n} {L : Submodule ℤ (n × X.Φ → ℂ)} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {θ φ : (n × X.Φ → ℂ) → ℂ}

theorem le_of_tube (hL : tors L = X.M n) (pol : IsPol L H) (hθ : θ ∈ Z.K.theta L H) (c : Chart X.ι L) (ne : c.tube.Nonempty)
    (h : ∀ z ∈ c.tube, ‖X.ι (normalisedValue H θ z)‖ ≤ 1) : ∀ z ∈ X.M n, ‖X.ι (normalisedValue H θ z)‖ ≤ 1 := fun z hz => by
  obtain ⟨x, ⟨e, he⟩, max⟩ := X.exists_max hL pol hθ
  refine (max z hz).trans (not_lt.1 fun l => ?_)
  have n0 := (one_pos.trans l).ne'
  have eq (z) : ‖X.ι (normalisedValue H ((normalisedValue H θ x)⁻¹ • θ) z)‖ = ‖X.ι (normalisedValue H θ z)‖ / ‖X.ι (normalisedValue H θ x)‖ := by
    rw [normalisedValue_smul, inv_mul_eq_div, map_div₀, norm_div]
  obtain ⟨u, a, -, b⟩ := X.tube_inter hL hL c ⟨H, (normalisedValue H θ x)⁻¹ • θ, pol, Submodule.smul_mem _ _ hθ,
    fun z m => (eq z).trans_le (div_le_one_of_le₀ (max z (hL.le m)) (norm_nonneg _))⟩ ne ⟨x, ⟨_, by simp, he⟩, (eq x).trans (div_self n0)⟩
  exact ((h u a).trans_lt l).ne (eq_of_div_eq_one ((eq u).symm.trans b))

theorem shift_wronskian (hθ : ∀ z, AnalyticAt ℂ θ z) (hφ : ∀ z, AnalyticAt ℂ φ z) {a} {c : ℂ} (eθ : shift H a θ = c • θ) (eφ : shift H a φ = φ) (w) (x : ℂ) :
    shift (H + H) a (der w θ * φ - θ * der w φ - x • (θ * φ)) = c • (der w θ * φ - θ * der w φ - x • (θ * φ)) := by
  ext z
  have d {θ} (h : ∀ z, AnalyticAt ℂ θ z) := eq_add_of_sub_eq (WeilPairingLegendre.der_shift (H := H) (a := a) (v := w) (z := z) h).symm
  have e : der w (c • θ) z = c * der w θ z := by rw [der, fderiv_const_smul (hθ z).differentiableAt]; rfl
  simp only [map_sub, _root_.map_smul, shift_mul, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, d hθ, d hφ, eθ, eφ, e, smul_eq_mul]; ring

variable (X) in
theorem partial_le (b : n × X.Φ) : ∃ C, ∀ (a : k) (M : ℕ) (y : n → k) F, a ≠ 0 → M ≠ 0 → IsIntegral ℤ (M * a * y b.1) →
    WeilPairingLegendre.Fn X.ι (CechLocalCohomology.lat X n (M * a)) {0} F → (∀ x : n → k, (∀ i, IsIntegral ℤ (x i / a)) → F (Z.K.emb X.Φ x) = chr y x * F 0) →
    ‖X.ι (b.2.1 a)‖ * ‖X.ι (fderiv ℂ F 0 (Pi.single b 1)) - X.ι (F 0) * (X.Ω b.2 * X.ι (b.2.1 (y b.1)))‖ ≤ C := by
  obtain ⟨i, σ⟩ := b
  obtain ⟨C, hC⟩ := WeilPairingLegendre.der_near X σ
  refine ⟨C, fun a M y F a0 M0 int fn per => ?_⟩
  obtain ⟨f, fp, fd⟩ : ∃ f : (Unit × X.Φ → ℂ) →ₗ[ℂ] n × X.Φ → ℂ, (∀ u, f (WeilPairingLegendre.pt X u) = Z.K.emb X.Φ (Pi.single i (M * a * u))) ∧
      f (WeilPairingLegendre.dir X σ) = σ.1 (M * a) • Pi.single (i, σ) 1 := by
    refine ⟨(CechLocalCohomology.scal X n (M * a)).mulVecLin ∘ₗ WeilPairingLegendre.inj X i, fun u => ?_, ?_⟩ <;> rw [LinearMap.comp_apply, mulVecLin_apply]
    · rw [WeilPairingLegendre.inj_pt, CechLocalCohomology.scal_emb, ← Pi.single_smul', smul_eq_mul]
    · ext b; rw [CechLocalCohomology.scal_apply, WeilPairingLegendre.inj_dir]; by_cases e : b = (i, σ) <;> simp [e]
  have sg {u v : k} (h : IsIntegral ℤ (u / v)) (j) : IsIntegral ℤ ((Pi.single i u : n → k) j / v) := by
    by_cases e : j = i <;> simp [e, h, isIntegral_zero]
  have key := hC (padicValNat p M) (F ∘ f) _ (fn.comp (WeilPairingLegendre.loc X).one_mem f (WeilPairingLegendre.forall_pt X fun u h => by
    rw [fp, CechLocalCohomology.mem_lat]; exact sg (by rwa [mul_div_cancel_left₀ _ (by simp [M0, a0])])) (by simp)) int fun u h => by
      have h : IsIntegral ℤ (M • u) := by
        obtain ⟨v, hv⟩ := pow_padicValNat_dvd (p := p) (n := M)
        rw [hv, mul_nsmul, nsmul_eq_mul _ u, Nat.cast_pow]; exact IsIntegral.nsmul h.2 v
      rw [Function.comp_apply, Function.comp_apply, map_zero, fp,
        per _ (sg (by rwa [mul_right_comm, mul_div_cancel_right₀ _ a0, ← nsmul_eq_mul])), mul_comm _ (F 0), chr, dotProduct_single,
        show y i * (M * a * u) = M * a * y i * u by ring]
      rfl
  have nM : (p : ℝ)⁻¹ ^ padicValNat p M = ‖(M : ℂ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 M0)]; simp
  rw [nM, WeilPairingLegendre.der_comp f (fn.an (by simp)), Function.comp_apply, map_zero, fd] at key
  refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ key) (by simpa)
  rw [← norm_mul, ← norm_mul]
  refine congrArg _ ?_
  simp only [der, ContinuousLinearMap.map_smul, smul_eq_mul, _root_.map_mul, _root_.map_natCast]; ring

end Conn

theorem conn : ∃ c : ℕ, ∀ N (y : n → k) (w : n × X.Φ → ℂ) (x : ℂ), (∀ a, ‖X.ι (w a)‖ * p ^ c ≤ p ^ N) →
    ‖X.ι x - ∑ a : n × X.Φ, X.Ω a.2 * X.ι (Z.K.emb X.Φ y a * w a)‖ ≤ 1 →
    ∀ U θ, IsChart X N U → ‖X.ι (U.2 0)‖ = 1 → IsTheta X N y U.1 θ →
      IsTheta X N y (U.1 + U.1) fun z => fderiv ℂ θ z w * U.2 z - θ z * fderiv ℂ U.2 z w - x * (θ z * U.2 z) := by
  choose C hC using Conn.partial_le X (n := n)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := (eventually_all.2 fun b => (tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (C b)).exists
  refine ⟨e, fun N y w x hw hx ⟨H, φ⟩ θ hU u0 hθ => ?_⟩
  change IsTheta X N y (H + H) (WeilPairingLegendre.der w θ * φ - θ * WeilPairingLegendre.der w φ - x • (θ * φ))
  have an (z) : AnalyticAt ℂ (WeilPairingLegendre.der w θ * φ - θ * WeilPairingLegendre.der w φ - x • (θ * φ)) z :=
    (((WeilPairingLegendre.analyticAt_directionalDeriv₃ (hθ.1 z) w).mul (hU.analytic z)).sub ((hθ.1 z).mul (WeilPairingLegendre.analyticAt_directionalDeriv₃ (hU.analytic z) w))).sub
      (analyticAt_const.mul ((hθ.1 z).mul (hU.analytic z)))
  have per := hθ.period.and hU.period
  simp only [CechFormalProperties.chr_zero, one_smul] at per
  refine ⟨an, per.mono fun _ h => Conn.shift_wronskian hθ.1 hU.analytic h.1 h.2 w x, ?_⟩
  obtain ⟨S, hS, even⟩ := hU.even
  obtain ⟨a, na, ha⟩ := tower_basis.eventually_iff.1 (per.and hS)
  have a0 := CechFormalProperties.ne_of_norm na
  obtain ⟨M, M0, int⟩ := (X.isLevel_std (n := n)).tors.ge ⟨a • y, rfl⟩
  rw [← map_nsmul, CechLocalCohomology.mem_std] at int
  have int (i) : IsIntegral ℤ (M * a * y i) := by simpa [mul_assoc] using int i
  have M0' := (Nat.cast_ne_zero (R := k)).2 M0
  have lv := CechLocalCohomology.isLevel_lat (X := X) (n := n) (mul_ne_zero M0' a0)
  have mem (l) (h : l ∈ CechLocalCohomology.lat X n (M * a)) : shift H l θ = θ ∧ shift H l φ = φ ∧ ∃ s ∈ S, Z.K.emb X.Φ s = l := by
    obtain ⟨l, rfl⟩ := lv.tors.le (mem_tors h)
    rw [CechLocalCohomology.mem_lat] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := @ha l fun i => (congrArg (IsIntegral ℤ) (by rw [nsmul_eq_mul]; field_simp)).mp ((h i).nsmul M)
    have : chr y l = 1 := WeilPairingLegendre.etr_eq_one_of_isIntegral (y := y ⬝ᵥ l) (.sum _ fun i _ => (congrArg (IsIntegral ℤ) (by field_simp)).mp ((int i).mul (h i)))
    exact ⟨by rw [h1, this, one_smul], h2, l, h3, rfl⟩
  have pol : IsPol (CechLocalCohomology.lat X n (M * a)) H := ⟨lv.lat, hU.pos, fun u hu v hv => by
    obtain ⟨⟨u, a, rfl⟩, v, b, rfl⟩ := And.intro (mem u hu).2.2 (mem v hv).2.2
    exact even u a v b⟩
  have iθ : IsInt X.ι (CechLocalCohomology.lat X n (M * a)) H θ := ⟨⟨hθ.1, fun l h => (mem l h).1⟩, lv.tors ▸ hθ.le⟩
  have iφ : IsInt X.ι (CechLocalCohomology.lat X n (M * a)) H φ := ⟨⟨hU.analytic, fun l h => (mem l h).2.1⟩, lv.tors ▸ hU.le⟩
  let c := Chart.mk H φ pol iφ
  refine Conn.le_of_tube lv.tors (pol.add pol) ⟨an, fun l h => (Conn.shift_wronskian (c := 1) hθ.1 hU.analytic
    ((mem l h).1.trans (one_smul _ _).symm) (mem l h).2.1 w x).trans (one_smul _ _)⟩ (c.mul ⟨H, _, pol, Model.isInt_neg iφ⟩) ?_ ?_ <;>
    rw [Chart.tube_mul]
  · exact ⟨0, ⟨mem_tors (zero_mem _), by simpa [normalisedValue] using u0⟩, mem_tors (zero_mem _), by simpa [normalisedValue] using u0⟩
  rintro z ⟨t, -, t'⟩
  have t' : -z ∈ c.tube := ⟨neg_mem_tors t.1, by simpa only [normalisedValue, herm_neg_left, herm_neg_right, neg_neg] using t'⟩
  have z0 : φ z ≠ 0 := c.tube_subset_gen t
  have fn : WeilPairingLegendre.Fn X.ι (CechLocalCohomology.lat X n (M * a)) c.tube (θ / φ) := ⟨c, θ, subset_rfl, iθ, fun _ _ => rfl⟩
  have key (b) := (hC b a M y _ a0 M0 (int _) (fn.translate t.1 (by simp [t, t'])) fun l h => by
    rw [zero_add, add_comm, Pi.div_apply, Th.eigen_add (ha h).1.1, Th.eigen_add ((ha h).1.2.trans (one_smul ℂ _).symm),
      mul_div_mul_left _ _ (Complex.exp_ne_zero _), one_mul, mul_div_assoc, Pi.div_apply]).trans (he b)
  simp only [fderiv_comp_add_right, zero_add, fun σ : X.Φ => na σ σ.2] at key
  rw [← two_nsmul]
  refine (Model.Params.norm_frac t 2).ge.trans ?_
  rw [show (WeilPairingLegendre.der w θ * φ - θ * WeilPairingLegendre.der w φ - x • (θ * φ)) z / c.θ z ^ 2 = WeilPairingLegendre.der w (θ / φ) z - x * (θ / φ) z by
    rw [WeilPairingLegendre.der_div (hθ.1 z) (iφ.1.1 z) z0]; simp [c]; field_simp]
  have s := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) zero_le_one fun b _ => (norm_mul (X.ι (w b)) _).trans_le
    ((mul_le_iff_le_one_right (pow_pos (one_pos.trans p1) N)).1
      ((mul_left_comm _ _ _).trans_le ((mul_le_mul_of_nonneg_left (key b) (norm_nonneg _)).trans (hw b))))
  rw [norm_sub_rev] at hx
  refine le_of_eq_of_le (congrArg _ ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le s ((norm_mul_le_of_le hx (fn.norm_le t)).trans_eq (mul_one _))))
  rw [sub_mul, Finset.sum_mul, ← add_sub_assoc, ← Finset.sum_add_distrib, map_sub, _root_.map_mul, sub_left_inj]
  conv_lhs => rw [WeilPairingLegendre.der, pi_eq_sum_univ' w, _root_.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, _root_.map_mul, show Z.K.emb X.Φ y b = b.2.1 (y b.1) from rfl]; ring

end ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
