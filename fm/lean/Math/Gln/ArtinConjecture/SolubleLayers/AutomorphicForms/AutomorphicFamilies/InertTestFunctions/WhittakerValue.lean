import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertWhittakerFunction
noncomputable section
namespace ArtinSoluble.X.OutI
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
open scoped Classical
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QL G) {N : ℕ}

namespace Val
open ArtinGaloisProofs.InertUnramifiedVector Filter ArtinGalois.EllipticWhittakerLocal.QL
open scoped ComplexConjugate
variable {n : ℕ} {d : ℤ} {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)

def Triv (n : ℤ) : Prop := ∀ a : x.K, ‖a‖ ≤ SymplecticTransfer.qv x.v ^ n → D.ψ a = 1

theorem exists_cond : ∃ c, ∀ n, Triv D n ↔ n ≤ c := by
  obtain ⟨c, h, a, l, ne⟩ : ∃ c, LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) D.ψ c := SymplecticTransfer.exists_conductor D.ψ D.cont D.ne
  have m := zpow_right_mono₀ (SymplecticTransfer.one_lt_residueCard₇ x.v).le
  exact ⟨c, fun n => ⟨fun t => not_lt.1 fun k => ne (t a (l.trans (m (Int.add_one_le_of_lt k)))), fun k a l => h a (l.trans (m k))⟩⟩

theorem norm_ϖ (n : ℤ) : ‖(D.ϖ ^ n).val‖ = SymplecticTransfer.qv x.v ^ (-n) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, SymplecticTransfer.norm_of_val _ D.unif, ← neg_one_mul n]
  exact (_root_.zpow_mul _ _ _).symm

def ballVol (n : ℤ) : ℝ := (D.dx {a | ‖a‖ ≤ SymplecticTransfer.qv x.v ^ n}).toReal

theorem ballVol_eq (n : ℤ) : ballVol D n ≠ 0 ∧ ∀ m, ballVol D (n + m) = ballVol D n * SymplecticTransfer.qv x.v ^ m := by
  have := D.haar
  have : BorelSpace x.K := ⟨rfl⟩
  obtain ⟨c, c0, e⟩ := SymplecticTransfer.addHaar_eq_smul D.dx (SymplecticTransfer.localFieldHaar x.v)
  have q := SymplecticTransfer.residueCard_pos₃ x.v
  have h : ∀ n, ballVol D n = c * SymplecticTransfer.qv x.v ^ n := fun n => by
    rw [ballVol, e, Measure.smul_apply, SymplecticTransfer.localVolume_ball, ENNReal.toReal_smul, ENNReal.toReal_ofReal (by positivity)]; rfl
  exact ⟨by rw [h]; positivity, fun m => by rw [h, h, zpow_add₀ q.ne', mul_assoc]⟩

theorem ball_int' (n : ℤ) (adj : Prop) [Decidable adj] : ∫ a : x.K, (if ‖a‖ ≤ SymplecticTransfer.qv x.v ^ n then if adj then conj (D.ψ a : ℂ) else 1 else 0) ∂D.dx =
    if adj → Triv D n then (ballVol D n : ℂ) else 0 := by
  have := D.haar
  have : BorelSpace x.K := ⟨rfl⟩
  by_cases h : adj → Triv D n
  · rw [if_pos h]
    refine Eq.trans (congrArg _ (funext fun a => ?_)) ((integral_indicator_const (μ := D.dx) (1 : ℂ)
      (isClosed_le continuous_norm (continuous_const (y := SymplecticTransfer.qv x.v ^ n))).measurableSet).trans (Complex.real_smul.trans (mul_one _)))
    rw [Set.indicator_apply]
    exact if_ctx_congr .rfl (fun l => ite_eq_right_iff.2 fun k => by simp [h k a l]) fun _ => rfl
  rw [if_neg h]
  unfold Triv at h
  push Not at h
  obtain ⟨k, a, l, ne⟩ := h
  have e : ∀ b, ‖a + b‖ ≤ SymplecticTransfer.qv x.v ^ n ↔ ‖b‖ ≤ SymplecticTransfer.qv x.v ^ n := fun b => ⟨fun m => by simpa using SymplecticTransfer.norm_sub_le_of_le_local m l, SymplecticTransfer.norm_add_le_of_le_local l⟩
  refine eq_zero_of_mul_eq_self_left (b := conj (D.ψ a : ℂ)) (fun e => ne (Circle.ext ((map_eq_one_iff _ (starRingEnd ℂ).injective).1 e))) ?_
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add_left_eq_self _ a)
  simp only [if_pos k, e, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul, mul_ite, mul_zero]

theorem q_sq (n : ℤ) : SymplecticTransfer.qv Q.x.v ^ n = (SymplecticTransfer.qv Q.y.v ^ n) ^ 2 := by rw [residueCard_eq_sq, sq, sq, mul_zpow]

theorem act_diag' (μ : Fin n → ℤ) (b : Tri n → Q.y.K) (g : Matrix (Fin n) (Fin n) Q.x.K) {a : Fin n → Q.x.Kˣ}
    (hg : g = diagonal fun i => (a i).val) (hn : ∀ i, ‖(a i).val‖ = SymplecticTransfer.qv Q.x.v ^ (-μ i)) :
    (Q.InLocalSymmetricSpace (Q.act 1 (Q.unipotentQuotientRepresentative b * g)) ∧ ∀ i j, ‖Q.act 1 (Q.unipotentQuotientRepresentative b * g) i j‖ ≤ 1) ↔
      ∀ p : Tri n, ‖X Q b p.1.1 p.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ p := by
  have hgi : g⁻¹ = diagonal (fun i => ((a i)⁻¹ : Q.x.Kˣ).val) :=
    inv_eq_left_inv (by rw [hg, diagonal_mul_diagonal]; simp only [Units.inv_mul, diagonal_one])
  have hbar : Q.entrywiseConjugate g = diagonal (fun i => Q.σ (a i : Q.x.K)) := by
    rw [hg]; exact Matrix.diagonal_map (map_zero Q.σ)
  have hM : Q.act 1 (Q.unipotentQuotientRepresentative b * g) = g⁻¹ * X Q b * Q.entrywiseConjugate g := by
    change (Q.unipotentQuotientRepresentative b * g)⁻¹ * 1 * Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b * g) = _
    rw [Matrix.mul_one, Matrix.mul_inv_rev, conjMatrix_mul₄, X_inv]
    simp only [Matrix.mul_assoc]
  have ent : ∀ i j, ‖Q.act 1 (Q.unipotentQuotientRepresentative b * g) i j‖ ≤ 1 ↔ ‖X Q b i j‖ ≤ SymplecticTransfer.qv Q.x.v ^ (μ j - μ i) := by
    intro i j
    rw [hM, hgi, hbar, mul_diagonal, diagonal_mul, norm_mul, norm_mul, norm_σ, Units.val_inv_eq_inv_val,
      norm_inv, hn, hn, ← _root_.zpow_neg, neg_neg]
    have q0 := SymplecticTransfer.residueCard_pos₃ Q.x.v
    rw [show SymplecticTransfer.qv Q.x.v ^ μ i * ‖X Q b i j‖ * SymplecticTransfer.qv Q.x.v ^ (-μ j) = ‖X Q b i j‖ / SymplecticTransfer.qv Q.x.v ^ (μ j - μ i) by
      rw [zpow_sub₀ q0.ne', _root_.zpow_neg, div_div_eq_mul_div]; ring, div_le_one (zpow_pos q0 _)]
  have hu : IsUnit (Q.unipotentQuotientRepresentative b * g).det := by
    rw [det_mul, det_deltaUnitriangular, one_mul, hg, det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _)
  have h1 : Q.InLocalSymmetricSpace (Q.act 1 (Q.unipotentQuotientRepresentative b * g)) := act_mem_symmetricSpace₅ Q 1 _ hu (by
    change (1 : Matrix (Fin n) (Fin n) Q.x.K) * Q.entrywiseConjugate 1 = 1
    rw [conjMatrix_one₄, Matrix.one_mul])
  refine ⟨fun H p => (ent _ _).1 (H.2 _ _), fun H => ⟨h1, fun i j => (ent i j).2 ?_⟩⟩
  rcases lt_trichotomy i j with l | rfl | l
  · exact H ⟨(i, j), l⟩
  · simp [X_diag]
  · rw [X_tri Q b l, norm_zero]; exact (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le

variable (hd : ‖(2 : Q.x.K) * Q.δv‖ = SymplecticTransfer.qv Q.x.v ^ d)
include hd

theorem norm_iff (b : Q.y.K) (n : ℤ) : ‖b‖ ≤ SymplecticTransfer.qv Q.y.v ^ (n - d) ↔ ‖2 * Q.δv * Q.e.f b‖ ≤ SymplecticTransfer.qv Q.x.v ^ n := by
  rw [norm_mul, hd, norm_e, ← le_div_iff₀' (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _), ← zpow_sub₀ (SymplecticTransfer.residueCard_ne_zero₄ _), q_sq, sq_le_sq₀ (norm_nonneg _) (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le]

theorem triv_iff (n : ℤ) : Triv Q.Dy (n - d) ↔ Triv Q.Dx n := by
  have := LocalCorrespondence.KrasnerRootRange.charZero Q.x
  have E (z : Q.x.K) (b) (h : 2 * Q.δv * Q.e.f b = z - Q.σ z) : Q.Dx.ψ z = Q.Dy.ψ b := by
    obtain ⟨c, hc⟩ := (Q.fix (z - Q.δv * Q.e.f b)).1 (by rw [map_sub, map_mul, σδ, σe]; linear_combination h)
    rw [← add_eq_of_eq_sub hc, AddChar.map_add_eq_mul, Q.triv, one_mul, Q.psiF]; rfl
  refine ⟨fun h z l => ?_, fun h b l => ?_⟩
  · obtain ⟨b, hb⟩ := anti Q (z - Q.σ z) (by rw [map_sub, σσ, neg_sub])
    rw [eq_div_iff (two_δ_ne Q), mul_comm] at hb
    exact (E z b hb).trans (h b ((norm_iff Q hd b n).2 (by rw [hb]; exact SymplecticTransfer.norm_sub_le_of_le_local l (by rwa [norm_σ]))))
  · rw [← E (θ Q * (2 * Q.δv * Q.e.f b)) b (by simp only [map_mul, map_ofNat, σδ, σe]; linear_combination -(2 * Q.δv * Q.e.f b) * θ_tr Q)]
    exact h _ ((norm_mul_le_of_le (θ_le Q) ((norm_iff Q hd b n).1 l)).trans_eq (one_mul _))

theorem key' (μ : Fin n → ℤ) (b : Tri n → Q.y.K) (p : Tri n)
    (h : ∀ q, len q < len p → ‖X Q b q.1.1 q.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ q) :
    ‖X Q b p.1.1 p.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ p ↔ ‖b p - c Q b p‖ ≤ SymplecticTransfer.qv Q.y.v ^ (wt μ p - d) := by
  set r := SymplecticTransfer.qv Q.x.v ^ wt μ p with hr
  have r0 : 0 ≤ r := (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le
  have hT : ‖θ Q * (P Q b p + Q.σ (P Q b p))‖ ≤ r := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (θ_le Q)).trans ?_
    rw [trace_rec, norm_neg]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ r0 fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 ht
    have a1 := h ⟨(p.1.1, t), h1⟩ (by simp only [len]; have := p.2; omega)
    have a2 := h ⟨(t, p.1.2), h2⟩ (by simp only [len]; have := p.2; omega)
    rw [norm_mul, norm_σ]
    refine (mul_le_mul a1 a2 (norm_nonneg _) (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _).le).trans_eq ?_
    rw [← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ _), hr]
    congr 1
    simp [wt]
  rw [norm_iff Q hd, ← norm_neg (2 * Q.δv * _)]
  rw [X_eq]
  constructor
  · intro l
    have := SymplecticTransfer.norm_sub_le_of_le_local l hT
    rwa [add_sub_cancel_right] at this
  · exact fun l => SymplecticTransfer.norm_add_le_of_le_local l hT

theorem int_iff' (μ : Fin n → ℤ) (b : Tri n → Q.y.K) :
    (∀ p : Tri n, ‖X Q b p.1.1 p.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ p) ↔
      ∀ p, ‖b p - c Q b p‖ ≤ SymplecticTransfer.qv Q.y.v ^ (wt μ p - d) := by
  refine ⟨fun H p => (key' Q hd μ b p fun q _ => H q).1 (H p), fun H => ?_⟩
  suffices ∀ (L : ℕ) (p : Tri n), len p = L → ‖X Q b p.1.1 p.1.2‖ ≤ SymplecticTransfer.qv Q.x.v ^ wt μ p from
    fun p => this _ p rfl
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih => exact fun p hp => (key' Q hd μ b p fun q hq => ih _ (hp ▸ hq) q rfl).2 (H p)

theorem value' {m : ℕ} (μ : Fin (m + 1) → ℤ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) (a : Fin (m + 1) → Q.x.Kˣ)
    (hg : g = diagonal fun i => (a i).val) (hn : ∀ i, ‖(a i).val‖ = SymplecticTransfer.qv Q.x.v ^ (-μ i)) :
    (∫ b : Tri (m + 1) → Q.y.K,
        (if Q.InLocalSymmetricSpace (Q.act 1 (Q.unipotentQuotientRepresentative b * g)) ∧ ∀ i j, ‖Q.act 1 (Q.unipotentQuotientRepresentative b * g) i j‖ ≤ 1 then (1 : ℂ) else 0) *
          conj (Q.inertBaseUnipotentCharacter b) ∂Measure.pi fun _ => Q.Dy.dx) =
      if ∀ p : Tri (m + 1), p.1.1.val + 1 = p.1.2.val → Triv Q.Dx (wt μ p) then ∏ p, (ballVol Q.Dy (wt μ p - d) : ℂ) else 0 := by
  have _ : BorelSpace Q.y.K := ⟨rfl⟩
  have _ : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  let adj : Tri (m + 1) → Prop := fun p => p.1.1.val + 1 = p.1.2.val
  let f : Tri (m + 1) → Q.y.K → ℂ := fun p a =>
    if ‖a‖ ≤ SymplecticTransfer.qv Q.y.v ^ (wt μ p - d) then if adj p then conj (Q.Dy.ψ a : ℂ) else 1 else 0
  have hint : ∀ b : Tri (m + 1) → Q.y.K,
      (if Q.InLocalSymmetricSpace (Q.act 1 (Q.unipotentQuotientRepresentative b * g)) ∧ ∀ i j, ‖Q.act 1 (Q.unipotentQuotientRepresentative b * g) i j‖ ≤ 1 then (1 : ℂ) else 0) *
          conj (Q.inertBaseUnipotentCharacter b) = ∏ p, f p (b p - c Q b p) := by
    intro b
    by_cases H : ∀ p, ‖b p - c Q b p‖ ≤ SymplecticTransfer.qv Q.y.v ^ (wt μ p - d)
    · rw [if_pos ((act_diag' Q μ b g hg hn).2 ((int_iff' Q hd μ b).2 H)), one_mul]
      change conj (Circle.coeHom (Q.Dy.ψ (∑ p : Tri (m + 1), if adj p then b p else 0))) = _
      rw [ArtinGaloisProofs.InertUnramifiedVector.map_sum, map_prod, map_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [f, if_pos (H p)]
      by_cases hp : adj p
      · rw [if_pos hp, if_pos hp, c_adj Q b p hp, sub_zero]
        rfl
      · rw [if_neg hp, if_neg hp]; simp
    · rw [if_neg fun l => H ((int_iff' Q hd μ b).1 ((act_diag' Q μ b g hg hn).1 l)), zero_mul]
      push Not at H
      obtain ⟨p, hp⟩ := H
      exact (Finset.prod_eq_zero (Finset.mem_univ p) (if_neg (not_le.2 hp))).symm
  have mp : MeasurePreserving (fun (b : Tri (m + 1) → Q.y.K) p => b p - c Q b p)
      (Measure.pi fun _ => Q.Dy.dx) (Measure.pi fun _ => Q.Dy.dx) :=
    shear Q.Dy.dx len (c Q) (cont_c Q) (c_loc Q)
  have hm : ∀ p, Measurable (f p) := fun p => by
    refine Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet ?_ measurable_const
    by_cases hp : adj p
    · simp only [if_pos hp]
      exact (Complex.continuous_conj.comp (continuous_subtype_val.comp Q.Dy.cont)).measurable
    · simp only [if_neg hp]; exact measurable_const
  have hmH : Measurable fun t : Tri (m + 1) → Q.y.K => ∏ p, f p (t p) :=
    Finset.measurable_prod _ fun p _ => (hm p).comp (measurable_pi_apply p)
  rw [integral_congr_ae (Eventually.of_forall hint)]
  have t := integral_map (μ := Measure.pi fun _ : Tri (m + 1) => Q.Dy.dx) mp.measurable.aemeasurable
    (f := fun t : Tri (m + 1) → Q.y.K => ∏ p, f p (t p)) hmH.aestronglyMeasurable
  rw [mp.map_eq, integral_fintype_prod_eq_prod] at t
  rw [← t]
  refine (Finset.prod_congr rfl fun p _ => ball_int' Q.Dy (wt μ p - d) (adj p)).trans ?_
  rw [Fintype.prod_ite_zero]
  exact if_congr (forall₂_congr fun p _ => triv_iff Q hd _) rfl rfl

omit hd in
theorem modulus_half_eq_prod {m : ℕ} (μ : Fin (m + 1) → ℤ) : ArtinGalois.AutomorphicAnalyticInputs.dl Q.w (1 / 2) μ = ∏ p, (SymplecticTransfer.qv Q.y.v : ℂ) ^ wt μ p := by
  rw [ArtinGaloisProofs.InertUnramifiedVector.prod_zpow _ _ (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ _)), sum_wt, ArtinGalois.AutomorphicAnalyticInputs.dl, show RamanujanSelberg.q Q.w = _ from residueCard_eq_sq Q,
    ← Real.rpow_natCast_mul (SymplecticTransfer.residueCard_pos₃ _).le, ← Complex.ofReal_zpow, ← Real.rpow_intCast]
  congr 2; simp

end Val

open Val ArtinGaloisProofs.InertUnramifiedVector in
theorem exists_value (m : ℕ) : ∃ (t : Q.x.G (m + 1)) (c : ℂ), IsDiagonalNormalizingAddChar Q.w Q.Dx.ψ t ∧ (∀ i j, Q.σ (t.val i j) = t.val i j) ∧
    c ≠ 0 ∧ (ArtinGalois.EllipticWhittakerLocal.Unr G Q → t = 1 ∧ c = 1) ∧ ∀ μ : Fin (m + 1) → ℤ,
      c * Q.InertWhittakerOfTestFunction (fun s => if Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1 then 1 else 0) (cocharacterDiagonal Q.Dx μ * t) =
        if Antitone μ then ArtinGalois.AutomorphicAnalyticInputs.dl Q.w (1 / 2) μ else 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ‖(2 : Q.x.K) * Q.δv‖ = SymplecticTransfer.qv Q.x.v ^ d := SymplecticTransfer.exists_norm_zpow (two_δ_ne Q)
  obtain ⟨c, hc⟩ := exists_cond Q.Dx
  have q := SymplecticTransfer.residueCard_pos₃ Q.x.v
  let ν (i : Fin (m + 1)) : ℤ := i.val * c
  obtain ⟨a, ha⟩ : ∃ a : Fin (m + 1) → Q.x.Kˣ, ∀ i, (a i).val = Q.e.f (Q.Dy.ϖ ^ ν i).val := ⟨fun i => Units.map Q.e.f.toMonoidHom (Q.Dy.ϖ ^ ν i), fun _ => rfl⟩
  have na : ∀ i, ‖(a i).val‖ = SymplecticTransfer.qv Q.x.v ^ (-ν i) := fun i => by rw [ha, norm_e, norm_ϖ, q_sq]
  obtain ⟨t, ht⟩ : ∃ t : Q.x.G (m + 1), t.val = diagonal fun i => (a i).val := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (a i).isUnit)
  have step {i j : Fin (m + 1)} (h : i.val + 1 = j.val) : ν j = ν i + c := by simp [ν, ← h, add_mul]
  have C0 : ∏ p, (ballVol Q.Dy (wt ν p - d) : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => Complex.ofReal_ne_zero.2 (ballVol_eq _ _).1
  refine ⟨t, _, ⟨ht ▸ isDiag_diagonal _, fun i j h => ?_⟩, fun i j => ?_, inv_ne_zero C0, fun U => ?_, fun μ => ?_⟩
  · have n : ‖t.val i i * (t.val j j)⁻¹‖ = SymplecticTransfer.qv Q.x.v ^ c := by
      rw [ht, diagonal_apply_eq, diagonal_apply_eq, ← div_eq_mul_inv, norm_div, na, na, ← zpow_sub₀ q.ne', step h.symm]; simp
    have k := (hc (c + 1)).not.2 (by omega)
    unfold Triv at k
    push Not at k
    obtain ⟨z, l, ne⟩ := k
    refine ⟨fun y l => (hc c).2 le_rfl _ ((norm_mul_le_of_le n.le l).trans_eq (mul_one _)), z / (t.val i i * (t.val j j)⁻¹), ?_, ?_⟩
    · rw [norm_div, n, div_le_iff₀' (zpow_pos q _)]; exact l.trans_eq (zpow_add_one₀ q.ne' c)
    · rwa [mul_div_cancel₀ _ (norm_pos_iff.1 ((zpow_pos q c).trans_eq n.symm))]
  · rw [ht, diagonal_apply, apply_ite Q.σ, ha, σe, map_zero]
  · obtain ⟨h, z, l, ne⟩ := U.1
    have c0 : c = 0 := le_antisymm (not_lt.1 fun k => ne ((hc 1).2 k z (l.trans_eq (_root_.zpow_one _).symm)))
      ((hc 0).1 fun y l => h y (l.trans_eq (_root_.zpow_zero _)))
    have d0 : d = 0 := (zpow_eq_one_iff_right₀ q.le (SymplecticTransfer.one_lt_residueCard₇ _).ne').1 (hd.symm.trans (norm_two_δ Q U))
    have V : ballVol Q.Dy 0 = 1 := by rw [ballVol, additiveMeasure_eq_normalized_of_conductor_zero Q.Dy U.2, SymplecticTransfer.localVolume_ball]; simp
    exact ⟨Units.ext (by simp [ht, ha, ν, c0]), by simp [wt, ν, c0, d0, V]⟩
  rw [inv_mul_eq_iff_eq_mul₀ C0, mul_ite, mul_zero]
  refine (value' Q hd (μ + ν) (cocharacterDiagonal Q.Dx μ * t).val (fun i => Q.Dx.ϖ ^ μ i * a i) ?_ fun i => ?_).trans (if_congr ?_ ?_ rfl)
  · rw [Units.val_mul, ht]; exact diagonal_mul_diagonal _ _
  · rw [Units.val_mul, norm_mul, na, norm_ϖ, Pi.add_apply, neg_add, zpow_add₀ q.ne']
  · simp only [hc, wt, Pi.add_apply]
    refine ⟨fun h => Fin.antitone_iff_succ_le.2 fun i => ?_, fun h p e => by linarith [step e, h p.2.le]⟩
    linarith [step (i := i.castSucc) (j := i.succ) rfl, h ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩ rfl]
  · rw [modulus_half_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [show wt (μ + ν) p - d = wt ν p - d + wt μ p by simp only [wt, Pi.add_apply]; ring, (ballVol_eq _ _).2, Complex.ofReal_mul, Complex.ofReal_zpow]

end ArtinSoluble.X.OutI
