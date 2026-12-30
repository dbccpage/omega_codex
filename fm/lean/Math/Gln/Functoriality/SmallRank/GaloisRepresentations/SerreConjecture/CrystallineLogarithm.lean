import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.CrystallineCompatibleSystems
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.RankTwoSystems
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.LargeResidualImage
section
open Ideal PadicHodge
open scoped Nat
noncomputable section
namespace TotallyRealModularity.H.k
section
variable {R S : Type} [CommRing R] [CommRing S] (p : ℕ)
def IsScaledPadicLogarithm (x L : R) : Prop := ∀ n, (p : R) ^ (2 * n + 3) ∣ x ^ p ^ n - 1 - (p : R) ^ (n + 2) * L
variable {p} {x y L M : R}
theorem IsScaledPadicLogarithm.map (f : R →+* S) (h : IsScaledPadicLogarithm p x L) : IsScaledPadicLogarithm p (f x) (f L) := fun n => by
  simpa using map_dvd f (h n)
theorem IsScaledPadicLogarithm.mul (h : IsScaledPadicLogarithm p x L) (h' : IsScaledPadicLogarithm p y M) : IsScaledPadicLogarithm p (x * y) (L + M) := fun n => by
  obtain ⟨a, ha⟩ := h n
  obtain ⟨b, hb⟩ := h' n
  refine ⟨a + b + p * (L + p ^ (n + 1) * a) * (M + p ^ (n + 1) * b), ?_⟩
  rw [mul_pow, eq_add_of_sub_eq (eq_add_of_sub_eq ha), eq_add_of_sub_eq (eq_add_of_sub_eq hb)]
  ring
theorem IsScaledPadicLogarithm.uq (tf : ∀ z : R, p * z = 0 → z = 0) (hs : ∀ z : R, (∀ n, (p : R) ^ n ∣ z) → z = 0)
    (h : IsScaledPadicLogarithm p x L) (h' : IsScaledPadicLogarithm p x M) : L = M := by
  have c : ∀ (n : ℕ) (z : R), (p : R) ^ n * z = 0 → z = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun z e => ih z (tf _ (by linear_combination e))
  refine sub_eq_zero.1 (hs _ fun n => ?_)
  obtain ⟨a, ha⟩ := h n
  obtain ⟨b, hb⟩ := h' n
  exact ⟨p * (b - a), sub_eq_zero.1 (c (n + 2) _ (by linear_combination hb - ha))⟩
theorem exL [IsAdicComplete (span {(p : R)}) R] (h : (p : R) ^ 2 ∣ x - 1) :
    ∃ L u, IsScaledPadicLogarithm p x L ∧ IsUnit u ∧ (p : R) ^ 2 * L = (x - 1) * u := by
  obtain ⟨z, hz⟩ := h
  have st : ∀ (n : ℕ) (u : R), ∃ u', (p : R) ^ (n + 1) ∣ u' - u ∧ (x ^ p ^ n = 1 + (p : R) ^ (n + 2) * z * u →
      x ^ p ^ (n + 1) = 1 + (p : R) ^ (n + 3) * z * u') := fun n u => by
    obtain ⟨c, hc⟩ := sq_dvd_add_pow_sub_sub ((p : R) ^ (n + 2) * z * u) 1 p
    refine ⟨u + p ^ (n + 1) * (z * u ^ 2 * c), by simp, fun e => ?_⟩
    rw [pow_succ p, pow_mul, e]
    simp only [one_pow] at hc
    linear_combination hc
  choose f f1 f2 using st
  let u : ℕ → R := fun n => Nat.rec 1 f n
  have u1 : ∀ n, x ^ p ^ n = 1 + (p : R) ^ (n + 2) * z * u n := fun n => by
    induction n with
    | zero => simp only [u, Nat.rec_zero, pow_zero, pow_one]; linear_combination hz
    | succ n ih => exact f2 n _ ih
  obtain ⟨v, hv⟩ := prec_dvd (p : R) u fun n => (pow_dvd_pow _ n.le_succ).trans (f1 n _)
  have hv' : ∀ n, (p : R) ^ (n + 1) ∣ v - u n := fun n => by
    simpa using dvd_add (hv (n + 1)) (show _ ∣ u (n + 1) - u n from f1 n (u n))
  refine ⟨z * v, v, fun n => ?_, ?_, by rw [hz]; ring⟩
  · obtain ⟨c, hc⟩ := hv' n
    exact ⟨-(z * c), by rw [u1]; linear_combination -(p : R) ^ (n + 2) * z * hc⟩
  · simpa using unit_one_add (span {(p : R)}) (x := v - 1) (mem_span_singleton.2 (by simpa [u] using hv' 0))
end

variable {p : ℕ} [Fact p.Prime]
variable (p) in
abbrev iC : Ainf p →+* Acris p := algebraMap _ _
theorem acris_eq_zero_of_p_mul_eq_zero (z : Acris p) (h : p * z = 0) : z = 0 :=
  isCpl_cc_span_p.nzd (fun x e => Subtype.ext (by
    have hp : IsUnit (p : AinfP p) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := AinfP p) (p : Ainf p)
    exact hp.mul_right_eq_zero.1 (by simpa using congrArg Subtype.val e))) z (by simpa using h)
def IsOneModPFlat₂ (e : Fl p) : Prop := pb p ∣ e - 1
theorem IsOneModPFlat₂.mul {e e' : Fl p} (h : IsOneModPFlat₂ e) (h' : IsOneModPFlat₂ e') : IsOneModPFlat₂ (e * e') := by
  simpa [IsOneModPFlat₂, mul_sub] using dvd_add (h'.mul_left e) h
theorem IsOneModPFlat₂.pow {e : Fl p} (h : IsOneModPFlat₂ e) (n : ℕ) : IsOneModPFlat₂ (e ^ n) := h.trans (sub_one_dvd_pow_sub_one e n)
theorem levelCoprimality_iff_norm_sub_one_le {e : Fl p} : IsOneModPFlat₂ e ↔ nF (e - 1) ≤ ‖(p : ℂ_[p])‖ := by simpa [IsOneModPFlat₂] using pb_pow_dvd_iff_nF_le 1 (e - 1)
theorem IsOneModPFlat₂.σ {e : Fl p} (h : IsOneModPFlat₂ e) (g : Γ p) : IsOneModPFlat₂ (σF g e) := by
  rw [levelCoprimality_iff_norm_sub_one_le] at h ⊢
  rwa [← tiltNorm_galois₃ g, map_sub, map_one] at h
theorem levelCoprimality_of_untilt_eq_one {e : Fl p} (h : e.untilt = 1) : IsOneModPFlat₂ e := by
  rw [levelCoprimality_iff_norm_sub_one_le, coeff0_iff', h]; simp
theorem IsOneModPFlat₂.dvd {e : Fl p} (h : IsOneModPFlat₂ e) : (p : Acris p) ^ 2 ∣ iC p (tm e) ^ p ^ 2 - 1 := by
  obtain ⟨w, hw⟩ := h
  have hp := (Fact.out : p.Prime)
  obtain ⟨γ, hγ⟩ := ex_γ (θ_xi (p := p)) p
  have h1 : (p : Acris p) ∣ iC p (xi p) ^ p := by
    have := congrArg (cc p) hγ
    rw [map_mul, map_natCast, map_pow] at this
    exact this ▸ (Nat.cast_dvd_cast (Nat.dvd_factorial hp.pos le_rfl)).mul_right _
  have h2 : (p : Ainf p) ∣ tm e ^ p - 1 - (-xi p * tm w) ^ p := (p_dvd_iff _).2 (by
    rw [map_sub, map_sub, map_pow, map_pow, map_mul, map_neg, c0_xi, coeffZero_teichmuller, coeffZero_teichmuller, map_one, neg_neg, ← hw,
      sub_pow_char, one_pow, sub_self])
  have h3 := map_dvd (iC p) h2
  rw [map_natCast, map_sub, map_sub, map_pow, map_one, map_pow, map_mul, map_neg, mul_pow, neg_pow] at h3
  have h4 := dvd_sub_pow_of_dvd_sub (a := iC p (tm e) ^ p) (b := 1)
    (by simpa using dvd_add h3 ((h1.mul_left ((-1) ^ p)).mul_right (iC p (tm w) ^ p))) 1
  simpa [← pow_mul, sq] using h4
def lam (e : Fl p) : Acris p := Classical.epsilon (IsScaledPadicLogarithm p (iC p (tm e) ^ p ^ 2))
theorem IsOneModPFlat₂.ex {e : Fl p} (h : IsOneModPFlat₂ e) : IsScaledPadicLogarithm p (iC p (tm e) ^ p ^ 2) (lam e) :=
  have := acris_isAdicComplete_span_p (p := p); Classical.epsilon_spec ((exL h.dvd).imp fun _ ⟨_, a⟩ => a.1)
theorem IsOneModPFlat₂.eq {e : Fl p} (h : IsOneModPFlat₂ e) {L} (a : IsScaledPadicLogarithm p (iC p (tm e) ^ p ^ 2) L) : lam e = L :=
  h.ex.uq acris_eq_zero_of_p_mul_eq_zero (fun _ => C_haus) a
theorem lam_mul {e e' : Fl p} (h : IsOneModPFlat₂ e) (h' : IsOneModPFlat₂ e') : lam (e * e') = lam e + lam e' :=
  (h.mul h').eq (by simpa only [tiltTeichmuller_mul, map_mul, mul_pow] using h.ex.mul h'.ex)
theorem lam_pow {e : Fl p} (h : IsOneModPFlat₂ e) (n : ℕ) : lam (e ^ n) = n * lam e := by
  induction n with
  | zero => simpa using lam_mul (h.pow 0) (h.pow 0)
  | succ n ih => rw [pow_succ, lam_mul (h.pow n) h, ih]; push_cast; ring
theorem lam_σ {e : Fl p} (h : IsOneModPFlat₂ e) (g : Γ p) : extA (good_σ g) (lam e) = lam (σF g e) :=
  ((h.σ g).eq (by simpa only [map_pow, ainfExtension_algebraMap_of_good, galois_teichmuller_ainf] using h.ex.map (extA (good_σ g)))).symm
theorem lam_unit {e : Fl p} (h : e.untilt = 1) (h1 : e ≠ 1) : IsUnit (algebraMap _ (Bcris p) (lam e)) := by
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨L, u, a, b, c⟩ := exL (levelCoprimality_of_untilt_eq_one h).dvd
  have m : iC p (tm e) ^ p ^ 2 - 1 ∈ muMon p := ⟨tm (e ^ p ^ 2) - 1, Submonoid.subset_closure
    ⟨_, by rw [map_pow, h, one_pow], fun z => h1 (by rw [← tiltRoot_apply_pow 2 e, z, map_one]), rfl⟩, by simp [tiltTeichmuller_pow]⟩
  have := (IsLocalization.map_units (Bcris p) ⟨_, m⟩).mul (b.map (algebraMap _ (Bcris p)))
  rw [← map_mul, ← c, map_mul] at this
  exact (levelCoprimality_of_untilt_eq_one h).eq a ▸ isUnit_of_mul_isUnit_right this
theorem unit_of {e : Fl p} (h : e.untilt = 1) : IsUnit e := (integerTilt_isUnit_iff_tiltNorm_eq_one e).2 (by simp [nF, h])
theorem lam_eq {ε e : Fl p} (h1 : ε.untilt = 1) (a : ℤ_[p]) (h : ∀ k : ℕ,
    (rt k e).untilt = (rt k ε).untilt ^ (PadicInt.toZModPow k a).val) :
    lam e = iC p (algebraMap _ _ a) * lam ε := by
  refine sub_eq_zero.1 (C_haus fun k => ?_)
  obtain ⟨u, hu⟩ := (unit_of h1).exists_right_inv
  set n := (PadicInt.toZModPow k a).val with hn
  have h2 : (rt k (e * u ^ n)).untilt = 1 := by
    rw [map_mul, map_mul, h, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← mul_pow, hu]; simp
  have h3 : e = ε ^ n * rt k (e * u ^ n) ^ p ^ k := by
    rw [tiltRoot_pow₂, mul_left_comm, ← mul_pow, hu]; simp
  have h4 : a - n ∈ RingHom.ker (PadicInt.toZModPow k) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, mem_span_singleton] at h4
  obtain ⟨c, hc⟩ := h4
  rw [h3, lam_mul ((levelCoprimality_of_untilt_eq_one h1).pow _) ((levelCoprimality_of_untilt_eq_one h2).pow _), lam_pow (levelCoprimality_of_untilt_eq_one h1), lam_pow (levelCoprimality_of_untilt_eq_one h2),
    sub_eq_iff_eq_add'.1 hc]
  exact ⟨lam (rt k (e * u ^ n)) - iC p (algebraMap _ _ c) * lam ε, by
    simp only [map_add, map_mul, map_pow, map_natCast]; push_cast; ring⟩
theorem exists_pow_levelCoprimality {x : Fl p} (hx : nF x = 1) : ∃ M, 0 < M ∧ IsOneModPFlat₂ (x ^ M) := by
  obtain ⟨r, ⟨n, hn, e⟩, hr⟩ := exists_residue_rep_tiltNorm_sub_lt_one x
  have hp := (Fact.out : p.Prime)
  have q1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.one_lt
  have r0 : r ≠ 0 := fun z => by simp [z, hx] at hr
  have r1 : r ^ (p ^ n - 1) = 1 := mul_right_cancel₀ r0 (by rw [← pow_succ, Nat.sub_add_cancel q1.le, e, one_mul])
  obtain ⟨N, hN⟩ := exists_pb_dvd_pow_of_nF_lt_one hr
  refine ⟨(p ^ n - 1) * p ^ N, Nat.mul_pos (by omega) (pow_pos hp.pos _), hN.trans ?_⟩
  have : x ^ ((p ^ n - 1) * p ^ N) - 1 = (x ^ (p ^ n - 1) - r ^ (p ^ n - 1)) ^ p ^ N := by
    rw [sub_pow_char_pow, r1, one_pow, pow_mul]
  rw [this]
  exact (pow_dvd_pow _ (self_le_prime_pow N)).trans (pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow _ _ _) _)
theorem per {ε x : Fl p} (h1 : ε.untilt = 1) (hx : nF x = 1) : ∃ (M : ℕ) (L : Acris p), 0 < M ∧
    ∀ (g : Γ p) (a : ℤ_[p]), (∀ k, σO g (rt k x).untilt =
      (rt k ε).untilt ^ (PadicInt.toZModPow k a).val * (rt k x).untilt) →
    extA (good_σ g) L = L + M * (iC p (algebraMap _ _ a) * lam ε) := by
  obtain ⟨M, hM, s⟩ := exists_pow_levelCoprimality hx
  obtain ⟨u, hu⟩ := ((integerTilt_isUnit_iff_tiltNorm_eq_one x).2 hx).exists_right_inv
  refine ⟨M, lam (x ^ M), hM, fun g a h => ?_⟩
  have h2 : ∀ k, (rt k (σF g x * u)).untilt = (rt k ε).untilt ^ (PadicInt.toZModPow k a).val := fun k => by
    rw [map_mul, map_mul, rt_galois_comm, untilt_σF, h, mul_assoc, ← map_mul, ← map_mul, hu]; simp
  have h3 : IsOneModPFlat₂ (σF g x * u) := levelCoprimality_of_untilt_eq_one (by simpa [tiltRoot_zero, h1] using h2 0)
  rw [lam_σ s, map_pow, show σF g x = x * (σF g x * u) by rw [mul_left_comm, hu, mul_one], mul_pow,
    lam_mul s (h3.pow M), lam_pow h3, lam_eq h1 a h2]
end TotallyRealModularity.H.k
end
end
section
open Ideal PadicHodge PadicHodge.W PadicHodge.G Matrix
open scoped TensorProduct
noncomputable section
namespace TotallyRealModularity.H.k
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {ρ : LRep p 2}
theorem tilt {y : ℕ → Qp p} (h : ∀ n, y (n + 1) ^ p = y n) (h0 : ‖y 0‖ = 1) :
    ∃ x : Fl p, nF x = 1 ∧ ∀ n, ((rt n x).untilt : ℂ_[p]) = y n := by
  have hn : ∀ n, ‖y n‖ = 1 := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [← h, norm_pow] at ih
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 ih
  obtain ⟨x, hx⟩ := ex_seq (p := p) (fun n => ⟨y n, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [PadicComplex.norm_extends, hn])⟩)
    fun n => Subtype.ext (by
      change ((y (n + 1) : Qp p) : ℂ_[p]) ^ p = y n
      rw [PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, h])
  refine ⟨x, ?_, fun n => by rw [hx]⟩
  rw [nF, ← tiltRoot_zero x, hx, PadicComplex.norm_extends, h0]
theorem act_tilt {ζ y : ℕ → Qp p} {ε x : Fl p} (h : ∀ n, ((rt n ε).untilt : ℂ_[p]) = ζ n)
    (h' : ∀ n, ((rt n x).untilt : ℂ_[p]) = y n) {g : Γ p} {k m : ℕ} (e : g (y k) = ζ k ^ m * y k) :
    σO g (rt k x).untilt = (rt k ε).untilt ^ m * (rt k x).untilt := Subtype.ext (by
  change σC g ((rt k x).untilt : ℂ_[p]) = _
  push_cast
  rw [h, h', σC_coe, e]
  simp only [PadicComplex.coe_eq, map_mul, map_pow])
theorem tmap_tmul_acris (g : Γ p) (a : Qp p) (L : Acris p) :
    algClosureTensorMap (σB g) (a ⊗ₜ[ℤ_[p]] cB L) = a ⊗ₜ[ℤ_[p]] cB (extA (good_σ g) L) := by
  simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, σB, extendBcris_acrisToBcris]; rfl
theorem tmul_acris_padicInt_mul (a : Qp p) (z : ℤ_[p]) (L : Acris p) : a ⊗ₜ[ℤ_[p]] cB (iC p (algebraMap _ _ z) * L) =
    algebraMap (Qp p) _ (a * algebraMap _ _ z) * (1 : Qp p) ⊗ₜ[ℤ_[p]] cB L := by
  rw [map_mul, show cB (iC p (algebraMap _ _ z)) = algebraMap _ _ z from rfl, ← Algebra.smul_def,
    ← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.smul_def]
  simp [mul_comm]
theorem mat {K T : Type} [Field K] [CommRing T] [Algebra K T] (τ : Tˣ) (b : T) : ∃ W : GL (Fin 2) T,
    ∀ (s : T →ₐ[K] T) (c e : K), e ≠ 0 → s τ = algebraMap K T e * τ → s b = b + algebraMap K T c * τ →
      !![1, c * e⁻¹; 0, e⁻¹].map (algebraMap K T) * W.val.map s = W.val := by
  refine ⟨⟨!![1, -b; 0, τ.val], !![1, b * τ⁻¹.val; 0, τ⁻¹.val], ?_, ?_⟩, fun s c e e0 h1 h2 => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply]
  · have u : algebraMap K T e⁻¹ * algebraMap K T e = 1 := by rw [← map_mul, inv_mul_cancel₀ e0, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, h1, h2]
    · linear_combination algebraMap K T c * τ * u
    · linear_combination τ * u
theorem crys (hρ : IsRepL H ρ) {I : Type} [Fintype I] {ζ : ℕ → Qp p} {y : I → ℕ → Qp p} {κ : I → Γ p → ℤ_[p]}
    {a : I → Qp p} (z0 : ζ 0 = 1) (z1 : ζ 1 ≠ 1) (hz : ∀ n, ζ (n + 1) ^ p = ζ n)
    (hy : ∀ i n, y i (n + 1) ^ p = y i n) (y0 : ∀ i, ‖y i 0‖ = 1)
    (hκ : ∀ i, ∀ g ∈ H, ∀ n, g (y i n) = ζ n ^ (PadicInt.toZModPow n (κ i g)).val * y i n)
    (e : ∀ g ∈ H, (ρ g).val = !![1, (∑ i, a i * algebraMap _ _ (κ i g)) * (epsL g : Qp p)⁻¹; 0, (epsL g : Qp p)⁻¹]) :
    Crys H ρ := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨ε, -, hε⟩ := tilt hz (by rw [z0, norm_one])
  have e1 : ε.untilt = 1 := Subtype.ext ((hε 0).trans (by rw [z0]; rfl))
  have e2 : ε ≠ 1 := fun c => z1 (coe_inj ((hε 1).symm.trans (by simp [c, PadicComplex.coe_eq])))
  choose x x1 x2 using fun i => tilt (hy i) (y0 i)
  choose M L M0 hL using fun i => per e1 (x1 i)
  obtain ⟨τ, hτ⟩ := (lam_unit e1 e2).map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  replace hτ : τ.val = (1 : Qp p) ⊗ₜ[ℤ_[p]] cB (lam ε) := hτ
  have zp : ∀ n, ζ n ^ p ^ n = 1 := fun n => by
    induction n with
    | zero => simpa using z0
    | succ n ih => rw [pow_succ', pow_mul, hz, ih]
  have t1 : ∀ g, algClosureTensorMap (σB g) τ.val = algebraMap (Qp p) _ (epsL g) * τ := fun g => by
    have : ∀ i, NeZero ((p ^ i : ℕ) : Qp p) := fun i => ⟨by exact_mod_cast pow_ne_zero _ hp.ne_zero⟩
    rw [hτ, tmap_tmul_acris, lam_σ (levelCoprimality_of_untilt_eq_one e1), lam_eq e1 (cyclotomicCharacter (Qp p) p g.toRingEquiv).val, tmul_acris_padicInt_mul, one_mul]
    · rfl
    · intro k
      rw [rt_galois_comm, untilt_σF]
      refine Subtype.ext ?_
      change σC g ((rt k ε).untilt : ℂ_[p]) = _
      push_cast
      rw [hε, σC_coe, show g (ζ k) = _ from cyclotomicCharacter.spec p g.toRingEquiv _ (zp k)]
      simp only [PadicComplex.coe_eq, map_pow]
  obtain ⟨b, hb⟩ : ∃ b : Qp p ⊗[ℤ_[p]] Bcris p, ∀ g ∈ H,
      algClosureTensorMap (σB g) b = b + algebraMap (Qp p) _ (∑ i, a i * algebraMap _ _ (κ i g)) * τ := by
    refine ⟨∑ i, (a i / M i) ⊗ₜ cB (L i), fun g hg => ?_⟩
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (M i : Qp p) ≠ 0 := by exact_mod_cast (M0 i).ne'
    rw [tmap_tmul_acris, hL i g _ fun k => act_tilt hε (x2 i) (hκ i g hg k), map_add, TensorProduct.tmul_add, ← mul_assoc,
      ← map_natCast (iC p), ← map_natCast (algebraMap ℤ_[p] (Ainf p)), ← map_mul, ← map_mul, tmul_acris_padicInt_mul, hτ,
      map_mul (algebraMap ℤ_[p] (Qp p)), map_natCast, ← mul_assoc, div_mul_cancel₀ _ this]
  obtain ⟨W, hW⟩ := mat (K := Qp p) τ b
  exact ⟨hρ, W, fun g hg => by rw [act, e g hg, hW _ _ _ (epsL g).ne_zero (t1 g) (hb g hg)]⟩
theorem hasHodgeTateWeights_kummerExtension (hρ : Crys H ρ) {c : Γ p → Qp p}
    (e : ∀ g ∈ H, (ρ g).val = !![1, c g; 0, (epsL g : Qp p)⁻¹]) :
    HasHT H ρ 1 (Finset.univ.val.map fun i : Fin 2 => (i.val : ℤ)) := by
  obtain ⟨a, ha⟩ := (isHodgeTateLocal_iff_exists_hodgeTateBasis.1 (isHodgeTateLocal_of_deRham (deRham_of_crystalline hρ))).2 1
  have r := ha.has hρ.1
  obtain ⟨U, A, hU, h⟩ := ha
  have T : ∀ (x : ℂ_[p]) (m : ℤ), x ≠ 0 → (∀ g ∈ H ⊓ U, (eC g)⁻¹ * σC g x * eC g ^ m = x) → m = 1 := fun x m h0 h =>
    by_contra fun c => h0 ((tate _ (hρ.1.1.inter hU) x).2 (1 - m) (by omega) fun g hg => by
      have := cyclotomicCharacter_padicComplex_ne_zero g
      rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ this, zpow_one]
      conv_rhs => rw [← h g hg]
      have := zpow_ne_zero m this
      field_simp)
  have ce : ∀ g, cI 1 (epsL g : Qp p)⁻¹ = (eC g)⁻¹ := fun g => by rw [map_inv₀]; rfl
  have d : a 0 + a 1 = 1 := T A.val.det _ A.det_ne_zero fun g hg => by
    have := congrArg det (h g hg.2)
    rw [det_mul, det_mul, det_diagonal, e g hg.1, Fin.prod_univ_two, ← zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g)] at this
    erw [← RingHom.map_det, ← RingHom.map_det] at this
    rwa [det_fin_two_of, one_mul, mul_zero, sub_zero, ce] at this
  have l : ∀ j, A.val 1 j ≠ 0 → a j = 1 := fun j z => T _ _ z fun g hg => by
    have := congrFun (congrFun (h g hg.2) 1) j
    rw [mul_diagonal, e g hg.1] at this
    simpa [mul_apply, ← ce] using this
  convert r using 1
  have : (a 0 = 0 ∧ a 1 = 1) ∨ (a 0 = 1 ∧ a 1 = 0) := by
    by_cases z : A.val 1 0 = 0
    · have := l 1 fun z' => A.det_ne_zero (by simp [det_fin_two, z, z'])
      omega
    · have := l 0 z
      omega
  rcases this with ⟨s, t⟩ | ⟨s, t⟩ <;> simp [s, t, List.Perm.swap]
end TotallyRealModularity.H.k
end
end
section

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace TotallyRealModularity.GoodModelsOverDVR

theorem q_eq {F : Fld} [NumberField F] {P : Ideal Zb} {v : HeightOneSpectrum (𝓞 F)}
    (e : v.asIdeal = P.under (𝓞 F)) : RamanujanSelberg.q v = (qN F P : ℝ) := by
  rw [RamanujanSelberg.q, e, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

theorem frobPoly_ne (F : Fld) (u : ℕ) (P : Ideal Zb) (c : ℂ) : RankTwoAutomorphy.frobPoly F u P c ≠ 0 := by
  intro h
  have e : (RankTwoAutomorphy.frobPoly F u P c).coeff 2 = 1 := by
    simp only [RankTwoAutomorphy.frobPoly, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  simp [h] at e

theorem finrank_of {F K : Fld} [NumberField F] (le : F ≤ K) (h : F.relfinrank K = 2) :
    Module.finrank ℚ K = 2 * Module.finrank ℚ F := by
  rw [← IntermediateField.finrank_bot_mul_relfinrank le, h, mul_comm]

theorem hecke_eq {F : Fld} [NumberField F] {u : ℕ} {P : Ideal Zb} {v : HeightOneSpectrum (𝓞 F)}
    (e : v.asIdeal = P.under (𝓞 F)) {α β c : ℂ} (h1 : α * β = 1)
    (h2 : (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ u * (α + β) = c) :
    RankTwoAutomorphy.satakeHeckePolynomialNat u v {α, β} = RankTwoAutomorphy.frobPoly F u P c := by
  have hs : ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ u) ^ 2 = (qN F P : ℂ) ^ u := by
    rw [← pow_mul, mul_comm, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by rw [q_eq e]; positivity), q_eq e]
    simp
  set s : ℂ := (Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ u with hsd
  have h3 : s * α * (s * β) = (qN F P : ℂ) ^ u := by
    rw [← hs]; linear_combination s ^ 2 * h1
  simp only [RankTwoAutomorphy.satakeHeckePolynomialNat, RankTwoAutomorphy.frobPoly, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, ← hsd, ← h2, ← h3]
  simp only [C_mul, C_add]
  ring

end TotallyRealModularity.GoodModelsOverDVR

namespace TotallyRealModularity.G

theorem automorphy_statement_transfer (h : FontaineMazurStatements.CompatibleSystemModularityParallel) : RankTwoAutomorphy.AutomorphyRankTwoSystem := by
  intro F M N _ _ _ _ u B a hu hpure hcm ⟨C, hC⟩ σ
  obtain ⟨φ, c, i, B', hB⟩ := h u F M N (fun P => (a P : M)) B C hu (fun P => (a P).isIntegral_coe)
    (fun P hP hO σ α e => hpure P hP hO σ α ((mem_roots (GoodModelsOverDVR.frobPoly_ne _ _ _ _)).2 (by
      simpa [RankTwoAutomorphy.frobPoly, IsRoot] using e)))
    (fun ⟨K, le, d, B', hK⟩ => hcm ⟨K, le, GoodModelsOverDVR.finrank_of le d, B', fun P hP hO hs =>
      RingOfIntegers.ext (by simpa using hK P hP hO hs)⟩)
    (fun l _ lam hl hs => by
      obtain ⟨r, R⟩ := hC l hl hs lam
      exact ⟨r, R.rep, R.det, fun P hP hO hl => ⟨R.unr P hP hO hl, R.tr P hP hO hl⟩, R.ine, fun P hP hl j hj =>
        ⟨(R.crys P hP hl j hj).1, (PadicHodge.local_admissibility_laws l).cris_dR _ _ _ (R.crys P hP hl j hj).1, (R.crys P hP hl j hj).2⟩⟩)
    σ
  refine ⟨φ, c, fun τ => ?_, B', fun P v a' b e => ?_⟩
  · simpa [neg_div] using i τ
  · obtain ⟨α, β, s, t, w⟩ := hB P v a' b e
    exact ⟨{α, β}, s, GoodModelsOverDVR.hecke_eq e t w⟩

end TotallyRealModularity.G
end
end
section

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace TotallyRealModularity.PrimeFieldDeRhamLemmas
variable {p : ℕ} [Fact p.Prime]

theorem p_zero : ((p : ℕ) : ladicResidueField p) = 0 := by
  rw [← map_natCast (IsLocalRing.residue (LadicAlgClValuationRing p)), IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  show Valued.v ((p : ℕ) : Ql p) < 1
  rw [PadicAlgCl.valuation_p]
  have := (Fact.out : p.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)

def fpField (p : ℕ) [Fact p.Prime] : Subfield (ladicResidueField p) :=
  { RankTwoAutomorphy.residuePrimeField p with
    inv_mem' := by
      rintro _ ⟨a, rfl⟩
      by_cases h : (p : ℤ) ∣ a
      · obtain ⟨b, rfl⟩ := h
        exact ⟨0, by simp⟩
      · have c : IsCoprime a (p : ℤ) :=
          (((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd).2 h).symm
        obtain ⟨s, t, e⟩ := c
        have e' := congrArg (Int.cast : ℤ → ladicResidueField p) e
        push_cast at e'
        rw [p_zero, mul_zero, add_zero] at e'
        exact ⟨s, by simpa using (eq_inv_of_mul_eq_one_left e')⟩ }

theorem mem_fp {x : ladicResidueField p} : x ∈ (⊥ : Subfield (ladicResidueField p)) ↔ x ∈ RankTwoAutomorphy.residuePrimeField p :=
  ⟨fun h => (bot_le : (⊥ : Subfield (ladicResidueField p)) ≤ fpField p) h, by
    rintro ⟨a, rfl⟩
    simp⟩

theorem deRham_of_crystalline_restrict {F F' : Fld} [NumberField F] (le : F ≤ F') {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (hr : IsRep F (gen r))
    {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P) (c : IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j (gen r))) :
    IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) := by
  have o : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) :=
    ⟨LarsenPink.isOpen_localGaloisSubgroup hj F, fun a ha b hb => by
      simp only [pullbackToLocalGalois, map_mul]; exact hr.1 _ ha.2 _ hb.2,
      hr.2.comp (LarsenPink.res_cont j).continuousOn fun _ a => a.2⟩
  exact ((PadicHodge.local_admissibility_laws p).desc 2 (localGaloisSubgroup j F P) (localGaloisSubgroup j F' P) _ (fun g hg => ⟨hg.1, fun x => hg.2 ⟨x, le x.2⟩⟩) o).1
    ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ c)

end TotallyRealModularity.PrimeFieldDeRhamLemmas

namespace TotallyRealModularity.G

theorem automorphyBigResidualImage_of_fontaineMazur (h : FontaineMazurStatements.FontaineMazurParallelWeight) : RankTwoAutomorphy.AutomorphyBigResidualImage := by
  intro p u _ F _ _ ι r hp hu hpu hrep hunr hodd hdet hfin hpcr norms_le_uniformBound
  have g : FontaineMazurStatements.IsGeometricParallelWeight u F r := ⟨hrep, hunr, fun c ⟨ψ, hc⟩ => hodd ψ c hc, hdet, hfin, fun P hP hl => by
    obtain ⟨⟨F', le, fd, c⟩, w⟩ := hpcr P hP hl
    exact ⟨⟨F', le, fd, c⟩, fun j hj => ⟨PrimeFieldDeRhamLemmas.deRham_of_crystalline_restrict le hrep hj (c j hj), w j hj⟩⟩⟩
  have l : FontaineMazurStatements.HasLargeImageOverPrimeField F (red r) := by
    obtain ⟨Y, h1, h2⟩ := norms_le_uniformBound
    refine ⟨Y⁻¹, fun a ha i j => ?_, fun s d e => ?_⟩
    · rw [inv_inv]; exact PrimeFieldDeRhamLemmas.mem_fp.2 (h1 a ha i j)
    · rw [inv_inv]; exact h2 s (fun i j => PrimeFieldDeRhamLemmas.mem_fp.1 (e i j)) d
  obtain ⟨φ, c, i, B, hB⟩ := h p u F ι r hp hu hpu g l
  refine ⟨φ, c, fun τ => ?_, B, fun P v a b e => ?_⟩
  · simpa [neg_div] using i τ
  · obtain ⟨m, s, t⟩ := hB P v a b e
    exact ⟨m, s, t⟩

end TotallyRealModularity.G
end
end
