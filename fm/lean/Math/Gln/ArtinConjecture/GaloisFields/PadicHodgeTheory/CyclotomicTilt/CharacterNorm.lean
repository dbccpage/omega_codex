import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt.Basic
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTate
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Tilt
namespace ArtinGaloisProofs.CyclotomicTiltDivisibility
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem zetaRoot_eq_root (z : Fl p) (n : ℕ) : zr z n = rt n z := by
  unfold zr
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, tiltRoot_pow₂]

def z0 : Roots p := Classical.choice Disc.nonempty_roots

theorem isPrimitiveRoot_ee (n : ℕ) : IsPrimitiveRoot (ee (z0 (p := p)) ((p : ℚ_[p]) ^ n)⁻¹) (p ^ n) := by
  cases n with
  | zero =>
    have : ee (z0 (p := p)) 1 = 1 := (rootOfUnityChar_eq_one_iff _).2 (by simp)
    simp [this]
  | succ n => exact isPrimitiveRoot_ee_inv_prime_pow _ n

theorem exists_k {z : Fl p} (hz : IsZeta z) (n : ℕ) :
    ∃ k : ℕ, ((rt n z).untilt : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] (ee (z0 (p := p)) ((p : ℚ_[p]) ^ n)⁻¹) ^ k := by
  have h1 := (isPrimitiveRoot_ee (p := p) n).map_of_injective (algebraMap (Qp p) ℂ_[p]).injective
  have h2 : ((rt n z).untilt : ℂ_[p]) ^ p ^ n = 1 := by rw [← zetaRoot_eq_root]; exact (hz n).1
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one h2
  exact ⟨i, hi.symm⟩

theorem root_succ_pow₄ (z : Fl p) (n : ℕ) : rt (n + 1) z ^ p = rt n z := by
  apply (iterateFrobeniusEquiv (Fl p) p n).injective
  simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def, tiltRoot_pow₂, ← pow_mul, ← pow_succ']

theorem pow_modEq' {R : Type} [CommRing R] {ζ : R} {k : ℕ} (hk : 0 < k) (h : IsPrimitiveRoot ζ k) {a b : ℕ}
    (e : ζ ^ a = ζ ^ b) : a ≡ b [MOD k] := by
  obtain ⟨u, hu⟩ := h.isUnit hk.ne'
  have hu' : IsPrimitiveRoot u k := IsPrimitiveRoot.coe_units_iff.1 (hu ▸ h)
  have e' : u ^ a = u ^ b := Units.ext (by push_cast [hu]; exact e)
  rwa [pow_eq_pow_iff_modEq, ← hu'.eq_orderOf] at e'

def kk {z : Fl p} (hz : IsZeta z) (n : ℕ) : ℕ := (exists_k hz n).choose

theorem untilt_root_eq_algebraMap {z : Fl p} (hz : IsZeta z) (n : ℕ) :
    ((rt n z).untilt : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] (ee (z0 (p := p)) ((p : ℚ_[p]) ^ n)⁻¹) ^ kk hz n :=
  (exists_k hz n).choose_spec

theorem kk_succ_modEq {z : Fl p} (hz : IsZeta z) (n : ℕ) : kk hz (n + 1) ≡ kk hz n [MOD p ^ n] := by
  have pr := (isPrimitiveRoot_ee (p := p) (n + 1)).map_of_injective (algebraMap (Qp p) ℂ_[p]).injective
  set ζ := algebraMap (Qp p) ℂ_[p] (ee (z0 (p := p)) ((p : ℚ_[p]) ^ (n + 1))⁻¹) with hζ
  have e1 : ζ ^ p = algebraMap (Qp p) ℂ_[p] (ee (z0 (p := p)) ((p : ℚ_[p]) ^ n)⁻¹) := by
    rw [hζ, ← map_pow, rootOfUnityChar_pow]
    congr 2
    have : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
    field_simp
    ring
  have e2 : ((rt (n + 1) z).untilt : ℂ_[p]) ^ p = ((rt n z).untilt : ℂ_[p]) := by
    rw [← root_succ_pow₄ z n, map_pow]; push_cast; rfl
  have s1 : ζ ^ kk hz (n + 1) = ((rt (n + 1) z).untilt : ℂ_[p]) := (untilt_root_eq_algebraMap hz (n + 1)).symm
  have s2 : (ζ ^ p) ^ kk hz n = ((rt n z).untilt : ℂ_[p]) := by rw [e1]; exact (untilt_root_eq_algebraMap hz n).symm
  have e3 : ζ ^ (p * kk hz (n + 1)) = ζ ^ (p * kk hz n) := by
    rw [mul_comm p, pow_mul, s1, e2, ← s2, ← pow_mul, mul_comm]
  have e4 := pow_modEq' (pow_pos hp.out.pos _) pr e3
  rw [pow_succ'] at e4
  exact Nat.ModEq.mul_left_cancel' hp.out.ne_zero e4

theorem zetaExponent_modEq_of_le {z : Fl p} (hz : IsZeta z) {n n' : ℕ} (h : n ≤ n') : kk hz n' ≡ kk hz n [MOD p ^ n] := by
  induction n', h using Nat.le_induction with
  | base => rfl
  | succ n' hn ih => exact ((kk_succ_modEq hz n').of_dvd (pow_dvd_pow p hn)).trans ih

theorem norm_le_pow_iff_dvd' (x : ℤ_[p]) (n : ℕ) : ‖x‖ ≤ (p : ℝ) ^ (-n : ℤ) ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem norm_sub_le_of_modEq {a b n : ℕ} (h : a ≡ b [MOD p ^ n]) :
    ‖((a : ℤ_[p]) - b)‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_le_pow_iff_dvd']
  have h1 := Nat.modEq_iff_dvd.1 h.symm
  have h2 := (Int.castRingHom ℤ_[p]).map_dvd h1
  simpa using h2

theorem exists_u {z : Fl p} (hz : IsZeta z) : ∃ u : ℤ_[p], ∀ n, (p : ℤ_[p]) ^ n ∣ u - kk hz n := by
  have hc : CauchySeq (fun n => (kk hz n : ℤ_[p])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε
      (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_sub_le_of_modEq (zetaExponent_modEq_of_le hz hn)) ?_
    simpa [zpow_neg, zpow_natCast, inv_pow] using hN
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u, fun n => ?_⟩
  rw [← norm_le_pow_iff_dvd']
  have ht : Tendsto (fun n' => ‖(kk hz n' : ℤ_[p]) - kk hz n‖) atTop (𝓝 ‖u - kk hz n‖) :=
    (hu.sub_const _).norm
  exact le_of_tendsto ht (eventually_atTop.2 ⟨n, fun n' hn' => norm_sub_le_of_modEq (zetaExponent_modEq_of_le hz hn')⟩)

theorem exists_Z {z : Fl p} (hz : IsZeta z) : ∃ u : ℤ_[p], ‖u‖ = 1 ∧ z = zetaFlat (z0 (p := p)) (u : ℚ_[p]) := by
  obtain ⟨u, hu⟩ := exists_u hz
  refine ⟨u, ?_, ?_⟩
  · by_contra h
    have h1 : ‖u‖ < 1 := lt_of_le_of_ne u.norm_le_one h
    rw [PadicInt.norm_lt_one_iff_dvd] at h1
    have h2 : (p : ℤ_[p]) ∣ (kk hz 1 : ℤ_[p]) := by
      have := dvd_sub h1 (by simpa using hu 1)
      simpa using this
    rw [← PadicInt.norm_lt_one_iff_dvd] at h2
    have h3 : ‖((kk hz 1 : ℤ) : ℤ_[p])‖ < 1 := by simpa using h2
    rw [PadicInt.norm_int_lt_one_iff_dvd] at h3
    obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.1 h3
    have h4 := untilt_root_eq_algebraMap hz 1
    have h5 : (ee (z0 (p := p)) ((p : ℚ_[p]) ^ 1)⁻¹) ^ p = 1 := by
      simpa using (isPrimitiveRoot_ee (p := p) 1).pow_eq_one
    rw [hc, pow_mul, ← map_pow, h5, map_one, one_pow] at h4
    apply (hz 1).2 0 (by omega)
    change ((zr z 1).untilt : ℂ_[p]) ^ p ^ 0 = 1
    rw [zetaRoot_eq_root]; simpa using h4
  · apply tilt_ext_untilt_rt
    intro n
    apply Subtype.ext
    rw [untilt_rt_zetaFlat, untilt_root_eq_algebraMap hz n, ← map_pow, rootOfUnityChar_pow]
    congr 1
    obtain ⟨c, hc⟩ := hu n
    have hu' : (u : ℚ_[p]) = (kk hz n : ℚ_[p]) + (p : ℚ_[p]) ^ n * c := by
      have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hc
      push_cast at this
      linear_combination this
    have hp0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
    have e : (u : ℚ_[p]) / (p : ℚ_[p]) ^ n = (kk hz n : ℚ_[p]) * ((p : ℚ_[p]) ^ n)⁻¹ + (c : ℚ_[p]) := by
      rw [hu']; field_simp
    have hc1 : ee (z0 (p := p)) (c : ℚ_[p]) = 1 :=
      (rootOfUnityChar_eq_one_iff _).2 ((PadicInt.padic_norm_e_of_padicInt c).trans_le c.norm_le_one)
    rw [e, AddChar.map_add_eq_mul, hc1, mul_one]

def ZetaFlatScaledPower (u : ℤ_[p]) (a : ℚ_[p]) : Fl p := zetaFlat (z0 (p := p)) ((u : ℚ_[p]) * a)

theorem zetaFlatScaledPower_add (u : ℤ_[p]) (a b : ℚ_[p]) : ZetaFlatScaledPower u (a + b) = ZetaFlatScaledPower u a * ZetaFlatScaledPower u b := by
  unfold ZetaFlatScaledPower; rw [mul_add, AddChar.map_add_eq_mul]

theorem sigmaF_Zc_eq_Zc_chi_mul (u : ℤ_[p]) (g : Γ p) (a : ℚ_[p]) : σF g (ZetaFlatScaledPower u a) = ZetaFlatScaledPower u (chi g * a) := by
  unfold ZetaFlatScaledPower; rw [σF_zetaFlat]; ring_nf

theorem tiltNorm_galois_eq (g : Γ p) (x : Fl p) : nF (σF g x) = nF x := by
  unfold nF; rw [untilt_σF]
  change ‖σC g ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p])‖ = _
  exact norm_σC g _

theorem tiltNorm_zetaFlatScaledPower_sub_one (u : ℤ_[p]) (hu : ‖u‖ = 1) {a : ℚ_[p]} (ha : a ≠ 0) :
    nF (ZetaFlatScaledPower u a - 1) = rho p ^ ‖a‖⁻¹ := by
  have hu0 : (u : ℚ_[p]) ≠ 0 := by
    intro h; rw [← PadicInt.padic_norm_e_of_padicInt, h, norm_zero] at hu; exact zero_ne_one hu
  rw [← norm_algebraMap_tilt, map_sub, map_one, ZetaFlatScaledPower, ← zeta_apply, norm_zeta_sub_one _ (mul_ne_zero hu0 ha), norm_mul,
    PadicInt.padic_norm_e_of_padicInt, hu, one_mul]

end
end ArtinGaloisProofs.CyclotomicTiltDivisibility
