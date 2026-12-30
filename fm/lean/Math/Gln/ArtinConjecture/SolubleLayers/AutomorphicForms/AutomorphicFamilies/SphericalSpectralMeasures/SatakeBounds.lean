import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.InverseRootsEigenvalue
noncomputable section
namespace ArtinSoluble.X.Fr.SphericalSpectralMeasure
open NumberField Finset
open scoped Classical
variable {n : ℕ}

def es (t : Fin n → ℂ) (j : ℕ) : ℂ := ∑ S ∈ powersetCard j univ, ∏ i ∈ S, t i

theorem elementarySymm_zero (t : Fin n → ℂ) : es t 0 = 1 := by simp [es]
theorem elementarySymm_top (t : Fin n → ℂ) : es t n = ∏ i, t i := by
  rw [es, show powersetCard n (univ : Finset (Fin n)) = {univ} by simpa using powersetCard_self (univ : Finset (Fin n)),
    sum_singleton]

theorem prod_one_add_eq_sum_elementarySymm (t : Fin n → ℂ) (z : ℂ) : ∏ i, (1 + z * t i) = ∑ j ∈ range (n + 1), z ^ j * es t j := by
  rw [prod_one_add, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j _ => ?_
  rw [es, mul_sum]
  exact sum_congr rfl fun S hS => by rw [prod_mul_distrib, prod_const, (mem_powersetCard.1 hS).2]

open Polynomial in
theorem exists_elementarySymm_eq (e : ℕ → ℂ) (h : e 0 = 1) : ∃ t : Fin n → ℂ, ∀ j ≤ n, es t j = e j := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ[X], ∀ i, p.coeff i = if i < n + 1 then (-1) ^ (n - i) * e (n - i) else 0 :=
    ⟨∑ i ∈ range (n + 1), monomial i ((-1) ^ (n - i) * e (n - i)), fun i => by simp [coeff_monomial]⟩
  have h1 : p.coeff n = 1 := by simp [hp, h]
  have hd : p.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.2 fun i hi => by rw [hp, if_neg (by omega)]) (by simp [h1])
  have hc : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have key : ∀ (M : Multiset ℂ) (m : ℕ), M.card = m → ∃ t : Fin m → ℂ, univ.val.map t = M := by
    rintro ⟨l⟩ _ rfl
    exact ⟨l.get, (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩
  obtain ⟨t, ht⟩ := key _ _ (hc.trans hd)
  refine ⟨t, fun j hj => ?_⟩
  have := coeff_eq_esymm_roots_of_card hc (k := n - j) (by omega)
  rw [leadingCoeff, hd, h1, hp, if_pos (by omega), Nat.sub_sub_self hj, one_mul, ← ht, esymm_map_val] at this
  exact (mul_left_cancel₀ (by simp) this).symm

theorem powerSum_eq_of_elementarySymm_eq {t t' : Fin n → ℂ} (h : ∀ j ≤ n, es t j = es t' j) (m : ℕ) : ∑ i, t i ^ m = ∑ i, t' i ^ m := by
  have : univ.val.map t = univ.val.map t' := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (univ.val.map t),
      ← Polynomial.roots_multiset_prod_X_sub_C (univ.val.map t'), Multiset.prod_X_sub_X_eq_sum_esymm,
      Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, card_val, card_univ, Fintype.card_fin, esymm_map_val]
    unfold es at h
    exact congrArg _ (sum_congr rfl fun j hj => by rw [h j (mem_range_succ_iff.1 hj)])
  simpa only [Multiset.map_map, Function.comp_def, sum_map_val] using
    congrArg (fun M : Multiset ℂ => (M.map (· ^ m)).sum) this

theorem pow_lt_two {x : ℝ} (h0 : 0 ≤ x) (h : x ^ 2 * 2 ^ (n + 1) ≤ 1) : (x + 1) ^ n < 2 := by
  have key : ∀ b : ℝ, 0 ≤ b ∧ 1 ≤ b ^ 2 * 2 ^ (n + 1) ∧ (b + 1) ^ n < 2 → (x + 1) ^ n < 2 := fun b ⟨b0, b1, b2⟩ => by
    have : x ≤ b := le_of_sq_le_sq (le_of_mul_le_mul_right (h.trans b1) (by positivity)) b0
    exact lt_of_le_of_lt (by gcongr) b2
  rcases lt_or_ge n 5 with hn | hn
  · interval_cases n
    exacts [key 1 (by norm_num), key (1 / 2) (by norm_num), key (2 / 5) (by norm_num), key (1 / 4) (by norm_num),
      key (9 / 50) (by norm_num)]
  have a : ∀ m : ℕ, 5 ≤ m → 64 * m ^ 2 ≤ 25 * 2 ^ (m + 1) := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ 2]; nlinarith
  have a' : (64 : ℝ) * n ^ 2 ≤ 25 * 2 ^ (n + 1) := by exact_mod_cast a n hn
  have b : n * x ≤ 5 / 8 := le_of_sq_le_sq (by linarith [mul_le_mul_of_nonneg_left a' (sq_nonneg x)]) (by norm_num)
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans_lt ?_
  rw [← Real.exp_nat_mul, ← Real.lt_log_iff_exp_lt two_pos]
  linarith [Real.log_two_gt_d9]

theorem root_le {t t' : Fin n → ℂ} {q : ℝ} (hq : 2 ≤ q) (h' : ∀ i, ‖t' i‖ ≤ q ^ (((n : ℝ) - 1) / 2))
    (h : ∀ j ≤ n, ‖es t j‖ ≤ ‖es t' j‖) (i : Fin n) : ‖t i‖ ≤ q ^ (n : ℝ) := by
  have q0 : 0 < q := by linarith
  have s0 : 0 ≤ q ^ (((n : ℝ) - 1) / 2) := by positivity
  have s2 : (q ^ (((n : ℝ) - 1) / 2)) ^ 2 = q ^ n / q := by
    rw [sq, ← Real.rpow_add q0, add_halves, Real.rpow_sub_one q0.ne', Real.rpow_natCast]
  generalize q ^ (((n : ℝ) - 1) / 2) = s at *
  rw [Real.rpow_natCast]
  by_contra! hi
  have t0 : t i ≠ 0 := norm_pos_iff.1 ((pow_pos q0 n).trans hi)
  have hb : ∀ j, ‖es t' j‖ ≤ n.choose j * s ^ j := fun j => by
    refine (norm_sum_le_of_le _ (n := fun _ => s ^ j) fun S hS => ?_).trans (by simp)
    rw [norm_prod, ← (mem_powersetCard.1 hS).2, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h' i
  have lt := pow_lt_two (n := n) (x := ‖t i‖⁻¹ * s) (by positivity) (by
    calc _ ≤ ((q ^ n)⁻¹ * s) ^ 2 * q ^ (n + 1) := by gcongr
      _ = 1 := by rw [mul_pow, s2]; field_simp; ring)
  have e := prod_one_add_eq_sum_elementarySymm t (-(t i)⁻¹)
  rw [prod_eq_zero (mem_univ i) (by simp [t0]), sum_range_succ', elementarySymm_zero, pow_zero, one_mul, eq_comm,
    add_eq_zero_iff_eq_neg] at e
  have le : ‖(-1 : ℂ)‖ ≤ ∑ j ∈ range n, (‖t i‖⁻¹ * s) ^ (j + 1) * n.choose (j + 1) := by
    rw [← e]
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_inv, mul_pow, mul_assoc, mul_comm (s ^ _)]
    exact mul_le_mul_of_nonneg_left ((h _ (mem_range.1 hj)).trans (hb _)) (by positivity)
  rw [add_pow, sum_range_succ'] at lt
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, norm_neg, norm_one] at lt le
  linarith

open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph ArtinGaloisProofs.a12_satake
open ArtinGalois.AutomorphicAnalyticInputs (sphericalHeckeEigenvalue₂)
variable {k : Type} [Field k] [NumberField k] (v : RamanujanSelberg.Pl k)

theorem two_le_q : 2 ≤ RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

def triv (n : ℕ) (i : Fin n) : ℂ := (RamanujanSelberg.q v ^ (((n : ℝ) - 1) / 2 - i) : ℝ)

theorem triv_ne (i : Fin n) : triv v n i ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (two_pos.trans_le (two_le_q v)) _).ne'

theorem exists_reps (g : GL (Fin n) (v.adicCompletion k)) : ∃ J, DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v n) g J := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact ex_reps g

theorem card_reps {g : GL (Fin n) (v.adicCompletion k)} {J} (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v n) g J) : J.card = deg v g := by
  rw [deg, RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (by group : g = 1 * g * 1) hJ, Set.ncard_coe_finset,
    card_image_of_injOn (RamanujanSelberg.HeckeCosetSatake.inj_on hJ)]

theorem deg_ne (g : GL (Fin n) (v.adicCompletion k)) : deg v g ≠ 0 := by
  obtain ⟨J, hJ⟩ := exists_reps v g
  exact card_reps v hJ ▸ card_ne hJ

theorem heckeEigenvalue_trivial (g : GL (Fin n) (v.adicCompletion k)) : sphericalHeckeEigenvalue₂ v (triv v n) g = deg v g := by
  have q0 := two_pos.trans_le (two_le_q v)
  have : ∀ a : Fin n → ℤ, ArtinGalois.AutomorphicAnalyticInputs.dl v (1 / 2) a * ∏ i, triv v n i ^ a i = 1 := fun a => by
    simp only [ArtinGalois.AutomorphicAnalyticInputs.dl, triv, ← Complex.ofReal_zpow, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
      ← Real.rpow_mul_intCast q0.le]
    rw [← Real.rpow_sum_of_pos q0, ← Real.rpow_add q0, mul_sum, ← sum_add_distrib, sum_eq_zero fun i _ => by ring]
    simp
  simp only [sphericalHeckeEigenvalue₂, this, deg]
  rw [← finsum_one, Nat.cast_finsum_mem (Set.finite_of_ncard_ne_zero (deg_ne v g)), Nat.cast_one]

theorem deg_inv (g : GL (Fin n) (v.adicCompletion k)) : deg v g⁻¹ = deg v g := by
  have : (fun i => (triv v n i)⁻¹) = triv v n ∘ Fin.revPerm := funext fun i => by
    simp only [triv, Function.comp, Fin.revPerm_apply, Fin.val_rev]
    rw [← Complex.ofReal_inv, ← Real.rpow_neg (zero_le_two.trans (two_le_q v)), Nat.cast_sub i.2]
    congr 2; push_cast; ring
  have e := ArtinGaloisProofs.SphericalEigenvalueInverseRoots.sphericalEigenvalue_inv_inv v (triv_ne v) g
  rwa [this, lamG_comp_perm v (triv_ne v), heckeEigenvalue_trivial, heckeEigenvalue_trivial, Nat.cast_inj] at e

theorem eigenvalueAt_eq_heckeEigenvalue {x : ArtinGalois.Pair.Dat k} {t : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) (hx : ∀ m, x v m = ∑ i, t i ^ m)
    (g : GL (Fin n) (v.adicCompletion k)) : ArtinGalois.AdelicMeasuresSpectralDensities.evX x v g = sphericalHeckeEigenvalue₂ v t g := by
  have hex : ∃ t' : Fin n → ℂ, (∀ i, t' i ≠ 0) ∧ ∀ m, x v m = ∑ i, t' i ^ m := ⟨t, ht, hx⟩
  rw [ArtinGalois.AdelicMeasuresSpectralDensities.evX, dif_pos hex]
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.SphericalEigenvalueInverseRoots.perm_of_map_eq hex.choose t (AutomorphicRepresentationsGL.psum_inj fun m => by
    simp only [Multiset.map_map, Function.comp_def, Finset.sum_map_val]
    rw [← hex.choose_spec.2 m, hx m])
  rw [hσ, lamG_comp_perm v ht]

theorem hecke_rel {w : RamanujanSelberg.G k n → ℂ} (hw : ∀ x ∈ RamanujanSelberg.KO v n, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g)
    {h : GL (Fin n) (v.adicCompletion k)} (hw' : ∀ x ∈ RamanujanSelberg.KO v n, ∀ g, RamanujanSelberg.hecke v h w (g * RamanujanSelberg.finitePlaceEmbedding v x) = RamanujanSelberg.hecke v h w g)
    {J} (hJ : DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v n) h J) (g : GL (Fin n) (v.adicCompletion k)) :
    ∑ x ∈ J, (deg v (g * x) : ℂ)⁻¹ • RamanujanSelberg.hecke v (g * x) w = (deg v g : ℂ)⁻¹ • RamanujanSelberg.hecke v g (RamanujanSelberg.hecke v h w) := by
  funext a
  have rk : ∀ {w : RamanujanSelberg.G k n → ℂ}, (∀ x ∈ RamanujanSelberg.KO v n, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) →
      IsRightIntegralInvariant₃ (v := v) fun y => w (a * RamanujanSelberg.finitePlaceEmbedding v y) := fun {w} hw g x hx => by
    dsimp only; rw [map_mul, ← mul_assoc, hw x (by rwa [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL])]
  have key : ∀ {w : RamanujanSelberg.G k n → ℂ}, (∀ x ∈ RamanujanSelberg.KO v n, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) → ∀ g,
      (deg v g : ℂ)⁻¹ * RamanujanSelberg.hecke v g w a = ArtinGaloisProofs.a12_satake.avg (v := v) (fun y => w (a * RamanujanSelberg.finitePlaceEmbedding v y)) g := fun {w} hw g => by
    obtain ⟨J, hJ⟩ := exists_reps v g
    rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 (deg_ne v g)),
      hecke_J hw (one_mem _) (one_mem _) (by group : g = 1 * g * 1) hJ, ← card_reps v hJ]
    exact fib' (rk hw) (by rwa [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, key hw, key hw']
  rw [ArtinGaloisProofs.a12_satake.avg_sum (rk hw)]
  simp only [hecke_J hw (one_mem _) (one_mem _) (by group : h = 1 * h * 1) hJ, map_mul, mul_assoc]

variable [NeZero n]

theorem heckeEigenvalue_minuscule {t : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) {j : ℕ} (hj : j ≤ n) :
    sphericalHeckeEigenvalue₂ v t (tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j))) = (δnh v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j)) : ℂ) * es t j := by
  obtain ⟨J, hJ⟩ := ex_reps (tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j)))
  have := (isHeckeEigenfunction_sphericalFunction (v := v) ht).2 j hj J hJ 1
  simp only [one_mul, iwasawaSphericalFunction_of_integral (one_mem (IntegralGLSubgroup v (Fin n))), mul_one] at this
  rw [heckeEigenvalue_eq_sum_sphericalFunction v t _ hJ, this]; rfl

theorem powerSum_eq_of_heckeEigenvalue_eq {t t' : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) (ht' : ∀ i, t' i ≠ 0) (h : ∀ g, sphericalHeckeEigenvalue₂ v t g = sphericalHeckeEigenvalue₂ v t' g) :
    ∀ m : ℕ, ∑ i, t i ^ m = ∑ i, t' i ^ m := powerSum_eq_of_elementarySymm_eq fun _ hj =>
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (δnh_pos _).ne') ((heckeEigenvalue_minuscule v ht hj).symm.trans ((h _).trans (heckeEigenvalue_minuscule v ht' hj)))

theorem satake_bound_of_heckeEigenvalue_le {t : Fin n → ℂ} (ht : ∀ i, t i ≠ 0) (h : ∀ g, ‖sphericalHeckeEigenvalue₂ v t g‖ ≤ deg v g) (i : Fin n) :
    RamanujanSelberg.q v ^ (-(n : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (n : ℝ) := by
  have q2 := two_le_q v
  have key : ∀ {t : Fin n → ℂ}, (∀ i, t i ≠ 0) → (∀ g, ‖sphericalHeckeEigenvalue₂ v t g‖ ≤ deg v g) → ‖t i‖ ≤ RamanujanSelberg.q v ^ (n : ℝ) := by
    intro t ht h
    refine root_le q2 (t' := triv v n) (fun i => ?_) (fun j hj => ?_) i
    · rw [triv, Complex.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (sub_le_self _ (Nat.cast_nonneg _))
    · have := h (tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j)))
      rw [← Complex.norm_natCast, ← heckeEigenvalue_trivial, heckeEigenvalue_minuscule v ht hj, heckeEigenvalue_minuscule v (triv_ne v) hj, norm_mul, norm_mul] at this
      exact le_of_mul_le_mul_left this (norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (δnh_pos _).ne'))
  refine ⟨?_, key ht h⟩
  rw [Real.rpow_neg (by linarith)]
  refine inv_le_of_inv_le₀ (norm_pos_iff.2 (ht i)) ?_
  rw [← norm_inv]
  refine key (t := fun i => (t i)⁻¹) (fun i => inv_ne_zero (ht i)) fun g => ?_
  rw [← inv_inv g, ArtinGaloisProofs.SphericalEigenvalueInverseRoots.sphericalEigenvalue_inv_inv v ht, deg_inv]; exact h _

theorem exists_param {ω : GL (Fin n) (v.adicCompletion k) → ℂ} (h1 : ω 1 = 1)
    (hK : ∀ g, ∀ x ∈ RamanujanSelberg.KO v n, ω (g * x) = ω g)
    (hm : ∀ g h J, DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO v n) h J → ∑ x ∈ J, ω (g * x) = deg v h * (ω g * ω h)) :
    ∃ t : Fin n → ℂ, (∀ i, t i ≠ 0) ∧ ∀ g, sphericalHeckeEigenvalue₂ v t g = deg v g * ω g := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hK hm
  have d0 : ∀ μ : Fin n → ℤ, (δnh v μ : ℂ) ≠ 0 := fun _ => Complex.ofReal_ne_zero.2 (δnh_pos _).ne'
  obtain ⟨t, ht⟩ := exists_elementarySymm_eq (n := n) (fun j => deg v (tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j))) * ω (tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j))) /
      (δnh v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j)) : ℂ)) (by
    have : ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n 0) = (0 : Fin n → ℤ) := funext fun i => if_neg (by simp [UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj])
    rw [← heckeEigenvalue_trivial, heckeEigenvalue_minuscule v (triv_ne v) n.zero_le, elementarySymm_zero, this, tμ_zero, h1, mul_one, mul_one, div_self (d0 _)])
  have t0 : ∀ i, t i ≠ 0 := by
    suffices es t n ≠ 0 by simpa only [elementarySymm_top, prod_ne_zero_iff, mem_univ, true_imp_iff] using this
    rw [ht n le_rfl]
    refine div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (deg_ne v _)) fun h0 => ?_) (d0 _)
    have : ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n n) = fun _ => (1 : ℤ) := funext fun i => if_pos (by simp [UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj])
    have cen : ∀ u, u * tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n n)) = tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n n)) * u := fun u =>
      Units.ext (Matrix.ext fun i j => by
        rw [this, Units.val_mul, Units.val_mul, ArtinGaloisProofs.a12_satake.tμ_val, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
    generalize tμ n v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n n)) = z at h0 cen
    obtain ⟨J, hJ⟩ := ex_reps z
    have e := hm z⁻¹ z J hJ
    rw [h0, sum_congr rfl (g := fun _ => 1)] at e
    · exact card_ne hJ (by simpa using e)
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hJ.1 x hx
      rw [cen, ← mul_assoc, hK _ _ hb, ← mul_assoc, hK _ _ ha, inv_mul_cancel, h1]
  have hA : IsHeckeEigenfunction₂ (v := v) (cc v t) ω := ⟨hK, fun j hj J hJ y => by
    rw [hm y _ J hJ, show cc v t j = (δnh v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n j)) : ℂ) * es t j from rfl, ht j hj, mul_div_cancel₀ _ (d0 _)]
    ring⟩
  refine ⟨t, t0, fun g => ?_⟩
  obtain ⟨J, hJ⟩ := ex_reps (v := v) g
  have hB := isHeckeEigenfunction_sphericalFunction (v := v) t0
  have u := ArtinGaloisProofs.a12_satake.uniq (cc_ne t0) hA hB g
  rw [iwasawaSphericalFunction_of_integral (one_mem _), h1, one_mul, one_mul] at u
  rw [heckeEigenvalue_eq_sum_sphericalFunction v t g hJ, fib' hB.1 hJ, ← u, ← fib' hA.1 hJ]
  simpa only [one_mul, h1] using hm 1 g J hJ

end ArtinSoluble.X.Fr.SphericalSpectralMeasure
