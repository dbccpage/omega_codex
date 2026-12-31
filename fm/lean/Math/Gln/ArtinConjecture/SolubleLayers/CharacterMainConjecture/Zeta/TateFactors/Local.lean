import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EulerProduct
import Gln.Functoriality.SmallRank.Assembly.EndTheorems.ImplicationsPart03

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField MeasureTheory WithZero
open scoped BigOperators
variable (x : WeilDeligneTheory.Pt) (χ : x.Kˣ →* ℂˣ)

abbrev dif : ℤ := nPsi x (WeilDeligneTheory.psi x)

abbrev dx : Measure x.K := sd x (WeilDeligneTheory.psi x)

instance : (dx x).IsAddHaarMeasure := (psi'.sd x _ (psi_good x)).1

def sat : ℂ := if WeilDeligneTheory.cond x χ = 0 then (χ (SymplecticTransfer.unif x.v) : ℂ) else 0

def tateEpsilonFactor (s : ℂ) : ℂ := tate x χ (WeilDeligneTheory.psi x) (dx x) * (x.q : ℂ) ^ (-((WeilDeligneTheory.cond x χ + dif x : ℤ) * s))

def gam (s : ℂ) : ℂ := tateEpsilonFactor x χ s * (1 - sat x χ * (x.q : ℂ) ^ (-s)) / (1 - sat x χ⁻¹ * (x.q : ℂ) ^ (-(1 - s)))

def up : x.kˣ →* x.Kˣ := Units.map (algebraMap x.k x.K).toMonoidHom

def res : x.kˣ →* ℂ := (Units.coeHom ℂ).comp (χ.comp (up x))

theorem up_val (a : x.kˣ) : (up x a : x.K) = algebraMap x.k x.K a := rfl

theorem ord_up_eq_ord (a : x.kˣ) : od (up x a) = ord x.v a.1 := by rw [od, ord, up_val, val_alg]

theorem psi_eq (a : x.k) : Zeta.psi {x.v} a = WeilDeligneTheory.psi x (-algebraMap x.k x.K a) := by
  obtain ⟨t, h, h'⟩ := HeckeSeries₂.exists_part (Set.finite_singleton x.v) a
  rw [HeckeSeries₂.psi_eq h h', (psi_std x).eq (q := -t) ⟨?_, fun w n => by simpa using h' w n⟩]
  · simp [eT]; ring_nf
  · rw [map_neg, neg_sub_neg, ← map_sub, val_alg]; exact h _ rfl

theorem vol_O : (dx x).real x.O = (√((x.q : ℝ) ^ dif x))⁻¹ := by
  rw [(psi'.sd x _ (psi_good x)).2, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_neg (by positivity)]
  congr 1; ring

theorem vol_sq : (x.q : ℂ) ^ dif x * ((dx x).real x.O : ℂ) ^ 2 = 1 := by
  have := ClassFieldsTheory.H.q_pos x
  have : (x.q : ℝ) ^ dif x * (dx x).real x.O ^ 2 = 1 := by
    rw [vol_O, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  simpa using congrArg Complex.ofReal this

theorem dif_eq : dif x = multiplicity x.v.asIdeal (differentIdeal ℤ (𝓞 x.k)) := by
  have h := TotallyRealModularity.EllipticConductor.ConductorStatementComparison.MonogenicOrderConductor.dvd_iff x
  have := (h 0).1 (by rw [pow_zero]; exact one_dvd _)
  rw [multiplicity_eq_of_dvd_of_not_dvd (k := (nPsi x (WeilDeligneTheory.psi x)).toNat) ((h _).2 (by omega)) (mt (h _).1 (by omega))]
  unfold dif; omega

theorem vol_eq : vol {x.v} = (1 - (x.q : ℝ)⁻¹) * (dx x).real x.O := by
  rw [vol, finprod_mem_singleton, vol_O, dif_eq, ClassFieldsTheory.H.q_eq, zpow_natCast, div_eq_mul_inv]

variable {x χ}

theorem shell_eq (m : ℤ) (y : x.K) : ind m y - ind (m - 1) y = if Valued.v y = exp m then 1 else 0 := by
  unfold ClassFieldsTheory.H.ind
  by_cases h : Valued.v y = 0
  · simp [h, exp_ne_zero.symm]
  rw [← exp_log h]
  simp only [exp_le_exp, exp_inj]
  split_ifs <;> first | omega | simp

theorem integral_eq {F : x.K → ℂ} (c : Continuous F) (z : x.kˣ)
    (supp : ∀ y, Valued.v y ≠ exp (-ord x.v z.1) → F y = 0) {f : UnitsAt {x.v} → ℂ} (e : ∀ y, f y = F (up x (z / y)))
    {H} [Finite (_ ⧸ H)] (p : H ≤ periods f) : vol {x.v} * mean f = (x.q : ℂ) ^ ord x.v z.1 * ∫ y, F y ∂dx x := by
  let _ := Fintype.ofFinite (_ ⧸ H)
  have one (u : UnitsAt {x.v}) : Valued.v (up x u : x.K) = 1 := (val_alg _ _).trans (HeckeSeries₂.val_unit _ _)
  have key : (fun y => 𝔼 a : _ ⧸ H, F (up x a.out⁻¹.1 * y)) =
      fun y => mean f * (ind (-ord x.v z.1) y - ind (-ord x.v z.1 - 1) y) := by
    refine funext (dense_ext ?_ (continuous_const.mul ((hasLevel_indicator₂ _).cont.sub (hasLevel_indicator₂ _).cont)) fun t => ?_)
    · simp only [Fintype.expect_eq_sum_div_card]; fun_prop
    simp only [Pi.mul_apply, Pi.sub_apply, shell_eq]
    split_ifs with h
    · rw [val_alg, ← HeckeSeries₂.val_eq _ z.ne_zero] at h
      have t0 : t ≠ 0 := by rintro rfl; simpa using h.symm
      obtain ⟨u, rfl⟩ : ∃ u : UnitsAt {x.v}, t = (z / u.1).1 := ⟨⟨z / Units.mk0 t t0, by rintro _ rfl; simp [h]⟩, by simp⟩
      rw [mul_one, HeckeSeries₂.mean_eq_quot p]
      refine Fintype.expect_equiv (Equiv.mulLeft (u : _ ⧸ H)) _ _ fun a => ?_
      rw [show Equiv.mulLeft (u : _ ⧸ H) a = (u * a.out : UnitsAt {x.v}) by simp, HeckeSeries₂.apply_out p, e, ← up_val,
        ← Units.val_mul, ← map_mul, Subgroup.coe_inv, inv_mul_eq_div, div_div]
      rfl
    · rw [mul_zero]
      exact Finset.expect_eq_zero fun a _ => supp _ (by rwa [map_mul, one, one_mul])
  have l : ∫ y, (𝔼 a : _ ⧸ H, F (up x a.out⁻¹.1 * y)) ∂dx x = ∫ y, F y ∂dx x := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [integral_div, integral_finset_sum]
    · simp only [int_mul, fun u => mem_completionUnits_iff_ord.1 (mem_completionUnits_iff_valued.2 (one u))]; simp
    refine fun a _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.intro (cpt_le x (-ord x.v z.1)) fun y h => supp _ ?_)
    rw [map_mul, one, one_mul]; exact fun e => h e.le
  have q0 := ClassFieldsTheory.H.q_ne x
  rw [← l, key, integral_const_mul, integral_sub (hasLevel_indicator₂ _).int (hasLevel_indicator₂ _).int, int_ind, int_ind, vol_eq, zpow_sub₀ q0]
  simp only [zpow_neg]
  push_cast; field_simp

variable (hχ : Continuous χ)
include hχ

theorem smooth_res₂ : HeckeSeries₂.IsTrivialNearOne₂ x.v (res x χ) :=
  ⟨exp (-WeilDeligneTheory.cond x χ : ℤ), exp_ne_zero, fun a h u => congrArg Units.val (tr_cond hχ (up x a) ((val_alg _ _).trans u)
    (by rwa [← val_alg, map_sub, map_one] at h))⟩

theorem gauss_eq (n : ℤ) : HeckeSeries₂.gauss x.v (res x χ) n = (x.q : ℂ) ^ n * ∫ y, sh χ⁻¹ (-n) y * WeilDeligneTheory.psi x (-y) ∂dx x := by
  obtain ⟨z, rfl⟩ := HeckeSeries₂.ord_surj x.v n
  obtain ⟨γ, g0, p⟩ := (smooth_res₂ hχ).periods z
  have := HeckeSeries₂.finite_cong x.v g0
  have l := hasSupportAndPeriodLevel_characterFunction_int (χ := χ⁻¹) hχ.inv (-ord x.v z.1)
  rw [(smooth_res₂ hχ).gauss_ord]
  refine integral_eq (F := fun y => sh χ⁻¹ (-ord x.v z.1) y * WeilDeligneTheory.psi x (-y)) (l.cont.mul ((continuous_additiveCharacter₃ (psi_good x)).comp continuous_neg))
    z (fun y h => by simp only [sh, if_neg h, zero_mul]) (fun y => ?_) p
  rw [HeckeSeries₂.gaussIntegrand, psi_eq, sh, if_pos, invCharacterExtendZero_coe, up_val]
  · simp [res]
  · rw [up_val, val_alg, ← HeckeSeries₂.val_eq _ z.ne_zero]; simp

theorem tate_ne : tate x χ (WeilDeligneTheory.psi x) (dx x) ≠ 0 := ClassFieldsTheory.tateNe x _ _ χ (psi_good x) inferInstance hχ

theorem gauss_ram (h : WeilDeligneTheory.cond x χ ≠ 0) (n : ℤ) :
    HeckeSeries₂.gauss x.v (res x χ) n = if n = -(WeilDeligneTheory.cond x χ + dif x) then (tate x χ (WeilDeligneTheory.psi x) (dx x))⁻¹ else 0 := by
  have q0 := ClassFieldsTheory.H.q_ne x
  rw [gauss_eq hχ]
  split_ifs with e
  swap
  · have := shell_zero (dx := dx x) (χ := χ⁻¹) (m := -n) (psi_good x) hχ.inv (by rwa [cond_inv])
      (by rw [cond_inv]; unfold dif at e; omega)
    have s (y : x.K) : sh χ⁻¹ (-n) (-y) = χ (-1) * sh χ⁻¹ (-n) y := by simpa [od] using sh_mul (χ := χ⁻¹) (-1) (-n) y
    rw [← integral_neg_eq_self]
    simp only [s, neg_neg, mul_assoc, integral_const_mul, this, mul_zero]
  obtain ⟨γ, hγ⟩ := ex_val x (-(WeilDeligneTheory.cond x χ + dif x))
  rw [← completion_ord_eq_iff] at hγ
  have hn : od γ = -n := by omega
  have F := fourierInversion_fubini (psi_good x) ((hasSupportAndPeriodLevel_characterTestFunction hχ).int (dx := dx x)) (-n) 1
  have a (z : x.K) : ind (-n) z * ∫ y, phi χ y * WeilDeligneTheory.psi x (z * (y - 1)) ∂dx x =
      (x.q : ℂ) ^ n * tate x χ (WeilDeligneTheory.psi x) (dx x) * (sh χ⁻¹ (-n) z * WeilDeligneTheory.psi x (-z)) := by
    simp only [show ∀ y, z * (y - 1) = y * z + -z from fun _ => by ring, AddChar.map_add_eq_mul, Circle.coe_mul, ← mul_assoc]
    rw [integral_mul_const, phi_hat (psi_good x) hχ hγ, phi, if_neg (by rwa [cond_inv]), sh_mul, hn, zero_add, neg_neg, sh]
    split_ifs with c
    · rw [ClassFieldsTheory.H.ind, if_pos c.le]; simp; field_simp
    · simp
  have b (y : x.K) : phi χ y * ind (nPsi x (WeilDeligneTheory.psi x) - -n) (y - 1) = ind (-WeilDeligneTheory.cond x χ) (y - 1) := by
    rw [show nPsi x (WeilDeligneTheory.psi x) - -n = -WeilDeligneTheory.cond x χ by unfold dif at e; omega, ClassFieldsTheory.H.ind]
    split_ifs with c
    · rw [mul_one, ← phi_one (χ := χ), phi, if_neg h]
      simpa using sh_add (k := 0) (tr_cond hχ) (by omega) 1 (h := y - 1) (by rwa [zero_sub])
    · simp
  simp only [a, b] at F
  rw [integral_const_mul, integral_sub_right_eq_self, int_ind] at F
  have V := vol_sq x
  rw [show dif x = -n + -WeilDeligneTheory.cond x χ by omega, zpow_add₀ q0] at V
  exact eq_inv_of_mul_eq_one_left (by linear_combination F + V)

theorem gauss_unr (h : WeilDeligneTheory.cond x χ = 0) (n : ℤ) : HeckeSeries₂.gauss x.v (res x χ) n =
    (dx x).real x.O / sat x χ ^ dif x * (HeckeSeries₂.geo (sat x χ) (n + dif x) -
      (sat x χ * x.q)⁻¹ * HeckeSeries₂.geo (sat x χ) (n + (dif x + 1))) := by
  have q0 := ClassFieldsTheory.H.q_ne x
  have c0 : sat x χ ≠ 0 := by simp [sat, h]
  have s (y : x.K) : sh χ⁻¹ (-n) y * WeilDeligneTheory.psi x (-y) =
      sat x χ ^ n * (ind (-n) y * WeilDeligneTheory.psi x (y * -1) - ind (-n - 1) y * WeilDeligneTheory.psi x (y * -1)) := by
    rw [← sub_mul, shell_eq, sh]
    split_ifs with c
    · lift y to x.Kˣ using (ne_of_val c).isUnit
      simp [invCharacterExtendZero_coe, sat, h, unr_eq ((cond_zero hχ).1 h) (LocalCoefficients.Loc.od_uniformizer x) y, completion_ord_eq_iff.2 c]
    · simp
  have i (m) := int_psi (psi_good x) ((hasLevel_indicator₂ m).int (dx := dx x)) (continuous_mul_const (-1))
  simp only [gauss_eq hχ, s]
  rw [integral_const_mul, integral_sub (i _) (i _), int_ind_psi (psi_good x), int_ind_psi (psi_good x)]
  have j (m) : ind (x := x) m (-1) = HeckeSeries₂.geo (sat x χ) m / sat x χ ^ m := by
    simp only [ClassFieldsTheory.H.ind, Valuation.map_neg, map_one, ← exp_zero, exp_le_exp, HeckeSeries₂.geo]
    split_ifs <;> simp [zpow_ne_zero _ c0]
  rw [j, j, show nPsi x (WeilDeligneTheory.psi x) - -n = n + dif x by ring, show nPsi x (WeilDeligneTheory.psi x) - (-n - 1) = n + (dif x + 1) by ring]
  simp only [zpow_add₀ c0, zpow_sub₀ q0, zpow_neg]
  field_simp

theorem invGamma_eq (lt : ‖sat x χ‖ < 1) : invGamma x.v (res x χ) = (gam x χ 0)⁻¹ := by
  refine (smooth_res₂ hχ).tsum_eq.trans ?_
  by_cases h : WeilDeligneTheory.cond x χ = 0
  swap
  · simp [gauss_ram hχ h, gam, tateEpsilonFactor, sat, cond_inv, h]
  have g (m : ℤ) : HasSum (fun n => HeckeSeries₂.geo (sat x χ) (n + m)) (1 - sat x χ)⁻¹ :=
    ((Equiv.addRight m).hasSum_iff (f := HeckeSeries₂.geo (sat x χ))).2 (HeckeSeries₂.hasSum_geo lt)
  have c0 : sat x χ ≠ 0 := by simp [sat, h]
  have t : (tate x χ (WeilDeligneTheory.psi x) (dx x))⁻¹ = (dx x).real x.O / sat x χ ^ dif x := inv_eq_of_mul_eq_one_left <| by
    rw [tate_unr hχ h (γ := SymplecticTransfer.unif x.v ^ dif x) (by rw [completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer, mul_one]), ← vol_sq x,
      show (χ (SymplecticTransfer.unif x.v ^ dif x) : ℂ) = sat x χ ^ dif x by simp [sat, h]]
    field_simp
  simp only [gauss_unr hχ h]
  rw [(((g _).sub ((g _).mul_left _)).mul_left _).tsum_eq, ← t, gam, show sat x χ⁻¹ = (sat x χ)⁻¹ by simp [sat, cond_inv, h]]
  simp [tateEpsilonFactor, Complex.cpow_neg_one, div_eq_mul_inv]; ring

end ArtinSoluble.C.Zeta.TateFactors
