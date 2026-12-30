import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.LocalAboveP
import Gln.ArtinConjecture.AllFieldsProofs.HarmonicAnalysis.LocalFourierInversion.Main
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.FunctionalEquation

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Filter Topology ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X ArtinAllFieldsLemmas.TateLocalFunctionalEquation IsDedekindDomain WithZero
open scoped Classical

namespace ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Tate

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (c : (w.adicCompletion K)ˣ →* ℂˣ)

def shellIntegrandOnUnits (ϖ : w.adicCompletion K) (n : ℤ) : w.adicCompletion K → ℂ :=
  fun x => if Valued.v x = 1 then localAdditiveCharacter w (-(ϖ ^ n * x)) * quasiCharacterFun c x else 0

def J (ϖ : w.adicCompletion K) (n : ℤ) : ℂ := mean w (shellIntegrandOnUnits c ϖ n)

def J0 : ℂ := mean w fun x => if Valued.v x = 1 then quasiCharacterFun c x else 0

def uniformizerFactor (ϖ : w.adicCompletion K) (s : ℂ) : ℂ := quasiCharacterFun c ϖ * (nrm K w : ℂ) ^ (-s)

def HigherUnitGroup₅ (M : ℤ) (hM : 1 ≤ M) : Subgroup (w.adicCompletion K)ˣ where
  carrier := {u | (u : w.adicCompletion K) - 1 ∈ B w M}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have : ((a * b : (w.adicCompletion K)ˣ) : w.adicCompletion K) - 1 =
        ((a : w.adicCompletion K) - 1) * ((b : w.adicCompletion K) - 1) + ((a : w.adicCompletion K) - 1) + ((b : w.adicCompletion K) - 1) := by
      push_cast; ring
    simp only [Set.mem_ofPred_eq, this] at ha hb ⊢
    exact add_mem (add_mem (B_mono (by omega) (B_mul ha hb)) ha) hb
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have v1 : Valued.v (a : w.adicCompletion K) = 1 := by
      have := Valuation.map_one_add_of_lt Valued.v (x := (a : w.adicCompletion K) - 1)
        (lt_of_le_of_lt (mem_B.1 ha) (by rw [← exp_zero, exp_lt_exp]; omega))
      rwa [add_sub_cancel] at this
    rw [mem_B, Units.val_inv_eq_inv_val, show (a : w.adicCompletion K)⁻¹ - 1 = -((a : w.adicCompletion K)⁻¹ * ((a : w.adicCompletion K) - 1)) by field_simp [a.ne_zero]; ring,
      Valuation.map_neg, map_mul, map_inv₀, v1, inv_one, one_mul]
    exact mem_B.1 ha

theorem v_one_add {M : ℤ} (hM : 1 ≤ M) {y : w.adicCompletion K} (hy : y ∈ B w M) : Valued.v (1 + y) = 1 :=
  Valuation.map_one_add_of_lt _ (lt_of_le_of_lt (mem_B.1 hy) (by rw [← exp_zero, exp_lt_exp]; omega))

theorem unitIndicator_higherUnitGroup (M : ℤ) (hM : 1 ≤ M) : unitSubgroupIndicator (HigherUnitGroup₅ (w := w) M hM) = e w 1 M := by
  funext x
  by_cases hx : x - 1 ∈ B w M
  · have x0 : x ≠ 0 := fun h => by simpa [h] using v_one_add hM hx
    rw [unitSubgroupIndicator, Set.indicator_of_mem (show x ∈ {y | ∃ u ∈ HigherUnitGroup₅ (w := w) M hM, (u : w.adicCompletion K) = y} from ⟨Units.mk0 x x0, hx, rfl⟩)]
    simp [e, hx]
  · rw [unitSubgroupIndicator, Set.indicator_of_notMem (s := {x | ∃ u ∈ HigherUnitGroup₅ (w := w) M hM, (u : w.adicCompletion K) = x}) (fun ⟨u, hu, h⟩ => hx (h ▸ hu))]
    simp [e, hx]

theorem openUnits (M : ℤ) (hM : 1 ≤ M) : ArtinAllFieldsProofs.Z.X.IsOpenUnits (HigherUnitGroup₅ (w := w) M hM) := by
  refine ⟨?_, fun u hu => by simpa using v_one_add hM (show (u : w.adicCompletion K) - 1 ∈ B w M from hu)⟩
  convert (isOpen_B (w := w) M).preimage (continuous_sub_right (1 : w.adicCompletion K)) using 1
  ext x
  exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hx => ⟨Units.mk0 x fun h => by
    simpa [h] using v_one_add hM (show x - 1 ∈ B w M from hx), hx, rfl⟩⟩

variable {c}

theorem cfun_zpow_of_ne_zero {ϖ : w.adicCompletion K} (h : ϖ ≠ 0) (n : ℤ) : quasiCharacterFun c (ϖ ^ n) = quasiCharacterFun c ϖ ^ n := by
  rw [quasiCharacterFun, dif_neg (zpow_ne_zero n h), quasiCharacterFun, dif_neg h, show Units.mk0 (ϖ ^ n) (zpow_ne_zero n h) = Units.mk0 ϖ h ^ n from
    Units.ext (by simp), map_zpow, Units.val_zpow_eq_zpow_val]

theorem cfun_ne_zero₂ {x : w.adicCompletion K} (h : x ≠ 0) : quasiCharacterFun c x ≠ 0 := by simp [quasiCharacterFun, h]

variable {M : ℤ} (hM1 : 1 ≤ M) (hM : ∀ y ∈ B w M, quasiCharacterFun c (1 + y) = 1) {d : ℤ}
  (hd : ∀ x ∈ B w d, localAdditiveCharacter w x = 1) (hd' : ∃ x ∈ B w (d - 1), localAdditiveCharacter w x ≠ 1)
  {ϖ : w.adicCompletion K} (hϖ : Valued.v ϖ = exp (-1 : ℤ))
include hM1 hM hϖ

omit hM1 hM in
theorem v_pow (n : ℤ) : Valued.v (ϖ ^ n) = exp (-n) := by
  rw [map_zpow₀, hϖ, ← exp_zsmul]; simp

theorem T_scale {f : w.adicCompletion K → ℂ} (hf : IsSchwartzWithLevels f) (n : ℤ) :
    T c f n = (nrm K w : ℂ) ^ (-n) * quasiCharacterFun c ϖ ^ n * mean w fun x => if Valued.v x = 1 then f (ϖ ^ n * x) * quasiCharacterFun c x else 0 := by
  have ϖ0 : ϖ ≠ 0 := fun h => exp_ne_zero ((hϖ.symm.trans (by rw [h, map_zero])) : exp (-1 : ℤ) = 0)
  have vn := v_pow hϖ n
  set g := fun x => if Valued.v x = 1 then f (ϖ ^ n * x) * quasiCharacterFun c x else 0 with hg
  have e1 : (fun x => sh c f n (ϖ ^ n * x)) = quasiCharacterFun c ϖ ^ n • g := by
    funext x
    rw [sh_apply, map_mul, vn, Pi.smul_apply, smul_eq_mul, hg]
    simp only [mul_eq_left₀ (exp_ne_zero (a := -n))]
    split_ifs
    · rw [quasiCharacterFun_mul, cfun_zpow_of_ne_zero ϖ0]; ring
    · rw [mul_zero]
  have hs := sc_sh hM1 hM hf n
  have h := mean_mul vn hs
  have hg' : g = (quasiCharacterFun c ϖ ^ n)⁻¹ • fun x => sh c f n (ϖ ^ n * x) := by
    rw [e1, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ (cfun_ne_zero₂ ϖ0)), one_smul]
  rw [hg', mean_smul _ (hs.comp_mul (zpow_ne_zero _ ϖ0)), h, T, vol_eq, neg_neg, zpow_neg]
  have := pow_ne_zero n.natAbs (show (nrm K w : ℂ) ≠ 0 from Nat.cast_ne_zero.2 (by have := ArtinAllFieldsLemmas.TateLocalAboveP.one_lt_nrm w; omega))
  field_simp [zpow_ne_zero, cfun_ne_zero₂ ϖ0]
  rw [mul_div_cancel_right₀]
  exact zpow_ne_zero _ (Nat.cast_ne_zero.2 (by have := ArtinAllFieldsLemmas.TateLocalAboveP.one_lt_nrm w; omega))

omit hM1 hM in
include hd in
theorem shellIntegral_eq_of_le {n : ℤ} (hn : d ≤ n) : J c ϖ n = J0 c := by
  unfold J J0
  congr 1; funext x
  simp only [shellIntegrandOnUnits]
  split_ifs with hx
  · rw [hd _ (neg_mem (mem_B.2 ?_)), one_mul]
    rw [map_mul, v_pow hϖ, hx, mul_one, exp_le_exp]; omega
  · rfl

include hd in
theorem zeta_key (s : ℂ) (hs : ‖uniformizerFactor c ϖ s‖ < 1) :
    zeta w (fun x => sd w * vol w M * (e w 0 (d - M) x * localAdditiveCharacter w (-x))) (quasiCharacterFun c) s =
      sd w * vol w M * (∑ n ∈ Finset.Ico (d - M) d, uniformizerFactor c ϖ s ^ n * J c ϖ n + uniformizerFactor c ϖ s ^ d * J0 c * (1 - uniformizerFactor c ϖ s)⁻¹) := by
  have ϖ0 : ϖ ≠ 0 := fun h => exp_ne_zero ((hϖ.symm.trans (by rw [h, map_zero])) : exp (-1 : ℤ) = 0)
  have q0 : (nrm K w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := ArtinAllFieldsLemmas.TateLocalAboveP.one_lt_nrm w; omega)
  set z := uniformizerFactor c ϖ s with hz
  have z0 : z ≠ 0 := mul_ne_zero (cfun_ne_zero₂ ϖ0) (by simp [q0])
  have hφ : IsSchwartzWithLevels (fun x : w.adicCompletion K => e w 0 (d - M) x * localAdditiveCharacter w (-x)) := by
    simpa using sc_psi (sc_e (w := w) 0 (d - M)) (-1)
  have term : ∀ n : ℤ, (nrm K w : ℂ) ^ (-(n : ℂ) * (s - 1)) *
      mean w ((shell w n).indicator fun x => sd w * vol w M * (e w 0 (d - M) x * localAdditiveCharacter w (-x)) * quasiCharacterFun c x) =
      sd w * vol w M * if d - M ≤ n then z ^ n * J c ϖ n else 0 := by
    intro n
    have e1 : ((shell w n).indicator fun x => sd w * vol w M * (e w 0 (d - M) x * localAdditiveCharacter w (-x)) * quasiCharacterFun c x) =
        sh c ((sd w * vol w M) • fun x => e w 0 (d - M) x * localAdditiveCharacter w (-x)) n := rfl
    have e2 : (fun x => if Valued.v x = 1 then e w 0 (d - M) (ϖ ^ n * x) * localAdditiveCharacter w (-(ϖ ^ n * x)) * quasiCharacterFun c x else 0) =
        if d - M ≤ n then shellIntegrandOnUnits c ϖ n else 0 := by
      funext x
      by_cases hx : Valued.v x = 1
      · have m : ϖ ^ n * x ∈ B w (d - M) ↔ d - M ≤ n := by
          rw [mem_B, map_mul, v_pow hϖ, hx, mul_one, exp_le_exp]; omega
        split_ifs with hn <;> simp [shellIntegrandOnUnits, hx, e, m, hn]
      · split_ifs <;> simp [shellIntegrandOnUnits, hx]
    rw [e1, show mean w _ = T c _ n from rfl, T_smul hM1 hM _ hφ, T_scale hM1 hM hϖ hφ, e2]
    have pw : (nrm K w : ℂ) ^ (-(n : ℂ) * (s - 1)) * ((nrm K w : ℂ) ^ (-n) * quasiCharacterFun c ϖ ^ n) = z ^ n := by
      rw [hz, uniformizerFactor, mul_zpow, ← Complex.cpow_intCast _ (-n), ← Complex.cpow_intCast ((nrm K w : ℂ) ^ (-s)) n,
        ← mul_assoc, ← Complex.cpow_add _ _ q0, Complex.cpow_intCast, ← Complex.cpow_mul_int]
      rw [mul_comm]; congr 2; push_cast; ring
    split_ifs with hn
    · rw [← pw, J]; ring
    · rw [mean_zero]; ring
  have fin := hasSum_sum_of_ne_finset_zero (f := fun n => if n ∈ Finset.Ico (d - M) d then z ^ n * J c ϖ n else 0)
    (s := Finset.Ico (d - M) d) (L := .unconditional ℤ) fun n hn => if_neg hn
  rw [Finset.sum_congr rfl fun n hn => if_pos hn] at fin
  have tail : HasSum (fun n : ℤ => if d ≤ n then z ^ n * J0 c else 0) (z ^ d * J0 c * (1 - z)⁻¹) := by
    refine ((show Function.Injective fun k : ℕ => d + (k : ℤ) from fun a b h => by simpa using h).hasSum_iff ?_).1 ?_
    · exact fun n hn => if_neg fun h => hn ⟨(n - d).toNat, by simp only; omega⟩
    · refine ((hasSum_geometric_of_norm_lt_one hs).mul_left (z ^ d * J0 c)).congr_fun fun k => ?_
      simp only [Function.comp_apply, if_pos (le_add_of_nonneg_right (Int.natCast_nonneg k)), zpow_add₀ z0, zpow_natCast]; ring
  refine (((fin.add tail).mul_left (sd w * vol w M)).congr_fun fun n => ?_).tsum_eq
  rw [term]
  congr 1
  simp only [Finset.mem_Ico]
  by_cases h1 : d ≤ n
  · rw [if_pos (by omega), if_neg (by omega), if_pos h1, shellIntegral_eq_of_le hd hϖ h1, zero_add]
  · by_cases h2 : d - M ≤ n
    · rw [if_pos h2, if_pos ⟨h2, by omega⟩, if_neg h1, add_zero]
    · rw [if_neg h2, if_neg (by omega), if_neg h1, add_zero]

include hd hd' in
theorem tate (hc : IsLocallyConstant c) : ∀ᶠ s in far, (ArtinAllFieldsProofs.Z.gamma w (quasiCharacterFun c) s)⁻¹ =
    sd w * (∑ n ∈ Finset.Ico (d - M) d, uniformizerFactor c ϖ s ^ n * J c ϖ n + uniformizerFactor c ϖ s ^ d * J0 c * (1 - uniformizerFactor c ϖ s)⁻¹) := by
  have hφ : IsSchwartzWithLevels (fun x : w.adicCompletion K => sd w * vol w M * (e w 0 (d - M) x * localAdditiveCharacter w (-x))) := by
    have := (sc_psi (sc_e (w := w) 0 (d - M)) (-1)).smul (sd w * vol w M)
    simpa [Pi.smul_def] using this
  have e0 : ArtinAllFieldsProofs.Z.fourier w (e w (-1) M) = fun x => sd w * vol w M * (e w 0 (d - M) x * localAdditiveCharacter w (-x)) := by
    rw [fourier_e hd hd']; simp
  have hF : ArtinAllFieldsProofs.Z.fourier w (fun x => sd w * vol w M * (e w 0 (d - M) x * localAdditiveCharacter w (-x))) =
      fun x => unitSubgroupIndicator (HigherUnitGroup₅ (w := w) M hM1) x * quasiCharacterFun c x := by
    rw [← e0, ArtinAllFieldsLemmas.LocalFourierInversion.inversion _ (sc_e (w := w) (-1) M).isSchwartz_of_isSchwartzWithLevels, unitIndicator_higherUnitGroup]
    funext x
    by_cases hx : x - 1 ∈ B w M
    · have := hM _ hx
      rw [add_sub_cancel] at this
      simp [e, hx, show -x + 1 ∈ B w M by simpa [neg_sub, sub_eq_neg_add, add_comm] using neg_mem hx, this]
    · have : -x + 1 ∉ B w M := fun h => hx (by simpa [neg_add_rev, sub_eq_add_neg, add_comm] using neg_mem h)
      simp [e, hx, this]
  have z1 : ∀ᶠ s in far, ‖uniformizerFactor c ϖ s‖ < 1 := by
    refine Tendsto.eventually_lt_const zero_lt_one (l := far) ?_
    have : Tendsto (fun s : ℂ => (nrm K w : ℂ) ^ (-s)) far (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [ArtinAllFieldsLemmas.TateLocalAboveP.norm_pow w]
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp tendsto_comap).const_mul_atBot (ArtinAllFieldsLemmas.TateLocalAboveP.log_pos w))
    simpa [uniformizerFactor] using ((this.const_mul (quasiCharacterFun c ϖ)).norm)
  have v0 := vol_ne (w := w) M
  filter_upwards [z1, ArtinAllFieldsProofs.Z.X.headTateP_holds ArtinAllFieldsProofs.Z.X.headTateFE_holds K w c hc _ (openUnits M hM1) _ hφ.isSchwartz_of_isSchwartzWithLevels hF] with s hs h
  rw [zeta_key hM1 hM hd hϖ s hs, unitIndicator_higherUnitGroup, mean_e_shift] at h
  change _ = vol w M * _ at h
  refine mul_left_cancel₀ v0 (h.symm.trans ?_)
  ring

include hd hd' in
theorem J_small (hc : IsLocallyConstant c) {n : ℤ} (hn : n < d - M) : J c ϖ n = 0 := by
  have ϖ0 : ϖ ≠ 0 := fun h => exp_ne_zero ((hϖ.symm.trans (by rw [h, map_zero])) : exp (-1 : ℤ) = 0)
  have N1 : 1 ≤ d - n - 1 := by omega
  have hN : ∀ y ∈ B w (d - n - 1), quasiCharacterFun c (1 + y) = 1 := fun y hy => hM y (B_mono (by omega) hy)
  have N2 : 1 ≤ d - n := by omega
  have hN2 : ∀ y ∈ B w (d - n), quasiCharacterFun c (1 + y) = 1 := fun y hy => hM y (B_mono (by omega) hy)
  have := far_neBot
  obtain ⟨s, a, b⟩ := ((tate N1 hN hd hd' hϖ hc).and (tate N2 hN2 hd hd' hϖ hc)).exists
  have h := mul_left_cancel₀ (sd_ne w) (a.symm.trans b)
  rw [show d - (d - n - 1) = n + 1 by ring, show d - (d - n) = n by ring,
    ← Finset.insert_Ico_add_one_left_eq_Ico (show n < d by omega),
    Finset.sum_insert (by simp)] at h
  have z0 : uniformizerFactor c ϖ s ≠ 0 := mul_ne_zero (cfun_ne_zero₂ ϖ0)
    (by simp [show (nrm K w : ℂ) ≠ 0 from Nat.cast_ne_zero.2 (by have := ArtinAllFieldsLemmas.TateLocalAboveP.one_lt_nrm w; omega)])
  have : uniformizerFactor c ϖ s ^ n * J c ϖ n = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (zpow_ne_zero n z0)

omit hϖ in
theorem sc_units : IsSchwartzWithLevels fun x => if Valued.v x = 1 then quasiCharacterFun c x else 0 := by
  have := sc_sh hM1 hM (sc_e (0 : w.adicCompletion K) 0) 0
  convert this using 1
  funext x
  rw [sh_apply, neg_zero, exp_zero]
  split_ifs with h <;> simp [e, mem_B, h]

omit hϖ in
theorem J0_ramified {u : w.adicCompletion K} (hu : Valued.v u = 1) (h : quasiCharacterFun c u ≠ 1) : J0 c = 0 := by
  have e2 := mean_mul (v := 0) (by simpa using hu) (sc_units hM1 hM)
  have e3 : (fun x => if Valued.v (u * x) = 1 then quasiCharacterFun c (u * x) else 0) =
      quasiCharacterFun c u • fun x => if Valued.v x = 1 then quasiCharacterFun c x else 0 := by
    funext x; simp [hu, quasiCharacterFun_mul]
  simp only [e3, neg_zero, vol_zero, one_mul, mean_smul _ (sc_units hM1 hM)] at e2
  exact (mul_eq_zero.1 (show (quasiCharacterFun c u - 1) * J0 c = 0 by rw [J0]; linear_combination e2)).resolve_left (sub_ne_zero.2 h)

end ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Tate
