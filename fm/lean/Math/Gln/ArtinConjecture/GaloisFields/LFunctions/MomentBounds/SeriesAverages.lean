import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.FiniteSeriesIntegrals
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base}

theorem mono_map_bar (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (μ : B.P →₀ ℕ) :
    mono (st a) μ = conj (mono a (μ.mapDomain bar)) ∧ len (μ.mapDomain bar) = len μ := by
  have hi : Function.Injective (bar : B.P → B.P) := fun p q h => by
    simpa [bar_bar hM hB] using congrArg bar h
  constructor
  · simp only [mono]
    rw [Finsupp.prod_mapDomain_index_inj hi]
    simp [Finsupp.prod, st, map_prod]
  · simp only [len]
    rw [Finsupp.prod_mapDomain_index_inj hi]
    simp [placeNorm_bar₃ hM hB]

theorem quadraticExpSeries_eval {X : Type} (l : B.P → X → ℂ) (z : X) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (QuadraticExpSeries l) z = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => l p z) := by
  refine (algHom_coeff_mexp (Pi.evalAlgHom ℂ (fun _ : X => ℂ) z) _ μ).trans ?_
  rw [QuadraticExpSeries]
  refine congrArg _ (congrArg powerSeriesExp ?_)
  ext ν
  rw [MvPowerSeries.coeff_map]
  change ((lin l ν : X → ℂ) - ((1 / 2 : ℂ) • (quad ν : X → ℂ))) z =
    lin (fun p => l p z) ν - (1 / 2 : ℂ) * quad ν
  simp only [lin, quad, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  · congr 1; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp

variable (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ : ℝ)

structure Env (N : ℕ) (KD : ℝ) : Prop where
  hM : ArtinGalois.MeanValueSeriesProperties.Mono
  h31 : ArtinGalois.LabelledConfigurationBounds.ExponentialFiniteSumIdentity
  hW : W.Ax c
  hι : 0 ≤ W.ι i
  one_le : 1 ≤ KD
  bd : ∃ b : B.P → ℝ, ∀ a, ArtinGalois.A6.Tame W c i N a → ∀ p, ‖a p‖ ≤ b p
  hD : ∀ a a', ArtinGalois.A6.Tame W c i N a → ArtinGalois.A6.Tame W c i N a' → ∀ z : ℂ, W.ι i ≤ z.re →
    ‖D (sh a z) a'‖ ≤ KD
  sym : ∀ z p, conj (lz W c i e₂ z p) = lz W c i e₂ z (bar p)

def Rep (n : ℕ) (Y L Bd : ℝ) (F : W.Pt i → ℂ) : Prop :=
  ∃ (U : Type) (_ : MeasurableSpace U) (m : Measure U) (G : U → ℂ) (a : U → B.P → ℂ),
    SFinite m ∧ Integrable G m ∧ (∀ p, Measurable fun u => a u p) ∧ (∀ u, IsShiftedTame W c i n (a u)) ∧
    (∀ u, Sup Y (a u)) ∧ (∀ μ : B.P →₀ ℕ, L < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) ∧
    (∫ u, ‖G u‖ ∂m) ≤ Bd ∧ ∀ z, F z = ∫ u, G u * GaussianExponential (lz W c i e₂ z) (a u) ∂m

variable {W c i e₂} {N n n' : ℕ} {KD Y L L' Bd Bd' : ℝ} {F F' : W.Pt i → ℂ}

theorem rep_mono (h : Rep W c i e₂ n Y L Bd F) (hn : n ≤ n') (hL : L ≤ L') (hB : Bd ≤ Bd') :
    Rep W c i e₂ n' Y L' Bd' F := by
  obtain ⟨U, _, m, G, a, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨U, _, m, G, a, h0, h1, h2, fun u => isShiftedTame_mono (h3 u) hn, h4,
    fun μ hμ => h5 μ (hL.trans_lt hμ), h6.trans hB, h7⟩

theorem Rep.nonneg (h : Rep W c i e₂ n Y L Bd F) : 0 ≤ Bd := by
  obtain ⟨U, _, m, G, a, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact le_trans (integral_nonneg fun u => norm_nonneg _) h6

variable (E : Env W c i e₂ N KD)
include E

theorem Env.hB : B.toPlaces.HasBoundedNormMultiplicity := E.hW.pl

theorem rep_one (Y : ℝ) : Rep W c i e₂ 0 Y 1 1 (fun _ => 1) := by
  refine ⟨Unit, inferInstance, Measure.dirac (), fun _ => 1, fun _ => 0, inferInstance,
    integrable_const _, fun _ => measurable_const, fun _ => isShiftedTame_zero 0, fun _ _ _ => rfl,
    fun μ hμ => ?_, by simp, fun z => by simp [GaussianExponential, pr]⟩
  have h0 : μ ≠ 0 := by rintro rfl; simp [len] at hμ
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 h0
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hp
  have : mono (0 : B.P → ℂ) μ = 0 :=
    Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hp) (by simp [hp])
  simp [this]

theorem rep_conj (h : Rep W c i e₂ n Y L Bd F) : Rep W c i e₂ n Y L Bd fun z => conj (F z) := by
  obtain ⟨U, _, m, G, a, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨U, _, m, fun u => conj (G u), fun u => st (a u), h0,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp h1,
    fun p => Complex.continuous_conj.measurable.comp (h2 _), fun u => isShiftedTame_st E.hM E.hW (h3 u),
    fun u p hp => by simp [st, h4 u (bar p) (by rw [placeNorm_bar₃ E.hM E.hB]; exact hp)],
    fun μ hμ => ?_, by simpa using h6, fun z => ?_⟩
  · obtain ⟨-, hl⟩ := mono_map_bar E.hM E.hB (0 : B.P → ℂ) μ
    simp only [fun u => (mono_map_bar E.hM E.hB (a u) μ).1, ← map_mul, integral_conj]
    rw [h5 _ (by rw [hl]; exact hμ), map_zero]
  · simp only [h7 z, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun u => by
      simp only [map_mul, conj_gaussianExponential E.hM E.hB _ _ (E.sym z)])

theorem Env.norm_exp_dataPairing_le_of_tame {a a' : B.P → ℂ} (h : IsShiftedTame W c i n a) (hn : n ≤ N) (h' : IsShiftedTame W c i n' a') (hn' : n' ≤ N) :
    ‖exp (pr a a')‖ ≤ KD :=
  norm_exp_pr_le_of_isShiftedTame E.hD (isShiftedTame_mono h hn) (tame_of_isShiftedTame E.hM E.hW (isShiftedTame_mono h' hn') E.hι)

theorem rep_mul (h : Rep W c i e₂ n Y L Bd F) (h' : Rep W c i e₂ n' Y L' Bd' F')
    (hn : n + n' ≤ N) (hL : 1 ≤ L) (hL' : 1 ≤ L') :
    Rep W c i e₂ (n + n') Y (L * L') (KD * Bd * Bd') fun z => F z * F' z := by
  have hBd := h.nonneg
  obtain ⟨U, _, m, G, a, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨U', _, m', G', a', k0, k1, k2, k3, k4, k5, k6, k7⟩ := h'
  have hM := E.hM
  have hB := E.hB
  obtain ⟨b₀, hb₀⟩ := E.bd
  set b : B.P → ℝ := fun p => if (nm p : ℝ) ≤ Y then |b₀ p| else 0 with hb
  have hb0 : ∀ p, 0 ≤ b p := fun p => by simp only [hb]; split_ifs <;> positivity
  have hbs : ∀ (x : B.P → ℂ) (k : ℕ), k ≤ N → IsShiftedTame W c i k x → Sup Y x → ∀ p, ‖x p‖ ≤ b p := by
    intro x k hk hx hs p
    simp only [hb]
    split_ifs with hY
    · exact (hb₀ x (tame_of_isShiftedTame hM E.hW (isShiftedTame_mono hx hk) E.hι) p).trans (le_abs_self _)
    · rw [hs p (not_le.1 hY), norm_zero]
  have ha := fun u => hbs _ n (by omega) (h3 u) (h4 u)
  have ha' := fun u => hbs _ n' (by omega) (k3 u) (k4 u)
  have hpm : Measurable fun t : U × U' => exp (pr (a t.1) (a' t.2)) := by
    simp only [fun t : U × U' => dataPairing_eq_sum hM hB (h4 t.1) (a' t.2)]
    exact Complex.continuous_exp.measurable.comp (Finset.measurable_sum _ fun p _ =>
      ((h2 p).comp measurable_fst).mul ((k2 _).comp measurable_snd))
  have hpb : ∀ t : U × U', ‖exp (pr (a t.1) (a' t.2))‖ ≤ KD := fun t =>
    E.norm_exp_dataPairing_le_of_tame (h3 t.1) (by omega) (k3 t.2) (by omega)
  have hGG := h1.mul_prod k1
  refine ⟨U × U', inferInstance, m.prod m', fun t => G t.1 * G' t.2 * exp (pr (a t.1) (a' t.2)),
    fun t => a t.1 + a' t.2, inferInstance,
    hGG.mul_bdd hpm.aestronglyMeasurable (ae_of_all _ hpb),
    fun p => ((h2 p).comp measurable_fst).add ((k2 p).comp measurable_snd),
    fun t => isShiftedTame_add (h3 t.1) (k3 t.2), fun t p hp => by simp [h4 t.1 p hp, k4 t.2 p hp],
    fun μ hμ => ?_, ?_, fun z => ?_⟩
  · let Gen : ℝ → Set (U × U' → ℂ) := fun x => {f | ∃ κ ν : B.P →₀ ℕ,
      x ≤ Real.log (len κ) + Real.log (len ν) ∧ f = fun t => mono (a t.1) κ * mono (a' t.2) ν}
    have l1 : Real.log (len (0 : B.P →₀ ℕ)) = 0 := by simp [len]
    have ll : ∀ κ ν : B.P →₀ ℕ, Real.log (len (κ + ν)) = Real.log (len κ) + Real.log (len ν) := by
      intro κ ν
      rw [len_add hM hB, Nat.cast_mul, Real.log_mul] <;>
        exact ne_of_gt (one_pos.trans_le (one_le_len hM hB _))
    have hG : Grd Gen := by
      refine ⟨⟨0, 0, by rw [l1]; norm_num, by funext t; simp [mono]⟩, ?_⟩
      rintro x y _ _ ⟨κ, ν, hx, rfl⟩ ⟨κ', ν', hy, rfl⟩
      refine ⟨κ + κ', ν + ν', by rw [ll, ll]; linarith, funext fun t => ?_⟩
      simp only [Pi.mul_apply, mono_add hM hB]; ring
    have sa : ∀ p, (fun t : U × U' => a t.1 p) ∈ Spn Gen (Real.log (nm p)) := fun p =>
      Submodule.subset_span ⟨Finsupp.single p 1, 0, by simp [len], funext fun t => by simp [mono]⟩
    have sa' : ∀ p, (fun t : U × U' => a' t.2 p) ∈ Spn Gen (Real.log (nm p)) := fun p =>
      Submodule.subset_span ⟨0, Finsupp.single p 1, by simp [len], funext fun t => by simp [mono]⟩
    have hf := hG.mono_mem hM hB (fun t => a t.1 + a' t.2) (fun p => Real.log (nm p))
      (fun p => Submodule.add_mem _ (sa p) (sa' p)) μ
    rw [log_len hM hB] at hf
    have hl : ∀ p, (fun t : U × U' => a t.1 p * a' t.2 (bar p)) ∈ Spn Gen 0 := fun p =>
      Submodule.subset_span ⟨Finsupp.single p 1, Finsupp.single (bar p) 1, by
        simp only [len, Finsupp.prod_single_index, pow_zero, pow_one]
        have := Real.log_nonneg (show (1 : ℝ) ≤ nm p by exact_mod_cast (by have := two_le_placeNorm₂ hM hB p; omega))
        have := Real.log_nonneg (show (1 : ℝ) ≤ nm (bar p) by
          exact_mod_cast (by have := two_le_placeNorm₂ hM hB (bar p); omega))
        linarith, funext fun t => by simp [mono]⟩
    have key := hG.vanish hM hB hGG (Λ := Real.log (L * L')) (x := Real.log (len μ))
      (Real.log_lt_log (by positivity) hμ) ?_ hf
      (measurable_mono (fun p => ((h2 p).comp measurable_fst).add ((k2 p).comp measurable_snd)) μ)
      (C := ‖mono (fun p => ((b p + b p : ℝ) : ℂ)) μ‖)
      (fun t => norm_mono_le (fun p => (norm_add_le _ _).trans (add_le_add (ha _ p) (ha' _ p))) μ)
      (fun t p => a t.1 p * a' t.2 (bar p)) (fun p => ((h2 p).comp measurable_fst).mul ((k2 _).comp measurable_snd))
      hl (fun p => b p * b (bar p)) (fun t p => by
        rw [norm_mul]; exact mul_le_mul (ha _ p) (ha' _ _) (norm_nonneg _) (hb0 p))
      (summable_of_hasFiniteSupport ((finite_setOf_nm_le hM hB Y).subset fun p hp => by
        by_contra h
        exact hp (by simp [hb, show ¬ (nm p : ℝ) ≤ Y from h])))
    · rw [← key]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [pr]
      ring
    · rintro y hy _ ⟨κ, ν, hκ, rfl⟩
      have e : (fun t : U × U' => G t.1 * G' t.2 * (mono (a t.1) κ * mono (a' t.2) ν)) =
          fun t => (G t.1 * mono (a t.1) κ) * (G' t.2 * mono (a' t.2) ν) := funext fun t => by ring
      rw [e]
      refine ⟨(h1.mul_bdd (measurable_mono h2 κ).aestronglyMeasurable
        (ae_of_all _ fun u => norm_mono_le (ha u) κ)).mul_prod
        (k1.mul_bdd (measurable_mono k2 ν).aestronglyMeasurable
        (ae_of_all _ fun u => norm_mono_le (ha' u) ν)), ?_⟩
      rw [integral_prod_mul (fun u => G u * mono (a u) κ) (fun u => G' u * mono (a' u) ν)]
      rcases lt_or_ge L (len κ) with hh | hh
      · rw [h5 κ hh, zero_mul]
      rcases lt_or_ge L' (len ν) with hh' | hh'
      · rw [k5 ν hh', mul_zero]
      exfalso
      rw [Real.log_mul (by positivity) (by positivity)] at hy
      linarith [Real.log_le_log (one_pos.trans_le (one_le_len hM hB κ)) hh,
        Real.log_le_log (one_pos.trans_le (one_le_len hM hB ν)) hh']
  · calc _ ≤ ∫ t, KD * (‖G t.1‖ * ‖G' t.2‖) ∂m.prod m' := by
          refine integral_mono (hGG.mul_bdd hpm.aestronglyMeasurable (ae_of_all _ hpb)).norm
            ((h1.norm.mul_prod k1.norm).const_mul KD) fun t => ?_
          rw [norm_mul, norm_mul, mul_comm KD]
          exact mul_le_mul_of_nonneg_left (hpb t) (by positivity)
      _ = KD * ((∫ u, ‖G u‖ ∂m) * ∫ u, ‖G' u‖ ∂m') := by
          rw [integral_const_mul, integral_prod_mul (fun u => ‖G u‖) (fun u => ‖G' u‖)]
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h6 k6 (integral_nonneg fun u => norm_nonneg _) hBd)
            (zero_le_one.trans E.one_le)
  · dsimp only
    rw [h7 z, k7 z, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    show G t.1 * _ * (G' t.2 * _) = G t.1 * G' t.2 * _ * _
    rw [mul_assoc (G t.1 * G' t.2), ← Vv_mul_Vv_eq_exp_mul_Vv_add hM hB (h4 t.1) (k4 t.2)]
    ring

theorem rep_pow (h : Rep W c i e₂ n Y L Bd F) (hL : 1 ≤ L) :
    ∀ k : ℕ, k * n ≤ N → Rep W c i e₂ (k * n) Y (L ^ k) ((KD * Bd) ^ k) fun z => F z ^ k := by
  intro k
  induction k with
  | zero => intro _; simpa using rep_one E Y
  | succ k ih =>
    intro hk
    rw [Nat.succ_mul] at hk
    have := rep_mul E (ih (by omega)) h hk (one_le_pow₀ hL) hL
    rw [Nat.succ_mul, pow_succ, pow_succ]
    simp only [pow_succ]
    exact rep_mono this le_rfl le_rfl (by rw [mul_comm KD, mul_assoc])

theorem rep_sq (h : Rep W c i e₂ n Y L Bd F) (hL : 1 ≤ L) (k : ℕ) (hk : k * n + k * n ≤ N) :
    Rep W c i e₂ (k * n + k * n) Y (L ^ k * L ^ k) (KD * (KD * Bd) ^ k * (KD * Bd) ^ k)
      fun z => ((‖F z‖ ^ (2 * k) : ℝ) : ℂ) := by
  have h1 := rep_pow E h hL k (by omega)
  have := rep_mul E h1 (rep_conj E h1) hk (one_le_pow₀ hL) (one_le_pow₀ hL)
  convert this using 2 with z
  rw [map_pow, ← mul_pow, Complex.mul_conj']
  push_cast
  ring

end ArtinGaloisProofs.CutoffMomentBound
