import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.MassBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Mass
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies
open ArtinGaloisProofs.ConfigMeasureFubini (tup finite_tup pool_finite box dens nu_eq theta_pos)
variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

lemma norm_sh (P : ArtinGalois.AW.Places) (a : P.P → ℂ) (u : ℂ) {p : P.P} (hp : 0 < nm p) :
    ‖sh a u p‖ = ‖a p‖ * (nm p : ℝ) ^ (-u.re) := by
  rw [sh, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hp), neg_re]

lemma nu_split (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (Φ Ψ : List (Ptc B) → ℂ)
    (h : ∀ cf : List (Ptc B), cf ≠ [] → cf.length ≤ c.R → Ψ cf = Φ cf) (h0 : Ψ [] = 0) :
    W.nu c i σ Φ = Φ [] + W.nu c i σ Ψ := by
  simp only [nu_eq ax, Finset.sum_range_succ']
  have hs : ∀ k ∈ Finset.range c.R, ∀ (π : Fin (k + 1) → B.Form) (t : Fin (k + 1) → ℝ),
      Ψ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) = Φ (List.ofFn fun a => (π a, (σ : ℂ) + t a * I)) := fun k hk π t =>
    h _ (by simp) (by simpa using Finset.mem_range.1 hk)
  rw [add_comm (Φ []), add_assoc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_) ?_
  · simp only [hs k hk]
  · have hu : (finite_tup ax i 0).toFinset = {Fin.elim0} := by
      ext π
      exact ⟨fun _ => Finset.mem_singleton.2 (Subsingleton.elim _ _),
        fun _ => (Set.Finite.mem_toFinset _).2 ⟨fun a => a.elim0, by simp⟩⟩
    have hv : volume.real (box W c i 0) = 1 := by rw [box, Measure.real, volume_pi_pi]; simp
    have hpt : ∀ (F : List (Ptc B) → ℂ) (t : Fin 0 → ℝ),
        dens W c i σ Fin.elim0 t * F (List.ofFn fun a => (Fin.elim0 a, (σ : ℂ) + t a * I)) = F [] := fun F t => by
      simp [dens]
    simp only [hu, Finset.sum_singleton, hpt, setIntegral_const, hv, h0]
    simp

lemma part_bound {K : ℝ} (hK : ∀ π, B.rank π ≤ c.R → ∀ p, ‖B.dat π p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ))
    {π : B.Form} (hπ : B.rank π ≤ c.R) (u : ℂ) (hu : -(c.ϑ / 2) ≤ u.re) (p : B.P) (hp : 1 ≤ nm p) :
    ‖sh (W.dat π) u p‖ ≤ |K| * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  rw [norm_sh B.toPlaces _ u hp]
  have hd : ‖W.dat π p‖ ≤ |K| * (nm p : ℝ) ^ (-c.ϑ) := by
    refine le_trans ?_ ((hK π hπ p).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
    unfold TowerWithFamilies.dat off
    split_ifs <;> simp
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast hp)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith)) (abs_nonneg K)

lemma J_bounds (ax : W.Ax c) (hnm : ∀ p : B.P, 2 ≤ nm p) {δ : ℝ} (hδ : 0 < δ) : ∃ M T₀ : ℝ, 9 ≤ T₀ ∧ ∀ i, T₀ ≤ W.T i →
    ∀ cf : List (Ptc B), cf.length ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = c.y) →
      (∀ p, ‖W.J cf p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) ∧
      Summable (fun p => ‖sh (W.J cf) ((2 * c.y : ℝ) : ℂ) p‖ ^ 2) ∧
      nsq (sh (W.J cf) ((2 * c.y : ℝ) : ℂ)) ≤ 4 * (c.R : ℝ) ^ 2 * δ * W.𝓛 i := by
  obtain ⟨K, hK, -⟩ := ax.a4.b41
  obtain ⟨T1, h43⟩ := ax.a4.b43 c.C₁ δ hδ
  refine ⟨2 * c.R * |K|, max (max 9 T1) (Real.exp (1 / c.y + 1)), le_max_of_le_left (le_max_left _ _), fun i hi cf hlen hcf => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hT, hT1⟩, hTy⟩ := hi
  have hy := y_pos c
  have hθy : c.y = c.ϑ / 20 := rfl
  have hlog : 1 / c.y + 1 ≤ W.𝓛 i := (Real.le_log_iff_exp_le (by linarith)).2 hTy
  have hlow : W.𝓛 i ^ (-10 : ℝ) ≤ c.y := by
    have h1 : 1 ≤ W.𝓛 i := by linarith [one_div_pos.2 hy]
    refine (Real.rpow_le_rpow_of_exponent_le h1 (show (-10 : ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ (by linarith) hy, ← one_div]
    linarith
  set L : List (B.Form × ℂ) := cf.map (fun ξ => (B.star ξ.1, -ξ.2)) ++ cf with hL
  have hpool : ∀ e ∈ L, W.Pool c i e.1 ∧ (e.2.re = -c.y ∨ e.2.re = c.y) := by
    intro e he
    rw [hL, List.mem_append, List.mem_map] at he
    rcases he with ⟨ξ, hξ, rfl⟩ | he
    · obtain ⟨hp, hr⟩ := hcf ξ hξ
      exact ⟨⟨(ax.a4.star ξ.1).2.1.le.trans hp.1, (ax.a4.star ξ.1).2.2.1.le.trans hp.2⟩, Or.inl (by simp [hr])⟩
    · exact ⟨(hcf e he).1, Or.inr (hcf e he).2⟩
  have hlenL : L.length ≤ 2 * c.R := by simp [hL]; omega
  have hJ : ∀ p, ‖W.J cf p‖ ≤ ∑ j : Fin L.length, ‖sh (W.dat (L.get j).1) (L.get j).2 p‖ := by
    intro p
    have e : (∑ j : Fin L.length, ‖sh (W.dat (L.get j).1) (L.get j).2 p‖)
        = (L.map fun e => ‖sh (W.dat e.1) e.2 p‖).sum := by
      conv_rhs => rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [e, hL, List.map_append, List.sum_append, List.map_map]
    clear e hpool hlenL hL L hlen hcf
    induction cf with
    | nil => simp [TowerWithFamilies.J]
    | cons ξ l ih =>
      have : W.J (ξ :: l) p = (W.hm ξ p - W.hp ξ p) + W.J l p := by simp [TowerWithFamilies.J, TowerWithFamilies.chg]
      rw [this]
      simp only [List.map_cons, List.sum_cons, Function.comp]
      have h1 := norm_sub_le (W.hm ξ p) (W.hp ξ p)
      have h2 := norm_add_le (W.hm ξ p - W.hp ξ p) (W.J l p)
      unfold TowerWithFamilies.hm TowerWithFamilies.hp at h1 h2 ⊢
      linarith
  have hnm1 : ∀ p : B.P, 1 ≤ nm p := fun p => by linarith [hnm p]
  refine ⟨fun p => ?_, ?_⟩
  · refine (hJ p).trans ((Finset.sum_le_sum fun j _ => part_bound hK (hpool _ (List.get_mem L j)).1.1 _ ?_ p (hnm1 p)).trans ?_)
    · rcases (hpool _ (List.get_mem L j)).2 with h | h <;> linarith [theta_pos c]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (2 * (c.R : ℝ))]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hlenL
  set g : Fin L.length → B.P → ℝ := fun j p => ‖sh (W.dat (L.get j).1) (((L.get j).2.re + 2 * c.y : ℝ) : ℂ) p‖ ^ 2 with hg
  have hx : ∀ j : Fin L.length, c.y ≤ (L.get j).2.re + 2 * c.y := fun j => by
    rcases (hpool _ (List.get_mem L j)).2 with h | h <;> linarith
  have hgs : ∀ j, Summable (g j) := fun j =>
    ax.a4.summ _ (hpool _ (List.get_mem L j)).1.1 _ (by linarith [hx j])
  have hgb : ∀ j, ∑' p, g j p ≤ δ * W.𝓛 i := fun j =>
    (h43 (W.T i) hT1 _ (hlow.trans (hx j))).2 _ (hpool _ (List.get_mem L j)).1.1 (hpool _ (List.get_mem L j)).1.2
  have hpt : ∀ p, ‖sh (W.J cf) ((2 * c.y : ℝ) : ℂ) p‖ ^ 2 ≤ (L.length : ℝ) * ∑ j, g j p := by
    intro p
    have h1 : ‖sh (W.J cf) ((2 * c.y : ℝ) : ℂ) p‖ ≤
        ∑ j, ‖sh (W.dat (L.get j).1) (((L.get j).2.re + 2 * c.y : ℝ) : ℂ) p‖ := by
      rw [norm_sh B.toPlaces _ _ (hnm1 p)]
      refine (mul_le_mul_of_nonneg_right (hJ p) (by positivity)).trans_eq ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sh B.toPlaces _ _ (hnm1 p), norm_sh B.toPlaces _ _ (hnm1 p), mul_assoc,
        ← Real.rpow_add (by exact_mod_cast hnm1 p), ofReal_re, ofReal_re, neg_add]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    simp [hg]
  have hsum : Summable fun p => (L.length : ℝ) * ∑ j, g j p :=
    (summable_sum fun j _ => hgs j).mul_left _
  have hsq := Summable.of_nonneg_of_le (fun p => by positivity) hpt hsum
  refine ⟨hsq, (hsq.tsum_le_tsum hpt hsum).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => hgs j]
  have hl : (L.length : ℝ) ≤ 2 * c.R := by exact_mod_cast hlenL
  have h0 : 0 ≤ δ * W.𝓛 i := mul_nonneg hδ.le (by linarith [one_div_pos.2 hy])
  have hS : ∑ j, ∑' p, g j p ≤ (L.length : ℝ) * (δ * W.𝓛 i) :=
    (Finset.sum_le_sum fun j _ => hgb j).trans_eq (by simp)
  refine (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)).trans ?_
  calc (L.length : ℝ) * (L.length * (δ * W.𝓛 i)) ≤ (2 * c.R) * ((2 * c.R) * (δ * W.𝓛 i)) := by gcongr
    _ = _ := by ring

theorem e52 (tl : ArtinGalois.MeanValueTheory.BasicEstimatesConjunction) (hm : ArtinGalois.A6.Mass) : ArtinGalois.A6.ShortFunctionEstimate := by
  obtain ⟨⟨hMono, -, hPoly, -, hMeanStatement, -, hPoint⟩, -⟩ := tl
  intro c e
  obtain ⟨C', hM⟩ := hm c
  have hy := y_pos c
  refine ⟨⌈max (|e| + 1) ((2 / c.y) * (C' + |e| + 1))⌉₊, fun B W hN ax K₀ => ?_⟩
  obtain ⟨hN1, hN2⟩ := max_le_iff.1 (Nat.ceil_le.1 hN)
  set δ : ℝ := 1 / (2 * (c.R : ℝ) ^ 2 + 1) with hδd
  obtain ⟨M, T1, hT9, hJ⟩ := J_bounds ax (δ := δ) (fun p => ((hMono B.toPlaces ax.pl).1 p).2.2.2) (by positivity)
  obtain ⟨Kl, hKl⟩ := ax.a3.l32 M
  obtain ⟨Kk, T2, hKk, hkuz⟩ := ax.a5.kuz
  obtain ⟨Km, T3, hKm, hmass⟩ := hM B W ax
  refine ⟨Kk + Km * (|Kl| * (|K₀| + 1)), max (max T1 T2) (max T3 (max (|K₀| + 1) (Real.exp (1 / c.y + 1)))), by positivity,
    fun i hi f hf => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hi1, hi2⟩, hi3, hiK, hiy⟩ := hi
  have hT : 9 ≤ W.T i := hT9.trans hi1
  have hlog : 1 / c.y + 1 ≤ W.𝓛 i := (Real.le_log_iff_exp_le (by linarith)).2 hiy
  have hι : W.ι i ≤ c.y := by
    unfold TowerWithFamilies.ι
    rw [div_le_iff₀ (by linarith [one_div_pos.2 hy])]
    have h1 : c.y * (1 / c.y + 1) ≤ c.y * W.𝓛 i := mul_le_mul_of_nonneg_left hlog hy.le
    rw [mul_add, mul_one_div_cancel hy.ne', mul_one] at h1
    linarith
  obtain ⟨-, hpoly⟩ := hPoly B c W ax.pl ax.a3
  obtain ⟨-, hChain_first_antitone, -⟩ := hpoly i
  obtain ⟨o₀, hΓ, -, hf₀⟩ := hPoint B c W ax i
  obtain ⟨hn, hlen, hmean, hE₀⟩ := hf₀ f
  have hX := X_one ax i
  have hy1 : c.y ≤ 1 / 20 := by
    have := theta_le_one c
    unfold Consts.y; linarith
  have hlA : K₀ * W.T i ^ e ≤ W.X i ^ c.A := by
    have h1 : K₀ * W.T i ^ e ≤ W.T i ^ (|e| + 1) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm (W.T i ^ |e|)]
      exact mul_le_mul (by linarith [le_abs_self K₀]) (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self e))
        (by positivity) (by linarith)
    refine h1.trans (le_trans ?_ (le_self_pow₀ hX (by have := ax.A1.1; omega)))
    rw [TowerWithFamilies.X, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hN1
  set l := max 1 (K₀ * W.T i ^ e) with hl
  have hl1 : 1 ≤ l := le_max_left _ _
  have hlT : l ≤ (|K₀| + 1) * W.T i ^ |e| := by
    have h1 := Real.one_le_rpow (show 1 ≤ W.T i by linarith) (abs_nonneg e)
    refine max_le (by nlinarith [abs_nonneg K₀]) ?_
    exact mul_le_mul (by linarith [le_abs_self K₀]) (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self e))
      (by positivity) (by positivity)
  set g : W.K → ℂ := fun x => f (o₀, x) with hg
  have hgl : g ∈ W.LenK i l := (hlen l).1 (hChain_first_antitone (le_max_right _ _) hf)
  have hng : W.nrm i 2 f = W.integralLpNorm 2 g := hn 2
  have hn0 : 0 ≤ W.nrm i 2 f := by
    rw [hng]
    exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  set Φ : List (Ptc B) → ℂ := fun cf => W.mean i (fun z => f z * W.Γs i 0 cf z.1) (W.J cf) with hΦd
  have hΦ : ∀ cf, Φ cf = W.placewiseMean i g (W.J cf) := fun cf => by simp only [hΦd, hΓ, mul_one, hmean, hg]
  have hΦ0 : Φ [] = W.E₀ i f := by
    rw [hΦ, hE₀, show W.J [] = 0 from rfl]
    exact ((hMeanStatement B c W ax.pl ax.a3).2 i l hl1 g hgl).2.1
  set Ψ : List (Ptc B) → ℂ := fun cf => if cf = [] ∨ c.R < cf.length then 0 else Φ cf with hΨ
  have hsplit : W.nu c i c.y Φ = Φ [] + W.nu c i c.y Ψ :=
    nu_split ax i c.y Φ Ψ (fun cf h h' => by simp [hΨ, h, h'.not_gt]) (by simp [hΨ])
  set b := |Kl| * (|K₀| + 1) * W.T i ^ (|e| + 1) * W.nrm i 2 f with hb
  have hb0 : 0 ≤ b := by positivity
  have hbd : ∀ cf, (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = c.y ∧ |ξ.2.im| ≤ 3 * W.H c i) →
      ‖Ψ cf‖ ≤ b ∧ (ArtinGalois.A6.rkL cf < 1 → Ψ cf = 0) := by
    intro cf hcf
    simp only [hΨ]
    split_ifs with hd
    · simp [hb0]
    push Not at hd
    constructor
    · obtain ⟨h1, h2, h3⟩ := hJ i hi1 cf hd.2 fun ξ hξ => ⟨(hcf ξ hξ).1, (hcf ξ hξ).2.1⟩
      rw [hΦ]
      refine (((hKl i).2 l hl1 g hgl).2 _ h1 (2 * c.y) (by linarith) h2).trans ?_
      have he : Real.exp (nsq (sh (W.J cf) ((2 * c.y : ℝ) : ℂ)) / 2) ≤ W.T i := by
        rw [← Real.exp_log (show 0 < W.T i by linarith)]
        refine Real.exp_le_exp.2 ?_
        have hδ : 2 * (c.R : ℝ) ^ 2 * δ ≤ 1 := by
          rw [hδd, mul_one_div, div_le_one (by positivity)]
          linarith
        have : 2 * (c.R : ℝ) ^ 2 * δ * W.𝓛 i ≤ 1 * W.𝓛 i :=
          mul_le_mul_of_nonneg_right hδ (by linarith [one_div_pos.2 hy])
        unfold TowerWithFamilies.𝓛 at this h3
        linarith
      have hlx : l ^ (2 * c.y) ≤ (|K₀| + 1) * W.T i ^ |e| :=
        ((Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)).trans_eq (Real.rpow_one l)).trans hlT
      rw [← hng]
      calc Kl * W.nrm i 2 f * l ^ (2 * c.y) * Real.exp (nsq (sh (W.J cf) ((2 * c.y : ℝ) : ℂ)) / 2)
          ≤ |Kl| * W.nrm i 2 f * ((|K₀| + 1) * W.T i ^ |e|) * W.T i := by
            refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
            refine mul_le_mul ?_ hlx (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (le_abs_self Kl) hn0
        _ = b := by
            rw [hb, Real.rpow_add (by linarith), Real.rpow_one]
            ring
    · intro h
      match cf, hd.1 with
      | ξ :: tl, _ =>
        have := (ax.a4.rank ξ.1).1
        simp [ArtinGalois.A6.rkL] at h
        omega
  have h1 := hmass i hi3 c.y hι (by linarith) Ψ b 1 hbd
  have h2 := hkuz i hi2 f (hChain_first_antitone hlA hf) c.y hι le_rfl
  rw [← hΦd] at h2
  rw [Nat.cast_one, neg_one_mul] at h1
  have hkey : W.T i ^ C' * W.T i ^ (|e| + 1) * W.X i ^ (-c.y) ≤ W.X i ^ (-c.y / 2) := by
    rw [TowerWithFamilies.X, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
      ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hy] at hN2
    linarith
  have hA : W.X i ^ (-(c.A : ℝ)) ≤ W.X i ^ (-c.y / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hX ?_
    have : (1 : ℝ) ≤ c.A := by exact_mod_cast ax.A1.1
    linarith
  calc ‖W.E i f - W.E₀ i f‖ = ‖(W.E i f - W.nu c i c.y Φ) + W.nu c i c.y Ψ‖ := by
        rw [hsplit, hΦ0]; congr 1; ring
    _ ≤ Kk * W.X i ^ (-(c.A : ℝ)) * W.nrm i 2 f + Km * W.T i ^ C' * W.X i ^ (-c.y) * b :=
        (norm_add_le _ _).trans (add_le_add h2 h1)
    _ = Kk * W.nrm i 2 f * W.X i ^ (-(c.A : ℝ)) +
          Km * (|Kl| * (|K₀| + 1)) * W.nrm i 2 f * (W.T i ^ C' * W.T i ^ (|e| + 1) * W.X i ^ (-c.y)) := by
        rw [hb]; ring
    _ ≤ Kk * W.nrm i 2 f * W.X i ^ (-c.y / 2) + Km * (|Kl| * (|K₀| + 1)) * W.nrm i 2 f * W.X i ^ (-c.y / 2) := by
        gcongr
    _ = _ := by ring

end ArtinGaloisProofs.A6Mass

theorem ArtinGalois.MeanValueTheory.mass_holds : ArtinGalois.MeanValueTheory.Mass := fun _ => ArtinGaloisProofs.A6Mass.mass

theorem ArtinGalois.MeanValueTheory.shortFunctionEstimateReduction_holds : ArtinGalois.MeanValueTheory.ShortFunctionEstimateReduction := fun tl hm _ => ArtinGaloisProofs.A6Mass.e52 tl hm
