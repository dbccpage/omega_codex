import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.HalaszMontgomery

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.End
variable {P ι : Type} {d : ℕ} {Q : P → ℝ} {B D δ : ℝ} {b : P → ℂ} {t : ι → P → ℂ} {z : ι → Fin d → ℂ} {π : ι}

theorem log_top : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop := by
  refine Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ?_)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.sub_const 1
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_pos.2 (show 1 < s from hs)

theorem near_one : ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Set.Ioc (1 : ℝ) 2 := Ioc_mem_nhdsGT (by norm_num)

def co (t : ι → P → ℂ) (z : ι → Fin d → ℂ) (V : Finset P) (a : Fin d ⊕ V) (σ : ι) : ℂ := Sum.elim (z σ) (fun v : V => t σ v) a

theorem co_le (hB : 1 ≤ B) (ht : ∀ σ v, ‖t σ v‖ ≤ B) (V : Finset P) (a : Fin d ⊕ V) (σ : ι) : ‖co t z V a σ‖ ≤ B * size (z σ) := by
  have := one_le_size (z σ)
  rcases a with i | v
  · exact (le_size (z σ) i).trans (le_mul_of_one_le_left (by linarith) hB)
  · exact (ht σ v).trans (le_mul_of_one_le_right (by linarith) this)

theorem co_split (V : Finset P) (M : List (Fin d ⊕ V)) : ∃ (I : List (Fin d)) (U : List P), (∀ v ∈ U, v ∈ V) ∧
    ∀ σ, (M.map (co t z V · σ)).prod = (I.map (z σ)).prod * (U.map (t σ)).prod := by
  induction M with
  | nil => exact ⟨[], [], by simp, by simp⟩
  | cons a M ih =>
    obtain ⟨I, U, hU, h⟩ := ih
    rcases a with i | v
    · exact ⟨i :: I, U, hU, fun σ => by simp only [List.map_cons, List.prod_cons, h σ]; simp only [co, Sum.elim_inl]; ring⟩
    · refine ⟨I, v :: U, fun u hu => ?_, fun σ => by simp only [List.map_cons, List.prod_cons, h σ]; simp only [co, Sum.elim_inr]; ring⟩
      rcases List.mem_cons.1 hu with rfl | hu
      exacts [v.2, hU u hu]

theorem apart (h1 : ∀ v, 1 ≤ Q v) (hs : ∀ s > (1 : ℝ), Summable fun v => Q v ^ (-s)) (hB : 1 ≤ B)
    (hb : ∀ v, ‖b v‖ ≤ B) (ht : ∀ σ v, ‖t σ v‖ ≤ B) (hD : 0 < D) (hδ : 0 < δ)
    (hlog : ∀ᶠ s : ℝ in 𝓝[>] 1, B * B * ∑' v, Q v ^ (-s) ≤ D * Real.log (s - 1)⁻¹)
    (hcorr : ∃ᶠ s : ℝ in 𝓝[>] 1, δ * Real.log (s - 1)⁻¹ ≤ pair Q s b (t π)) {O : ι → Prop} {c : ℝ} (hc : 0 ≤ c)
    (hcv : ∀ σ, σ ≠ π → O σ → ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      pair Q s (t σ) (t π) ≤ c * (1 + Real.log (size (z σ)) + Real.log (size (z π)))) (T : Finset P) :
    ∃ V : Finset P, (∀ v ∈ V, v ∉ T) ∧ ∃ η > (0 : ℝ), η ≤ 1 ∧ ∀ σ, σ ≠ π → O σ → ∃ a, η ≤ ‖co t z V a π - co t z V a σ‖ := by
  set M : ℝ := c * (1 + Real.log (size (z π) + d) + Real.log (size (z π))) + 2 * (B * B) * (T.card + 1) + 1 with hM
  have norms_le_uniformBound : ∀ᶠ s : ℝ in 𝓝[>] 1, M < δ ^ 2 / D * Real.log (s - 1)⁻¹ :=
    (log_top.const_mul_atTop (by positivity)).eventually_gt_atTop M
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := (hcorr.and_eventually (hlog.and (norms_le_uniformBound.and near_one))).exists
  have hpp : M < pair Q s (t π) (t π) := by
    have h := halasz_montgomery_inequality h1 (hs s hs4.1) hb ht {π} (δ / D)
    simp only [Finset.sum_singleton] at h
    have := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 2 * (δ / D) by positivity)
    have := mul_le_mul_of_nonneg_left hs2 (sq_nonneg (δ / D))
    have e : 2 * (δ / D) * (δ * Real.log (s - 1)⁻¹) - (δ / D) ^ 2 * (D * Real.log (s - 1)⁻¹) = δ ^ 2 / D * Real.log (s - 1)⁻¹ := by
      field_simp; ring
    linarith
  obtain ⟨V, hV, η, hη, hsep⟩ := separate h1 (by linarith [hs4.1]) (hs s hs4.1) (by linarith) (ht π) T
  refine ⟨V, hV, min η 1, lt_min hη one_pos, min_le_right _ _, fun σ hσ hO => ?_⟩
  by_cases hz : ∃ i, 1 ≤ ‖z π i - z σ i‖
  · obtain ⟨i, hi⟩ := hz
    exact ⟨.inl i, (min_le_right _ _).trans hi⟩
  push Not at hz
  have hsz : size (z σ) ≤ size (z π) + d := by
    have : ∑ i, ‖z σ i‖ ≤ ∑ i, (‖z π i‖ + 1) := Finset.sum_le_sum fun i _ => by
      have := norm_sub_norm_le (z σ i) (z π i)
      rw [norm_sub_rev] at this
      linarith [hz i]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    unfold size; linarith
  have hl := Real.log_le_log (by linarith [one_le_size (z σ)]) hsz
  obtain ⟨v, hv, h⟩ := hsep (t σ) (ht σ) (by
    have := hcv σ hσ hO s hs4
    have := mul_le_mul_of_nonneg_left hl hc
    linarith)
  exact ⟨.inr ⟨v, hv⟩, (min_le_left _ _).trans h⟩

set_option maxHeartbeats 1600000 in
theorem one_prime (h1 : ∀ v, 1 ≤ Q v) (hs : ∀ s > (1 : ℝ), Summable fun v => Q v ^ (-s)) (hB : 1 ≤ B)
    (hb : ∀ v, ‖b v‖ ≤ B) (ht : ∀ σ v, ‖t σ v‖ ≤ B) (hδ : 0 < δ)
    (hlog : ∀ᶠ s : ℝ in 𝓝[>] 1, B * B * ∑' v, Q v ^ (-s) ≤ D * Real.log (s - 1)⁻¹)
    {Occ : ℕ → ι → Prop} {T : Finset P} {C : ℕ} {E : ℕ → ℝ → ι → ℂ} (H : Terms Q b t z π Occ T C E)
    {V : Finset P} (hV : ∀ v ∈ V, v ∉ T) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hsep : ∀ σ, σ ≠ π → Occ 0 σ → ∃ a, η ≤ ‖co t z V a π - co t z V a σ‖)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεK : (K + 2) * ε ≤ δ / 4) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, δ * Real.log (s - 1)⁻¹ ≤ pair Q s b (t π) → ∀ F : Finset ι, F.card ≤ K →
      (∀ σ ∈ F, Occ 0 σ ∧ Real.log (size (z σ)) ≤ ε * Real.log (s - 1)⁻¹) →
      (∀ σ (m : ℕ), Occ m σ → m ≤ ε * Real.log (s - 1)⁻¹ → Real.log (size (z σ)) ≤ ε * Real.log (s - 1)⁻¹ →
        δ / 2 * Real.log (s - 1)⁻¹ ≤ pair Q s b (t σ) → σ ∈ F) → False := by
  set e : ℝ := ε / (C + 1) with he
  have he0 : 0 < e := by positivity
  set A : ℝ := C / e with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (D / ε)
  have hmono : ∀ M : List (Fin d ⊕ V), ∀ᶠ j : ℕ in atTop, ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      Summable (fun σ => (M.map (co t z V · σ)).prod * E j s σ) ∧
      ‖∑' σ, (M.map (co t z V · σ)).prod * E j s σ‖ ≤ (s - 1)⁻¹ ^ C * Real.exp (-(A * j)) := by
    intro M
    obtain ⟨I, U, hU, h⟩ := co_split (t := t) (z := z) V M
    filter_upwards [H.small I U A (fun v hv => hV v (hU v hv)), H.sum M.length] with j hj hj' s hs'
    refine ⟨?_, by simpa only [h] using hj s hs'⟩
    have hsum := summable_of_sum_le (fun σ => by have := one_le_size (z σ); positivity) (hj' s hs')
    refine Summable.of_norm_bounded (hsum.mul_left (B ^ M.length * Real.exp (B * B * ∑' v, Q v ^ (-s)))) fun σ => ?_
    have hz := one_le_size (z σ)
    have p1 := prod_le (co t z V · σ) (show 1 ≤ B * size (z σ) by nlinarith) _ M le_rfl fun a _ => co_le hB ht V a σ
    have p2 : 1 ≤ Real.exp (B * B * ∑' v, Q v ^ (-s)) * Real.exp (-pair Q s b (t σ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [pair_le h1 (hs s hs'.1) hb (ht σ)])
    rw [norm_mul]
    calc _ ≤ (B * size (z σ)) ^ M.length * ‖E j s σ‖ * 1 := by rw [mul_one]; gcongr
      _ ≤ (B * size (z σ)) ^ M.length * ‖E j s σ‖ * (Real.exp (B * B * ∑' v, Q v ^ (-s)) * Real.exp (-pair Q s b (t σ))) := by
        gcongr
      _ = _ := by rw [mul_pow]; ring
  have hfac := factors (co t z V) E (fun j s => (s - 1)⁻¹ ^ C * Real.exp (-(A * j))) _ hmono K []
  have hj : Tendsto (fun s : ℝ => ⌊e * Real.log (s - 1)⁻¹⌋₊) (𝓝[>] 1) atTop :=
    tendsto_nat_floor_atTop.comp (log_top.const_mul_atTop he0)
  have norms_le_uniformBound : ∀ᶠ s : ℝ in 𝓝[>] 1, (2 * B) ^ K * (Real.exp A + 1) < η ^ K * Real.exp (δ / 4 * Real.log (s - 1)⁻¹) :=
    ((Real.tendsto_exp_atTop.comp (log_top.const_mul_atTop (show 0 < δ / 4 by positivity))).const_mul_atTop
      (show 0 < η ^ K by positivity)).eventually_gt_atTop _
  filter_upwards [hj.eventually hfac, hj.eventually H.occ, hj.eventually (H.sum (K + N)), hj.eventually H.main, near_one, hlog,
    norms_le_uniformBound, log_top.eventually_ge_atTop 0] with s hfac hocc hsum hmain hs' hlog norms_le_uniformBound hL hπ F hF hF0 hFl
  clear hmono hj
  have hℓ : (s - 1)⁻¹ = Real.exp (Real.log (s - 1)⁻¹) := (Real.exp_log (inv_pos.2 (sub_pos.2 hs'.1))).symm
  have hℓ' : s - 1 = Real.exp (-Real.log (s - 1)⁻¹) := by rw [Real.exp_neg, ← hℓ, inv_inv]
  replace hfac := hfac s hs'
  replace hocc := hocc s hs'
  replace hsum := hsum s hs'
  replace hmain := hmain s
  generalize Real.log (s - 1)⁻¹ = L at *
  have j1 := Nat.floor_le (show 0 ≤ e * L by positivity)
  have j2 := Nat.lt_floor_add_one (e * L)
  generalize ⌊e * L⌋₊ = j at *
  have hu0 : 0 ≤ ε * L := by positivity
  have hCj : (C : ℝ) * j ≤ ε * L := by
    have : ((C : ℝ) + 1) * (e * L) = ε * L := by rw [he]; field_simp
    have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    have : 0 ≤ e * L := by positivity
    nlinarith
  have hAj : (C : ℝ) * L - A * j ≤ A := by
    have : A * (e * L) = C * L := by rw [hA]; field_simp
    nlinarith
  have hx : 1 ≤ Real.exp (ε * L) := Real.one_le_exp hu0
  replace hmain := hmain ⟨hs'.1, by
    have : Real.exp (-L) ≤ Real.exp (-(C * j)) := Real.exp_le_exp.2 (by nlinarith)
    linarith⟩
  have hsz : ∀ σ, Real.log (size (z σ)) ≤ ε * L ↔ size (z σ) ≤ Real.exp (ε * L) := fun σ =>
    Real.log_le_iff_le_exp (by linarith [one_le_size (z σ)])
  choose a ha using fun σ : F.erase π => hsep σ (Finset.mem_erase.1 σ.2).1 (hF0 σ (Finset.mem_erase.1 σ.2).2).1
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ : ∃ G : List ((Fin d ⊕ V) × ℂ), G.length ≤ K ∧ (∀ p ∈ G, ‖p.2‖ ≤ B * Real.exp (ε * L)) ∧
      (∀ p ∈ G, η ≤ ‖co t z V p.1 π - p.2‖) ∧ ∀ σ ∈ F, σ ≠ π → ∃ p ∈ G, co t z V p.1 σ - p.2 = 0 := by
    refine ⟨(F.erase π).attach.toList.map fun σ => (a σ, co t z V (a σ) σ), ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList, Finset.card_attach]
      exact Finset.card_erase_le.trans hF
    · intro p hp
      obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hp
      exact (co_le hB ht V _ _).trans
        (mul_le_mul_of_nonneg_left ((hsz σ).1 (hF0 σ (Finset.mem_erase.1 σ.2).2).2) (by linarith))
    · intro p hp
      obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hp
      exact ha σ
    · intro σ hσ hne
      exact ⟨_, List.mem_map.2 ⟨⟨σ, Finset.mem_erase.2 ⟨hne, hσ⟩⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩, sub_self _⟩
  obtain ⟨s1, b1⟩ := hfac (B * Real.exp (ε * L)) (by positivity) G hG1 hG2
  simp only [List.map_nil, List.prod_nil, one_mul] at s1 b1
  set f : ι → ℂ := fun σ => (G.map fun p => co t z V p.1 σ - p.2).prod * E j s σ with hf
  set u : ι → ℝ := fun σ => ‖E j s σ‖ * Real.exp (-pair Q s b (t σ)) * size (z σ) ^ (K + N) with hu
  have u0 : ∀ σ, 0 ≤ u σ := fun σ => by have := one_le_size (z σ); positivity
  have us : Summable u := summable_of_sum_le u0 hsum
  have ub : ∑' σ, u σ ≤ Real.exp (ε * L) := (us.tsum_le_of_sum_le hsum).trans (Real.exp_le_exp.2 hCj)
  set Y : ℝ := (2 * B) ^ K * Real.exp (ε * L) ^ K with hY
  have hB0 : 0 < B := by linarith
  have hY0 : 0 < Y := by positivity
  have hh : 1 ≤ Real.exp (δ / 2 * L) := Real.one_le_exp (by positivity)
  have hpt : ∀ σ, ‖if σ = π then 0 else f σ‖ ≤ Y * Real.exp (δ / 2 * L) * u σ := by
    intro σ
    have hz := one_le_size (z σ)
    have h0 : 0 ≤ Y * Real.exp (δ / 2 * L) * u σ := by have := u0 σ; positivity
    split_ifs with hne
    · rwa [norm_zero]
    by_cases hE : E j s σ = 0
    · simp only [hf, hE, mul_zero, norm_zero]; exact h0
    have hEE : ‖E j s σ‖ = ‖E j s σ‖ * Real.exp (-pair Q s b (t σ)) * Real.exp (pair Q s b (t σ)) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have hco : ∀ p ∈ G, ‖co t z V p.1 σ - p.2‖ ≤ B * size (z σ) + B * Real.exp (ε * L) := fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (co_le hB ht V _ _) (hG2 p hp))
    by_cases hsm : size (z σ) ≤ Real.exp (ε * L)
    · by_cases hp : δ / 2 * L ≤ pair Q s b (t σ)
      · obtain ⟨p, hp, h⟩ := hG4 σ (hFl σ (C * j) (hocc σ hE) (by exact_mod_cast hCj) ((hsz σ).2 hsm) hp) hne
        have : (G.map fun p => co t z V p.1 σ - p.2).prod = 0 := List.prod_eq_zero (List.mem_map.2 ⟨p, hp, h⟩)
        simp only [hf, this, zero_mul, norm_zero]; exact h0
      · have p1 := prod_le (fun p : (Fin d ⊕ V) × ℂ => co t z V p.1 σ - p.2) (show 1 ≤ 2 * B * Real.exp (ε * L) by nlinarith) K G hG1
          fun p hp => (hco p hp).trans (by nlinarith)
        rw [mul_pow, ← hY] at p1
        have p2 : Real.exp (pair Q s b (t σ)) ≤ Real.exp (δ / 2 * L) * size (z σ) ^ (K + N) :=
          (Real.exp_le_exp.2 (not_le.1 hp).le).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz))
        calc _ = _ := norm_mul _ _
          _ ≤ Y * (‖E j s σ‖ * Real.exp (-pair Q s b (t σ)) * Real.exp (pair Q s b (t σ))) := by rw [← hEE]; gcongr
          _ ≤ Y * (‖E j s σ‖ * Real.exp (-pair Q s b (t σ)) * (Real.exp (δ / 2 * L) * size (z σ) ^ (K + N))) := by gcongr
          _ = _ := by simp only [hu]; ring
    · replace hsm := (not_le.1 hsm).le
      have p1 := prod_le (fun p : (Fin d ⊕ V) × ℂ => co t z V p.1 σ - p.2) (show 1 ≤ 2 * B * size (z σ) by nlinarith) K G hG1
        fun p hp => (hco p hp).trans (by nlinarith)
      have p2 : Real.exp (pair Q s b (t σ)) ≤ size (z σ) ^ N := by
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hsm N)
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ((pair_le h1 (hs s hs'.1) hb (ht σ)).trans (hlog.trans ?_))
        rw [div_le_iff₀ hε] at hN
        nlinarith
      have p3 : (2 * B) ^ K ≤ Y * Real.exp (δ / 2 * L) :=
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)).trans (le_mul_of_one_le_right hY0.le hh)
      calc _ = _ := norm_mul _ _
        _ ≤ (2 * B * size (z σ)) ^ K * (‖E j s σ‖ * Real.exp (-pair Q s b (t σ)) * Real.exp (pair Q s b (t σ))) := by
          rw [← hEE]; gcongr
        _ ≤ (2 * B * size (z σ)) ^ K * (‖E j s σ‖ * Real.exp (-pair Q s b (t σ)) * size (z σ) ^ N) := by gcongr
        _ = (2 * B) ^ K * u σ := by simp only [hu]; rw [mul_pow (2 * B), pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right p3 (u0 σ)
  have r1 : ‖∑' σ, if σ = π then 0 else f σ‖ ≤ Y * Real.exp (δ / 2 * L) * Real.exp (ε * L) :=
    (tsum_of_norm_bounded (us.hasSum.mul_left _) hpt).trans (mul_le_mul_of_nonneg_left ub (by positivity))
  have r2 : ‖∑' σ, f σ‖ ≤ Y * Real.exp A := by
    refine b1.trans (mul_le_mul ?_ ?_ (by rw [hℓ]; positivity) hY0.le)
    · rw [hY, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) K
    · rw [hℓ, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
  have r3 : η ^ K * Real.exp (δ * L - ε * L) ≤ ‖f π‖ := by
    simp only [hf]
    rw [norm_mul]
    exact mul_le_mul (le_prod _ hη.le hη1 K G hG1 hG3) ((Real.exp_le_exp.2 (by linarith)).trans hmain) (by positivity)
      (norm_nonneg _)
  have r4 : ‖f π‖ ≤ ‖∑' σ, f σ‖ + ‖∑' σ, if σ = π then 0 else f σ‖ := by
    refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
    rw [s1.tsum_eq_add_tsum_ite π, add_sub_cancel_right]
  set Z : ℝ := Real.exp (ε * L) ^ K * (Real.exp (δ / 2 * L) * Real.exp (ε * L)) with hZ
  have hZ0 : 0 < Z := by positivity
  have r5 : Real.exp (δ / 4 * L) * Z ≤ Real.exp (δ * L - ε * L) := by
    rw [hZ, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hεK hL
    linarith
  have r6 : Y * Real.exp A ≤ Y * Real.exp A * (Real.exp (δ / 2 * L) * Real.exp (ε * L)) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hh hx)
  have r7 := mul_lt_mul_of_pos_right norms_le_uniformBound hZ0
  have r8 := mul_le_mul_of_nonneg_left r5 (show 0 ≤ η ^ K by positivity)
  have r9 : (2 * B) ^ K * (Real.exp A + 1) * Z =
      Y * Real.exp A * (Real.exp (δ / 2 * L) * Real.exp (ε * L)) + Y * Real.exp (δ / 2 * L) * Real.exp (ε * L) := by
    rw [hY, hZ]; ring
  linarith

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.End

namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open End

theorem s_end : St_end := by
  intro P ι d Q b t z π Occ W H
  by_contra hW
  replace hW : W.Infinite := hW
  obtain ⟨B₀, hB₀⟩ := H.bdd
  obtain ⟨D₀, hD₀⟩ := H.log
  obtain ⟨δ, hδ, hcorr⟩ := H.corr
  obtain ⟨B, hB, hb, ht⟩ : ∃ B : ℝ, 1 ≤ B ∧ (∀ v, ‖b v‖ ≤ B) ∧ ∀ σ v, ‖t σ v‖ ≤ B :=
    ⟨max B₀ 1, le_max_right _ _, fun v => (hB₀ v).1.trans (le_max_left _ _), fun σ v => ((hB₀ v).2 σ).trans (le_max_left _ _)⟩
  obtain ⟨D, hD, hlog⟩ : ∃ D > (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] 1, B * B * ∑' v, Q v ^ (-s) ≤ D * Real.log (s - 1)⁻¹ := by
    refine ⟨B * B * max D₀ 1, by positivity, ?_⟩
    filter_upwards [hD₀, log_top.eventually_ge_atTop 0] with s h hL
    rw [mul_assoc (B * B)]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * D ^ 2 / δ ^ 2)
  obtain ⟨U, hUW, hU⟩ := hW.exists_subset_card_eq K
  have hlz : ∀ σ, 0 ≤ Real.log (size (z σ)) := fun σ => Real.log_nonneg (one_le_size _)
  obtain ⟨c, hc, hcv⟩ : ∃ c > (0 : ℝ), ∀ w ∈ U, ∀ w' ∈ U, ∀ (m m' : ℕ) σ σ', σ ≠ σ' → Occ w m σ → Occ w' m' σ' →
      ∀ s ∈ Set.Ioc (1 : ℝ) 2, pair Q s (t σ) (t σ') ≤ c * (1 + m + m' + Real.log (size (z σ)) + Real.log (size (z σ'))) := by
    refine ((eventually_gt_atTop (0 : ℝ)).and ((eventually_all_finset U).2 fun w hw => (eventually_all_finset U).2 fun w' hw' => ?_)).exists
    obtain ⟨C, hC⟩ := H.convex w (hUW hw) w' (hUW hw')
    filter_upwards [eventually_ge_atTop C] with c hc m m' σ σ' hne h h' s hs
    refine (hC m m' σ σ' hne h h' s hs).trans (mul_le_mul_of_nonneg_right hc ?_)
    have := hlz σ; have := hlz σ'; positivity
  obtain ⟨ε, hε, hε1, hεK, hεc⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ (K + 2) * ε ≤ δ / 4 ∧ c * (5 * ε) ≤ δ ^ 2 / (8 * D) := by
    refine ⟨min 1 (min (δ / 4 / (K + 2)) (δ ^ 2 / (8 * D) / (c * 5))), by positivity, min_le_left _ _, ?_, ?_⟩
    · rw [← le_div_iff₀' (by positivity)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← mul_assoc, ← le_div_iff₀' (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have hone := (eventually_all_finset U).2 fun w hw => show ∀ᶠ s : ℝ in 𝓝[>] 1,
      δ * Real.log (s - 1)⁻¹ ≤ pair Q s b (t π) → ∀ F : Finset ι, F.card ≤ K →
      (∀ σ ∈ F, Occ w 0 σ ∧ Real.log (size (z σ)) ≤ ε * Real.log (s - 1)⁻¹) →
      (∀ σ (m : ℕ), Occ w m σ → m ≤ ε * Real.log (s - 1)⁻¹ → Real.log (size (z σ)) ≤ ε * Real.log (s - 1)⁻¹ →
        δ / 2 * Real.log (s - 1)⁻¹ ≤ pair Q s b (t σ) → σ ∈ F) → False by
    obtain ⟨T, C, E, hT⟩ := H.terms w (hUW hw)
    obtain ⟨V, hV, η, hη, hη1, hsep⟩ := apart (z := z) H.one H.summable hB hb ht hD hδ hlog hcorr (O := Occ w 0) hc.le
      (fun σ hne h s hs => by simpa using hcv w hw w hw 0 0 σ π hne h (H.self w (hUW hw)) s hs) T
    exact one_prime H.one H.summable hB hb ht hδ hlog hT hV hη hη1 hsep K hε hε1 hεK
  obtain ⟨s, hπ, hone, hlog, hs, hL⟩ := (hcorr.and_eventually (hone.and (hlog.and (near_one.and
    ((log_top.const_mul_atTop hε).eventually_ge_atTop 1))))).exists
  generalize Real.log (s - 1)⁻¹ = L at *
  have hL0 : 0 < L := by by_contra h; nlinarith [not_lt.1 h]
  let Lg : P → ι → Prop := fun w σ => ∃ m : ℕ, Occ w m σ ∧ m ≤ ε * L ∧ Real.log (size (z σ)) ≤ ε * L ∧ δ / 2 * L ≤ pair Q s b (t σ)
  have hfew : ∀ F : Finset ι, (∀ σ ∈ F, ∃ w ∈ U, Lg w σ) → F.card < K := by
    intro F hF
    have := card_correlating_classes_le H.one (H.summable s hs.1) hb ht hD hδ hL0 hlog F (fun σ hσ => ?_) (fun σ hσ τ hτ hne => ?_)
    · exact_mod_cast this.trans_lt hK
    · obtain ⟨w, -, m, -, -, -, h⟩ := hF σ hσ
      exact h
    · obtain ⟨w, hw, m, h, h2, h3, -⟩ := hF σ hσ
      obtain ⟨w', hw', m', h', h2', h3', -⟩ := hF τ hτ
      refine (hcv w hw w' hw' m m' σ τ hne h h' s hs).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hεc hL0.le))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hex : ∀ w : U, ∃ σ, Lg w σ ∧ ¬Occ w 0 σ := by
    intro w
    by_contra hcon
    push Not at hcon
    have hfin : {σ | Lg w σ}.Finite := by
      by_contra hi
      obtain ⟨F, hF, hF'⟩ := Set.Infinite.exists_subset_card_eq hi K
      exact (hfew F fun σ hσ => ⟨w, w.2, hF hσ⟩).ne hF'
    refine hone w w.2 hπ hfin.toFinset (hfew _ fun σ hσ => ⟨w, w.2, hfin.mem_toFinset.1 hσ⟩).le (fun σ hσ => ?_)
      fun σ m h h2 h3 h4 => hfin.mem_toFinset.2 ⟨m, h, h2, h3, h4⟩
    have h : Lg w σ := hfin.mem_toFinset.1 hσ
    exact ⟨hcon σ h, h.choose_spec.2.2.1⟩
  choose g hg hg' using hex
  have hinj : Function.Injective g := by
    intro w w' e
    by_contra hne
    obtain ⟨m, h, -⟩ := hg w
    obtain ⟨m', h', -⟩ := hg w'
    exact hg' w (H.two w (hUW w.2) w' (hUW w'.2) m m' _ (fun x => hne (Subtype.ext x)) h (e ▸ h'))
  have := hfew (Finset.univ.image g) fun σ hσ => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hσ
    exact ⟨w, w.2, hg w⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hU] at this
  exact lt_irrefl _ this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
