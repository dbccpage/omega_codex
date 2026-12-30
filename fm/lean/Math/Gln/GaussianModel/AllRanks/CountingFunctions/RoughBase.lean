import Gln.GaussianModel.AllRanks.CountingFunctions.GainingSystems

noncomputable section
namespace Grand.Count.Sizes.UpLow
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {H : Sizes k} {d : ℕ} {𝒯 : Sys Ω → Prop} (u : H.UpLow d 𝒯) (r : k.Rich)
include u r

theorem exists_ent : ∃ (C : ℕ) (D : ℝ), ∀ N : Sys Ω, N.Over k ⊤ → ∃ O V t, 𝒯 O ∧ H.Size O D ∧ H.Gains d C V t ∧
    ent k (O * (V * N)) ≤ ent k O + d * log t + D := by
  obtain ⟨D, up⟩ := u.up
  obtain ⟨C, low⟩ := u.low
  have : 0 ≤ d * log (C + 1) := mul_nonneg (by simp) (log_nonneg (by simp))
  refine ⟨C, D + d * log (C + 1) + 1, fun N n => ?_⟩
  obtain ⟨Y, ⟨ty, s, y⟩, -, near⟩ := exists_ent_near (p := fun Y => 𝒯 Y ∧ ∃ s, H.Size Y s) r (fun A a =>
    Metric.nhds_basis_ball.frequently_iff.2 fun _ e => (u.dense a e).imp fun _ ⟨s, l, t, z⟩ => ⟨l, t, s, z⟩) n one_pos
  obtain ⟨t, ⟨V, tv, v, g⟩, t2, ts⟩ := (low.and_eventually ((eventually_ge_atTop 2).and (eventually_ge_atTop s))).exists
  obtain ⟨O, tO, o, e⟩ := up (V * Y) ((C + 1) * t) (u.mul tv ty) (by nlinarith [C.cast_nonneg (α := ℝ)]) ((v.mul y).mono (by linarith))
  refine ⟨O, V, t, tO, o.mono (by linarith), g, ?_⟩
  have := (abs_le.1 (near _ (o.over.mul v.over))).1
  rw [mul_assoc, mul_assoc] at this
  rw [log_mul (by positivity) g.pos.ne'] at e
  linarith

theorem exists_layers : ∃ D ≥ 1, ∀ N : Sys Ω, N.Over k ⊤ → ∃ (O : _) (L : H.Layers O D), 𝒯 O ∧ H.Size O D ∧ ∀ η > 0, ∃ f, (∀ i, 0 ≤ f i) ∧ L.E f ≤ η ∧
    ∀ i (A M : Sys Ω) T Λ, A.Over k ⊤ → M.Over k ⊤ → A * M = N → 0 < T → 0 < Λ →
      (L.P i * A).hull k Λ / Λ ≤ exp (D / η) * L.p i * T ^ d / Λ + f i + D * (1 + L.z i + H.tilt A T) / T := by
  obtain ⟨C, B, h⟩ := u.exists_ent r
  obtain ⟨D, D1, DB, DC, DE⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| (eventually_ge_atTop B).and <| (eventually_ge_atTop (2 * 2 ^ C : ℝ)).and <|
    eventually_ge_atTop (2 * (B + 1 + d * B + (2 * C * d + 2)))).exists
  refine ⟨D, D1, fun N n => ?_⟩
  obtain ⟨O, V, t, tO, o, g, e⟩ := h N n
  obtain ⟨L⟩ := o.layers
  have := g.pos
  refine ⟨O, { L with mean_size := L.mean_size.trans DB }, tO, o.mono DB, fun η η0 => ?_⟩
  have z (i) : 0 < exp (D / η) * L.p i * t ^ d := by have := L.pos i; positivity
  let f (i) := (L.P i * (V * N)).hull k (exp (D / η) * L.p i * t ^ d) / (exp (D / η) * L.p i * t ^ d)
  refine ⟨fun i => 2 * f i, fun i => mul_nonneg zero_le_two (div_nonneg (Sys.hull_nonneg (z i).le) (z i).le), ?_, ?_⟩ <;> dsimp only
  · have a (i) : log (L.p i) + D / η * f i ≤ ent k (L.P i * (V * N)) + d * L.z i + (2 * C * d + 2 - d * log t) := by
      have := (L.size i).nonneg
      have h := (g.mul_right r n).log_le r (L.size i) (L.pos i) (L.full i) (exp_pos (D / η))
      rw [log_exp] at h
      linear_combination h + (d : ℝ) * log_le_sub_one_of_pos (x := 1 + L.z i) (by positivity)
    have b := L.mono a
    rw [L.add, L.add, L.add, L.const, L.mul, L.mul] at b
    have c : D / η * L.E f ≤ D / 2 := by linear_combination b + L.ent_le + L.mean_ent (g.over.mul n) + e + (d : ℝ) * L.mean_size + DE / 2
    have D0 : 0 < D := by linarith
    rw [L.mul]; field_simp at c; linarith
  · rintro i A M T Λ a m rfl T0 l
    have p := (L.size i).over
    have := (L.size i).nonneg
    have := H.tilt_nonneg A T0.le
    refine (g.linear (p.mul a) (mul_pos (exp_pos (D / η)) (L.pos i)) T0 l).trans ?_
    gcongr _ + 2 * ?_ + ?_ / _
    · exact div_le_div_of_nonneg_right ((Sys.hull_le_mul r ((p.mul a).mul g.over).source m (z i).le).trans_eq (by congr 1; ac_rfl)) (z i).le
    · grw [← DC, H.tilt_mul_le_two p a T0.le, (L.size i).le T0.le]; nlinarith [show (0 : ℝ) < 2 ^ C by positivity]

theorem absorbs : ∃ (C : ℝ) (K : ℝ → ℝ), (∀ η, 0 < K η) ∧ ∀ (N : Sys Ω) T, N.Over k ⊤ → 1 ≤ T →
    ∃ O, 𝒯 O ∧ H.Size O C ∧ ∀ η > 0, K η * H.tilt N T ≤ T → ∀ (M : Sys Ω) Λ, M.Over k ⊤ → 0 < Λ →
      (N * M).hull k (K η * T ^ d * Λ) / (K η * T ^ d * Λ) ≤ (O * M).hull k Λ / Λ + η := by
  obtain ⟨D, D1, h⟩ := u.exists_layers r
  choose G G1 GD using fun η => exists_ge_ge 1 (D * (1 + D) / (η / 4))
  choose K K0 KD KG using fun η => ((eventually_gt_atTop (0 : ℝ)).and <| (eventually_ge_atTop (D / (η / 4))).and <|
    eventually_ge_atTop (exp (D / (η / 4)) * G η ^ d / (η / 4))).exists
  refine ⟨D, K, K0, fun N T n T1 => ?_⟩
  obtain ⟨O, L, tO, o, h⟩ := h N n
  refine ⟨O, tO, o, fun η η0 small M Λ m l => ?_⟩
  obtain ⟨f, -, ef, h⟩ := h (η / 4) (by positivity)
  specialize G1 η; specialize GD η; specialize K0 η; specialize KD η; specialize KG η
  have T0 : 0 < T := by linarith
  rw [div_le_comm₀ (by positivity) (by positivity)] at GD KD KG
  have tl : H.tilt N (G η * T) / (G η * T) ≤ 1 / K η :=
    (H.tilt_div_anti N T0 (le_mul_of_one_le_left T0.le G1)).trans (by rw [div_le_div_iff₀ T0 K0]; linarith)
  have a (i) : (N * M).hull k (K η * T ^ d * Λ) / (K η * T ^ d * Λ) ≤ Λ⁻¹ * (L.P i * M).hull k Λ + f i + D / G η * L.z i + (D / G η + η / 2) := by
    have p := L.pos i
    have := (L.size i).nonneg
    have a := (isMeter_hull r n).ruzsa (t := K η * T ^ d) (L.size i).over m p l (by positivity)
    have b := h i N 1 (G η * T) (K η * T ^ d * L.p i) n .one (mul_one _) (by positivity) (by positivity)
    rw [show exp (D / (η / 4)) * L.p i * (G η * T) ^ d / (K η * T ^ d * L.p i) = exp (D / (η / 4)) * G η ^ d / K η by rw [mul_pow]; field_simp,
      mul_comm _ N] at b
    have c : D * (1 + L.z i) / (G η * T) ≤ D * (1 + L.z i) / (G η * 1) := by gcongr
    linear_combination a + b + c + KG + KD + D * tl + (one_le_div p).2 (L.full i)
  have b := L.mono a
  rw [L.const, L.add, L.add, L.add, L.const, L.mul, L.mul] at b
  linear_combination b + ef + GD + D / G η * L.mean_size + Λ⁻¹ * L.mean_hull m l.le

theorem exists_rough : ∃ K ≥ 1, ∀ s : Finset (Sys Ω), ∃ X κ, H.Size X K ∧ 0 < κ ∧ κ ≤ X.hull k κ ∧
    ∀ N ∈ s, N.Over k ⊤ → ∀ T > 0, K * (1 + H.tilt N T) ≤ T → (X * N).hull k (K * T ^ d * κ) ≤ K * T ^ d * κ / 4 := by
  classical
  obtain ⟨D, D1, h⟩ := u.exists_layers r
  obtain ⟨K, KD, KE⟩ := exists_ge_ge (24 * D * D) (12 * exp (D / (1 / 24)))
  have K1 : 2 * D ≤ K := by nlinarith
  have K0 : 0 < K := by linarith
  refine ⟨K, by linarith, fun s => ?_⟩
  obtain ⟨O, L, -, -, h⟩ := h (∏ N ∈ s with N.Over k ⊤, N) (.prod fun _ m => (mem_filter.1 m).2)
  obtain ⟨f, f0, ef, h⟩ := h (1 / 24) (by norm_num)
  obtain ⟨i, le⟩ := L.exists_le fun i => 24 * D * f i + L.z i
  rw [L.add, L.mul] at le
  have p := L.pos i
  have z0 := (L.size i).nonneg
  replace le : 24 * D * f i + L.z i ≤ 2 * D := by linear_combination le + 24 * D * ef + L.mean_size
  have z : L.z i ≤ 2 * D := by nlinarith [f0 i]
  have fi : f i ≤ 1 / 12 := by nlinarith
  refine ⟨_, _, (L.size i).mono (z.trans K1), p, L.full i, fun N m n T T0 small => ?_⟩
  have := H.tilt_nonneg N T0.le
  have a := h i N _ T (K * T ^ d * L.p i) n (.prod fun _ m => (mem_filter.1 (mem_of_mem_erase m)).2)
    (mul_prod_erase _ (fun N => N) (mem_filter.2 ⟨m, n⟩)) T0 (by positivity)
  have b : exp (D / (1 / 24)) * L.p i * T ^ d / (K * T ^ d * L.p i) ≤ 1 / 12 := by
    rw [div_le_iff₀ (by positivity)]; linear_combination L.p i * T ^ d / 12 * KE
  have c : f i + D * (1 + L.z i + H.tilt N T) / T ≤ 1 / 6 := by
    have : D * (1 + L.z i + H.tilt N T) / T ≤ 1 / 8 - f i := by
      have : 0 ≤ 1 / 8 - f i := by linarith
      rw [div_le_iff₀ T0]
      linear_combination (1 / 8 - f i) * small + (1 / 8 - f i) * (1 + H.tilt N T) * KD + D * (1 + H.tilt N T) * (le + D1) + D * H.tilt N T * z0
    linarith
  have : (L.P i * N).hull k (K * T ^ d * L.p i) / (K * T ^ d * L.p i) ≤ 1 / 4 := by linarith
  rw [div_le_iff₀ (by positivity)] at this; linarith

end Grand.Count.Sizes.UpLow
