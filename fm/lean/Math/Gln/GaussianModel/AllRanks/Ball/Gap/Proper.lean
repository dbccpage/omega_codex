import Gln.GaussianModel.AllRanks.Ball.Gap.Symbol

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set 𝔸
open Real (Angle)
set_option linter.unusedSectionVars false

variable {n : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℚ Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [ContinuousConstSMul ℚ Q]
  [LocallyCompactSpace Q] [T2Space Q] [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure] [(volume : Measure Q).Regular]
  (M : Motion n Q) {f g b h : C(Q, ℝ)}

def auto (h : C(Q, ℝ)) : C(Q, ℝ) := conv (dens (turn 0 h)) h

namespace Motion

theorem Δ_conv (m : h ∈ M.D) (c : HasCompactSupport g) (f) : M.Δ (conv (dens g) h) f = dens (conv (M.lap h) g) f := by
  have k := M.conv_mem' (dens g) m
  rw [← M.lap_apply k]
  refine DFunLike.congr_fun (ext_waves fun θ ξ => ?_) f
  have : conv (M.lap h) (cosCharacter (-θ) ξ) = M.q ξ • conv (dens h) (cosCharacter (-θ) ξ) := by simp [conv_cosChar, M.lap_apply m, M.laplacian_cosChar_eq_symbol_mul m, M.Δ_sine m, mul_smul]
  rw [M.lap_apply k, M.laplacian_cosChar_eq_symbol_mul k, apply_eq_conv (dens (conv (M.lap h) g)), conv_dens _ c, conv_comm, turn_zero_cosChar, this, map_smul, apply_eq_conv (dens _),
    conv_dens _ (M.compact m), turn_zero_cosChar]; rfl

theorem auto_apply (m : h ∈ M.D) (x) : auto h x = ∫ y, h y * shift x h y := by
  rw [auto, conv_apply, dens_apply (M.compact (M.turn_mem 0 m)), ← integral_neg_eq_self]; simp

theorem Δ_auto_le (m : h ∈ M.D) (c : HasCompactSupport g) (l : ∀ x, |f x| ≤ g x) : M.Δ (auto h) f ≤ M.Δ h h * dens g 1 := by
  have t := M.turn_mem 0 m
  rw [auto, M.Δ_conv m (M.compact t), ← smul_eq_mul, ← map_smul]
  refine dens_mono (compact_conv _ (M.compact t)) c fun x => (le_abs_self _).trans ?_
  have k := M.turn_mem x t
  have a := M.nonneg (add_mem m k)
  have b := M.nonneg (sub_mem m k)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, M.Δ_turn _ _ t, M.Δ_turn _ _ m, M.symm k m] at a b
  rw [abs_mul, mul_comm, conv_apply, M.lap_apply m]
  refine mul_le_mul (l x) ?_ (abs_nonneg _) ((abs_nonneg _).trans (l x))
  simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_window (R : ℝ) : ∃ χ ∈ M.D, χ 0 = 1 ∧ (∀ x, |χ x| ≤ 1) ∧ ∃ B > 0, ∀ ξ, M.q ξ ≤ R → ∀ f g : C(Q, ℝ), HasCompactSupport g →
    (∀ x, |f x| ≤ g x) → M.Δ (χ * cosCharacter 0 ξ) f ≤ B * dens g 1 := by
  obtain ⟨b, m, -, p, o, -⟩ := M.exists_even univ_mem
  have c := M.compact m
  have A := dens_pos (f := b) (x := 0) c (by simp [mul_self_nonneg]) (by simp [o])
  have E := M.nonneg m
  refine ⟨(dens b b)⁻¹ • auto b, M.D.smul_mem _ (M.conv_mem' _ m), by simp [M.auto_apply m, ← dens_apply c, A.ne'], fun x => ?_,
    (dens b b)⁻¹ * (M.Δ b b + (|R| + 1) * dens b b), by positivity, fun ξ r f g k l => ?_⟩
  · have i := integrable_mul c b
    have := integral_mono ((integrable_mul c (shift x b)).const_mul 2) (i.add (i.comp_add_left x)) fun y => by
      simp only [Pi.add_apply, shift_apply]; linarith [sq_nonneg (b y - b (x + y))]
    rw [integral_add' i (i.comp_add_left x), integral_add_left_eq_self fun y => b y * b y, integral_const_mul, ← dens_apply c b] at this
    rw [ContinuousMap.smul_apply, smul_eq_mul, M.auto_apply m, abs_mul, abs_inv, abs_of_pos A, inv_mul_le_one₀ A,
      abs_of_nonneg (integral_nonneg (f := fun y => b y * shift x b y) fun y => mul_nonneg (p _) (p _))]
    linarith
  · have u := M.mul_character₂ m 0 ξ
    have v := M.mul_sine m ξ
    have e : auto b * cosCharacter 0 ξ = auto (b * cosCharacter 0 ξ) + auto (b * sine ξ) := by
      ext x
      rw [ContinuousMap.add_apply, ContinuousMap.mul_apply, M.auto_apply m, M.auto_apply u, M.auto_apply v,
        ← integral_add (integrable_mul (M.compact u) _) (integrable_mul (M.compact v) _), ← integral_mul_const]
      congr 1; ext y
      rw [cosCharacter_apply, show 0 + ξ x = ξ (x + y) - ξ y by simp, cos_sub]; simp; ring
    have z : 0 ≤ dens g 1 := by rw [dens_apply k]; exact integral_nonneg fun x => by simpa using (abs_nonneg _).trans (l x)
    rw [smul_mul_assoc, e, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, mul_assoc]
    grw [M.Δ_auto_le u k l, M.Δ_auto_le v k l, ← add_mul, M.energy m, show M.q ξ ≤ |R| + 1 by linarith [le_abs_self R]]

theorem equi_symbol_le_and_cos_ge {K : Set (Fin n → 𝔸)} (k : K ∈ 𝓝 0) (R : ℝ) : EquicontinuousCharacters {ξ : Dual Q | M.q ξ ≤ R ∧ ∀ u ∈ K, 3 / 4 ≤ (ξ (M.j u)).cos} := by
  obtain ⟨χ, m, o, le, B, pB, bd⟩ := M.exists_window R
  have lim {f} (h : f ∈ waves Q) : Tendsto (fun ξ => M.Δ (χ * cosCharacter 0 ξ) f) (far Q) (𝓝 0) := by
    refine waves_induction h (fun θ η => ?_) (fun f g a b => by simpa using a.add b) fun c f a => by simpa using a.const_mul c
    simpa [M.laplacian_cosChar_eq_symbol_mul (M.mul_character₂ m _ _), dens_apply (M.compact (M.mul_character₂ m _ _)), mul_right_comm _ (θ + _).cos] using
      (tendsto_far (M.compact (M.mul_character₂ m θ η))).const_mul (M.q η)
  have small (f) : ∀ᶠ ξ in far Q, M.q ξ ≤ R → M.Δ (χ * cosCharacter 0 ξ) f < 1 / 8 := by
    obtain ⟨c, l, p, e⟩ := M.exists_one (M.compact m)
    obtain ⟨ε, pε, s⟩ := exists_pos_mul_lt (a := 1 / 16) (by norm_num) (B * dens c 1)
    obtain ⟨g, w, near⟩ := exists_waves f (M.compact l) pε
    filter_upwards [(lim w).eventually (gt_mem_nhds (b := 0) (a := 1 / 16) (by norm_num))] with ξ a r
    have d := M.compact (M.D.smul_mem ε l)
    have := bd ξ r (c * (f - g)) (ε • c) d fun x => by
      by_cases z : c x = 0
      · simp [z]
      · simpa [abs_of_nonneg (p x), mul_comm, abs_sub_comm] using mul_le_mul_of_nonneg_left (near x (subset_tsupport _ z)).le (p x)
    rw [M.Δ_congr (M.mul_character₂ m _ _) (h := f - g) fun x z => by simp [e x (tsupport_mul_subset_left z)], map_sub,
      show dens (ε • c) 1 = ε * dens c 1 by simp [dens_apply d, dens_apply (M.compact l), integral_const_mul]] at this
    linarith
  obtain ⟨w, W, N, C, c, mono, h, pole⟩ := M.pole (inter_mem k (((χ.continuous.comp M.continuous_j).tendsto 0).eventually
    (le_mem_nhds (a := 3 / 4) (by norm_num [o])))) (M.compact m)
  obtain ⟨A, a⟩ := M.mass_le c C
  have bdd : BddAbove (range fun i => dens (W i) 1) := ⟨A, forall_mem_range.2 fun i => a _ (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2⟩
  obtain ⟨I, top⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, dens (W i) 1) (by positivity : 0 < 1 / 8 / B))
  refine EquicontinuousCharacters.mono (mem_comk.1 ((finite_Iic I).eventually_all.2 fun i _ => small (w + W i))) fun ξ ⟨r, near⟩ s => ?_
  obtain ⟨i, big⟩ := pole _ (M.mul_character₂ m 0 ξ) tsupport_mul_subset_left
    (fun x => by simpa using (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (ξ x).toReal)).trans (le x)) fun u ⟨a, (b : _ ≤ χ _)⟩ => by
      rw [ContinuousMap.mul_apply, cosCharacter_apply, zero_add]; nlinarith [near u a]
  obtain l | l := le_total i I
  · linarith [s i l r]
  have d := M.compact (sub_mem (h i).1 (h I).1)
  have u := bd ξ r (W i - W I) _ d fun x => (abs_of_nonneg (sub_nonneg.2 (mono l x))).le
  have v : dens (W i - W I) 1 = dens (W i) 1 - dens (W I) 1 := by
    rw [dens_apply d, dens_apply (M.compact (h i).1), dens_apply (M.compact (h I).1),
      ← integral_sub (integrable_mul (M.compact (h i).1) _) (integrable_mul (M.compact (h I).1) _)]; simp
  have x : B * dens (W i - W I) 1 < 1 / 8 := (lt_div_iff₀' pB).1 (by linarith [le_ciSup bdd i])
  have y := s I (le_refl I) r
  simp only [map_add, map_sub] at u y big
  linarith

theorem exists_frequencyHom : ∃ r : Dual Q →+ Euc (Fin n), ∀ (ξ : Dual Q) u, ξ (M.j (vec u 0)) = (inner ℝ (r ξ) u : ℝ) := by
  have (ξ : Dual Q) : ∃ v, ∀ u, ξ (M.j (vec u 0)) = (inner ℝ v u : ℝ) :=
    exists_frequency ⟨.mk' (fun u => ξ (M.j (vec u 0))) fun u v => by simp only [← map_add, ← vec_add, add_zero],
      ξ.continuous.comp (M.continuous_j.comp (continuous_vec continuous_id continuous_const))⟩
  choose r e using this
  exact ⟨.mk' r fun ξ η => frequency_unique fun u => by simp [inner_add_left, ← e], e⟩

def frequencyHom : Dual Q →+ Euc (Fin n) := M.exists_frequencyHom.choose

def level (N : ℕ) : AddSubgroup (Dual Q) := ⨅ y ∈ lattice (Fin n) N, (Dual.eval (M.j (vec 0 y))).ker

theorem mem_level {N : ℕ} {ξ} : ξ ∈ M.level N ↔ ∀ y ∈ lattice (Fin n) N, ξ (M.j (vec 0 y)) = 0 := by simp only [level, AddSubgroup.mem_iInf]; rfl

theorem apply_vec (ξ : Dual Q) (u y) : ξ (M.j (vec u y)) = (inner ℝ (M.frequencyHom ξ) u : ℝ) + ξ (M.j (vec 0 y)) := by
  rw [frequencyHom, ← M.exists_frequencyHom.choose_spec]; simp only [← map_add, ← vec_add, add_zero, zero_add]

def size (ξ : Dual Q) : ℝ := M.q ξ + ‖M.frequencyHom ξ‖ ^ 2
theorem isQuad_size : IsQuad M.size := M.isQuad.add (isQuad_norm _)
theorem q_le (ξ) : M.q ξ ≤ M.size ξ := le_add_of_nonneg_right (sq_nonneg _)
theorem norm_frequencyHom_le (ξ) : ‖M.frequencyHom ξ‖ ≤ M.size ξ + 1 := by unfold size; nlinarith [M.q_nonneg ξ, sq_nonneg (‖M.frequencyHom ξ‖ - 1)]
theorem size_sub (ξ η) : M.size (ξ - η) ≤ 2 * M.size ξ + 2 * M.size η := M.isQuad_size.sub_le (fun ξ => (M.q_nonneg ξ).trans (M.q_le ξ)) ξ η

def box (N : ℕ) (R : ℝ) : Set (Dual Q) := {ξ | ξ ∈ M.level N ∧ M.size ξ ≤ R}

theorem equi_box_of_ne_zero {N : ℕ} (z : N ≠ 0) (R) : EquicontinuousCharacters (M.box N R) := by
  have a := ((continuous_real (ι := Fin n)).norm.const_mul (R + 1)).tendsto 0 |>.eventually (ge_mem_nhds (a := 1 / 2) (by simp))
  have b := (continuous_finite (ι := Fin n)).tendsto 0 ((isOpen_lattice (q := N) (by simpa)).mem_nhds (by simp))
  refine (M.equi_symbol_le_and_cos_ge (a.and b) R).mono fun ξ ⟨l, s⟩ => ⟨(M.q_le ξ).trans s, fun u ⟨a, b⟩ => ?_⟩
  rw [← vec_real_finite u, apply_vec, M.mem_level.1 l _ b, add_zero, Real.Angle.cos_coe]
  have : |inner ℝ (M.frequencyHom ξ) (real u)| ≤ 1 / 2 := by grw [abs_real_inner_le_norm, norm_frequencyHom_le, s, a]
  grw [← Real.one_sub_sq_div_two_le_cos, ← sq_abs, this]; norm_num

theorem tendsto_q {l : Filter (Dual Q)} {S} (e : EquicontinuousCharacters S) (m : S ∈ l) (h : ∀ x, Tendsto (fun ξ : Dual Q => ξ x) l (𝓝 0)) : Tendsto M.q l (𝓝 0) := by
  have w : Tendsto (cosCharacter 0) l (𝓝 (cosCharacter 0 0)) := by
    refine ContinuousMap.tendsto_of_tendstoLocallyUniformly (tendstoLocallyUniformly_iff_forall_tendsto.2 fun x => ?_)
    have : Tendsto (fun p : Dual Q × Q => p.1 (p.2 - x)) (l ×ˢ 𝓝 x) (𝓝 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε p =>
      (Eventually.prod_mk m (((continuous_sub_right x).tendsto' x 0 (sub_self x)).eventually (e ε p))).mono fun _ h => h.2 _ h.1
    simpa using Uniform.tendsto_nhds_right.1 ((Real.Angle.continuous_cos.tendsto _).comp (this.add ((h x).comp tendsto_fst)))
  obtain ⟨b, k, -, p⟩ := M.exists_even_pos 0
  have d := ((dens b).continuous.tendsto _).comp w
  have := (((M.lap b).continuous.tendsto _).comp w).div d p.ne'
  rw [M.lap_apply k, M.laplacian_cosChar_eq_symbol_mul k, q_zero, zero_mul, zero_div] at this
  exact this.congr' ((d.eventually_ne p.ne').mono fun ξ (n : dens b _ ≠ 0) => by simp [M.lap_apply k, M.laplacian_cosChar_eq_symbol_mul k, n])

theorem exists_net (R) : ∃ T ⊆ M.box 1 R, T.Finite ∧ ∀ ξ ∈ M.box 1 R, ∃ η ∈ T, M.size (ξ - η) ≤ 1 := by
  let κ : Dual Q →+ (Q → Angle) × Euc (Fin n) := (AddMonoidHom.mk' (⇑) fun _ _ => rfl).prod M.frequencyHom
  have t : Tendsto κ (comap κ (𝓝 0) ⊓ 𝓟 (M.box 1 (4 * R))) (𝓝 0) := tendsto_inf_left tendsto_comap
  have := (M.tendsto_q (M.equi_box_of_ne_zero one_ne_zero _) (mem_inf_of_right (mem_principal_self _)) (tendsto_pi_nhds.1 t.fst_nhds)).add (t.snd_nhds.norm.pow 2)
  obtain ⟨U, u, s⟩ := eventually_inf_principal.1 (this.eventually (ge_mem_nhds (a := 1) (by simp)))
  have b : TotallyBounded (κ '' M.box 1 R) := ((isCompact_univ (X := Q → Angle)).prod (isCompact_closedBall (0 : Euc (Fin n)) (R + 1))).totallyBounded.subset <| by
    rintro _ ⟨ξ, m, rfl⟩; exact ⟨trivial, mem_closedBall_zero_iff.2 ((M.norm_frequencyHom_le ξ).trans (by linarith [m.2]))⟩
  obtain ⟨T, l, f, c⟩ := exists_subset_image_finite_and.1 (totallyBounded_iff_subset.1 b {p | p.1 - p.2 ∈ U}
    (by rw [uniformity_eq_comap_nhds_zero_swapped]; exact preimage_mem_comap u))
  refine ⟨T, l, f, fun ξ m => ?_⟩
  obtain ⟨_, ⟨η, k, rfl⟩, h⟩ := mem_iUnion₂.1 (c (mem_image_of_mem κ m))
  exact ⟨η, k, @s (ξ - η) (by rwa [mem_preimage, map_sub]) ⟨sub_mem m.1 (l k).1, by linarith [M.size_sub ξ η, m.2, (l k).2]⟩⟩

theorem exists_residues : ∃ F : Set (Dual Q), F.Finite ∧ ∀ ξ ∈ M.level 1, ∃ f ∈ F, ∃ η ∈ M.level 1, ξ - f = 2 • η := by
  let half (ξ : Dual Q) : Dual Q := ξ.comp ⟨DistribSMul.toAddMonoidHom Q (2⁻¹ : ℚ), continuous_const_smul _⟩
  have e (ξ x) : half ξ x = ξ ((2⁻¹ : ℚ) • x) := rfl
  have two (ξ x) : 2 • half ξ x = ξ x := by rw [e, ← map_nsmul]; congr 1; module
  let κ (ξ : M.level 1) (t : Fin n → ZMod 2) : Prop := half ξ (M.j (vec 0 (Test.cellPoint 1 t))) = 0
  refine ⟨range fun k => (Function.invFun κ k).1, finite_range _, fun ξ m => ?_⟩
  have k := Function.invFun_eq (f := κ) ⟨⟨ξ, m⟩, rfl⟩
  refine exists_range_iff.2 ⟨κ ⟨ξ, m⟩, ?_⟩
  generalize Function.invFun κ _ = f at k
  refine ⟨half (ξ - f), M.mem_level.2 fun y l => ?_, by ext; rw [Dual.nsmul_apply, two]⟩
  obtain ⟨t, h, -⟩ := existsUnique_cellPoint one_ne_zero (by simpa using l) 2
  have a : half (ξ - f) (M.j (vec 0 y)) = half (ξ - f) (M.j (vec 0 (Test.cellPoint 1 t))) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← vec_sub, sub_zero, e, ← map_smul, ← vec_smul, smul_zero]
    exact M.mem_level.1 (sub_mem m f.2) _ (by simpa using smul_mem_lattice 2⁻¹ h)
  have b (η : M.level 1) := Real.Angle.two_nsmul_eq_zero_iff.1 ((two η _).trans (M.mem_level.1 η.2 (Test.cellPoint 1 t) (by simpa using cellPoint_mem t)))
  rw [a, e, Dual.sub_apply, ← e, ← e, sub_eq_zero]
  by_cases z : κ f t
  · exact Eq.trans (k ▸ z : κ ⟨ξ, m⟩ t) (Eq.symm z)
  · exact ((b ⟨ξ, m⟩).resolve_left (k ▸ z : ¬κ ⟨ξ, m⟩ t)).trans ((b f).resolve_left z).symm

theorem exists_level (ξ : Dual Q) : ∃ N : ℕ, N ≠ 0 ∧ N • ξ ∈ M.level 1 := by
  let χ : (Fin n → 𝔸f) →+ Angle := .mk' (fun y => ξ (M.j (vec 0 y))) fun u v => by simp only [← map_add, ← vec_add, add_zero]
  have c : Continuous χ := ξ.continuous.comp (M.continuous_j.comp (continuous_vec continuous_const continuous_id))
  obtain ⟨N, z, h⟩ := (divisible_ne_zero.and (eventually_lattice_subset ((c.norm.tendsto 0).eventually (gt_mem_nhds (a := 1) (by simp))))).exists
  refine ⟨N, z, M.mem_level.2 fun y m => angle_eq_zero fun k => ?_⟩
  have : ‖χ (k • (N : ℚ) • y)‖ < 1 := h _ (nsmul_mem (by simpa using smul_mem_lattice N m) k)
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul] at this
  rwa [Dual.nsmul_apply]

theorem exists_generators : ∃ S : Set (Dual Q), S.Finite ∧ ∀ p, IsQuad p → (∀ ξ, 0 ≤ p ξ) → (∀ ξ, p ξ ≤ M.q ξ) → (∀ ξ ∈ S, p ξ = 0) → ∀ ξ, p ξ = 0 := by
  obtain ⟨F, f, res⟩ := M.exists_residues
  obtain ⟨R, one, b⟩ := (f.image M.size).bddAbove.exists_ge 1
  obtain ⟨T, sub, t, net⟩ := M.exists_net (4 * (R + 1))
  refine ⟨F ∪ T, f.union t, fun p h pos le z => ?_⟩
  have null {s} (m : s ∈ F ∪ T) (ξ) : p (ξ - s) = p ξ := by rw [← h.add_null pos (z s m), add_sub_cancel]
  have small (k : ℕ) : ∀ ξ ∈ M.box 1 (R + 1), p ξ ≤ (1 / 4) ^ k * (R + 1) := by
    induction k with
    | zero => exact fun ξ m => by linarith [le ξ, M.q_le ξ, m.2]
    | succ k ih =>
      intro ξ m
      obtain ⟨η, a, c⟩ := net (2 • ξ) ⟨nsmul_mem m.1 2, by rw [M.isQuad_size.nsmul]; push_cast; linarith [m.2]⟩
      have := ih (2 • ξ - η) ⟨sub_mem (nsmul_mem m.1 2) (sub a).1, by linarith⟩
      rw [null (.inr a), h.nsmul] at this
      push_cast at this; rw [pow_succ]; linarith
  have large (k : ℕ) : ∀ ξ ∈ M.box 1 (R + 2 ^ k), p ξ = 0 := by
    induction k with
    | zero => exact fun ξ m => (pos ξ).antisymm' <| (ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _)
        fun k => small k ξ (by simpa using m)).trans (by simp)
    | succ k ih =>
      intro ξ m
      obtain ⟨f, a, η, l, e⟩ := res ξ m.1
      have := M.size_sub ξ f
      rw [e, M.isQuad_size.nsmul] at this
      push_cast at this
      rw [← null (.inl a), e, h.nsmul, ih η ⟨l, by linarith [m.2, b _ ⟨f, a, rfl⟩, pow_succ (2 : ℝ) k]⟩, mul_zero]
  intro ξ
  obtain ⟨N, n, l⟩ := M.exists_level ξ
  obtain ⟨k, s⟩ := pow_unbounded_of_one_lt (M.size (N • ξ)) one_lt_two
  simpa [h.nsmul, n] using large k _ ⟨l, by linarith⟩

theorem exists_rank : ∃ (ℓ : ℕ) (Λ : Dual Q →+ Euc (Fin ℓ)), (∀ ξ, ‖Λ ξ‖ ^ 2 = M.q ξ) ∧ ∀ x, (∀ ξ, inner ℝ (Λ ξ) x = 0) → x = 0 := by
  obtain ⟨S, f, h⟩ := M.exists_generators
  obtain ⟨m, Λ, a, b⟩ := M.isQuad.exists_squares M.q_nonneg f
  obtain ⟨ℓ, Λ', e, s⟩ := exists_spanning Λ
  exact ⟨ℓ, Λ', fun ξ => e ξ ▸ (sub_eq_zero.1 (h _ (M.isQuad.sub (isQuad_norm Λ)) (by simpa) (by simp) (fun ξ m => by linarith [a ξ, b ξ m]) ξ)).symm, s⟩

end Motion
end Grand.Ball.Gap
