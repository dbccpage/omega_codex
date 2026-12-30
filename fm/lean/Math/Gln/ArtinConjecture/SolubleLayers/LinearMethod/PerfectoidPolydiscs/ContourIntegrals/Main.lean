import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.Residue
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [CompleteSpace V] {x : Sp Λ J} {c : ℝ} {n : ℕ}
attribute [local irreducible] Pt.nullForms Pt.analyticForms Pt.smallForms AlexanderSpanierCochain₃.loc

theorem decay_eq (h : x ∈ spec _) : decay Λ J c n x = c * ∏ j, min (size (leg x j))⁻¹ (size (leg x j)) ^ n := by
  simp only [decay, size, KoecherPrinciple₂.sg, Pt.comap_apply, legAt_coord, inv_inv, fun j => abs_of_nonpos (Real.log_nonpos (x.nonneg _) (PerfectoidCovers.coord_lt_one h j).le)]
theorem decay_pos (c0 : 0 < c) (h : x ∈ NonzeroLegsLocus Λ J) : 0 < decay Λ J c n x := by
  rw [decay_eq h.1]; exact mul_pos c0 (Finset.prod_pos fun j _ => by have := (mem_legged h.1).1 h j; positivity)
theorem decay_cont : ContinuousOn (decay Λ J c n) (NonzeroLegsLocus Λ J) := by
  have s (j) : ContinuousOn (fun x => size (leg x j)) (NonzeroLegsLocus Λ J) := fun x m => (tendsto_size m.1 j).mono_left inf_le_left
  exact ((continuousOn_finset_prod .univ fun j _ => (((s j).inv₀ fun x m => ((mem_legged m.1).1 m j).ne').inf (s j)).pow n).const_mul c).congr fun x m => decay_eq m.1
variable (Λ J n) in
theorem decay_act (c0 : 0 < c) : ∃ L ≥ (1 : ℝ), ∀ k, ∀ x ∈ NonzeroLegsLocus Λ J, decay Λ J c n x ≤ L ^ (∑ j, (k j).natAbs) * decay Λ J c n (x.comap (monomialPullback Λ (uniformiserPowers Λ k) 1)) := by
  have q0 : 0 < KoecherPrinciple₂.ab p Λ.U.π := KoecherPrinciple₂.q_pos Λ.U
  have q1 : KoecherPrinciple₂.ab p Λ.U.π ≤ 1 := (KoecherPrinciple₂.q_lt Λ.U).le
  refine ⟨(KoecherPrinciple₂.ab p Λ.U.π)⁻¹ ^ n, one_le_pow₀ ((one_le_inv₀ q0).2 q1), fun k x m => ?_⟩
  rw [decay_eq m.1, decay_eq (mapsTo_comap_actP _ _ m.1), mul_left_comm, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_) c0.le <;> have pos := (mem_legged m.1).1 m j
  · positivity
  rw [pow_right_comm, ← mul_pow, leg_act, size_sc (leg_mem m.1 j), uniformiserPowers, Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0,
    mul_min_of_nonneg _ _ (by positivity), mul_inv, ← mul_assoc, ← mul_assoc, ← zpow_neg]
  refine pow_le_pow_left₀ (by positivity) (min_le_min (le_mul_of_one_le_left (by positivity) ?_) (le_mul_of_one_le_left pos.le ?_)) n <;>
    (rw [← zpow_natCast, inv_zpow', ← zpow_add₀ q0.ne']; exact one_le_zpow_of_nonpos₀ q0 q1 (by omega))
theorem pis_neg_eq_inv (k : J → ℤ) : uniformiserPowers Λ (-k) = (uniformiserPowers Λ k)⁻¹ := funext fun _ => zpow_neg _ _

section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ_[p] H] [IsUltrametricDist H] [CompleteSpace H] (G : Gauge Λ J H) {s : ℝ}
theorem Gauge.move_mem (s0 : 0 < s) {k w A v} {Φ : Node Λ J → ℂ_[p]} (h : (fun ω => Φ ω / Hol.ev _ ω.y (lw Λ J w), v) ∈ (G.act (uniformiserPowers Λ k)⁻¹).has s A) :
    (move w k Φ, v) ∈ G.graph := by
  unfold move; simpa only [pis_neg_eq_inv, lw, map_prod, map_pow, ev_legAt, ev_lE] using G.mem_graph s0 h
theorem Gauge.bound (c0 : 0 < c) (e : G.wt = decay Λ J c n) : ∃ L ≥ (1 : ℝ), ∀ w, ∀ s > 0, ∃ r > 0, ∃ c > 0, ∀ k Φ, ∀ B > 0, IsInt s Φ → (∀ ω ∈ box Λ r, ‖Φ ω‖ ≤ B) →
    ∃ v, (move w k Φ, v) ∈ G.graph ∧ ‖v‖ ≤ c * L ^ (∑ j, (k j).natAbs) * B := by
  obtain ⟨L, L1, hL⟩ := decay_act Λ J n c0
  refine ⟨L, L1, fun w s s0 => ?_⟩
  obtain ⟨C, car⟩ := exists_carries Λ J s0
  obtain ⟨b, b0, wt⟩ := G.exists_wt car.1 1
  obtain ⟨r, r0, nr⟩ := exists_small car.near
  obtain ⟨m, m0, lo⟩ := car.low (limit_integral_aux_condition w)
  refine ⟨r, r0, b * 2 / m, by positivity, fun k Φ B B0 h le => ?_⟩
  obtain ⟨v, hv⟩ := (G.act (uniformiserPowers Λ k)⁻¹).exists_has (A := .univ) s0 h w 1 (by simp) (fun Ψ c => ⟨by simpa using c, fun _ _ _ => trivial⟩) (by simp)
  refine ⟨v, G.move_mem s0 hv, (Gauge.has_le _ (c := b * L ^ ∑ j, (k j).natAbs) s0 car (by positivity) (fun x m => (wt x m).trans_le ?_) (div_pos B0 m0) hv
    fun x m => ?_).trans_eq (by ring)⟩
  · simp only [Gauge.act, inv_inv, e, mul_assoc]; exact mul_le_mul_of_nonneg_left (hL k x (car.legged m)) b0.le
  · filter_upwards [nr x m, (((Pt.continuous_val _).tendsto x).eventually_const_le (lo x m)).comap pt] with ω a b _
    rw [norm_div]; exact div_le_div₀ B0.le (le ω a) m0 b

open Classical in
theorem Gauge.isIntegral (c0 : 0 < c) (e : G.wt = decay Λ J c n) {ε : J → Kˣ →ₜ* ℂ_[p]ˣ} (hε : ∀ j, IsLocallyConstant (ε j))
    {v : (Kˣ →ₜ* ℂ_[p]ˣ) → (J → Emb p K) → (J → Kˣ) → V} (Γ : Submodule ℂ_[p] (H × V))
    (bd : ∀ a ∈ Γ, ‖a.1‖ < 1 → ‖a.2‖ ≤ 1)
    (rad : ∀ χ σ u o R, IsAlg χ → (∀ τ, 1 ≤ integerWeights χ τ) → (∀ᶠ t in 𝓝[>] 0, (fun _ => AlexanderSpanierDeRhamCochain.radial Λ ε χ σ u o t) ∈ G.fin ∧ (G.cl fun _ => AlexanderSpanierDeRhamCochain.radial Λ ε χ σ u o t) = R) →
      (R, v χ σ u) ∈ Γ) : ∃ I, IteratedIntegrals.IsIntegral (Λ := Λ) ε v I := by
  obtain ⟨I, hI⟩ := G.exists_linear
  obtain ⟨X, cX, mem⟩ := G.graph_countable
  obtain ⟨L, S, cl, XS, ext, cont, C, C0, hC⟩ := exists_extension Γ bd cX
  replace mem := mem S cl XS
  refine ⟨L ∘ₗ I, ?_, fun s s0 Ψ f n k h ⟨j, z⟩ => ?_, fun χ w alg hw => ⟨(2 * Fintype.card J + 1) * ((∑ τ, w τ) * Fintype.card J) + 1 + 1, fun s' s0 Φ a h z O k => ?_⟩⟩
  · refine (G.bound c0 e).imp fun _ h => ⟨h.1, fun w s s0 => (h.2 w s s0).imp fun r ⟨r0, b, b0, h⟩ => ⟨r0, C * b, mul_pos C0 b0, fun k Φ B B0 i l => ?_⟩⟩
    obtain ⟨y, m, l⟩ := h k Φ B B0 i l
    rw [LinearMap.comp_apply, hI _ m, mul_assoc C, mul_assoc C]
    exact (hC _ (mem _ m)).trans (mul_le_mul_of_nonneg_left l C0.le)
  · obtain ⟨a, d, lg, hd, e⟩ := exists_value f n
    have m := Gauge.pres_has _ ((G.act (uniformiserPowers Λ k)⁻¹).mem_pres (A := .univ) a hd fun j => ⟨h j, fun _ _ _ => trivial⟩)
    rw [Gauge.int_regular _ s0 h z lg, ← e] at m
    rw [LinearMap.comp_apply, hI _ (G.move_mem (k := k) (w := 0) (A := .univ) (v := 0) (Φ := term Ψ f n) s0
      (by simpa only [lw, Pi.zero_apply, pow_zero, Finset.prod_const_one, map_one, div_one] using m)), L.map_zero]
  have hϑ (j) : IsLocallyConstant ⇑(ε j * sm χ) := (hε j).mul alg.smooth
  choose g hg using exists_runge Λ hϑ
  obtain ⟨s, hs, ss⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsGT (one_pos (α := ℝ))) (Ioo_mem_nhdsGT s0))
  let G' := G.act (uniformiserPowers Λ k)⁻¹
  obtain ⟨y, hy⟩ := G'.exists_has (A := {u | ‖u‖ = 1}) hs.1 h w (fun u => if ‖u‖ = 1 then 1 else 0) (fun u => by split_ifs <;> simp)
    (fun Ψ c => ⟨contour_map₂ (on_unitCircle hs 1).1 (contour_mono c ss) (· * ·) (mul_zero 0), fun _ _ n => (ite_ne_right_iff.1 (left_ne_zero_of_mul n)).1⟩) fun ω => by
      by_cases q : ∀ j, ‖ω.u j‖ = 1
      · rw [Finset.prod_eq_one fun j _ => if_pos (q j), one_mul]
      · rw [(not_forall.1 q).elim (z ω), mul_zero]
  rw [LinearMap.comp_apply, hI _ (G.move_mem hs.1 hy)]
  have inS (a) (c : J → Option J → ℂ_[p]) : (G'.int a (lw Λ J w) fun j => uc K (c j)) ∈ S :=
    mem _ (G.mem_graph hs.1 (G'.pres_has (G'.mem_pres a (limit_integral_aux_condition w) fun j => on_unitCircle hs (c j))))
  have lim {f : ℕ → H} {y} (t : Tendsto f atTop (𝓝 y)) (m : ∀ n, f n ∈ S) : Tendsto (fun n => L (f n)) atTop (𝓝 (L y)) :=
    (cont y (cl.mem_of_tendsto t (.of_forall m))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall m⟩)
  refine tendsto_nhds_unique (lim (G'.tendsto_residue hϑ hg h hs hy a O) fun n => S.sum_mem fun _ _ => S.sum_mem fun _ _ => S.smul_mem _ (inS _ _)) ?_
  simp only [map_sum, L.map_smul]
  refine tendsto_finset_sum _ fun σ _ => ?_
  have forest {par} := tendsto_forest (par := par) (v := (∏ j, ∏ τ, Λ.per (σ j) τ ^ w τ) • v χ σ (uniformiserPowers Λ k))
    (fun n => L.compMultilinearMap ((G'.int (g σ n) (lw Λ J w)).compLinearMap fun _ => uc K)) fun o => by
      obtain ⟨R, t, e⟩ := G'.exists_radial hϑ (hg σ) (integerWeights χ) o
      simp only [(hw _).1, Int.toNat_natCast] at t
      have q : L R = v χ σ (uniformiserPowers Λ k) := ext _ (rad χ σ (uniformiserPowers Λ k) o R alg (fun τ => by have := hw τ; omega) e)
      simpa only [L.map_smul, q, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply] using lim t fun _ => inS _ _
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply] at forest
  refine (tendsto_finset_sum _ fun par m => (forest (par := par) (Finset.mem_filter.1 m).2).const_smul (a par σ)).trans_eq (congrArg _ ?_)
  simp [mul_smul]
end

theorem exists_integral {ε : J → Kˣ →ₜ* ℂ_[p]ˣ} (hε : ∀ j, IsLocallyConstant (ε j)) {v} (h : BerkovichSpaces.IsBounded (V := V) Λ ε v) : ∃ I, IteratedIntegrals.IsIntegral (Λ := Λ) ε v I := by
  obtain ⟨c, c0, n, h⟩ := h
  obtain ⟨H, _, _, _, _, cl, fin, le, ge⟩ := exists_banach (k := ℂ_[p])
    (fun B (φ : ℝ → AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ J))) => ∀ᶠ ε in 𝓝[>] 0, (weighted fun x => B * decay Λ J c n x).Exact (Apart Λ J) (Fintype.card J) (φ ε))
    (fun _ => .of_forall fun _ => .zero) (fun a b => (a.and b).mono fun _ h => h.1.add h.2) fun B0 h k0 l => h.mono fun _ h => h.weighted_smul k0 fun x m =>
      ⟨(mul_pos B0 (decay_pos c0 m.1)).le, (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right l (decay_pos c0 m.1).le)⟩
  refine Gauge.isIntegral (n := n) ⟨decay Λ J c n, decay_cont, fun _ => decay_pos c0, cl, fin, le⟩ c0 rfl hε (.span _ {z | ∃ χ σ u o, (IsAlg χ ∧ ∀ τ, 1 ≤ integerWeights χ τ) ∧ z.2 = v χ σ u ∧
    ∀ᶠ t in 𝓝[>] 0, (fun _ => AlexanderSpanierDeRhamCochain.radial Λ ε χ σ u o t) ∈ fin ∧ (cl fun _ => AlexanderSpanierDeRhamCochain.radial Λ ε χ σ u o t) = z.1}) (fun z m lt => ?_)
    fun χ σ u o R a b e => Submodule.subset_span ⟨χ, σ, u, o, ⟨a, b⟩, rfl, e⟩
  obtain ⟨N, a, g, rfl⟩ := Submodule.mem_span_set'.1 m
  choose χ σ u o pos e ev using fun i => (g i).2
  simp only [Prod.snd_sum, Prod.smul_snd, e]
  refine h _ a χ σ u o pos (Eventually.frequently ((eventually_all.2 ev).mono fun t k => ?_))
  obtain ⟨_, ex⟩ := (ge _ (fin.sum_mem (t := .univ) fun i _ => fin.smul_mem (a i) (k i).1)
    (by simpa only [map_sum, cl.map_smul, (k _).2, Prod.fst_sum, Prod.smul_fst] using lt)).exists
  simpa only [one_mul, Finset.sum_apply, Pi.smul_apply] using ex
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
