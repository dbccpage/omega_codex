import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Minors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.CellLabels

noncomputable section
namespace FormsAsCovers.Summit.Height
open Grand Grand.𝔸 FormsAsCovers.Graph Set Filter Topology Real FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch
open Grand.Limit hiding Tame
open FormsAsCovers.Near.Copy (whole isWhole)
open FormsAsCovers.Summit.Exact (Pulls)
open Polar (invar sect)
variable {n k : ℕ} {P Y : Type} [Divisors P] [Divisors Y] {ρ : Y → P}

theorem divisor_pull (h : Pulls ρ) {u} : IsDivisor u → IsDivisor (u ∘ ρ) | ⟨H, a, b⟩ => ⟨H ∘ ρ, h a, h b⟩

theorem probe_ne_zero₂ (j) : probe k j ≠ 0 := fun e => by
  have := congrArg Zsqrtd.re (congrFun e j.1)
  simp only [probe, Pi.add_apply, Pi.single_apply] at this
  split_ifs at this <;> simp at this

theorem exists_cutoff {y : Point k} (hp : y.2.1 ≠ 0) (hα : y.2.2 ≠ 0) {N} (o : N ∈ 𝓝 y) : ∃ (h : _ → ℝ) (f : _ → ℝ), ContDiff ℝ 2 h ∧ Continuous f ∧ f (invar y) = 1 ∧
    ∀ x : Point k, x.2.1 ≠ 0 → h (coords x) = f (invar x) ∧ (f (invar x) ≠ 0 → x ∈ saturate N) := by
  obtain ⟨a, ne⟩ := Polar.exists_uAt hp hα
  obtain ⟨c, d, one, e⟩ := Polar.exists_sect ne
  obtain ⟨unit, back⟩ := True.Tubes.rescale_inv (x := y) one
  have cont : Continuous (rescale (n := k) c⁻¹ d⁻¹) := by unfold rescale; fun_prop
  obtain ⟨f, sub, -, smooth, -, top⟩ := exists_contDiff_tsupport_subset (n := 2) ((Polar.eventually_pos ne).and
    ((cont.continuousAt.comp (Polar.contDiffAt_sect (k := 0) (Polar.invar_pos.2 ne)).continuousAt).eventually (p := (· ∈ N)) (by rwa [Function.comp, e, ← back])))
  refine ⟨fun v => f (fun a => v.1 a.1 a.2, fun a b => v.2.1 a.1 b.1 * v.2.2 a.2 b.2), f, smooth.comp (by fun_prop), smooth.continuous, top, fun x hx => ⟨?_, fun ne => ?_⟩⟩
  · have : (len x.2.1 : ℂ) ≠ 0 := mod_cast (Height.len_pos hx).ne'
    exact congrArg f (Prod.ext rfl (funext₂ fun _ _ => by simp only [coords, invar, Polar.outerProductEntry, map_mul, Complex.star_def]; field_simp))
  obtain ⟨pos, mem⟩ := sub (subset_tsupport f ne)
  obtain ⟨c', d', one', e'⟩ := Polar.exists_sect (Polar.invar_pos.1 pos)
  exact ⟨c⁻¹ * c', d⁻¹ * d', by rw [mul_mul_mul_comm, norm_mul, unit, one', one_mul], by simpa [e', rescale, mul_smul] using mem⟩

theorem exists_limit {Y} {U : Ultrafilter Y} {pt : Y → Point k} {r} (mem : ∀ᶠ q in U, pt q ∈ leafPatch k 2 r) :
    ∃ y : Point k, y.2.1 ≠ 0 ∧ ∀ f : Point k → ℂ, IsUnitScalingInvariant f → ContinuousAt f y → Tendsto (f ∘ pt) U (𝓝 (f y)) := by
  let x q := rescale (len (pt q).2.1 : ℂ)⁻¹ (len (pt q).2.1) (pt q)
  have pos := mem.mono fun _ m => Height.len_pos m.1.p_ne
  have one : ∀ᶠ q in U, len (x q).2.1 = 1 := pos.mono fun q p => by simp [x, rescale, Height.len_smul, abs_of_pos p, p.ne']
  obtain ⟨y, -, (lim : Tendsto x U _)⟩ := (isCompact_closedBall 0 (max 2 (max 1 r))).ultrafilter_le_nhds' (U.map x) <| show ∀ᶠ q in U, x q ∈ _ by
    filter_upwards [mem, pos, one] with q m p one
    exact mem_closedBall_zero_iff.2 (max_le_max m.2.1.1 (max_le_max ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => (Height.norm_le_len _ _).trans one.le)
      (by simpa [x, rescale, norm_smul, abs_of_pos p, mul_comm] using m.2.2)))
  refine ⟨y, fun zero => ?_, fun f ph cont => (cont.tendsto.comp lim).congr' (pos.mono fun q p => ph _ _ (by simp [p.ne']) _)⟩
  simpa [zero, len] using (isClosed_eq (f := fun y : Point k => len y.2.1) (by unfold len; fun_prop) continuous_const).mem_of_tendsto lim one

set_option maxHeartbeats 600000 in
theorem eventually_leaf [NeZero n] [NeZero k] (K : Complexify n k) {c : P → Chain n} (hc : HasUnits c) : ∀ᶠ N in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ {Y : Type} [Divisors Y] {ρ : Y → P}, Pulls ρ →
    ∀ (Z : Set Y) W (pt : Y → Point k), (∀ q ∈ Z, 0 < (c (ρ q)).z → ∃ b, InPatch (c (ρ q)) ε b ∧ HasCells b N (fun i => finite (Tube.diag (Pi.single i 1))) ∧ Represents K b.toBallForms (pt q)) →
      (∀ j, ∃ V, IsDivisor V ∧ ∀ q ∈ Z, 0 < (c (ρ q)).z → V q = (c (ρ q)).z * log ‖alphaAt (pt q) (probe k j)‖) ∧ IsLeaf (fun q => (c (ρ q)).z) W Z pt := by
  obtain ⟨r, L, N₀, pol⟩ := exists_polarises k 2
  obtain ⟨C, pC, comp⟩ := exists_comparable K
  obtain ⟨ε₁, p₁, uniq⟩ := exists_pos_mul_lt (show (0 : ℝ) < 5⁻¹ by simp) n
  obtain ⟨δ₁, q₁, C₁, tent⟩ := exists_tent' n p₁
  obtain ⟨_, _, tent⟩ := tent hc
  filter_upwards [eventually_gt_atTop N₀] with N big
  have : NeZero N := ⟨by omega⟩
  refine Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [eventually_le_nhds p₁, eventually_le_nhds q₁, eventually_le_nhds (exp_pos (-C₁ - 1)),
    ((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).eventually (eventually_leafPatch k pol.pos)] with ε l₁ l₂ l₃ good Y _ ρ pull Z W pt spec
  have hy (i : Fin n) := Tube.finite_diag_mem (Pi.single i 1)
  have on {q} m z : OnLeaf K (c (ρ q)) N _ (pt q) := (spec q m z).imp fun _ h => ⟨h.1.1, h.2.2, h.2.1⟩
  have mem {q} m z : pt q ∈ leafPatch k 2 r ∧ 9 / 10 ≤ ‖detAt (pt q)‖ := have ⟨_, h, _, r⟩ := spec q m z; good _ ((comp r).2.1 _ h) (r.tame h.1)
  have dom {H h} (d : LeafDominates N (leafPatch k 2 r) H h) : ∃ E, IsDivisor E ∧ ∀ q ∈ Z, 0 < (c (ρ q)).z → E q = (c (ρ q)).z * h (pt q) := by
    obtain ⟨u, cu, eu⟩ := hc.leafConvex hy K d.1
    obtain ⟨v, cv, ev⟩ := hc.leafConvex hy K d.2
    exact ⟨_, ((pull cu).isDivisor.sub (pull cv).isDivisor).const_mul 2⁻¹, fun q m z => by
      simp only [Function.comp, eu _ _ (mem m z).1 (on m z), ev _ _ (mem m z).1 (on m z)]; ring⟩
  choose V dV eV using fun j => dom ((pol.atom j (fun _ => 1) contDiff_const).choose_spec.2 N big.le)
  have pos {q} (m z j) : 0 < ‖alphaAt (pt q) (probe k j)‖ ∧ 0 < len (pt q).2.1 := ⟨norm_pos_iff.2 ((mem m z).1.1.alpha_ne _ (probe_ne_zero₂ j)), Height.len_pos (mem m z).1.1.p_ne⟩
  obtain ⟨σ, dσ, eσ⟩ := dom (pol.sigma N big.le)
  obtain ⟨H, cH, eH⟩ := hc.leafConvex hy K (pol.convex N big.le)
  refine ⟨fun j => ⟨_, (dV j).sub dσ, fun q m z => by rw [eV j q m z, eσ q m z, logAtom, log_mul (pos m z j).1.ne' (pos m z j).2.ne']; ring⟩,
    _, isWhole.div.2 (IsDivisor.inf' Finset.univ_nonempty dV).neg, 0, _, pull cH, fun U l all => ?_⟩
  obtain ⟨y, hp, lim⟩ := exists_limit (all.mono fun _ h => (mem h.1 h.2.1).1)
  have real (f : Point k → ℝ) (ph : IsUnitScalingInvariant f) (cont : Continuous f) : Tendsto (f ∘ pt) U (𝓝 (f y)) :=
    tendsto_ofReal_iff.1 (lim (f ·) (fun c d e x => congrArg _ (ph c d e x)) (by fun_prop))
  have hα j : y.2.2 j ≠ 0 := fun zero => by
    have := ge_of_tendsto (b := exp (-l)) (real (fun x => ‖alphaAt x (probe k (j, j, true))‖ * len x.2.1) (fun a b e x => by
      simp only [alphaAt, rescale, smul_dotProduct, norm_smul, Height.len_smul]; rw [mul_mul_mul_comm, mul_comm ‖b‖, ← norm_mul, e, one_mul]) (by unfold alphaAt len; fun_prop)) <|
      all.mono fun q ⟨m, z, _, le⟩ => (le_log_iff_exp_le (mul_pos (pos m z _).1 (pos m z (j, j, true)).2)).1 <| le_of_mul_le_mul_left (by
        have := eV (j, j, true) q m z
        rw [logAtom] at this; linarith [Finset.inf'_le (V · q) (Finset.mem_univ (j, j, true))]) z
    simp [Sheet.alphaAt_test_vector, zero, (exp_pos _).not_ge] at this
  have ne : y.2.2 ≠ 0 := fun e => hα 0 (congrFun e 0)
  refine ⟨y, hp, hα, lim, fun w h weight fl => ?_⟩
  obtain ⟨O, o, M, flat⟩ := pol.flat y w h hp ne weight fl.out.1 fl.out.2 1 one_pos
  obtain ⟨φ, f, smooth, cont, one, cut⟩ := exists_cutoff hp ne o
  obtain ⟨E, dE, eE⟩ := dom ((pol.smooth φ smooth).choose_spec.2 N big.le)
  obtain ⟨s, sub, cover⟩ := (isCompact_lattice (ι := Fin n) (q := 1)).elim_nhds_subcover (fun a => (· - a) ⁻¹' lattice (Fin n) (M + 1 : ℕ))
    fun a _ => ((isOpen_lattice (NeZero.ne _)).preimage (by fun_prop)).mem_nhds (by simp)
  obtain ⟨a, cells⟩ : ∃ a : Fin n → s, ∀ᶠ q in U, ∃ b, InPatch (c (ρ q)) ε b ∧ HasCells b (M + 1) (a ·) := Ultrafilter.eventually_exists_iff.1 <| all.mono fun q h => by
    obtain ⟨b, h, -⟩ := spec q h.1 h.2.1
    have (i : Fin n) : ∃ a : s, b.fin (Pi.single i 1) - a.1 ∈ lattice (Fin n) (M + 1 : ℕ) := by simpa using cover (fin_single_mem b i)
    choose a cells using this
    exact ⟨a, b, h, cells⟩
  obtain ⟨D, _, d, -, -, lower, upper⟩ := tent (M + 1) (a ·) fun i => sub _ (a i).2
  obtain ⟨v, cv, ev⟩ := hc.leafConvex (y := (a ·)) (fun i => sub _ (a i).2) K (flat _ M.le_succ).1
  refine ⟨_, isWhole.div.2 ((divisor_pull pull ⟨_, d⟩).min (dE.const_mul 2)), ?_, _, pull cv, fun q m z p => ?_⟩
  · filter_upwards [all, cells, (real (f ∘ invar) (fun c d e x => congrArg f (Polar.phase_invariant_invar c d e x)) (cont.comp (by unfold invar Polar.outerProductEntry; fun_prop))).eventually_const_le
      (u := 2⁻¹) (by norm_num [one])] with q ⟨m, z, _⟩ ⟨b, h, cells⟩ (half : _ ≤ f (invar (pt q)))
    exact le_min ((lower _ b (h.mono l₂) cells).trans' (by nlinarith [(log_le_iff_le_exp (rho_pos h.1)).2 (h.small.trans l₃)]))
      (by rw [eE q m z, (cut _ (mem m z).1.1.p_ne).1]; nlinarith)
  obtain ⟨b, patch, -, rep⟩ := spec q m z
  obtain ⟨eq, near⟩ := cut _ (mem m z).1.1.p_ne
  have l := (mem m z).2
  have second : (c (ρ q)).mirror.z ≤ 5 / 4 * (c (ρ q)).z := by
    grw [rep.mirror_z patch.1 (norm_pos_iff.1 (by linarith)), ← l, ← sq_nonneg ‖yAt _‖, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨b', patch', cells, -⟩ := upper _ z (by linarith) (lt_min_iff.1 p).1.le
  obtain rfl := (patch.mono l₁).unique patch' uniq.le
  rw [Function.comp, Function.comp, ev _ _ ⟨(mem m z).1, near fun e => by simp [eE q m z, eq, e] at p⟩ ⟨_, patch.1, rep, cells⟩, eH _ _ (mem m z).1 (on m z)]; ring

end FormsAsCovers.Summit.Height
