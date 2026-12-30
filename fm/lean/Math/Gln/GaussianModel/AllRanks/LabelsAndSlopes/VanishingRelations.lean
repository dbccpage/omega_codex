import Gln.GaussianModel.AllRanks.Chain.Structure
import Gln.GaussianModel.AllRanks.Chart.Field.Defs
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.AdelicFrames
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.BasisExtraction
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Slope

namespace Grand.Label
open Matrix Set Tube Limit 𝔸
open scoped SchwartzMap RealInnerProductSpace
variable {n M : ℕ} [HasField n] [NeZero M] {P : Type} [Setting n P] {N : Window} {U : Chart n (.sym M)} {c : Chain n} {γ : 𝓢(Euc (Fin n), ℝ)}

theorem level_wide (γ : 𝓢(Euc (Fin n), ℝ)) (M : ℕ) : (Test.cell γ 0 (M : ℚ)⁻¹).level ∣ M := Test.level_cell_inv_dvd _ (zero_mem _) dvd_rfl

theorem density_le_mass (h : U.IsSharp c) (cl : U.datum.Clean) (pos : ∀ ξ, 0 ≤ γ ξ) {ξ j} (e : pair U c ξ = Pi.single j 1) (one : γ ξ = 1) :
    (U.ball c).density ≤ (U.ball c).mass (Test.mirror (Test.cell γ 0 (M : ℚ)⁻¹)) := by
  obtain ⟨t, m, mass, atoms⟩ := exists_flip h
  obtain ⟨b, hb⟩ := vecMul_surjective_iff_isUnit.2 cl.2 (Pi.single j 1)
  have s := c.mirror.hasSum_mass (.sym M) (mirror_sharp h) (c.flip_mem M (mem_fullTimes h m)).1 (Window.fits_of_level (level_wide γ M) (level_wide γ M))
  have val (x : (Window.sym M).Point n) : Test.cell γ 0 (M : ℚ)⁻¹ ((Window.sym M).point x) = γ x.1 := by
    rw [Test.cell_apply _ _ (inv_ne_zero (NeZero.ne _)), sub_zero]
    exact ite_eq_left ((Window.exists_inCell (N := .sym M)).1 ⟨_, Window.inCell_lift x.2⟩)
  simp only [val] at s
  rw [mass _ (level_wide γ M)]
  refine le_mul_of_one_le_right (AtomicBall.density_nonneg _) (one.ge.trans (le_hasSum s ⟨(ξ, b), (atoms _).2 fun x hx => ?_⟩ fun _ _ => pos _))
  obtain ⟨t, rfl⟩ := (mem_lattice_clean U cl.1).1 hx
  rw [point_eq]
  refine ⟨t j, ?_, (dotProduct_mulVec ..).trans ((congrArg (· ⬝ᵥ fun i => (t i : ZMod (M ^ 2))) hb).trans (single_one_dotProduct ..))⟩
  simpa [e, real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct] using inner_pos U c (pt t) ξ

theorem exists_not_dual {U : Chart n N} (h : U.IsSharp c) (cl : U.datum.Clean) : ∃ j, ∀ ξ, pair U c ξ = Pi.single j 1 → ¬IsDual (c.atoms N (U.leave c)) ξ := by
  obtain ⟨x, m, out⟩ := SetLike.exists_of_lt (lt_atoms_leave h)
  obtain ⟨y, hy, e⟩ := exists_cell cl c x.2
  obtain ⟨v, hv⟩ := pos_surjective h ((N.size : ℝ)⁻¹ • (x - y).1)
  replace e : ((N.size : ℝ) • pos U c v, 0) = x - y := Prod.ext (by rw [hv, smul_inv_smul₀ (NeZero.ne _)]) (sub_eq_zero.2 e.symm).symm
  contrapose! out
  obtain ⟨t, rfl⟩ : ∃ t, v = pt t := by
    choose ξ a b using out
    choose t ht using fun j => b j _ (e ▸ sub_mem m ((lt_atoms_leave h).le hy))
    exact ⟨t, funext fun j => by simpa only [inner_pos, a, dotProduct_single_one, pt_apply] using ht j⟩
  convert add_mem (nsmul_mem (point_mem U c (atom_mem U t)) N.size) hy using 1
  rw [← sub_eq_iff_eq_add, ← e, point_eq, Nat.cast_smul_eq_nsmul]
  exact Prod.ext rfl (funext fun i => by simp)

theorem stable_reals (f : c.IsFixed) (s : c.z = 0) (t q) : Stable (reals (c.group M t) q) := fun a o v ⟨y, hy, m⟩ =>
  ⟨_, mulVec_mem_of_integral o.mem hy, by
    have := f.int_mem_group M s ⟨a, o.integral⟩ m
    rw [← map_multIn n (RingHom.fst ℝ 𝔸f), ← map_multIn n (RingHom.snd ℝ 𝔸f)]
    rwa [mulVec_vec] at this⟩

theorem exists_enter_eq (d : fieldLevel n ∣ M) (cl : U.datum.Clean) : ∃ (σ : Fin (frank n) → Fin n) (m : ℕ), m ≠ 0 ∧
    ∀ c : Chain n, c.IsFixed → U.IsSharp c → ¬c.leg ∣ m → ∃ j, U.enter c = arr U (atom U (Pi.single (σ j) 1)) c := by
  obtain ⟨σ, m, z, gen⟩ := exists_generators U.frame
  refine ⟨σ, m, z, fun c f h leg => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => arr U (atom U (Pi.single (σ j) 1)) c
  obtain ⟨i, hi⟩ := exists_arrivalTime_eq_enter h cl.1
  have l := arrivalTime_le_enter h (atom_mem U _) (atom_single_ne U (σ j))
  have iff (i t) := mem_atoms_iff (t := t) h.z_eq ((atoms_enter h).ge (point_mem U c (atom_mem U _))) (point_ne_zero h (atom_single_ne U i))
  have col (i) : ((M : ℝ)⁻¹ • U.g c).col i = (M : ℝ)⁻¹ • U.g c *ᵥ pt (Pi.single i 1) := by ext; simp
  have := gen (LinearIn.smul (Chart.commute_g d f h.mem) (M : ℝ)⁻¹) (stable_reals (M := M) f h.z_eq (arr U (atom U (Pi.single (σ j) 1)) c) (M : ℚ)⁻¹)
    (fun j' => col _ ▸ (mem_reals_den (N := .sym M)).2 ⟨_, (iff _ _).2 (hj j')⟩) i
  rw [col] at this
  obtain ⟨a, m⟩ := (mem_reals_den (N := .sym M)).1 (saturated h.z_eq (enter_mem h) l leg (inv_ne_zero (NeZero.ne _)) ((mem_reals_enter h).2 ⟨_, rfl⟩) this)
  refine ⟨j, (hi.trans_le ((iff i _).1 ?_)).antisymm l⟩
  rwa [sub_eq_zero.1 (free_lattice h cl.1 _ (sub_mem (point_mem U c (atom_mem U (Pi.single i 1))) (atoms_le h (l.trans_lt h.enter_lt) m)) (sub_self _))]

theorem exists_not_dual' (d : fieldLevel n ∣ M) (cl : U.datum.Clean) : ∃ (σ : Fin (frank n) → Fin n) (m : ℕ), m ≠ 0 ∧
    ∀ c : Chain n, c.IsFixed → U.IsSharp c → ¬c.leg ∣ m → ∃ j, ∀ ξ, pair U c ξ = Pi.single (σ j) 1 → ¬IsDual (c.atoms (.sym M) (U.leave c)) ξ := by
  obtain ⟨σ, m, z, gen⟩ := exists_dual_generators U.frame
  refine ⟨σ, m, z, fun c f h leg => ?_⟩
  have mem (v) : ((M : ℝ) • U.g c) *ᵥ v ∈ reals (c.group M (U.leave c)) M ↔ (((Window.sym M).size : ℝ) • pos U c v, 0) ∈ c.atoms (.sym M) (U.leave c) := by
    rw [mem_reals_mod (N := .sym M), pos_eq, ← WithLp.toLp_smul, smul_smul, smul_mulVec]
    simp [sq, Chain.atoms]
  have iff {i ξ} (e : pair U c ξ = Pi.single i 1) : IsDual (c.atoms (.sym M) (U.leave c)) ξ ↔
      ∀ v, ((M : ℝ) • U.g c) *ᵥ v ∈ reals (c.group M (U.leave c)) M → ∃ t : ℤ, v i = t := by
    rw [IsDual, ((MulAction.surjective₀ (NeZero.ne ((Window.sym M).size : ℝ))).comp (pos_surjective h)).forall]
    exact forall_congr' fun v => by rw [Function.comp_apply, mem, inner_pos, e, dotProduct_single_one]
  obtain ⟨i, hi⟩ := exists_not_dual h cl
  obtain ⟨ξ, e⟩ := (pair_bijective h).2 (Pi.single i 1)
  by_contra! all
  refine hi ξ e ((iff e).2 fun v hv => ?_)
  obtain ⟨t, ht⟩ := exists_divide h h.enter_lt.le leg hv
  obtain ⟨s, hs⟩ := gen (LinearIn.smul (Chart.commute_g d f h.mem) M) (stable_reals f h.z_eq _ _) (fun j => let ⟨_, a, b⟩ := all j; (iff a).1 b)
    ((m : ℝ)⁻¹ • (v - pt t)) (by rw [mulVec_smul, mulVec_sub, smul_mulVec _ _ (pt t)]; exact ht) i
  exact ⟨s + t i, by simp [← hs, z]⟩

theorem exists_dual_bump (U : Chart n N) (j : Fin n) : ∃ γ : 𝓢(Euc (Fin n), ℝ), (∀ ξ, 0 ≤ γ ξ) ∧ ∀ c, U.IsSharp c → ∀ ξ,
    (pair U c ξ = Pi.single j 1 → γ ξ = 1) ∧ (γ ξ ≠ 0 → IsDual (U.datum.lattice (U.g c)) ξ → pair U c ξ = Pi.single j 1) := by
  by_cases! ex : ∀ c, ¬U.IsSharp c; · exact ⟨0, fun _ => le_rfl, fun c h => (ex c h).elim⟩
  obtain ⟨c₀, h₀⟩ := ex
  let b : ContDiffBump (Pi.single j 1 : Fin n → ℝ) := ⟨4⁻¹, 2⁻¹, by norm_num, by norm_num⟩
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (LinearEquiv.ofBijective _ (pair_bijective h₀)).toContinuousLinearEquiv
    (b.hasCompactSupport.toSchwartzMap b.contDiff), fun _ => b.nonneg, fun c h ξ => ⟨fun e => ?_, fun z dual => ?_⟩⟩
  · have := norm_pair_sub_le h c₀ ξ
    rw [e, Pi.norm_single] at this
    exact b.one_of_mem_closedBall (mem_closedBall_iff_norm.2 (this.trans (by norm_num [b])))
  obtain ⟨t, e⟩ := dual.exists_pair
  have a : ‖pair U c₀ ξ - Pi.single j 1‖ < 2⁻¹ := mem_ball_iff_norm.1 (b.support_eq.le z)
  have l := norm_le_norm_add_norm_sub' (pair U c₀ ξ) (Pi.single j 1)
  rw [Pi.norm_single, norm_one] at l
  rw [e, sub_eq_zero.1 (eq_zero_of_norm_pt (t := t - Pi.single j 1) ?_), pt_single]
  rw [pt_sub, pt_single, ← e]
  linarith [norm_sub_le_norm_sub_add_norm_sub (pair U c ξ) (pair U c₀ ξ) (Pi.single j 1), norm_pair_sub_le h₀ c ξ]

variable (P) in
theorem exists_trivial_leave (dv : fieldLevel n ∣ M) (cl : U.datum.Clean) : ∃ m ≠ 0, ∃ v : Fin (frank n) → P → ℝ, (∀ j, TrivialOn U (v j)) ∧
    ∀ p ∈ placesNotOverInfinity P U, ¬(chain p).leg ∣ m → ∃ j, U.leave (chain p) = v j p := by
  obtain ⟨σ, m, z, gen⟩ := exists_not_dual' dv cl
  choose γ pos hγ using exists_dual_bump U
  let ψ (j) := Test.mirror (Test.cell (γ j) 0 (M : ℚ)⁻¹)
  have f (j) : (Window.sym M).Fits (ψ j) := fits_mirror (level_wide _ M)
  have d := half_pos U.density_pos
  have low (j) (p) (hp : p ∈ placesNotOverInfinity P U) : U.density / 2 ≤ (U.ball (chain p)).mass (ψ j) := by
    obtain ⟨ξ, e⟩ := (pair_bijective hp).2 (Pi.single j 1)
    exact le_trans (by rw [Chart.ball]; linarith [(Chart.density_near hp.point_mem).2]) (density_le_mass hp cl (pos j) e ((hγ j _ hp ξ).1 e))
  refine ⟨m, z, _, fun j => ((Trivial.of_unit (G_mem_units (ψ (σ j)))).sub (trivialOn_before U (f (σ j)))).mul ((lipOn_mass U (f (σ j))).inv d (low (σ j))),
    fun p hp leg => (gen _ (isFixed p) hp leg).imp fun i hj => ?_⟩
  generalize σ i = j at hj ⊢
  have := before_eq_G (φ := ψ j) (M := M) (τ := U.leave (chain p)) hp.z_eq fun t l ξ ann => by
    have zero (ξ) (ann : ∀ u ∈ (chain p).group M t, psi (ξ ⬝ᵥ u) = 1) : Test.cell (γ j) 0 (M : ℚ)⁻¹ ξ = 0 := by
      rw [Test.cell_apply _ _ (inv_ne_zero (NeZero.ne _)), sub_zero]
      split_ifs with m; swap; · rfl
      have dual : IsDual ((chain p).atoms (.sym M) (U.leave (chain p))) (real ξ) := fun v hv => isDual_of_psi (N := .sym M) m ann v ((chain p).atoms_mono _ l.le hv)
      exact not_not.1 fun z => hj _ ((hγ j _ hp _).2 z fun v hv => dual v ((lt_atoms_leave hp).le hv)) dual
    rw [Test.mirror_mirror, zero ξ ann, zero (-ξ) fun u hu => by simpa using ann _ (neg_mem hu)]; simp
  refine (eq_inv_mul_iff_mul_eq₀ (d.trans_le (low j p hp)).ne').2 ?_
  linear_combination this - hp.before_eq (f j) ⟨hp.enter_lt.le, le_rfl⟩

variable {D x : P → ℝ}

theorem pow_eq_zero (hD : U.Supports D) (t : Tame x) {m : ℕ} (hm : m ≠ 0) {v : Fin (frank n) → P → ℝ} (triv : ∀ j, TrivialOn U (v j))
    (cover : ∀ p ∈ placesNotOverInfinity P U, ¬(chain p).leg ∣ m → ∃ j, x p = v j p) : cls (z : P → ℝ) * cls D * cls x ^ frank n = 0 := by
  have sub : {p ∈ placesNotOverInfinity P U | ¬(chain p).leg ∣ m} ⊆ placesNotOverInfinity P U := sep_subset ..
  simpa using ((separation P U).some.mono sub zero_le_one fun _ _ => (one_mul _).ge).prod_eq_zero (U.tame_time P) (fun _ => U.time_nonneg _) hD
    (livesOn_fibreWeight_ne_zero (d := m + 1) (by omega)) (fun p s ne => ⟨Chart.isSharp_of_ne hD ne ((mul_eq_zero.1 ((chain p).z_mul_fibreWeight _)).resolve_right s), fun a =>
      s ((chain p).fibreWeight_eq_zero fun b => (chain p).leg_prime.not_dvd_one ((Nat.dvd_add_right a).1 b))⟩)
    (fun _ => t) (fun j => (triv j).mono sub) fun p hp => cover p hp.1 hp.2

theorem enter_pow (d : fieldLevel n ∣ M) (cl : U.datum.Clean) (hD : U.Supports D) (t : Tame x) (e : ∀ p ∈ placesNotOverInfinity P U, x p = U.enter (chain p)) :
    cls (z : P → ℝ) * cls D * cls x ^ frank n = 0 :=
  let ⟨σ, _, z, h⟩ := exists_enter_eq d cl
  pow_eq_zero hD t z (fun j => trivialOn_arrivalTime U (atom_mem U (Pi.single (σ j) 1))) fun p hp => e p hp ▸ h _ (isFixed p) hp

theorem leave_pow (d : fieldLevel n ∣ M) (cl : U.datum.Clean) (hD : U.Supports D) (t : Tame x) (e : ∀ p ∈ placesNotOverInfinity P U, x p = U.leave (chain p)) :
    cls (z : P → ℝ) * cls D * cls x ^ frank n = 0 :=
  let ⟨_, z, _, triv, cover⟩ := exists_trivial_leave P d cl
  pow_eq_zero hD t z triv fun p hp => e p hp ▸ cover p hp

end Grand.Label
