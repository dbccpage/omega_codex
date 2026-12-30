import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Divisor
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.TestProfileErrors
import Gln.GaussianModel.FiniteCovers.CostFunction.Boxes.Height
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.TestProfileDivisors

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Graphs MeasureTheory Set Filter Topology Lin.Sub
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}
open Plane.Band Cost.Box
open Plane.Gates (vals mem_of_values)
namespace Cost.Target
variable {P : Plane L Z} (T : Target P) {B : P.Band}

structure Far (X : B.Crossing) (M : Marking P) (δ ξ ε : ℝ) : Prop extends T.Probes X δ ξ ε where
  ψ_eq : M.ψ = B.ψ
  mass_le : mass B.ψ ≤ 1
  pos : 0 < δ
  prime : ∃ p ∈ P.good, p ∉ X.S ∧ (Real.log p + 12 * B.w) * δ ≤ ε
  small : ε ≤ 1 / 2
  bdl : Bdl (M.poly B.w)
  ht_le : ht (M.poly B.w) ≤ δ ^ 4 * Real.exp ξ

variable {T} {X : B.Crossing} {M : Marking P} {δ ξ ε η e E : ℝ}

namespace Probes
variable (h : T.Probes X δ ξ ε) (p : 0 < δ)
include h p

theorem width_mul_corank_eq_sq_div_two : B.w * cork X.K = δ ^ 2 / 2 := by rw [X.jetCorank_eq_mass_div, mul_div_cancel₀ _ X.w_pos.ne', h.β_eq, T.mass_stripOn p.le, sq]

theorem comass_le' (l : δ ≤ 1) : comass X.β ≤ (1 + 2 * δ) * B.w * (Real.exp ξ * cork X.K) := by
  have a := (T.comass_stripOn (ξ := ξ) p.le p.le).2
  have b := (le_abs_self _).trans (Real.abs_exp_sub_one_le ((abs_of_pos p).trans_le l))
  rw [← h.β_eq, Real.exp_add, ← sq, ← h.width_mul_corank_eq_sq_div_two p] at a
  rw [abs_of_pos p] at b
  linarith [mul_le_mul_of_nonneg_left b (mul_pos (Real.exp_pos ξ) (mul_pos X.w_pos X.corank_K_pos)).le]

theorem carry (l : δ ≤ 1) (m : 1 / 4 ≤ mass B.ψ) (f : P.Fin X.β) {A : L.Sub Unit} (a : Bdl A) (k : Bdl B.K) {N : B.J} (n : Bdl N.1) (A') :
    rk (jet B.K A ⊔ N) ≤ sh X.K (A ⊔ A') + X.mean (X.beyond · N.1 A') + 2 * δ + 4 * (ε + (ht A + (ht B.K + ht N.1 + P.E X.β)) / (Real.exp ξ * cork X.K)) := by
  have c := X.carry A' f a k n
  have u0 := mul_pos (Real.exp_pos ξ) X.corank_K_pos
  have w1 : (1 : ℝ) ≤ B.w := by linarith [X.width, B.pos]
  have e0 : 0 ≤ ε := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h.abs_deg_sub) (Real.exp_pos ξ)
  have E0 : 0 ≤ P.E X.β := f.nonneg
  have b0 := X.mean_nonneg fun _ m => X.beyond_nonneg N.1 A' m
  have b1 := X.mean_le (f := (X.beyond · N.1 A')) zero_le_one fun p m => (sub_le_self _ (X.span_nonneg ..)).trans (X.span_le_one _ _ m)
  have r0 := rk_nonneg (jet B.K A ⊔ N)
  have r1 := Jets.rk_le_one (jet B.K A ⊔ N)
  generalize rk (jet B.K A ⊔ N) = r, X.mean (X.beyond · N.1 A') = b at *
  have d := mul_le_mul h.abs_deg_sub (abs_le.2 ⟨by linarith [sh_le_one X.K (A ⊔ A')], by linarith [sh_nonneg X.K (A ⊔ A')]⟩ : |1 - sh X.K (A ⊔ A') - b| ≤ 1)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at d
  replace d := mul_le_mul_of_nonneg_left (abs_le.1 d).1 X.corank_K_pos.le
  have v : (P.E X.β + comass X.β * mass B.ψ * (1 - r)) / B.w ≤ P.E X.β + Real.exp ξ * cork X.K * mass B.ψ * (1 - r + 2 * δ) := by
    rw [div_le_iff₀ X.w_pos]
    have := B.pos
    linarith [mul_le_mul_of_nonneg_left (h.comass_le' p l) (mul_nonneg B.pos.le (sub_nonneg.2 r1)), mul_le_mul_of_nonneg_left w1 E0,
      mul_nonneg u0.le (by positivity : 0 ≤ mass B.ψ * r * δ * B.w)]
  obtain ⟨H, eH⟩ : ∃ H, (ht A + (ht B.K + ht N.1 + P.E X.β)) / (Real.exp ξ * cork X.K) = H := ⟨_, rfl⟩
  have H0 : 0 ≤ H := eH ▸ div_nonneg (by linarith [ht_nonneg a, ht_nonneg k, ht_nonneg n]) u0.le
  have : mass B.ψ * (r - sh X.K (A ⊔ A') - b - 2 * δ) ≤ ε + H :=
    le_of_mul_le_mul_left (by rw [Crossing.len] at c; linarith [(div_eq_iff u0.ne').1 eH]) u0
  rw [eH]; by_contra! k; nlinarith

end Probes

namespace Far
variable (h : T.Far X M δ ξ ε)
include h

theorem mul_le : 12 * (B.w * δ) ≤ ε ∧ δ ≤ B.w * δ := let ⟨p, _, _, l⟩ := h.prime
  ⟨by linarith [mul_nonneg (Real.log_natCast_nonneg p) h.pos.le], le_mul_of_one_le_left h.pos.le (by linarith [X.width, B.pos])⟩

theorem le_half : δ ≤ 1 / 2 := by linarith [h.mul_le.1, h.mul_le.2, h.small]

theorem free : M.Free B.w X.β := ⟨X.profile, fun k => X.disjoint (h.ψ_eq ▸ k.1), by rw [h.ψ_eq]; linarith [X.width, X.mass_mem.2]⟩

theorem height_le : (M.V B.w).height ≤ .ofReal (ε * (Real.exp ξ * cork X.K)) := by
  refine (M.height_V_le h.free.lt h.bdl).trans (ENNReal.ofReal_le_ofReal ?_)
  have := X.w_pos; have := X.corank_K_pos; have p := h.pos
  calc _ ≤ 2 * B.w * (δ ^ 4 * Real.exp ξ) := by grw [h.ht_le]
    _ = 4 * (B.w * δ) ^ 2 * (Real.exp ξ * cork X.K) := by linear_combination -4 * B.w * δ ^ 2 * Real.exp ξ * h.width_mul_corank_eq_sq_div_two p
    _ ≤ _ := by gcongr; nlinarith [h.mul_le.1, h.mul_le.2, h.small]

theorem exists_sees : ∃ (p : _) (m : ℕ), M.Sees X.probe p X.div δ ξ ∧ B.w - ε + 10 * (B.w * δ) ≤ B.w - mass X.β - δ * Real.log p - mass M.ψ / (m + 1) ∧
    (m + 1) * ht (M.poly B.w) ≤ 4 * (B.w * δ) * (Real.exp ξ * cork X.K) := by
  obtain ⟨p, g, n, l⟩ := h.prime
  have d := h.pos; have d2 := h.le_half
  have b : mass X.β ≤ δ := by rw [h.β_eq, T.mass_stripOn d.le]; nlinarith
  have lp : 1 / 2 < Real.log p := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (mod_cast p.2.two_le))
  refine ⟨p, ⌊δ⁻¹⌋₊, ⟨h.free, h.bdl, g, X.depth_div, X.coprime_div n, fun z => ?_, fun z k => ?_, ?_⟩, ?_, ?_⟩
  · rw [X.probe_ψ, h.β_eq, stripOn_apply]; split_ifs <;> linarith
  · rw [X.probe_ψ, h.β_eq] at k; exact Ioo_subset_Ioo_right (by linarith) (stripOn_ne_zero.1 k.ne').1.2
  · rw [h.ψ_eq]; change _ < B.w - mass X.β - _; linarith [X.width, h.small, h.mul_le.2]
  · have : mass M.ψ / (⌊δ⁻¹⌋₊ + 1) ≤ δ := by grw [h.ψ_eq, h.mass_le, ← Nat.lt_floor_add_one]; simp
    linarith [h.mul_le.2]
  · have : ⌊δ⁻¹⌋₊ + 1 ≤ 2 * δ⁻¹ := by linarith [Nat.floor_le (inv_pos.2 d).le, (one_le_inv₀ d).2 (by linarith)]
    refine (mul_le_mul this h.ht_le (ht_nonneg h.bdl) (by positivity)).trans_eq ?_
    field_simp; linear_combination -4 * h.width_mul_corank_eq_sq_div_two d

theorem moves_le (g : P.Gates) (E0 : 0 ≤ E) (energy : ∑ τ ∈ vals g, P.energy ((cellOf g.1 τ).indicator X.β) ≤ .ofReal (E * (Real.exp ξ * cork X.K)))
    (η0 : 0 ≤ η) (near : ∀ p ∈ X.S, ∀ᵐ v ∂placesOver P.D p, ∀ z, X.β z ≠ 0 → exc (g.1 z • M.N (z * (P.θ (p, v))⁻¹)) (M.N (z * (P.θ (p, v))⁻¹)) ≤ η) :
    moves (B := X.probe) g (M.on B.w X.β) ≤ 2 * (E + 3 * ε + (mass B.ψ + ε) * η) := by
  obtain ⟨p, m, s, l, k⟩ := h.exists_sees
  have u0 := mul_pos (Real.exp_pos ξ) X.corank_K_pos
  have c : IsPartition X.β (vals g) (cellOf g.1) := g.2.1.isPartition _
  have fib (τ) := X.probe.fibred.restrict (isOpen_cellOf g.1 τ)
  have fin τ (m : τ ∈ vals g) : P.Fin ((cellOf g.1 τ).indicator X.β) :=
    P.energy_ne_top.1 (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top energy) τ m)
  have a := s.gate g (fun τ m => P.isBundle_K _ (fin τ m)) m
  have heights : ∑ τ ∈ vals g, ht (X.probe.cell (cellOf g.1 τ)) ≤ comass X.β + E * (Real.exp ξ * cork X.K) := by
    rw [Finset.sum_congr rfl fun τ m => P.energy_eq (fin τ m), ← ENNReal.ofReal_sum_of_nonneg fun τ m => (fin τ m).nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at energy
    have e := (c.mono (φ := fun z => Z.exp z * X.β z) fun _ => right_ne_zero_of_mul).sum_mass (X.profile.profile.integrable_mul Z.continuous_exp)
    refine le_trans ?_ (add_le_add e.le energy)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ m => le_of_mul_le_mul_left ?_ X.w_pos
    have o := (fin τ m).isOpen
    refine (P.ht_K (Nat.cast_pos.1 X.w_pos) (fin τ m) ((integral_mono o.profile.integrable X.profile.profile.integrable
      (indicator_le_self' fun z _ => X.profile.nonneg z)).trans_lt X.probe.lt)).trans_le ?_
    have e : mass ((cellOf g.1 τ).indicator fun z => Z.exp z * X.β z) = comass ((cellOf g.1 τ).indicator X.β) := by simp only [mass, comass, indicator_mul_right]
    have z : 0 ≤ mass ((cellOf g.1 τ).indicator X.β) * comass ((cellOf g.1 τ).indicator X.β) :=
      mul_nonneg (integral_nonneg o.nonneg) (integral_nonneg fun z => mul_nonneg (Z.exp_pos z).le (o.nonneg z))
    rw [e]; linarith [le_mul_of_one_le_left (fin τ m).nonneg (by linarith [X.width, B.pos] : (1 : ℝ) ≤ B.w)]
  have zeros : ∑ τ ∈ vals g, excMod X.div (τ • M.poly B.w ⊔ M.poly B.w) (X.probe.cell (cellOf g.1 τ)) ≤
      cork X.K * ((∑ p ∈ X.S, X.Δ p * ∫ v, meanOver X.β fun z => rk (M.N (z * (P.θ (p, v))⁻¹)) ∂placesOver P.D p) + X.deg * η) := by
    simp only [X.excMod_div]
    rw [Finset.sum_comm, Crossing.deg, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p m => ?_
    rw [← Finset.mul_sum, ← mul_add, mul_left_comm, ← integral_finsetSum _ fun τ _ => X.integrable_excess_reduction _ _ m]
    have i := (X.integrable_rk _ m).congr ((X.ae_at m).mono fun v t => t.rk_hat_cellwise M.stepwise M.inW)
    refine mul_le_mul_of_nonneg_left ((integral_mono_ae (integrable_finsetSum _ fun τ _ => X.integrable_excess_reduction _ _ m)
      ((i.fun_add (integrable_const η)).const_mul (cork X.K)) ?_).trans_eq (by simp [integral_const_mul, integral_add i])) (X.pos p m).le
    filter_upwards [X.ae_at m, near p m] with v t near
    have n := M.stepwise.mul_right (P.θ (p, v))⁻¹
    have j := (n.comp (rk · + η)).integrable X.profile.profile.integrable
    refine le_of_mul_le_mul_left (le_trans ?_ (((c.mono fun _ => left_ne_zero_of_mul).sum_mass j).trans_le ?_)) X.w_pos
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ o => ?_
      replace o := mem_of_values o
      have n' := (M.join o).stepwise.mul_right (P.θ (p, v))⁻¹
      have a := congrArg Jets.val (t.hat_cellwise (M.join o).stepwise (M.join o).inW)
      simp only [X.hat_apply, val_jet] at a
      rw [← M.poly_join o h.free.lt, Marking.poly, show (M.join o).ψ = _ from h.ψ_eq]
      refine (mul_le_mul_of_nonneg_left ((excess_mono₃ ((le_sup_left.trans a.le).trans (sup_le le_rfl ((X.red p v).mono (le_cellwise ..)))) le_rfl).trans
        (Spec.excess_spec_le ..)) X.w_pos.le).trans ?_
      have b := (fib τ).excess_cellwise_kernel n' (r := rk) fun z => (fib τ).hasShare ((M.join o).inW _)
      rw [X.probe.fibred.cellwise_restrict n' (fun z => (M.join o).inW _) (isOpen_cellOf g.1 τ)] at b
      refine (mul_le_mul_of_nonneg_left (excess_mono₃ le_sup_left le_rfl) X.w_pos.le).trans (b.trans_le ?_)
      refine integral_mono ((n'.comp rk).integrable (fib τ).profile.profile.integrable) (j.indicator (isOpen_cellOf ..).measurableSet) fun z => ?_
      by_cases i : z ∈ cellOf g.1 τ; swap; · simp [i]
      by_cases e : X.β z = 0; · simp [i, e]
      simp only [indicator_of_mem i]
      exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 (eq_of_mem_cellOf i ▸ near z e :)) (X.profile.nonneg z)
    · rw [← mul_assoc, X.jetCorank_eq_mass_div, mul_div_cancel₀ _ X.w_pos.ne', mul_add, meanOver, mul_div_cancel₀ _ X.mass_mem.1.ne']
      simp only [mass, mul_add]
      rw [integral_add ((n.comp rk).integrable X.profile.profile.integrable) (X.profile.profile.integrable.mul_const _), integral_mul_const]
  have ev := (abs_le.1 (h.even (M.stepwise.comp rk) fun z => (abs_of_nonneg (rk_nonneg _)).trans_le (GaussianFoundations.rk_le_one _))).2
  have mean : M.mean = (∫ z, B.ψ z * rk (M.N z)) - mass B.ψ := by
    simp only [Marking.mean, h.ψ_eq, mul_sub, mul_one]
    exact integral_sub ((M.stepwise.comp rk).integrable B.profile.profile.integrable) B.profile.profile.integrable
  have d := abs_le.1 h.abs_deg_sub
  rw [X.integral_div, mean] at a
  change ((B.w - mass X.β - _ - _) * _ + _) * cork X.K ≤ _ + ∑ τ ∈ vals g, excMod X.div (τ • M.poly B.w ⊔ M.poly B.w) _ +
    _ * (2 * ht (M.poly B.w)) + _ * (cork X.K * (_ - moves (B := X.probe) g (M.on B.w X.β) / 2)) at a
  refine le_of_mul_le_mul_left ?_ u0
  have c0 := X.corank_K_pos.le
  linarith [mul_le_mul_of_nonneg_left l u0.le, h.comass_le' h.pos (by linarith [h.le_half]), mul_le_mul_of_nonneg_left ev c0, mul_le_mul_of_nonneg_left d.1 c0,
    mul_le_mul_of_nonneg_left d.2 (mul_nonneg c0 η0)]

theorem integral_sh_le {Y : L.Sub Unit} (y : Bdl Y) (l : X.K ≤ Y) (η0 : 0 ≤ η) (price : ht Y ≤ comass X.β * (1 - sh X.K Y + η)) :
    ∫ t in -mass B.ψ..0, sh X.K (M.V B.w t ⊔ Y) ≤
      mass B.ψ * sh X.K Y + (mass B.ψ + ε) * X.mean (X.beyond · (M.poly B.w) Y) + 2 * ε + 2 * B.w * η := by
  obtain ⟨p, m, s, j, k⟩ := h.exists_sees
  have u0 := mul_pos (Real.exp_pos ξ) X.corank_K_pos
  have e {Y} (l : X.K ≤ Y) : cork Y = cork X.K * (1 - sh X.K Y) := by rw [mul_sub, corank_mul_share, excess_eq_corank_sub, sup_eq_left.2 l]; ring
  have a := s.subspace y l m
  simp only [X.probe_w, show X.probe.ψ = X.β from rfl, X.integral_div, X.excMod_div_eq _ l, e l, e (le_sup_of_le_right l), intervalIntegral.integral_const_mul, Crossing.len] at a
  rw [intervalIntegral.integral_sub intervalIntegrable_const (Antitone.intervalIntegrable fun _ _ k => sh_mono (sup_le_sup_right ((M.V _).antitone k) _)),
    intervalIntegral.integral_const, smul_eq_mul] at a
  rw [h.ψ_eq] at a j
  have d := abs_le.1 h.abs_deg_sub
  have s0 := sh_nonneg X.K Y
  have s1 := sub_nonneg.2 (sh_le_one X.K Y)
  have c0 := X.corank_K_pos.le
  have w0 := X.w_pos; have d0 := h.pos
  refine le_of_mul_le_mul_left ?_ u0
  linarith [mul_le_mul_of_nonneg_left j (mul_nonneg u0.le s1), mul_le_mul_of_nonneg_right (h.comass_le' h.pos (by linarith [h.le_half])) (add_nonneg s1 η0),
    mul_le_mul_of_nonneg_left d.1 (mul_nonneg c0 s1), mul_le_mul_of_nonneg_left d.2 (mul_nonneg c0 (X.mean_nonneg fun _ m => X.beyond_nonneg (M.poly B.w) Y m)),
    mul_le_mul_of_nonneg_left h.le_half (mul_nonneg u0.le (mul_nonneg w0.le η0)), mul_le_mul_of_nonneg_left h.mul_le.1 (mul_nonneg u0.le s0),
    mul_nonneg u0.le (by positivity : 0 ≤ B.w * δ * sh X.K Y), mul_pos u0 (mul_pos w0 d0)]

theorem dist_le {B' : P.Band} {X' : B'.Crossing} (k : T.Probes X' δ ξ ε) (w : B'.w = B.w) (f : M.Free B'.w B'.ψ) (m : 1 / 4 ≤ mass B'.ψ) (fin : P.Fin X'.β)
    (b : Bdl B'.K) {Y : L.Sub Unit} (y : Bdl Y) (l : X.K ≤ Y) (η0 : 0 ≤ η) (price : ht Y ≤ comass X.β * (1 - sh X.K Y + η)) {N : B'.J} (n : Bdl N.1)
    (low : ht B'.K + ht N.1 + P.E X'.β ≤ ε * (Real.exp ξ * cork X.K)) :
    dist (M.on B'.w B'.ψ) (mass B.ψ • (ind N).shift (-1)) ≤ mass B.ψ * (2 * sh X.K Y - 1 - rk N + 2 * X'.mean (X'.beyond · N.1 Y)) - M.mean +
      2 * (mass B.ψ + ε) * X.mean (X.beyond · (M.poly B.w) Y) + 4 * B.w * η + 30 * ε := by
  have u0 := mul_pos (Real.exp_pos ξ) X.corank_K_pos
  have ε0 : 0 ≤ ε := by linarith [h.mul_le.1, h.mul_le.2, h.pos]
  have eK : X'.K = X.K := by simp only [Crossing.K, w, h.β_eq, k.β_eq]
  have top := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.height_le
  have on {g : ℝ → ℝ} := integrates_Ioc (g := g) (neg_nonpos.2 B.pos.le)
  have i := (((on (g := fun t => sh X.K (M.V B.w t ⊔ Y)) (Antitone.intervalIntegrable fun _ _ k => sh_mono (sup_le_sup_right ((M.V _).antitone k) _))).add
    (on (g := fun _ => X'.mean (X'.beyond · N.1 Y) + 9 * ε - rk N) intervalIntegrable_const)).add ((integrates_ht top).mul (4 / (Real.exp ξ * cork X.K)))).mul 2
  replace i := i.add (integrates_rk_sub (mass B.ψ • (ind N).shift (-1)) (M.on B'.w B'.ψ))
  have d := integrates_dist (M.on B'.w B'.ψ) (mass B.ψ • (ind N).shift (-1))
  refine (d.2.ge.trans ((integral_mono_ae d.1 i.1 ((ae_finiteHeight top).mono fun t v => ?_)).trans i.2.le)).trans ?_
  · have z := mul_nonneg (div_pos four_pos u0).le (ht_nonneg v)
    dsimp only
    rw [dist_eq_two_mul_excess, add_sub_assoc]; gcongr
    simp only [GaussianFoundations.Flag.smul_apply _ B.pos, shift_apply, ind_apply, sub_le_iff_le_add, div_le_iff₀ B.pos, zero_add, add_neg_cancel, zero_mul, neg_one_mul, map_apply,
      congrArg M.V w]
    split_ifs with lo hi
    · simpa [lo.not_gt, excess_eq_zero₂.2 le_top] using z
    · have a := k.carry h.pos (by linarith [h.le_half]) m fin v b n Y
      rw [eK, add_div] at a
      simp only [indicator_of_mem (mem_Ioc.2 ⟨not_le.1 lo, hi⟩), exc, div_mul_eq_mul_div, mul_div_assoc]
      linarith [(div_le_iff₀ u0).2 low, h.mul_le.1, h.mul_le.2]
    · simpa [hi, M.V_of_pos _ (not_le.1 hi)] using z
  · rw [intervalIntegral.integral_const, smul_eq_mul, f.mean_on B'.pos, mean_smul _ B.pos.le, mean_shift, mean_ind, B'.rk_top, div_mul_eq_mul_div, mul_div_assoc]
    linarith [h.integral_sh_le y l η0 price, (div_le_iff₀ u0).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) h.height_le), mul_le_mul_of_nonneg_left h.mass_le ε0]

end Far
end Cost.Target
end FiniteCoverTheory
