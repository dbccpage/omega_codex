import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.SeriesRing
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Splitting
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.GaussNorms
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}
  {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] {lg : Γ p → ℤ_[p]} {τ : Γ p → Matrix (Fin d) (Fin d) Λ}
open PowerSeries
namespace CyclotomicTwist

theorem exists_continuous_log_cyclotomic : ∃ lg : Γ p → ℤ_[p], (∀ g, lg g = logEps g) ∧ Continuous lg ∧ ∀ g h, lg (g * h) = lg g + lg h := by
  have hp : p.Prime := Fact.out
  have e (g : Γ p) : (PadicHodge.epsL g : Qp p) = algebraMap ℤ_[p] _ (cyclotomicCharacter (Qp p) p g.toRingEquiv) := rfl
  have nm (a : ℤ_[p]) : ‖algebraMap _ (Qp p) a‖ = ‖a‖ := norm_algebraMap' (Qp p) (a : ℚ_[p])
  have n1 (g : Γ p) : ‖(PadicHodge.epsL g : Qp p)‖ = 1 := by rw [e, nm, PadicInt.norm_units]
  have l (g : Γ p) : algebraMap _ (Qp p) (logEps g) = padicLogarithm (PadicHodge.epsL g : Qp p) := PadicPeriodWeights.logEps_eq g
  have ch : P.IsChar ⊤ (PadicHodge.epsL (p := p)) := PadicPeriodWeights.isChar_eps
  have le (g : Γ p) : ‖logEps g‖ ≤ 1 := by
    have : ‖(PadicHodge.epsL g : Qp p) ^ (p ^ 2).totient - 1‖ < ‖(p : Qp p)‖ := by
      rw [e]; generalize cyclotomicCharacter (Qp p) p g.toRingEquiv = u
      obtain ⟨a, k⟩ : (p : ℤ_[p]) ^ 2 ∣ u ^ (p ^ 2).totient - 1 := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_pow, map_one]
        exact congrArg Units.val (ZMod.pow_totient (u.map (PadicInt.toZModPow (p := p) 2).toMonoidHom))
      rw [← map_pow, ← (algebraMap ℤ_[p] (Qp p)).map_one, ← map_sub, k, map_mul, norm_mul, nm a, map_pow, map_natCast, norm_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) a.norm_le_one).trans_lt (pow_lt_self_of_lt_one₀ Log.norm_p_pos Log.norm_p_lt one_lt_two)
    rw [← norm_padicLogarithm this, plog_pow (n1 g), ← l, Nat.totient_prime_pow_succ hp, pow_one, Nat.cast_mul, norm_mul, norm_mul,
      ← map_natCast (algebraMap ℚ_[p] (Qp p)) (p - 1), norm_algebraMap', norm_algebraMap', Padic.norm_natCast_p_sub_one, mul_one] at this
    exact ((mul_lt_iff_lt_one_right Log.norm_p_pos).1 this).le
  refine ⟨fun g => ⟨logEps g, le g⟩, fun _ => rfl, .subtype_mk ?_ le, fun g h => Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective
    (?_ : algebraMap _ _ (logEps _) = algebraMap _ _ (logEps g + logEps h)))⟩
  · simp only [← (algebraMap_isometry ℚ_[p] (Qp p)).comp_continuous_iff, Function.comp_def, l]
    exact continuous_iff_continuousAt.2 fun g => (continuousAt_padicLogarithm (n1 g)).tendsto.comp (ch.2.continuousAt univ_mem)
  · rw [map_add, l, l, l, ch.1 g trivial h trivial]; exact padicLogarithm_mul₂ (n1 g) (n1 h)

theorem ζ_lt (z : Roots p) : ∀ n, ‖z.ζ n - 1‖ < 1
  | 0 => by simp [show z.ζ 0 = 1 by simpa using D.BoundaryPointRing.isPrimitiveRoot_ζ z 0]
  | n + 1 => Log.near_of_pow (k := n + 1) (by simp [(D.BoundaryPointRing.isPrimitiveRoot_ζ z _).pow_eq_one])

theorem ζ_lim (z : Roots p) : Tendsto (fun n => ‖z.ζ n - 1‖) atTop (𝓝 1) := by
  have hp : p.Prime := Fact.out
  have big := (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).atTop_mul_const' (Nat.sub_pos_of_lt hp.one_lt)
  have := (tendsto_const_nhds (x := (p : ℝ)⁻¹)).rpow (tendsto_inv_atTop_nhds_zero_nat.comp big) (.inl (by simp [hp.ne_zero]))
  rw [Real.rpow_zero] at this
  exact (tendsto_add_atTop_iff_nat 1).1 (this.congr' ((big.eventually_ne_atTop 0).mono fun n k => by
    beta_reduce; rw [← D.BoundaryPointRing.norm_ζ_pow z n]; exact Real.pow_rpow_inv_natCast (norm_nonneg _) k))

theorem mem_max {F : Λ⟦X⟧} : F ∈ maximalIdeal Λ⟦X⟧ ↔ constantCoeff F ∈ maximalIdeal Λ := isUnit_iff_constantCoeff.not

theorem map_mem {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) {I : Ideal A} {J : Ideal R} (le : ∀ a ∈ I, φ a ∈ J) {k : ℕ} {a b} (m : a - b ∈ I ^ k) :
    φ a - φ b ∈ J ^ k := map_sub φ a b ▸ J.le_comap_pow φ k (Ideal.pow_right_mono le k m)

theorem bin_pow (n : ℕ) (a : ℤ_[p]) : PowerSeries.binomialSeries Λ (n * a) = PowerSeries.binomialSeries Λ a ^ n := by
  induction n <;> simp [add_mul, pow_succ, *]

theorem bin_congr (m : (p : Λ) ∈ maximalIdeal Λ) {a b : ℤ_[p]} {k : ℕ} (h : a - b ∈ Ideal.span {(p : ℤ_[p]) ^ k}) :
    PowerSeries.binomialSeries Λ a - PowerSeries.binomialSeries Λ b ∈ maximalIdeal Λ⟦X⟧ ^ k := by
  obtain ⟨u, e⟩ := Ideal.mem_span_singleton.1 h
  rw [sub_eq_iff_eq_add.1 e, binomialSeries_add, ← sub_one_mul, ← Nat.cast_pow, bin_pow, ← one_pow (p ^ k)]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right k.le_succ (SModEq.sub_mem.1
    (SModEq.pow_pow_add_one (mem_max.2 (by rwa [map_natCast])) (SModEq.sub_mem.2 (mem_max.2 (by simp))) k)))

variable (lg τ) in
def tw (g : Γ p) : Matrix (Fin d) (Fin d) Λ⟦X⟧ := PowerSeries.binomialSeries Λ (lg g) • (τ g).map PowerSeries.C

theorem isMat (m : (p : Λ) ∈ maximalIdeal Λ) (h : IsMat (maximalIdeal Λ) H τ) (c : Continuous lg) (a : ∀ g h, lg (g * h) = lg g + lg h) :
    IsMat (maximalIdeal Λ⟦X⟧) H (tw lg τ) := by
  refine ⟨by simp [tw, h.one, show lg 1 = 0 by simpa using a 1 1], fun g x k y => ?_, fun i j k g₀ x => ?_⟩
  · simp only [tw, a, h.mul g x k y, Matrix.map_mul, binomialSeries_add, smul_mul_smul_comm]
  filter_upwards [h.cts i j k g₀ x, nhdsWithin_le_nhds (c.tendsto g₀ (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) (-k : ℤ))))] with g u v
  exact Ideal.mul_sub_mul_mem _ (bin_congr m ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 v)))
    (map_mem PowerSeries.C (fun a m => mem_max.2 (by rwa [constantCoeff_C])) u)

theorem det_ne (m : (p : Λ) ∈ maximalIdeal Λ) {g} (n : lg g ≠ 0) (e : ℤ_[p]ˣ) :
    PowerSeries.map (residue Λ) (tw lg τ g - algebraMap ℤ_[p] Λ⟦X⟧ e • 1).det ≠ 0 := fun z => by
  have : CharP (ResidueField Λ)⟦X⟧ p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (PowerSeries.C.comp (residue Λ)), RingHom.comp_apply, (residue_eq_zero_iff _).2 m, map_zero])
  have ne (e : ℤ_[p]ˣ) := ((e.isUnit.map (algebraMap ℤ_[p] Λ)).map (residue Λ)).ne_zero
  have alg : IsAlgebraic (ResidueField Λ) (PowerSeries.map (residue Λ) (PowerSeries.binomialSeries Λ (lg g))) := by
    refine ⟨Matrix.det ((τ g).map (fun a => Polynomial.X * .C (residue Λ a)) - .diagonal fun _ => .C (residue Λ (algebraMap ℤ_[p] Λ e))),
      ne_zero_of_map (f := Polynomial.evalRingHom 0) ?_, .trans ?_ z⟩
    · rw [RingHom.map_det]
      refine ne_of_eq_of_ne (congrArg Matrix.det (?_ : _ = Matrix.diagonal fun _ => -residue Λ (algebraMap ℤ_[p] Λ e))) (by simp [ne e])
      ext i j; by_cases q : i = j <;> simp [q]
    · rw [RingHom.map_det, AlgHom.map_det]
      refine congrArg _ (Matrix.ext fun i j => ?_)
      by_cases q : i = j <;> simp [q, tw, PowerSeries.algebraMap_apply, -Polynomial.X_mul_C]
  refine absurd (isUnit_iff_constantCoeff.1 ((alg.isIntegral.sub isIntegral_one).isUnit ?_)) (by simp [← coeff_zero_eq_constantCoeff_apply, -coeff_zero_eq_constantCoeff])
  rw [PadicInt.unitCoeff_spec n, mul_comm, ← Nat.cast_pow, bin_pow, map_pow, ← one_pow (p ^ (lg g).valuation), ← sub_pow_char_pow]
  exact pow_ne_zero _ fun k => ne (PadicInt.unitCoeff n) (by simpa [Algebra.smul_def] using congrArg (coeff 1) k)

variable (Λ) in
def inc : Λ⟦X⟧ →+* Ser Λ := PowerSeries.map (algebraMap Λ _)

theorem red_inc (F) : red Λ (inc Λ F) = PowerSeries.map (residue Λ) F := by ext; simp [red, inc]

variable (p Λ) in
theorem exists_annulus (b : ℕ) : ∃ (R : Type) (_ : CommRing R) (π : Ser Λ →+* R), Function.Surjective π ∧ IsAdicComplete (Ideal.span {π PowerSeries.X}) R ∧
    (∀ a, π PowerSeries.X * a = 0 → a = 0) ∧ (∀ a ∈ maximalIdeal Λ, π PowerSeries.X ^ b ∣ π (inc Λ (.C a))) ∧ ∀ (x : Λ →+* Qp p) t, Dom t b x →
      ∃ w : R →+* Qp p, IsPt (.span {π PowerSeries.X}) w ∧ w (π PowerSeries.X) = t ∧ (∀ a, w (π (inc Λ (.C a))) = x a) ∧ ∀ F, w (π F) = value b x t F := by
  choose v e pt vX vC using fun i : {i : (Λ →+* Qp p) × Qp p // Dom i.2 b i.1} => i.2.exists_hom
  obtain ⟨R, _, π, s, c, reg, k⟩ := exists_ring v (fun i => (pt i).le) fun i => by rw [vX]; exact ⟨i.2.ne, i.2.lt⟩
  have vi (i a) : v i (inc Λ (.C a)) = i.1.1 a := by simp [inc, vC]
  refine ⟨R, _, π, s, c, reg, fun a m => ⟨π (.C ⟨.monomial 1 a, reesAlgebra.monomial_mem.2 (by rwa [pow_one])⟩), ?_⟩, fun x t h => ?_⟩
  · rw [← π.map_pow, ← π.map_mul, ← sub_eq_zero, ← π.map_sub, k]
    intro i
    rw [RingHom.map_sub, RingHom.map_mul, RingHom.map_pow, vi, vX, vC]
    simp [mul_left_comm _ (i.1.1 a), i.2.ne]
  obtain ⟨w, hw⟩ : ∃ w : R →+* Qp p, ∀ F, w (π F) = v ⟨(x, t), h⟩ F := ⟨_, π.liftOfSurjective_comp_apply s ⟨v ⟨(x, t), h⟩, fun F m => (k F).1 m _⟩⟩
  have le : ∀ a, ‖w a‖ ≤ 1 := s.forall.2 fun F => hw F ▸ (pt _).le F
  refine ⟨w, ⟨by simpa only [s.forall, hw] using (pt ⟨(x, t), h⟩).fin, le, fun a m => ?_⟩, by rw [hw, vX], fun a => by rw [hw, vi], fun F => by rw [hw, e]⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 m
  rw [map_mul, hw, vX, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h.lt (le a)

theorem exists_parts [IsNoetherianRing Λ] (h7 : 7 ≤ p) [NeZero f] (hH : IsExt f H) (hl : ∀ g, lg g = logEps g) (z : Roots p) {ω₀ : Qp p}
    (hω : IsPrimitiveRoot ω₀ (p ^ f - 1)) (ω : Λ) (mem : (p : Λ) ∈ maximalIdeal Λ) (h : IsMat (maximalIdeal Λ) H τ) {J : Type} [Fintype J]
    {c : J → Γ p → Fin d → Λ⟦X⟧} (hc : ∀ j, IsCoc (maximalIdeal _) H (tw lg τ) (c j)) :
    ∃ (b m : ℕ) (y : ZMod f → J → Γ p → Fin d → Ser Λ), ∀ x, IsPt (maximalIdeal Λ) x → x ω = ω₀ → ∀ᶠ n in atTop, ∃ v : Ser Λ →+* Qp p,
      value b x (z.ζ n - 1) = v ∧ IsPt (maximalIdeal _) (v.comp (inc Λ)) ∧ (ofMatrix fun g => (tw lg τ g).map (v.comp (inc Λ))) = far z τ x n ∧
        Parts H (far z τ x n) n (v PowerSeries.X ^ m) (fun j g => v.comp (inc Λ) ∘ c j g) fun ν j g => v ∘ y ν j g := by
  have U := eventually_all.2 fun i => eventually_all.2 fun j => h.cts i j 1 1 H.one_mem
  rw [hH.1.nhdsWithin_eq H.one_mem, pow_one] at U
  obtain ⟨b, sp⟩ := exists_split h7 hH U hl z hω J d
  obtain ⟨R, _, π, s, _, reg, dvd, pt⟩ := exists_annulus p Λ (b + 1)
  let φ := π.comp (inc Λ)
  let ψ := φ.comp PowerSeries.C
  let _ := (ψ.comp (algebraMap ℤ_[p] Λ)).toAlgebra
  have φX : φ .X = π PowerSeries.X := congrArg π (map_X _)
  have db (a) (m : a ∈ maximalIdeal Λ) : π PowerSeries.X ^ b ∣ ψ a := (pow_dvd_pow _ b.le_succ).trans (dvd a m)
  have d1 (a) (m : a ∈ maximalIdeal Λ) : ψ a ∈ Ideal.span {π PowerSeries.X} := Ideal.mem_span_singleton.2 ((dvd_pow_self _ b.succ_ne_zero).trans (dvd a m))
  have loc (F) (m : F ∈ maximalIdeal Λ⟦X⟧) : φ F ∈ Ideal.span {π PowerSeries.X} := by
    rw [eq_X_mul_shift_add_const F, map_add, map_mul, φX]; exact add_mem (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)) (d1 _ (mem_max.1 m))
  have mat : IsMat (.span {π PowerSeries.X}) H fun g => ψ.mapMatrix (τ g) :=
    ⟨by rw [h.one, map_one], fun g x k y => by rw [h.mul g x k y, map_mul], fun i j k g m => (h.cts i j k g m).mono fun _ => map_mem ψ d1⟩
  obtain ⟨m, y, sp⟩ := sp R (π PowerSeries.X) (ψ ω) reg (map_natCast ψ p ▸ db _ mem) _ (fun g => φ (PowerSeries.binomialSeries Λ (lg g))) mat
    (fun g m i j => by rw [← mat.one, ← map_sub]; exact db _ (m i j))
    (fun g k => by simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton, φX] using map_mem φ loc (bin_congr mem ((lg g).appr_spec k)))
    (fun j g i => φ (c j g i)) fun j => ⟨fun g x k y => by ext; simp [(hc j).mul g x k y, tw, Matrix.mulVec, dotProduct, ψ],
      fun i k g m => ((hc j).cts i k g m).mono fun _ => map_mem φ loc⟩
  obtain ⟨y, rfl⟩ := s.comp_left.comp_left.comp_left.comp_left y
  refine ⟨b + 1, m, y, fun x hx e => ?_⟩
  obtain ⟨q, -, -, -, dom⟩ := hx.dom (b + 1) (ζ_lt z) (ζ_lim z)
  filter_upwards [dom, eventually_gt_atTop 0] with n dom n0
  obtain ⟨w, pt, wX, wC, val⟩ := pt x _ dom.1
  obtain rfl : w.comp ψ = x := RingHom.ext wC
  obtain ⟨θ, parts⟩ := sp n n0 w pt wX e
  exact ⟨w.comp π, (funext val).symm, ⟨pt.fin.imp fun E k => ⟨k.1, fun a => k.2 (φ a)⟩, fun a => pt.le (φ a), fun a m => pt.lt _ (loc a m)⟩,
    congrArg _ (funext fun g => Matrix.ext fun i j => ((w.comp φ).map_mul _ _).trans (congrArg (· * _) (θ g))), parts⟩

end CyclotomicTwist
end ArtinSoluble.X.CohomologyInFamilies
