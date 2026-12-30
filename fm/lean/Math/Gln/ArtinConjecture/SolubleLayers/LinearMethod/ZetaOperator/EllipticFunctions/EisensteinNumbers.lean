import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Conjugates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.SeriesRepresentation
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
noncomputable section
open Filter Topology NumberField IsDedekindDomain MeasureTheory
open scoped ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions.Deuring₂
open C.Rec Loc
open Z.K (Af)
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) (s : Bool) {φ : k → ℤ}

theorem eisensteinKronecker_zero_eq_tsum (σ : k →+* ℂ) {ϕ : k → ℂ} {r : ℕ} (h : Summable fun l => ϕ l / σ l ^ (r + 1)) : ek σ ϕ r 0 = r.factorial * ∑' l, ϕ l / σ l ^ (r + 1) := by
  have : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  let F (c z : ℂ) (t : ℝ) := c * (t * conj z) ^ r * conj z ^ (0 + 1) * Complex.exp (-(t * (z * conj z)))
  have K (c z) : IntegrableOn (F c z) (.Ioi 0) ∧ ∫ t in .Ioi 0, F c z t = r.factorial * (c / z ^ (r + 1)) ∧
      ∫ t in .Ioi 0, ‖F c z t‖ = r.factorial * ‖c / z ^ (r + 1)‖ := by
    obtain rfl | z0 := eq_or_ne z 0
    · simp [F]
    have N := Complex.normSq_pos.2 z0
    obtain ⟨g, g0, i, e⟩ : ∃ g : ℝ → ℝ, (∀ t > 0, 0 ≤ g t) ∧ ∫ t in .Ioi 0, g t = r.factorial ∧ F c z = fun t => g t • (c / z ^ (r + 1)) := by
      refine ⟨fun t => z.normSq ^ (r + 1) * (t ^ r * Real.exp (-(z.normSq * t))), fun t _ => by positivity, ?_, funext fun t => ?_⟩
      · have := Real.integral_rpow_mul_exp_neg_mul_Ioi (Nat.cast_add_one_pos r) N
        rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one] at this
        simp only [Real.rpow_natCast] at this
        rw [integral_const_mul, this]; simp [z0]
      · simp [F, ← Complex.mul_conj, mul_pow]; field_simp; ring
    rw [e]
    refine ⟨(Integrable.of_integral_ne_zero (i.trans_ne (by positivity))).smul_const _, by rw [integral_smul_const, i]; simp, ?_⟩
    rw [← i, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun t h => norm_smul_of_nonneg (g0 t h) _
  refine (integral_tsum_of_summable_integral_norm (fun l => (K (ϕ l) (σ l)).1) ?_).symm.trans ?_ <;> simp only [K, tsum_mul_left]
  exact h.norm.mul_left _

theorem exists_lat {c : k} (c0 : c ≠ 0) : ∃ L : AddSubgroup k, IsLattice L ∧ ∀ x, ‖Q.e x‖ ≤ ‖Q.e c‖ ↔ ∃ n : ℕ, ¬ p ∣ n ∧ n • x ∈ L := by
  have : IsLattice (integralClosure ℤ k).toSubmodule.toAddSubgroup :=
    ⟨(Submodule.fg_iff_addSubgroup_fg _).1 (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite ℤ (𝓞 k)))), fun x => by
      obtain ⟨n, a, n0, e⟩ := CMCurveConjugates.exists_den x
      refine ⟨n.natAbs, by simpa, ?_⟩
      rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, zsmul_eq_mul x, ← e]; exact zsmul_mem a.2 _⟩
  refine ⟨_, Tm.lat_comap this (LinearEquiv.smulOfNeZero k k _ (inv_ne_zero c0)).toAddEquiv, fun x => ?_⟩
  change _ ↔ ∃ n : ℕ, _ ∧ IsIntegral ℤ (c⁻¹ * n • x)
  rw [← div_le_one (norm_pos_iff.2 ((map_ne_zero _).2 c0)), ← norm_div, ← map_div₀, norm_e_le_iff]
  simp only [nsmul_eq_mul, div_eq_inv_mul, mul_left_comm]

def cut (φ : k → ℤ) (n : ℕ) (a : Q2 p) (l : k) : ℤ := φ l * ball n a (Q.e l)
theorem cast_cut (n a l) : (cut Q φ n a l : ℂ) = φ l * ball n a (Q.e l) := by unfold cut ball; split_ifs <;> simp

theorem norm_e_pow (n : ℕ) : ‖Q.e (p ^ n)‖ = (p : ℝ)⁻¹ ^ n := by rw [map_pow, map_natCast, norm_pow, LF.norm_p p (Q2 p)]

theorem tame_cut (h : IsDiv p φ) (n a) : IsTame 1 (cut Q φ n a) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖a‖ + (p : ℝ)⁻¹ ^ n) (Nat.one_lt_cast.2 hp.1.one_lt)
  obtain ⟨L, l, e⟩ := exists_lat Q (inv_ne_zero (NeZero.ne ((p : k) ^ N)))
  obtain ⟨L', l', e'⟩ := exists_lat Q (NeZero.ne ((p : k) ^ n))
  rw [map_inv₀, norm_inv, norm_e_pow, inv_pow, inv_inv] at e
  rw [norm_e_pow] at e'
  have t : IsTame 1 fun l => (cut Q φ n a l : ℂ) := by
    simp only [cast_cut]
    refine ((IsThetaAdmissible.map h (Int.castAddHom ℂ)).mul (Ψ := fun l => ball n a (Q.e l)) l l' (fun x h => (e x).1 ?_) fun y m d h x => if_congr ?_ rfl rfl).tame
    · linarith [(ite_ne_right_iff.1 h).1, norm_sub_norm_le (Q.e x) a]
    have h := (e' y).2 ⟨m, d, h⟩
    have U {x y : Q2 p} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max x.1 y.1).trans (max_le a b)
    rw [map_add, add_sub_right_comm]
    exact ⟨fun k => by simpa only [add_neg_cancel_right] using U k ((norm_neg _).trans_le h), (U · h)⟩
  exact ⟨by simpa only [Int.cast_ne_zero] using t.supp, by simpa only [Function.Periodic, Int.cast_inj] using t.per⟩

def sm (φ : k → ℤ) (n : ℕ) (a : Q2 p) (r : ℕ) : ℂ_[p] := Q.ι (∑' l, (cut Q φ n a l : ℂ) / Q.emb s l ^ r)

theorem val_eq (h : IsDiv p φ) (Ω n a) {r : ℕ} (hr : 2 ≤ r) : Q.val1 s Ω φ (ball n a) r 0 = Ω⁻¹ ^ (r + 1) * (r.factorial * sm Q s φ n a (r + 1)) := by
  obtain ⟨_, _, -, H⟩ := exists_conj Q.rank (σ := Q.emb s) (by cases s; exacts [mt ComplexEmbedding.isReal_conjugate_iff.1 Q.imag, Q.imag]) 1
  simp only [Quad.val1, ← cast_cut]
  rw [eisensteinKronecker_zero_eq_tsum _ (H _ (tame_cut Q h n a) (by simp [cut, h.origin]) _ (by omega)).1, map_mul, map_natCast, Quad.per, pow_zero, one_div, inv_pow, sm]

theorem ball_scale {A : Type} [Zero A] [One A] (n m : ℕ) (x) : (ball (n + m) 0 (Q.e (p ^ n) * x) : A) = ball m 0 x := if_congr (by
  rw [sub_zero, sub_zero, norm_mul, norm_e_pow, pow_add, mul_le_mul_iff_right₀ (by have := hp.1.pos; positivity)]) rfl rfl

theorem ball_unit {A : Type} [Zero A] [One A] {u : Q2 p} (h : ‖u‖ = 1) (n a x) : (ball n (u * a) (u * x) : A) = ball n a x := by
  rw [ball, ← mul_sub, norm_mul, h, one_mul, ball]

theorem eisensteinSum_scale (n m r : ℕ) : sm Q s φ (n + m) 0 r = ((p : ℂ_[p]) ^ n)⁻¹ ^ r * sm Q s (fun l => φ (p ^ n * l)) m 0 r := by
  rw [sm, sm, ← (Equiv.mulLeft₀ _ (NeZero.ne ((p : k) ^ n))).tsum_eq]
  simp only [cut, Equiv.mulLeft₀_apply, RingHom.map_mul, ball_scale, mul_pow, div_mul_eq_div_div_swap, tsum_div_const]
  rw [map_div₀, div_eq_inv_mul]; simp only [RingHom.map_pow, map_natCast, inv_pow]

theorem dil_self (t : IsTame p φ) {d : Af k} (h : Tendsto (fun n : ℕ => algebraMap k (Af k) (p ^ n) * (d - 1)) atTop (𝓝 0)) : dil d φ = φ := by
  refine funext fun x => Tm.dil_eq ?_
  obtain ⟨L, l, per⟩ := t.per
  have c := Tm.self_of_eventually_algebraMap (Tm.cauchy (algebraMap k _ 0) l.full x)
  suffices ∀ (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (i : k →+* A) (d : A), Tendsto (fun n : ℕ => i (p ^ n) * (d - 1)) atTop (𝓝 0) →
    (∀ᶠ y in (𝓝 (i 0)).comap i, (0 : k) • x - y • x ∈ L) → ∀ᶠ y in (𝓝 d).comap i, φ (y • x) = φ x from this _ _ d h c
  intro A _ _ _ i d h c
  rw [map_zero, eventually_comap] at c
  obtain ⟨n, e⟩ := (h.eventually c.eventually_nhds).exists
  refine ((((tendsto_id (x := 𝓝 d)).sub_const 1).const_mul _).eventually e).comap i |>.mono fun y h => Tm.per_eq (per _ ⟨n, ?_⟩)
  simpa [mul_assoc, sub_mul] using h (p ^ n * (y - 1)) (by simp)

open Z.K in
theorem exists_local {w : Pl k} (hw : (p : 𝓞 k) ∈ w.asIdeal) {z z' : Af k} (h : Ad.ev w z * Ad.ev w z' = 1) :
    ∃ d : (Af k)ˣ, Ad.ev w d = Ad.ev w z ∧ ∀ φ : k → ℤ, IsTame p φ → dil d.val φ = φ := by
  classical
  have ex (z : Af k) : ∃ d, ∀ v, Ad.ev v d = if v = w then Ad.ev v z else 1 := ⟨idem {w} * (z - 1) + 1, fun v => by
    rw [RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, Ad.ev_idem]
    by_cases e : v = w
    · rw [if_pos e, if_pos (Set.mem_singleton_iff.2 e)]; ring
    · rw [if_neg e, if_neg (mt Set.mem_singleton_iff.1 e)]; ring⟩
  choose d e using ex
  refine ⟨.mkOfMulEqOne (d z) (d z') (Ad.ev_ext fun v => ?_), (e z w).trans (if_pos rfl), fun φ t => dil_self t (d := d z) ?_⟩
  · rw [RingHom.map_mul, e, e, RingHom.map_one]
    split_ifs with k; exacts [k ▸ h, mul_one 1]
  refine Tendsto.apply_nhds (f := fun (n : ℕ) (_ : Unit) => algebraMap k (Af k) (p ^ n) * (d z - 1)) (x := 0)
    ((Ad.hasBasis_box _).tendsto_right_iff.2 fun m m0 => ?_) ()
  filter_upwards [((Ad.tendsto_pow hw).mul_const (Ad.ev w z - 1)).eventually_mem
    ((Ad.isClopen_v w (Nat.cast_ne_zero.2 m0)).2.mem_nhds (by simp))] with n l
  refine Ad.mem_box.2 fun _ v _ => ?_
  rw [Pi.zero_apply, sub_zero, Ad.val_eq, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, e]
  split_ifs with k
  · subst k; exact l
  · rw [sub_self, mul_zero]; simp

theorem exists_comp : ∃ G : Af k →* Q2 p, (∀ x, G (algebraMap k _ x) = Q.e x) ∧ (∀ b, Tendsto Q.e (Tm.fl b) (𝓝 (G b))) ∧
    ∀ u, ‖u‖ = 1 → ∃ d : (Af k)ˣ, G d = u ∧ ∀ φ : k → ℤ, IsTame p φ → dil d.val φ = φ := by
  obtain ⟨w, hw, -⟩ := Z.K.Ad.existsUnique_induces Q.ι Q.σ
  obtain ⟨e, c, v, -⟩ := Z.K.Ad.padicEmb_spec hw
  have i : IsClosedEmbedding (unramifiedQuadraticInclusion (p := p)) := (unramifiedQuadraticInclusion (p := p)).toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (unramifiedQuadraticInclusion (p := p)).toRingHom.injective)
  have E (x) : unramifiedQuadraticInclusion (Q.e x) = Q.ι (Q.σ x) := congrArg (algebraMap _ ℂ_[p]) (Q.coe_e x)
  have c := c.comp (Z.K.Ad.continuous_ev w)
  obtain ⟨G, g⟩ : ∃ G : Af k →* Q2 p, ∀ b, unramifiedQuadraticInclusion (G b) = e (Z.K.Ad.ev w b) := by
    have ex (b) : ∃ u, unramifiedQuadraticInclusion u = e (Z.K.Ad.ev w b) :=
      Z.K.Ad.denseRange_algebraMap.induction_on b (i.isClosed_range.preimage c) fun x => ⟨_, (E x).trans (v x).symm⟩
    choose G g using ex
    exact ⟨⟨⟨G, i.injective (by rw [g, RingHom.map_one, e.map_one, map_one])⟩,
      fun a b => i.injective (by change unramifiedQuadraticInclusion (G _) = unramifiedQuadraticInclusion (G a * G b); rw [g, RingHom.map_mul, e.map_mul, map_mul, g, g])⟩, g⟩
  have gx (x) : G (algebraMap k _ x) = Q.e x := i.injective (((g _).trans (v x)).trans (E x).symm)
  have c : Continuous G := i.continuous_iff.2 (c.congr fun b => (g b).symm)
  refine ⟨G, gx, fun b => ((c.tendsto b).comp tendsto_comap).congr gx, fun u u1 => ?_⟩
  have : IsUltrametricDist (Q2 p) := ⟨fun a b c => dist_triangle_max a.1 b.1 c.1⟩
  have S := Z.K.Ad.of_dense Q.dense (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero) (Z.K.Ad.isCompact_integral_finiteAdeles.image c).isClosed fun x h =>
    ⟨Z.K.idem {w} * algebraMap k _ x, fun v => by
      rw [Valuation.map_mul, Z.K.Ad.val_alg, Z.K.Ad.val_eq, Z.K.Ad.ev_idem]
      split_ifs with k
      · rwa [Valuation.map_one, one_mul, show v = w from k, ← Z.K.Ad.norm_le_one hw, ← E, norm_emb, ← mem_closedBall_zero_iff]
      · simp, i.injective (by rw [g, RingHom.map_mul, Z.K.Ad.ev_idem, if_pos (Set.mem_singleton w), one_mul, ← g, gx])⟩
  obtain ⟨z, -, a⟩ := S (mem_closedBall_zero_iff.2 u1.le)
  obtain ⟨z', -, b⟩ := @S u⁻¹ (by rw [mem_closedBall_zero_iff, norm_inv, u1, inv_one])
  obtain ⟨d, h, k⟩ := exists_local ((Z.K.Ad.exists_induces _ _).1 ⟨_, hw⟩) (z := z) (z' := z') (e.injective (by
    rw [e.map_mul, e.map_one, ← g, ← g, a, b, ← map_mul, mul_inv_cancel₀ (norm_ne_zero_iff.1 (u1.trans_ne one_ne_zero)), map_one]))
  exact ⟨d, i.injective (by rw [g, h, ← g, a]), k⟩

theorem eisensteinSum_conj (τ : ℂ ≃+* ℂ) (hτ : ∀ x, τ (Q.σ x) = Q.emb false x) {ς : ℂ_[p] → ℂ_[p]} (hς : ∀ z, ς (Q.ι z) = Q.ι (τ z)) :
    ∃ (b : (Af k)ˣ) (u : Q2 p) (c : ℂ_[p]), ‖u‖ = 1 ∧ Tendsto Q.e (Tm.fl b.val) (𝓝 u) ∧ c ≠ 0 ∧ ∀ φ : k → ℤ, IsDiv p φ → ∀ a, ∀ r ≥ 3,
      ς (sm Q true φ 0 (u * a) r) = c ^ r * sm Q false (dil b.val φ) 0 a r := by
  obtain ⟨b, c, c0, H⟩ := exists_conj Q.rank Q.imag τ
  obtain ⟨G, gx, lim, -⟩ := exists_comp Q
  obtain ⟨t, t0, u1⟩ : ∃ t ≠ 0, ‖Q.e t * G b‖ = 1 := by
    obtain ⟨n, e⟩ := Q2.exists_norm (b.isUnit.map G).ne_zero
    exact ⟨p ^ n, zpow_ne_zero _ (NeZero.ne _), by
      rw [norm_mul, e, map_zpow₀, map_natCast, norm_zpow, LF.norm_p p (Q2 p), ← mul_zpow, inv_mul_cancel₀ (NeZero.ne _), one_zpow]⟩
  obtain ⟨T, hT⟩ := t0.isUnit.map (algebraMap k (Af k))
  rw [← gx, ← hT, ← G.map_mul, ← Units.val_mul] at u1
  refine ⟨T * b, _, Q.ι (c / Q.emb false t), u1, lim _, (map_ne_zero _).2 (div_ne_zero c0 ((map_ne_zero _).2 t0)), fun φ h a r hr => ?_⟩
  have lim := lim (T * b).val
  generalize G (T * b).val = u at u1 lim
  have tm := tame_cut Q h 0 (u * a)
  have d (l) : dil b.val (cut Q φ 0 (u * a)) (t * l) = cut Q (dil (T * b).val φ) 0 a l := by
    refine (Tm.self_of_eventually_algebraMap ((Tm.tame_dil tm b).eventually_dil (algebraMap k _ t) l)).trans ?_
    rw [← hT, ← tm.dil_mul]
    refine Tm.dil_eq ?_
    have : IsUltrametricDist (Q2 p) := ⟨fun a b c => dist_triangle_max a.1 b.1 c.1⟩
    filter_upwards [h.tame.eventually_dil (T * b).val l, (lim.mul_const (Q.e l)).eventually_mem (Metric.closedBall_mem_nhds _ one_pos)] with y e m
    rw [cut, cut, e, smul_eq_mul, map_mul, ← ball_unit u1 0 a]
    refine congrArg _ (if_congr ?_ rfl rfl)
    rw [pow_zero, ← mem_closedBall_iff_norm', ← mem_closedBall_iff_norm', IsUltrametricDist.closedBall_eq_of_mem m]
  rw [sm, sm, hς, show Q.emb true = Q.σ from rfl, (H _ tm (by simp [cut, h.origin]) r hr).2, ← map_pow Q.ι, ← map_mul Q.ι, ← (Equiv.mulLeft₀ t t0).tsum_eq]
  congr 1
  simp only [hτ]
  simp only [Equiv.mulLeft₀_apply, d, RingHom.map_mul, mul_pow, div_mul_eq_div_div_swap, tsum_div_const]; ring

end ArtinSoluble.L.Op.EllipticFunctions.Deuring₂
