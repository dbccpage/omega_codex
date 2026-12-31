import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TorsionPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.HondaFormalModule.CartierDuality
noncomputable section
open Filter Topology PowerSeries
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] (𝔈 : Curve p) (s : Bool) {f g : ℂ_[p]⟦X⟧} {C : ℝ}

namespace Cv
open P.Honda (IntegralType)

theorem tendsto_lev (x : 𝔈.X) : Tendsto (fun k : Q2 p => lev 𝔈 s (k • x)) (𝓝 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using (tendsto_norm_zero (E := Q2 p)).mul_const ‖𝔈.q s x‖)
  filter_upwards [(((Std.continuous_qsmul (𝔈.toPt x)).norm.tendsto 0).pow (p ^ rot s)).eventually_le_const (u := ‖(p : ℂ_[p])‖)
    (by rw [zero_smul, norm_zero, zero_pow (NeZero.ne _)]; exact (mixed p).pos)] with k h
  have := norm_lg_sub_lg (x := lev 𝔈 s (k • x)) (y := 0) (by simp)
    (by rwa [sub_zero, ← (cg 𝔈 s _).le_iff le_rfl, P.Phase.frobeniusIterate_natCast, norm_pow, 𝔈.toPt.map_smul])
  rw [P.Honda.hondaLog_zero, sub_zero, sub_zero, hondaLog_levelPoint, 𝔈.q_smul, norm_mul, LF.norm_emb] at this
  exact this.ge

theorem exists_mul : ∃ g, SeriesBoundedBy g 1 ∧ (∀ x y, ev g (lev 𝔈 s (x + y)) = ev g (lev 𝔈 s x) * ev g (lev 𝔈 s y)) ∧
    ∀ a, ev g (tor 𝔈 s a) = psi 𝔈.toRoots a := by
  have eq : ∀ {a b}, torHom 𝔈 s a = torHom 𝔈 s b ↔ ‖a - b‖ ≤ 1 := IntegralType.Pt.ext_iff.trans (tor_eq_iff 𝔈 s)
  obtain ⟨χ, hχ⟩ : ∃ χ : _ → ℂ_[p], ∀ a, χ (torHom 𝔈 s a) = psi 𝔈.toRoots a := ⟨_, Function.FactorsThrough.extend_apply
    (f := torHom 𝔈 s) (g := psi 𝔈.toRoots) (fun a b e => by rw [← sub_add_cancel a b, psi_add, psi_eq_one (eq.1 e), one_mul]) 0⟩
  have fin : ∀ m : ℕ, (torHom 𝔈 s '' {a | ‖a‖ ≤ p ^ m}).Finite := fun m => by
    have := LF.proper p (Q2 p)
    obtain ⟨t, -, f, h⟩ := (isCompact_closedBall (0 : Q2 p) (p ^ m)).finite_cover_balls one_pos
    refine (f.image (torHom 𝔈 s)).subset (Set.image_subset_iff.2 fun a ha => ?_)
    obtain ⟨b, hb, l⟩ := Set.mem_iUnion₂.1 (h (mem_closedBall_zero_iff.2 ha))
    exact ⟨b, hb, eq.2 (mem_ball_iff_norm'.1 l).le⟩
  have mono : Monotone fun m => (fin m).toFinset := fun a b h => Set.Finite.toFinset_mono
    (Set.image_mono fun x (k : ‖x‖ ≤ _) => k.trans (pow_le_pow_right₀ Std.p1.le h))
  obtain ⟨e, int, mul, val⟩ := P.Honda.exists_char mono (χ := fun _ => χ) (fun _ _ _ => rfl) (by
    simp only [Set.Finite.mem_toFinset, Set.forall_mem_image, ← map_add, hχ]
    exact fun m a ha b hb => ⟨⟨_, EllipticFunctions.Ser.add_le (K := Q2 p) ha hb, rfl⟩, psi_add a b⟩) (fun x => by
    classical
    obtain ⟨m, hm⟩ := ((P.Honda.pow_tendsto (norm_nonneg _) x.lt (mixed p).mono).eventually_le_const (radius_pos (p := p) 0)).exists
    rw [← radius_pow 0 m, zero_add] at hm
    refine (tendsto_add_atTop_iff_nat m).1 (squeeze_zero (fun _ => by positivity) (fun n => ?_) (MultiplicativeGroup.tendsto_p (p := p)))
    obtain ⟨Z, -, mem, le⟩ := exists_prod 𝔈 s (le_of_pow_le_pow_left₀ (NeZero.ne _) (radius_pos _).le hm) n
    rw [Std.np, ← Finset.prod_image (f := (‖x.c - ·‖)) (g := IntegralType.Pt.c) fun _ _ _ _ => IntegralType.Pt.ext]
    refine le.trans' (Finset.prod_le_prod_of_subset_of_le_one₀ (fun z h => ?_) (fun _ _ => norm_nonneg _)
      (Finset.forall_mem_image.2 fun y _ _ => EllipticFunctions.Ser.sub_le x.lt.le y.lt.le))
    obtain ⟨-, a, l, rfl⟩ := mem z h
    exact Finset.mem_image.2 ⟨_, (fin _).mem_toFinset.2 ⟨a, add_comm m n ▸ l, rfl⟩, rfl⟩)
  have le := fun n : ℕ => (norm_pow (p : ℂ_[p]) _).trans_le (pow_le_of_le_one (norm_nonneg _) (mixed p).lt.le n.succ_ne_zero)
  let z : ℕ ↪ (Std.PadicComplexEvaluation p s).Pt := ⟨fun n => ⟨_, (le n).trans_lt (mixed p).lt⟩, fun a b h =>
    Nat.succ_injective (Nat.pow_right_injective hp.1.two_le (by exact_mod_cast IntegralType.Pt.mk.inj h))⟩
  obtain ⟨g, hg, eg⟩ := exists_lim (u := fun n => (P.Honda.ip ((Finset.range n).map z) e : Polynomial ℂ_[p]).toPowerSeries)
    (F := fun x => if h : ‖x‖ < 1 then e ⟨x, h⟩ else 0) (fun n k => by rw [Polynomial.coeff_coe]; exact int.coeff_le _ k) (by
      filter_upwards [near_one (mixed p).lt] with r ⟨_, pr, r1⟩ n x hx
      have : ∀ Q : Polynomial ℂ_[p], ev Q.toPowerSeries x = Q.eval x := fun Q =>
        (tsum_eq_sum (s := Q.support) (by simp +contextual)).trans (by simp [Polynomial.eval_eq_sum, Polynomial.sum])
      rw [dif_pos (hx.trans_lt r1), this, norm_sub_rev]
      refine (int.approx ((Finset.range n).map z) ⟨x, hx.trans_lt r1⟩).trans ((Finset.prod_le_prod₀ (s := (Finset.range n).map z) (f := fun y => ‖x - y.c‖)
        (g := fun _ => r) (fun _ _ => norm_nonneg _)
        (Finset.forall_mem_map.2 fun n _ => EllipticFunctions.Ser.sub_le hx ((le n).trans pr.le))).trans ?_)
      simp)
  have eg : ∀ x, ev g (lev 𝔈 s x) = e (proj 𝔈 s x) := fun x => (eg _ (lev_lt ..)).trans (dif_pos _)
  refine ⟨g, hg, fun x y => by simp only [eg, map_add, mul], fun a => ?_⟩
  obtain ⟨m, h⟩ := pow_unbounded_of_one_lt ‖a‖ (Std.p1 (p := p))
  exact (eg _).trans ((val m _ ((fin m).mem_toFinset.2 ⟨a, h.le, rfl⟩)).trans (hχ a))

theorem norm_const {Y : Type} {D : Disc p Unit Y} {F} (hF : F ∈ D.hol) {ρ ε : ℝ} (ρ1 : ρ < 1) (ε0 : 0 < ε)
    (h : ∀ x, D.rad x ≤ ρ → ε < ‖F x‖) : ∃ c, ∀ x, D.rad x ≤ ρ → ‖F x‖ = c := by
  obtain ⟨G, hG, near⟩ := Disc.mem_holIn.1 hF ρ ρ1 ε ε0
  have e : ∀ x, D.rad x ≤ ρ → ‖G x‖ = ‖F x‖ := fun x hx => EllipticFunctions.Ser.norm_eq (by rw [norm_sub_rev]; exact (near x hx).trans_lt (h x hx))
  obtain ⟨n, Q, hQ⟩ := (ArtinSoluble.C.Rec.Ser.poly_ind (P := fun G => ∀ᶠ n : ℕ in atTop, ∃ Q : Polynomial ℂ_[p], ∀ x, G x = Q.eval (D.T x () (ppow p (-n))))
    (fun r _ a => by
      obtain ⟨n, m, e⟩ := MultiplicativeGroup.exists_nsmul (a ())
      filter_upwards [eventually_ge_atTop n] with k h
      obtain ⟨k, rfl⟩ := exists_add_of_le h
      refine ⟨r • (.X ^ p ^ k) ^ m, fun x => ?_⟩
      simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, MultiplicativeGroup.ppow_add]
      rw [← AddChar.map_nsmul_eq_pow, ← e]; simp [Disc.mon])
    (fun _ _ a b => (a.and b).mono fun n ⟨⟨A, a⟩, B, b⟩ => ⟨A + B, by simp [a, b]⟩) hG).exists
  refine ⟨‖Q.leadingCoeff‖ * (Q.roots.map norm).prod, fun x hx => ?_⟩
  rw [← e x hx, hQ, (IsAlgClosed.splits Q).eval_eq_prod_roots, norm_mul, ← normHom_apply (Multiset.prod _), map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r hr => ?_
  rw [Function.comp, normHom_apply, norm_sub_rev]
  refine EllipticFunctions.Ser.norm_eq (not_le.1 fun le => ?_)
  obtain ⟨y, rfl⟩ := Tower₄.sharp_surj r
  have le := pow_le_pow_left₀ (norm_nonneg _) le (p ^ n)
  rw [sub_sub_cancel_left, norm_neg, Tower₄.T_eq, Tower₄.norm_sharp, Tower₄.norm_sharp, ← norm_pow, ← norm_pow, P.Phase.frobenius_pow_prime_pow, add_neg_cancel,
    P.Phase.frobeniusIterate_zero, ← Std.rad_unit, ← P.Phase.frobeniusIterate_natCast] at le
  obtain ⟨w, hw⟩ := Tower₄.co_surj (D := D) fun _ => le.trans_lt (D.rad_lt x)
  have l : D.rad w ≤ ρ := by rw [Std.rad_unit, hw]; exact le.trans hx
  refine (ε0.trans (h w l)).ne' ?_
  rw [← e w l, hQ, Tower₄.T_eq, hw]; simpa using Polynomial.isRoot_of_mem_roots hr

theorem char_trivial {χ : AddChar 𝔈.X ℂ_[p]} (hol : ⇑χ ∈ 𝔈.D.hol) {c} (log : ∀ x, P.padicLogarithm (χ x) = c * 𝔈.q s x)
    (triv : ∀ a : Q2 p, χ (a • 𝔈.ξ s) = 1) : c = 0 := by
  by_contra c0
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have ζ1 : ‖ζ - 1‖ < 1 := not_le.1 fun h => (one_le_pow₀ h (n := p)).not_gt (by
    simpa [hζ.pow_eq_one] using (MultiplicativeGroup.frob_near (EllipticFunctions.Ser.sub_le (hζ.isOfFinOrder hp.1.ne_zero).norm_eq_one.le norm_one.le) 1).trans_lt (mixed p).lt)
  obtain ⟨y, big⟩ : ∃ y, ‖ζ - 1‖ < ‖χ y - 1‖ := by
    by_contra! h
    obtain ⟨M, hM⟩ := MultiplicativeGroup.summable_bound (norm_nonneg _) ζ1 ((0 : ℕ) + 1)
    obtain ⟨k, hk⟩ := NormedSpace.exists_lt_norm ℚ_[p] (Q2 p) (M / ‖c * 𝔈.q s (𝔈.ξ (!s))‖)
    rw [div_lt_iff₀ (norm_pos_iff.2 (mul_ne_zero c0 (by simp [𝔈.q_ξ_eq_zero]))), ← LF.norm_emb (e2 (p := p) s) k, ← norm_mul, mul_left_comm,
      ← 𝔈.q_smul, ← log, MultiplicativeGroup.padicLog_eq_tail_mul ((h _).trans_lt ζ1), norm_mul] at hk
    exact hk.not_ge ((mul_le_of_le_one_right (norm_nonneg _) ((h _).trans ζ1.le)).trans
      (tsum_of_norm_bounded hM fun n => by grw [norm_mul, norm_pow, h, MultiplicativeGroup.norm_lc]))
  have ρ1 := max_lt (𝔈.D.rad_lt y) (𝔈.D.rad_lt 0)
  have : ∀ n : ℕ, ∃ x, 𝔈.D.rad x ≤ max (𝔈.D.rad y) (𝔈.D.rad 0) ∧ ‖χ x - ζ‖ ≤ 1 / (n + 1) := fun n => by
    by_contra! h
    obtain ⟨C, h⟩ := norm_const (F := (χ · - ζ)) (𝔈.D.hol.sub_mem hol (Disc.const_mem (Subring.mem_top ζ))) ρ1 Nat.one_div_pos_of_nat h
    refine big.ne (Eq.trans ?_ (EllipticFunctions.Ser.norm_eq (x := χ y - ζ) (by rwa [sub_sub_sub_cancel_left, norm_sub_rev])))
    rw [h y (le_max_left _ _), ← h 0 (le_max_right _ _), χ.map_zero_eq_one, norm_sub_rev]
  choose x rad near using this
  have t := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm near tendsto_one_div_add_atTop_nhds_zero_nat)
  have t1 := tendsto_iff_norm_sub_tendsto_zero.1 (t.pow p)
  rw [hζ.pow_eq_one] at t1
  obtain ⟨U, le⟩ := Ultrafilter.exists_le (atTop.map x)
  obtain ⟨a, ha⟩ := (𝔈.zeros s).near _ ρ1 U (le (Eventually.of_forall (f := atTop) rad)) fun _ => (tendsto_map' (g := x) (x := atTop) (f := 𝔈.q s) (by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_div] using t1.div_const ‖c * p‖)
    filter_upwards [t1.eventually_le_const (u := 1 / 3) (by norm_num)] with n h
    rw [← MultiplicativeGroup.norm_padicLog_eq h, ← χ.map_nsmul_eq_pow, log, map_nsmul, nsmul_eq_mul, ← mul_assoc, ← norm_div,
      mul_div_cancel_left₀ _ (mul_ne_zero c0 (mixed p).ne)]; rfl)).mono_left le
  exact hζ.ne_one hp.1.one_lt ((tendsto_nhds_unique ((tendsto_map' (f := χ) t).mono_left le) (Disc.tendsto_of_T hol ha)).trans (triv a))

end Cv

open Cv in
theorem exists_char : ∃ g, SeriesBoundedBy g 1 ∧ der 𝔈 s g = g ∧ ∀ a, ev g (tor 𝔈 s a) = psi 𝔈.toRoots a := by
  obtain ⟨g, hg, mul, val⟩ := exists_mul 𝔈 s
  have ψ0 : psi 𝔈.toRoots (0 : Q2 p) = 1 := psi_eq_one (by simp)
  have g0 : ev g 0 = 1 := by rw [← ψ0, ← val, tor, zero_smul, lev_zero]
  let e : AddChar 𝔈.X ℂ_[p] := ⟨fun x => ev g (lev 𝔈 s x), by rw [lev_zero, g0], mul⟩
  let E : AddChar 𝔈.X ℂ_[p] := ⟨(𝔈.E · ((-1 : Q2 p) • 𝔈.ξ (!s))), 𝔈.E_zero _, fun _ _ => 𝔈.E_add ..⟩
  have he : ⇑e ∈ 𝔈.D.int := MultiplicativeGroup.series_mem (R := padicComplexIntegers₄ p) (M := 1) (fun n => (hg n).trans (by simp)) hg (Disc.holIn_mono IsRingOfIntegersOfClosed.le (isHonda 𝔈 s).mem) (lev_lt 𝔈 s)
  have hE : ⇑E ∈ 𝔈.D.int := (Disc.isMor_id.prod (D := 𝔈.D) (F := 𝔈.D) (ψ := fun _ => (-1 : Q2 p) • 𝔈.ξ (!s))
    fun i a => Disc.const_mem (Subring.mem_top (𝔈.D.T _ i a))).int.comp_mem (Disc.holIn_mono IsRingOfIntegersOfClosed.le 𝔈.E_mem)
  have lt : ∀ {χ : AddChar 𝔈.X ℂ_[p]}, ⇑χ ∈ 𝔈.D.int → ∀ x, ‖χ x - 1‖ < 1 := fun h x => by
    simpa using ArtinSoluble.C.Rec.Ser.sub_lt' (ArtinSoluble.C.Rec.Ser.sub_const_lt h x) (ArtinSoluble.C.Rec.Ser.sub_const_lt h 0)
  have log : ∀ x, P.padicLogarithm (e x) = 𝔈.per s s * constantCoeff (der 𝔈 s g) * 𝔈.q s x := fun x => by
    have t := (tendsto_lev 𝔈 s x).comp (squeeze_zero_norm (f := fun n : ℕ => (n.factorial : Q2 p))
      (fun n => by rw [← LF.norm_emb (e2 (p := p) s), map_natCast]) (tendsto_zero_iff_norm_tendsto_zero.1 (MultiplicativeGroup.tendsto_factorial (p := p))))
    have d := fun {g : ℂ_[p]⟦X⟧} (h : Conv g) => h.hasDerivAt (x := 0) (by simp)
    have sl := fun {g} h => (continuousAt_dslope_same.2 (@d g h).differentiableAt).tendsto.comp t
    have := tendsto_nhds_unique ((MultiplicativeGroup.tendsto_tail (lt he x)).mul (sl (converges_hondaLog 0))) (((sl hg.conv).mul_const (𝔈.q s x)).congr fun n => by
      have a := sub_smul_dslope (ev g) 0 (lev 𝔈 s (n.factorial • x))
      have b := sub_smul_dslope (ev (HondaQuasiLog₂ p 0)) 0 (lev 𝔈 s (n.factorial • x))
      rw [(lev_spec 𝔈 s _).2, ev_hondaLog (by simp), map_nsmul] at b
      rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.2 n.factorial_ne_zero), ← e.map_nsmul_eq_pow]
      simp only [Function.comp, Nat.cast_smul_eq_nsmul, e, AddChar.coe_mk, g0, P.Honda.hondaLog_zero, sub_zero, smul_eq_mul, nsmul_eq_mul'] at a b ⊢
      rw [← a, mul_assoc, ← b]; ring)
    rwa [← MultiplicativeGroup.padicLog_eq_tail_mul (lt he x), dslope_same, dslope_same, (d hg.conv).deriv, (d (converges_hondaLog 0)).deriv, derivative_eq 𝔈 s g, ev_smul, ev_zero,
      ev_zero, map_mul, const_dLg, mul_one, mul_one] at this
  have one := sub_eq_zero.1 <| (mul_eq_zero.1 <| char_trivial 𝔈 s (χ := e * E) (Disc.mem_hol (mul_mem he hE))
    (c := 𝔈.per s s * (constantCoeff (der 𝔈 s g) - 1)) (fun x => by
      rw [AddChar.mul_apply, MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt (lt he x) (lt hE x), log]
      simp only [E, AddChar.coe_mk, 𝔈.padicLog_E_eq_sum_coord_mul_coord s, 𝔈.coord_smul_ξ]; cases s <;> simp [Curve.coord] <;> ring) fun a => by
      rw [← ψ0, ← add_neg_cancel a, psi_add]
      refine congrArg₂ (· * ·) (val a) ((𝔈.E_smul ..).symm.trans ?_)
      rw [smul_smul, neg_one_mul, ← 𝔈.E_ξ]
      cases s; exacts [(𝔈.E_smul ..).trans (𝔈.E_comm ..), rfl]).resolve_left (𝔈.per_ne_zero s s)
  have ex : ∀ {f g}, Conv f → Conv g → (∀ x, ev f (lev 𝔈 s x) = ev g (lev 𝔈 s x)) → f = g := fun a b h =>
    Cv.ext a b fun t ht => ((range_lev 𝔈 s).ge ht).elim fun x e => e ▸ h x
  refine ⟨g, hg, ex (hg.conv.der 𝔈 s) hg.conv fun y => ?_, val⟩
  obtain ⟨G, hG, h⟩ := exists_affine 𝔈 s hg.conv (a := 1) (by simp) y
  simp only [map_one, one_pow, one_mul, one_smul] at h
  obtain rfl := ex hG (hg.conv.smul (ev g (lev 𝔈 s y))) fun x => by rw [ev_smul, mul_comm, ← mul]; exact h x 0
  have sm : ∀ c : ℂ_[p], der 𝔈 s (c • g) = c • der 𝔈 s g := fun c => by rw [der, der, Derivation.map_smul, smul_mul_assoc, smul_comm]
  simpa [sm, lev_zero, ev_zero, one] using (h 0 1).symm

end ArtinSoluble.L.Op.EllipticFunctions
