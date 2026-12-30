import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Prime.FinitePoints
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Prime.TwoCrosses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.HalfBallGeometry

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Grand Filter NumberField FormsAsCovers.Graph FormsAsCovers.Infinity.Pole
open Grand.Limit (Divisors IsConvex)
open Wild.Base (surface)
open FormsAsCovers.Tests.Hecke (Good)
open Scales (capped capped_of_le)
open Wild (orders)
attribute [-simp] Grand.Chain.val_apply

variable {P Q Q' : Type} [Meets 1 P] [Divisors Q'] {n N M o m : ℕ} [HasField n] [NeZero n] [NeZero N] [NeZero M] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (G : Good n M)
  {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {r η ε : ℝ} {ψ : ℝ → ℝ} {V : Q' → ℝ} {pr : Q' → Pair n} {A : Exact.TubeFamily N pr r} (band : A.IsBand o ψ V) (bell : Near.IsBell η ψ)
include hi two band bell

theorem level_flat {ι : P → Q'} (k : IsChains ((pr · |>.det) ∘ ι)) (concavity : IsConvex (-V ∘ ι)) (pos : 0 ≤ ε) : letI W := level (pr · |>.det) V m ε ∘ ι
    IsConvex (-W) ∧ IsFlat W {p | IsFinite (pr (ι p)).det} ∧ |W| ∈ capped ((pr · |>.det) ∘ ι) := by
  have e : base n = 2 := two
  have strict := isStrict_comp band.strict (ι := ι) ((concavity.const_mul zero_le_two).congr (by simp))
  have unit := Submodule.smul_mem _ ε (k.unit (margin _ m))
  have flat := (isFlat e k strict bell.smooth bell.compact fun p on no => by
    have legs := legs_det (pr (ι p)); have both := band.legs _ (pos_of_mul_pos_right on zero_le_two)
    have ne : (pr (ι p)).chain.z ≠ 0 := fun z => no ⟨legs.1.trans z, legs.2.trans (both.1 z)⟩
    exact (isQuaternion_det hi two ((Chain.z_nonneg _).lt_of_ne' ne) ((Chain.z_nonneg _).lt_of_ne' (both.not.1 ne))).1).smul (t := 2⁻¹) (by simp)
  rw [show (2 : ℝ)⁻¹ • ((2 : ℝ) • V) ∘ ι = V ∘ ι from inv_smul_smul₀ two_ne_zero (V ∘ ι)] at flat
  refine ⟨(concavity.add (Divisors.sup_mem (Divisors.unit_mem unit) IsConvex.zero)).congr fun _ => (neg_add_eq_sub ..).trans (neg_sub ..).symm, flat.sub unit fun p z => mul_nonneg pos
    ((add_nonneg (theta_nonneg e.le (k.fixed p) z) (add_nonneg (Chain.fibreWeight_nonneg ..) (Chain.fibreWeight_nonneg ..))).trans (margin_eq z).ge), ?_⟩
  obtain ⟨⟨φ, val⟩, D, D0, below⟩ := And.intro (exists_exponent (ε • margin (base n) m)) (GraphBandOrders.exists_le_profile e.le bell.smooth.continuous bell.compact)
  refine capped_of_le (add_mem (add_mem (capped_poles strict bell.nonneg k) (capped_val e k φ)) (capped_val e k (D • thetaUnit _ 0))) fun p z => ?_
  have top := hasSum_le (fun σ => (mul_le_mul_of_nonneg_left (le_of_abs_le (below σ)) (graph_nonneg ..)).trans_eq (by rw [sub_zero, mul_left_comm]))
    ((strict.order.choose_spec.2 p).finite z) ((hasSum_thetaUnit (k.fixed p) z 0).mul_left D)
  have a := (pr (ι p)).det.fibreWeight_nonneg N; have b := (pr (ι p)).det.fibreWeight_nonneg A.d
  rw [z.1, z.2] at top
  simp only [Pi.add_apply, Pi.abs_apply, ← val, map_smul, show ∀ c : Chain (base n), c.val (D • thetaUnit _ 0) = D * c.val (thetaUnit _ 0) from (map_smul ·.G ..)]
  dsimp [level, posPart_def, negPart_def] at top ⊢; clear * - top a b; grind

set_option maxHeartbeats 1600000 in
theorem exists_primeTrail [Subsingleton (InfinitePlace (Fld n))] (large : BoundsNodes n o) {c : Q → Chain (base n)} (fixed : ∀ p, (c p).IsFixed) (ρ : Q → Q') (γ : linearGL (base n))
    (moved : ∀ p, (pr (ρ p)).det = γ.1 • c p) (quaternion : ∀ p, IsQuaternion (γ.1 • c p) ↔ IsQuaternion (c p)) {ι : P → Q} (chains : IsChains (c ∘ ι)) (gauged : IsLargeOrder o (c ∘ ι))
    {v} (m0 : m ≠ 0) (divides : ∀ e, FinitePlace.mk (cond e v G.v) (m : Fld (base n)) < 1) (pos : 0 < ε) : letI inner := primePoint m V ε (pr · |>.det) v ∘ ρ
      ∃ t : Trail G c ι (V ∘ ρ) inner, (∀ p, 0 < t.core c true p → IsFinite (c p) ∧ t.core c true p ≤ V (ρ p)) ∧ (∃ k : ℕ, inner ≤ k • (t.core c true)⁺) ∧
        ∀ K, IsTamed K c {p | 0 < t.core c true p} := by
  obtain ⟨J, _, _, w, node⟩ := exists_node two band bell large m0 divides le_rfl pos
  obtain ⟨I, _, i₀, g, on, k, k0, t, t0, fills⟩ := exists_curve hi two band bell m0 pos
  obtain ⟨⟨b, den⟩, R, ratio⟩ := And.intro (exists_exponent (t • Chain.shrink m (Chain.origin (base n)))) node.ratio
  choose fast κ κ0 zeros using fun e => legOver_spec (n := n) (cond e v G.v)
  choose x x0 multiple using fun e => exists_multiple (n := base n) m0 (divides e)
  have val φ p : (c p).val (γ.1⁻¹ • φ) = (pr (ρ p)).det.val φ := by rw [moved, Chain.smul_val]
  have one : 1 < m + 1 := by omega
  let a : Marks (base n) := @Marks.mk _ _ (fun _ => J) _ _ (γ.1⁻¹ • w · ·) _ _ (γ.1⁻¹ • legOver v) ⟨isFast_natExp one, (fast false).smul γ⟩ I _ i₀ (fun _ => (γ.1⁻¹ • g ·)) (fun _ => γ.1⁻¹ • b)
    ⟨_, Set.finite_range (γ.1⁻¹ • g ·), fun _ i => AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have le e j p : a.core c e p ≤ (pr (ρ p)).det.val (w e j) := (Finset.inf'_le (orders c <| a.φ e ·) (Finset.mem_univ j) p).trans_eq (val ..)
  have all {e p} (h : 0 < a.core c e p) j := h.trans_le (le e j p)
  have det := 𝔸.absDet_pos γ.1
  have finite p : IsFinite (pr (ρ p)).det ↔ IsFinite (c p) := by simp [IsFinite, moved, FormsAsCovers.Summit.Cover.mirror_z_smul (fixed p), det.ne']
  have inside {e p} (h : 0 < a.core c e p) : IsFinite (pr (ρ p)).det ∧ a.core c e p ≤ V (ρ p) ∧ a.core c e p ≤ (pr (ρ p)).det.zFin (cond e v G.v) :=
    (node.inside e (all h)).imp_right (.imp (fun ⟨j, l⟩ => (le e j p).trans (l.trans (sub_le_self _ (posPart_nonneg _)))) fun ⟨j, l⟩ => (le e j p).trans l)
  have legs {e p} (h : 0 < a.core c e p) := (ratio e _ (all h) (inside h).1).1
  have aux {e p} (h : 0 < a.core c e p) : (c p).val a.aux = 0 ∧ (c p).val a.aux.exponentFieldMirror = 0 := by
    have key {c : Chain (base n)} (z : c.z = 0) (l : 0 < c.zp m) : c.val a.aux = 0 := (val_natExp c).trans (mul_eq_zero_of_right _ ((zp_eq_anomaly_of_z_eq_zero z _).symm.trans
      (c.fibreWeight_eq_zero fun d => c.leg_prime.not_dvd_one ((Nat.dvd_add_right (not_imp_comm.1 c.fibreWeight_eq_zero l.ne')).1 d))))
    have z := h.trans_le (inside h).2.2; have fin := (finite p).1 (inside h).1
    have first := (mul_pos (x0 e) z).trans_le (multiple e (pr _).det_fixed).1
    have second := (mul_pos (x0 e) ((Chain.zFin_nonneg ..).lt_of_ne' (right_ne_zero_of_mul (z.trans_le (legs h)).ne'))).trans_le (multiple e (pr _).det_fixed.isFixed_fieldMirror).1
    rw [moved, Chain.fmirror_zp_eq_mirror_zp, Chain.zp, ← inv_inv γ.1, Horoball.mirror_anomaly _ (Nat.cast_ne_zero.2 m0)] at second
    exact ⟨key fin.1 (by simpa [moved] using first), (Chain.fieldMirror_val ..).symm.trans (key (by simpa using fin.2) (by rw [Chain.fmirror_zp_eq_mirror_zp]; simpa [Chain.zp, det] using second))⟩
  obtain ⟨C, cuts, C0⟩ := (node.cuts.and (eventually_gt_atTop 0)).exists
  replace cuts {e p} (i : 0 < level (pr · |>.det) V m ε (ρ p)) (j : 0 < (pr (ρ p)).det.zFin (cond e v G.v)) (d) :
      (pr (ρ p)).det.zFin (cond d v G.v) ≤ C * a.core c d p := by
    rw [← div_le_iff₀' C0, Marks.core, Finset.inf'_apply]; exact Finset.le_inf' _ _ fun o _ => ((div_le_iff₀' C0).2 (cuts e d _ i j o)).trans (val ..).ge
  have mem {e p} (i j) : 0 < a.core c e p := pos_of_mul_pos_right (lt_of_lt_of_le j (cuts (e := e) i j e)) C0.le
  have good {p} (h : 0 < a.core c false p) : letI k := max 1 (R * (𝔸.absDet γ.1)⁻¹); letI z := (pr (ρ p)).det.zFin G.v; z ≤ k * (c p).zFin G.v ∧ z ≤ k * (c p).fieldMirror.zFin G.v :=
    ⟨le_of_eq_of_le (by rw [moved]; exact FormsAsCovers.Blur.Periods.zFin_smul (fixed p) γ.2) (le_mul_of_one_le_left (Chain.zFin_nonneg ..) (le_max_left ..)),
      (legs h).trans (by rw [moved, Bool.cond_false, slow_smul G (fixed p), ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (Chain.zFin_nonneg ..))⟩
  refine ⟨⟨a, fun e p h => (aux h).imp Eq.le Eq.le, ⟨_, fun p h => ⟨(inside h).2.1, (good h).imp (inside h).2.2.trans (inside h).2.2.trans⟩⟩,
    fun _ p h => (val ..).trans_le (on _ fun i => (h i).trans_eq (val ..)), fun Y K _ ξ E more poles => ?_⟩, fun p h => ⟨(finite p).1 (inside h).1, (inside h).2.1⟩,
    ⟨⌈κ true * C⌉₊, fun p => ?_⟩, fun K => (node.isTamed (pr · |>.det_fixed) K m0 (divides true)).move γ moved fun _ => all⟩
  swap
  · refine (le_or_gt _ 0).elim (·.trans (nsmul_nonneg (posPart_nonneg (a.core c true p)) _)) fun h => ?_
    have top := (le_posPart _).trans_eq (zeros true (pr (ρ p)).det_fixed); have z := pos_of_mul_pos_right ((lt_min_iff.1 h).2.trans_le top) (κ0 _).le
    exact min_le_of_right_le (top.trans ((mul_le_mul_of_nonneg_left (cuts (lt_min_iff.1 h).1 z true) (κ0 _).le).trans ((mul_assoc ..).ge.trans
      ((mul_le_mul (Nat.le_ceil _) (le_posPart _) (mem (lt_min_iff.1 h).1 z).le (Nat.cast_nonneg _)).trans (nsmul_eq_mul ..).ge))))
  have same : (pr · |>.det) ∘ ρ ∘ ι = fun p => γ.1 • (c ∘ ι) p := funext fun _ => moved _
  have far : IsChains ((pr · |>.det) ∘ ρ ∘ ι) := same ▸ isChains_smul chains _ fun _ => (fixed _).smul γ.2
  have back : capped ((pr · |>.det) ∘ ρ ∘ ι) ≤ capped (c ∘ ι) := same ▸ capped_of_smul chains γ (quaternion <| ι ·)
  obtain ⟨concavity, flat, cap⟩ := level_flat (m := m) hi two band bell far (IsLargeOrder.convex (ι := ρ ∘ ι) (same ▸ gauged.smul _) far band.own) pos.le
  have unit φ : -orders (c ∘ ι) φ ∈ Divisors.units P := neg_mem (chains.unit φ.val)
  let z e := (-orders (c ∘ ι) (γ.1⁻¹ • legOver (cond e v G.v)))⁻
  have fibre e p : z e p = κ e * (pr (ρ (ι p))).det.zFin (cond e v G.v) := (negPart_neg _).trans ((congrArg _ (val ..)).trans (zeros e (pr _).det_fixed))
  have pole e : (-orders (c ∘ ι) (γ.1⁻¹ • legOver (cond e v G.v)))⁺ = fun p => (c (ι p)).z := funext fun _ => (fast e).smul γ (fixed _)
  have above {e p} (j : 0 < z e p) := pos_of_mul_pos_right (j.trans_eq (fibre e p)) (κ0 e).le
  have charts {e p} (i : 0 < level (pr · |>.det) V m ε (ρ (ι p))) (j : 0 < z e p) (d) : ∀ o, 0 ≤ (c (ι p)).val (a.all ξ d o) := by
    rintro (o | (_ | _) | o)
    · exact (nonneg_of_mul_nonneg_right ((Chain.zFin_nonneg ..).trans (cuts i (above j) d)) C0).trans ((le d o _).trans (val ..).ge)
    iterate 2 simp [aux (mem i (above j))]
    cases d; exacts [(more o).1 _ ((finite _).1 (inside (mem i (above j))).1), (map_zero _).ge]
  obtain ⟨Z, X, shares, ⟨zR, zX, eU⟩, first, second, chart, small⟩ := flat.exists_pair (S := surface Y ⊤) (z := z) (A := E) (t := orders (c ∘ ι) (-a.aux)) (s := a.cuts K)
    (φ := fun e => (orders (c ∘ ι) <| a.all ξ e ·)) (u := (orders (c ∘ ι) <| γ.1⁻¹ • g ·)) .rfl (fun e => pole e ▸ isPencil (unit _)) (fun e p i j => (inside (mem i (above j))).1)
    (fun p h => ((finite _).1 h).1) ⟨concavity, Divisors.unit_mem (unit (γ.1⁻¹ • b)), fun _ _ => Divisors.unit_mem (unit _), fun _ => Divisors.unit_mem (unit _)⟩
    (fun e => by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop k, (tendsto_natCast_atTop_atTop.atTop_mul_const (κ0 e)).eventually_ge_atTop (t * x e)] with d l₁ l₂ p i j
      replace i : 0 < level _ V m ε (ρ (ι p)) := posPart_pos_iff.1 i
      have eq := (multiple e (pr _).det_fixed).2 (above j); have below : level (pr · |>.det) V m ε (ρ (ι p)) ≤ _ := sub_le_self _ (posPart_nonneg _)
      have den : orders (c ∘ ι) (γ.1⁻¹ • b) p = t * (pr (ρ (ι p))).det.zp m :=
        (val ..).trans ((den _).symm.trans ((map_smul ..).trans (congrArg (t * ·) (zp_eq_anomaly_of_z_eq_zero (inside (mem i (above j))).1.1 m).symm)))
      rw [den, show orders (c ∘ ι) (-a.aux) p = 0 by simp [aux (mem i (above j))]]
      refine ⟨⟨le_rfl, by positivity⟩, mul_nonneg t0 (Chain.fibreWeight_nonneg ..), min_le_of_left_le (by rw [eq, fibre, ← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right l₂ (above j).le),
        fun o => (posPart_eq_self.2 i.le).trans_le ?_⟩
      have main := below.trans (fills i (above j) ((mul_pos (x0 e) (above j)).trans_eq eq.symm) o)
      rw [← val] at main; exact main.trans (mul_le_mul_of_nonneg_right l₁ (pos_of_mul_pos_right (i.trans_le main) k0).le))
    (fun e => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (κ e * C)).mono fun d l p i j o => ⟨charts (posPart_pos_iff.1 i) j e o, fun h => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_map.1 h
      replace i := posPart_pos_iff.1 i
      exact (fibre e p).trans_le ((mul_le_mul_of_nonneg_left (cuts i (above j) e) (κ0 _).le).trans ((mul_assoc ..).ge.trans
        (mul_le_mul l ((le e o _).trans (val ..).ge) (mem i (above j)).le d.cast_nonneg)))⟩)
    ⟨⌈κ false / κ true⌉₊, fun p i j => ⟨by
      have := κ0 false; have := κ0 true
      grw [← Nat.le_ceil, fibre, fibre, ← mul_assoc, div_mul_cancel₀ _ (κ0 _).ne']; gcongr
      exact (Chain.zFin_nonneg ..).eq_or_lt.elim (·.ge.trans (above j).le) fun h => by rw [← (FormsAsCovers.Blur.Hodge.of_zFin_pos h).2, (FormsAsCovers.Blur.Hodge.of_zFin_pos (above j)).2], charts i j _⟩⟩
    ⟨poles.1, poles.2.1, fun p i j => poles.2.2 p (mem i (above j))⟩
  have any φ : |orders (c ∘ ι) φ| ∈ capped (c ∘ ι) := capped_val (n := base n) two chains φ
  refine ⟨_, _, X.width, ⟨pole false, pole true⟩, fun _ => ⟨Z, X, ⟨shares, small _ (fun _ _ h l => capped_of_le h fun p z => l p ((finite _).2 z)) (back cap)
    (capped_of_le (any (γ.1⁻¹ • legOver G.v)) fun _ _ => (negPart_neg _).trans_le (max_le (le_abs_self _) (abs_nonneg _))) (any _) (fun _ => any _) fun _ => map_add (orders (c ∘ ι)) .. ▸ any _,
    ?_, 0, fun p i j => .inl ?_⟩, ⟨zR.symm, zX.symm⟩, ⟨?_, le_rfl⟩, first, second, chart, by
      rw [eU, zX]; exact fun p => min_le_min (le_posPart _) ((val ..).ge.trans ((le_posPart _).trans (negPart_neg _).ge))⟩⟩
  · rw [shares.band, eU, zR]; simp only [fibre]
    exact ⟨κ false * max 1 (R * (𝔸.absDet γ.1)⁻¹), fun p i j => by
      simpa only [mul_assoc, mul_le_mul_iff_right₀ (κ0 _)] using! good (mem (e := false) (posPart_pos_iff.1 i) (pos_of_mul_pos_right j (κ0 _).le))⟩
  · rw [eU] at i; exact (finite _).1 (inside (mem (posPart_pos_iff.1 i) (above (zX ▸ j)))).1
  simpa using! Meets.nonneg (H := fun _ : Fin 1 => fun p => (c (ι p)).z) (D := X.U) (by simpa using (show IsConvex _ from X.band.1).isDivisor.sub (show IsConvex _ from X.mem).isDivisor)
    X.U_nonneg fun _ => X.fast.1

end FormsAsCovers.Summit.Far.Boxes
