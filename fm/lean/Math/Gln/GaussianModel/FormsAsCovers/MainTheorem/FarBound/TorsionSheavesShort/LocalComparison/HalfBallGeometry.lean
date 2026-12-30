import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.ChainHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointGeometry
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.HalfBallUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.BandOnBase

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Grand Filter NumberField FormsAsCovers.Graph FormsAsCovers.Infinity.Pole
open Grand.Limit (Divisors IsConvex)
open Wild.Base (surface Pencils)
open FormsAsCovers.Tests.Hecke (Good)
open Scales (capped capped_of_le)
open Wild (orders)
attribute [-simp] Grand.Chain.val_apply

variable {P Q Q' : Type} [Meets 1 P] [Divisors Q'] {n N M o : ℕ} [HasField n] [NeZero n] [NeZero N] [NeZero M] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (G : Good n M)
  {φ : Exponent (base n)}

theorem capped_regular {c : P → Chain (base n)} (k : IsChains c) (pos : ∀ p, IsFinite (c p) → 0 ≤ (c p).val φ)
    (C) (pole : ∀ p, IsQuaternion (c p) → -(c p).val φ ≤ C * ((c p).z + (c p).mirror.z)) : |orders c φ| ∈ capped c :=
  capped_of_le (Scales.capped_unit (u := orders c φ) (k.unit φ) C pole) fun p h => (abs_of_nonneg (pos p h)).le

theorem IsFast.capped {c : P → Chain (base n)} {t : ℝ} (h : IsFast (t • φ)) (pos : 0 < t) (k : IsChains c) : |orders c φ| ∈ capped c ∧ |orders c φ.exponentFieldMirror| ∈ capped c := by
  have le {c : Chain (base n)} (f : c.IsFixed) : -c.val φ ≤ t⁻¹ * c.z := by
    rw [le_inv_mul_iff₀ pos, ← h f, show c.val (t • φ) = t * c.val φ from map_smul c.G t φ.val, mul_neg]; exact neg_le_negPart _
  have slow p : -(c p).val φ.exponentFieldMirror ≤ t⁻¹ * (c p).mirror.z := by simpa [Chain.fieldMirror_val] using le (k.fixed p).isFixed_fieldMirror
  exact ⟨capped_regular k (fun p f => by simpa [f.1] using le (k.fixed p)) t⁻¹ fun p _ => by grw [le (k.fixed p), ← (c p).mirror.z_nonneg, add_zero],
    capped_regular k (fun p f => by simpa [f.2] using slow p) t⁻¹ fun p _ => by grw [slow p, ← (c p).z_nonneg, zero_add]⟩

theorem IsFast.smul (h : IsFast φ) (g : linearGL (base n)) : IsFast (g.1⁻¹ • φ) := fun c f => by rw [← c.smul_val, h (f.smul g.2), c.smul_z]

set_option maxHeartbeats 3200000 in
theorem exists_trail [Subsingleton (InfinitePlace (Fld n))] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {r η ψ V} {pr : Q' → Pair n} {A : Exact.TubeFamily N pr r}
    (band : A.IsBand o ψ V) (bell : Near.IsBell η ψ) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (all : IsChains (pr · |>.det))
    (good : ∀ ⦃c : Chain (base n)⦄, c.IsFixed → 0 < c.zFin G.v → ∀ m ∈ [2, N, A.d], c.zp m = 0) {c : Q → Chain (base n)} (fixed : ∀ p, (c p).IsFixed) (ρ : Q → Q')
    (γ : linearGL (base n)) (moved : ∀ p, (pr (ρ p)).det = γ.1 • c p) (quaternion : ∀ p, IsQuaternion (γ.1 • c p) ↔ IsQuaternion (c p))
    {ι : P → Q} (chains : IsChains (c ∘ ι)) (gauged : IsLargeOrder o (c ∘ ι)) {graph w l} (deep : 0 < l)
    {B : Scales.Ball (pr · |>.chain.z) V graph (.range fun g p => (pr p).det.G g) w l} {L : B.Lens (pr · |>.det.zFin G.v) (pr · |>.det.fieldMirror.zFin G.v)} (h : L.IsTrue (pr · |>.det)) :
    ∃ t : Trail G c ι (V ∘ ρ) (B.core ∘ ρ), t.core c true = B.wide ∘ ρ ∧
      ∀ j p, 0 < B.wide (ρ p) → (∀ i, 0 < (c p).val (t.u j i)) → ‖graph (ρ p) - B.β‖ ≤ 1 / (j + 1) := by
  obtain ⟨I, _, i₀, g, a, old, ⟨κ, κ0, fast⟩, on, y, cap, bound⟩ := h.exists_fibres hi two band bell deep (good <| pr · |>.det_fixed) near all
  have val φ p : (c p).val (γ.1⁻¹ • φ) = (pr (ρ p)).det.val φ := by rw [moved, Chain.smul_val]
  have new := old.pull (ρ := ρ) (val := orders c) (τ := (γ.1⁻¹ • ·)) (funext <| val ·)
  rw [smul_neg] at new
  obtain ⟨χ, v, u, q, curves, route⟩ := new.exists_curve_path
  obtain ⟨below, x, unit, shape⟩ := (B.pull ρ).shape (B.wide ∘ ρ) (.tail _ (.head _))
  choose φ eq using fun i => new.units (unit i)
  let m : Marks (base n) := @Marks.mk _ _ (cond · (Fin 4) (Bool ⊕ I)) (Bool.rec (inferInstanceAs (Fintype (Bool ⊕ I))) (Fin.fintype 4)) (Bool.rec ⟨.inl true⟩ ⟨(0 : Fin 4)⟩)
    (Bool.rec (Scales.Ball.Lens.node (γ.1⁻¹ • g ·) (γ.1⁻¹ • a) (γ.1⁻¹ • a.exponentFieldMirror)) φ) _ _ (-(γ.1⁻¹ • κ • a)) ⟨(isFast_natExp one_lt_two).smul γ, fast.smul γ⟩ (Option I) _ i₀
    (fun j i => i.elim (χ j) (γ.1⁻¹ • g ·)) v ⟨{u, q, -(γ.1⁻¹ • natExp _ 2)} ∪ .range (γ.1⁻¹ • g ·), (Set.toFinite _).union (Set.finite_range _),
      fun j => Option.forall.2 ⟨AddSubgroup.closure_mono Set.subset_union_left (curves j).1, fun i => AddSubgroup.subset_closure (.inr ⟨i, rfl⟩)⟩⟩
  let _ := m.fintype; have := m.nonempty
  have le e i p : m.core c e p ≤ (c p).val (m.φ e i) := Finset.inf'_le (orders c <| m.φ e ·) (Finset.mem_univ i) p
  have core : m.core c true = B.wide ∘ ρ := eq_of_forall_le_iff fun f => (Finset.le_inf'_iff ..).trans <|
    show (∀ i ∈ Finset.univ (α := Fin 4), f ≤ orders c (φ i)) ↔ _ by simp only [eq, shape]; simp [Fin.forall_fin_succ, and_assoc]
  have z p : (pr (ρ p)).chain.z = (c p).z := by rw [← (legs_det _).1, moved, Chain.smul_z]
  have first p : (pr (ρ p)).det.zFin G.v = (c p).zFin G.v := by rw [moved]; exact FormsAsCovers.Blur.Periods.zFin_smul (fixed p) γ.2
  have second p : (pr (ρ p)).det.fieldMirror.zFin G.v = (𝔸.absDet γ.1)⁻¹ * (c p).fieldMirror.zFin G.v := by rw [moved, slow_smul G (fixed p)]
  have det := 𝔸.absDet_pos γ.1
  obtain ⟨k, k1, big⟩ := exists_ge_ge 1 (𝔸.absDet γ.1)⁻¹
  have legs p : (c p).val (γ.1⁻¹ • a) ≤ k * (c p).zFin G.v ∧ (c p).val (γ.1⁻¹ • a.exponentFieldMirror) ≤ k * (c p).fieldMirror.zFin G.v :=
    ⟨(le_of_max_le_left ((new.zeros p).1.trans (first p)).le).trans (le_mul_of_one_le_left (Chain.zFin_nonneg ..) k1),
      (le_of_max_le_left ((new.zeros p).2.1.trans (second p)).le).trans (mul_le_mul_of_nonneg_right big (Chain.zFin_nonneg ..))⟩
  have node {p} (pos : 0 < m.core c false p) : 0 < (c p).zFin G.v ∧ 0 < (c p).fieldMirror.zFin G.v :=
    ⟨pos_of_mul_pos_right (pos.trans_le ((le false (.inl true) p).trans (legs p).1)) (by linarith), pos_of_mul_pos_right (pos.trans_le ((le false (.inl false) p).trans (legs p).2)) (by linarith)⟩
  have ball {p} (pos : 0 < B.wide (ρ p)) : IsQuaternion (c p) ∧ (c p).z + (c p).mirror.z ≤ (1 + 𝔸.absDet γ.1 * 2) * (pr (ρ p)).chain.z := by
    obtain ⟨x, y⟩ := h.ratio pos
    rw [moved] at x y; rw [FormsAsCovers.Summit.Cover.mirror_z_smul (fixed p), inv_mul_le_iff₀ det] at y
    exact ⟨(quaternion p).1 x, by linarith only [y, z p]⟩
  have regular : ∀ e p, 0 < m.core c e p → (c p).val m.aux ≤ 0 ∧ (c p).val m.aux.exponentFieldMirror ≤ 0 := by
    have key {c : Chain (base n)} (e : c.zp 2 = 0) : c.val m.aux ≤ 0 := (c.smul_val ..).ge.trans (posPart_eq_zero.1 ((parts_natExp one_lt_two _).1.trans (by simp [e])))
    rintro (_ | _) p pos <;> rw [← Chain.fieldMirror_val]
    · exact ⟨key (good (fixed p) (node pos).1 _ (.head _)), key (good (fixed p).isFixed_fieldMirror (node pos).2 _ (.head _))⟩
    have q := (ball (pos.trans_eq (congrFun core p))).1
    exact ⟨key (Chain.zp_eq_zero_of_z_pos _ q.2.choose_spec.1 _), key (Chain.zp_eq_zero_of_z_pos _ (by simpa using slow_pos q) _)⟩
  replace on p (pos : ∀ i, 0 < (c p).val (γ.1⁻¹ • g i)) := (val ..).trans_le (on (ρ p) fun i => (pos i).trans_eq (val ..))
  refine ⟨⟨m, regular, ⟨k, fun p pos => ⟨(le false (.inr i₀) p).trans (on p fun i => pos.trans_le (le false (.inr i) p)), (le false (.inl true) p).trans (legs p).1,
    (le false (.inl false) p).trans (legs p).2⟩⟩, fun j p pos => on p (pos <| some ·), fun Y K _ ξ E more poles => ?_⟩, core, fun j p x y => (curves j).2 p x (y none)⟩
  have charts e : AreCharts (orders c) (m.core c e) (m.all ξ e) (m.cuts K e) := by
    rintro (i | i) p pos
    · exact ⟨pos.le.trans (le e i p), fun _ => le e i p⟩
    refine ⟨?_, by simp⟩
    obtain (_ | _) | i := i
    iterate 2 exact (neg_nonneg.2 (by first | exact (regular e p pos).1 | exact (regular e p pos).2)).trans (map_neg (c p).val _).ge
    have sharp {c : Chain (base n)} (l : 0 < c.zFin G.v) : c.z = 0 := c.z_nonneg.eq_of_not_lt' fun z => l.ne' (c.zFin_of_z_pos z _)
    cases e; exacts [(more i).1 p ⟨sharp (node pos).1, by simpa using sharp (node pos).2⟩, (map_zero (c p).val).ge]
  have same : (pr · |>.det) ∘ ρ ∘ ι = fun p => γ.1 • (c ∘ ι) p := funext fun _ => moved _
  have far : IsChains ((pr · |>.det) ∘ ρ ∘ ι) := same ▸ isChains_smul chains _ fun _ => (fixed _).smul γ.2
  have concavity : IsConvex (-V ∘ ρ ∘ ι) := IsLargeOrder.convex (ι := ρ ∘ ι) (same ▸ gauged.smul _) far band.own
  have back : capped ((pr · |>.det) ∘ ρ ∘ ι) ≤ capped (c ∘ ι) := same ▸ capped_of_smul chains γ (quaternion <| ι ·)
  have parts : (-orders (c ∘ ι) m.first)⁺ = ((pr · |>.chain.z) ∘ ρ) ∘ ι ∧ (-orders (c ∘ ι) m.first)⁻ = κ • ((pr · |>.det.zFin G.v) ∘ ρ) ∘ ι :=
    ⟨funext fun p => (m.fast.2 (fixed _)).trans (z _).symm, (negPart_neg _).trans <| funext fun p => (congrArg (max · 0) ((val ..).trans (map_smul (pr (ρ (ι p))).det.G κ a.val))).trans <|
      .trans (by rw [mul_max_of_nonneg _ _ κ0.le, mul_zero]; rfl) (congrArg (κ * ·) (old.zeros (ρ (ι p))).1)⟩
  have flip : -orders (c ∘ ι) m.last = - -orders (c ∘ ι) m.first := congrArg _ (map_neg ..)
  have pencil φ := isPencil (Y := Y) (neg_mem (show orders (c ∘ ι) φ ∈ _ from chains.unit φ))
  obtain ⟨W, route⟩ := route Y ι (κ := κ) (slow := 0) (A := E) (fun φ => chains.unit φ) concavity κ0 (by have := pencil m.last; rwa [flip, posPart_neg, parts.2, negPart_neg, parts.1] at this)
    (by simpa only [parts] using pencil m.first) ⟨IsConvex.zero, le_rfl, fun _ _ _ => rfl⟩
    ⟨poles.1, poles.2.1, fun p x y => poles.2.2 p (x.trans_eq (y.symm.trans (congrFun core _).symm))⟩ (charts false) (by
      rintro (i | i | i)
      · exact (new.vertical i).imp fun _ h => (h <| ι ·)
      · exact ⟨0, fun p pos => (neg_nonpos.2 (charts true (.inr (.inl i)) _ (pos.trans_eq (congrFun core _).symm)).1).trans (by simp)⟩
      obtain ⟨C, pole⟩ := (more i).2
      exact ⟨⌈|C| * (1 + 𝔸.absDet γ.1 * 2)⌉₊, fun p pos => (pole p (ball pos).1).trans <| (mul_le_mul (le_abs_self C) (ball pos).2 (add_nonneg (Chain.z_nonneg _) (Chain.z_nonneg _))
        (abs_nonneg C)).trans ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Chain.z_nonneg _)))⟩)
    (show AreCharts _ (B.wide ∘ ρ) _ _ from core ▸ charts true)
  refine ⟨_, _, W, ⟨parts.1, (congrArg _ flip).trans ((posPart_neg _).trans parts.2)⟩, fun j => ?_⟩
  obtain ⟨R, X, shares, ⟨zR, zX⟩, large, width, x, y', at', mem⟩ := route j
  refine ⟨R, X, ⟨shares, ?_, ⟨κ * 2 * k, fun p a b => ?_⟩, 1 + 𝔸.absDet γ.1 * 2, fun p a b => ?_⟩, ⟨parts.2.trans zR.symm, by rw [flip, negPart_neg, parts.1, zX]⟩, width, x, y',
    (zero_add E).ge.trans large.2, fun p => le_min ?_ (((B.shape _ (.head _)).1 _).trans (congrFun zX p).ge)⟩
  · have move {φ} (k : |orders ((pr · |>.det) ∘ ρ ∘ ι) φ| ∈ capped ((pr · |>.det) ∘ ρ ∘ ι)) : |orders c (γ.1⁻¹ • φ) ∘ ι| ∈ capped (c ∘ ι) :=
      capped_of_le (back k) fun _ _ => (congrArg abs (val ..)).le
    have neg {φ} (k : |orders (c ∘ ι) φ| ∈ capped (c ∘ ι)) : |orders c (-φ) ∘ ι| ∈ capped (c ∘ ι) := capped_of_le k fun _ _ => by rw [map_neg]; exact (abs_neg _).le
    have aux := IsFast.capped (t := 1) (φ := m.aux) (by rw [one_smul]; exact m.fast.1) one_pos chains; have legs := fast.capped κ0 far
    have nat := IsFast.capped (t := 1) (φ := natExp _ 2) (by rw [one_smul]; exact isFast_natExp one_lt_two) one_pos far
    have own i := move (φ := g i) <| capped_of_le (add_mem (cap _ far) (add_mem (add_mem nat.1 nat.2) (sum_mem (t := {N, A.d}) fun m _ => capped_fibre far m))) fun p fin => by
      have key (c : Chain (base n)) := (parts_natExp one_lt_two c).1.ge.trans (max_le (le_abs_self _) (abs_nonneg _))
      refine (bound i _ fin).trans (add_le_add le_rfl (add_le_add ((mul_add ..).trans_le (add_le_add (key _) ?_)) (by rw [Finset.sum_apply]; rfl)))
      simpa [Chain.fieldMirror_val] using key (pr (ρ (ι p))).det.fieldMirror
    refine mem _ (fun _ _ k l => capped_of_le k fun _ _ => l _) (zero_mem _) (back (capped_of_le (capped_poles (isStrict_comp band.strict (ι := ρ ∘ ι)
      ((concavity.const_mul zero_le_two).congr (by simp))) bell.nonneg far) fun p _ => show max (-V (ρ (ι p))) 0 ≤ max (-(2 * V (ρ (ι p)))) 0 by clear * -; grind))
      (fun n => back (h.capped _ (.inr ⟨n, rfl⟩) _ far)) ?_
    rintro φ ((((rfl | rfl) | ⟨u, k, e⟩) | ⟨i, rfl⟩) | ⟨((_ | _) | i) | (_ | _) | i, rfl⟩)
    exacts [move legs.1, neg aux.1, capped_of_le (back (h.capped u (.inl k) _ far)) fun p _ => (congrArg abs (congrFun e (ι p))).ge,
      own i, move legs.2, move legs.1, own i, neg aux.2, neg aux.1,
      capped_regular chains ((more i).1 <| ι ·) _ (more i).2.choose_spec]
  · rw [zR] at b ⊢
    have le := ((at' p).2 (shares.band ▸ a)).2.2 (pos_of_mul_pos_right b κ0.le)
    simp only [mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left ((le (.inl true)).trans (mul_le_mul_of_nonneg_left (legs _).1 zero_le_two)) κ0.le,
      mul_le_mul_of_nonneg_left ((le (.inl false)).trans (mul_le_mul_of_nonneg_left (legs _).2 zero_le_two)) κ0.le⟩
  · rw [zX] at b ⊢; exact .inr (ball (b.trans_eq (((at' p).2 a).2.1 b).symm))
  exact (le_or_gt _ 0).elim (·.trans (X.U_nonneg p)) fun pos => ((B.shape _ (.head _)).1 _).trans ((at' p).1 pos)

end FormsAsCovers.Summit.Far.Boxes
