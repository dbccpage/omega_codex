import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ExponentialDecay
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Tubes

namespace FormsAsCovers.Infinity.True.Wall
open Tests Space Sheaves Filter Topology Near.Arch
open FormsAsCovers.Infinity.Norm (Setup)
open Near (KilledByDominatedDivisor NormOn)
variable {P : Type} {Y : Space P} {W D E : P → ℝ}

section
open Finset FormsAsCovers.Infinity.Norm.Setup
open Near (Shallow Inherits isTest_sum isTest_of_dom)
variable {m q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ G V : P → ℝ} {π : Patches P} {K L B c : ℝ} {C : ℕ → ℝ} {ζ : ℕ → Tests.Poly P}

theorem normOn_wall_at_depth {V : P → ℝ} {κ : Type} [Fintype κ] {u : κ → P → ℝ} {ζ : Tests.Poly P} {a b : ℝ} (m : ζ ∈ F.polys) (tame : ∀ k, u k ∈ F.Tame) (cV : -V ∈ Y.Convex) (dG : G ∈ Y.Div) (dτ : τ ∈ Y.Div) (pa : 0 ≤ a) (pb : 0 < b)
    (h : ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < G p) → (∃ n : ℕ, ∀ᶠ p in U, τ p < n * V p) →
      Based F U u ζ a b) : ∀ᶠ T in F.theories, Shallow T (τ ⊔ 0) K → ∀ s > 0, (∀ k, T.Dom s (u k)) →
      NormOn T (fun M => T.LiesOn F.z M ∧ T.LiesOn V M ∧ ∀ N, Inherits T M N → T.LiesOn V N → T.LiesOn G N) ζ
        (K * (Fintype.card κ * (s * fee F * (a + 1)) + 2 * b)) := by
  have dz := F.dom.div
  have cover (l : ℕ) := exists_finite (F := F) (S := fun p => 0 < (F.z ⊓ G ⊓ ((l : ℝ) • F.z - τ)) p ∧ τ p < l * V p) (Q := fun E => E ∈ Y.Div ∧ ∀ᶠ T in F.theories, ∀ s > 0,
      (∀ k, T.Dom s (u k)) → NormOn T (T.LiesOn (F.z ⊓ E)) ζ (Fintype.card κ * (s * fee F * (a + 1)) + 2 * b)) fun U on => by
    simp only [Pi.inf_apply, lt_min_iff, eventually_and] at on
    obtain ⟨on, amid⟩ := on
    obtain ⟨Q, q, le⟩ := h U ⟨on.1.1, l, on.2.mono fun _ => sub_pos.1⟩ on.1.2 ⟨l, amid⟩
    choose S mem bound using fun k => exists_of_norm (q k).1 ((q k).2.trans_lt (lt_add_one a))
    obtain ⟨S', mem', rest⟩ := exists_of_norm (sub_mem m (sum_mem fun k _ => mul_mem (X_mem (tame k)) (q k).1)) (le.trans_lt (lt_two_mul_self pb))
    obtain ⟨E, d, le, sub⟩ := inter_mem mem' (iInter_mem.2 mem)
    replace sub p (x : 0 < (F.z ⊓ E) p) := sub p (lt_min_iff.1 x).1 (lt_min_iff.1 x).1 (lt_min_iff.1 x).2
    refine ⟨E, ⟨d, ?_⟩, le⟩
    filter_upwards [rest.2 _ (inf_div dz d) fun p x => ⟨min_le_left .., (sub p x).1⟩, price_eventually_theory_constants_eq F,
      eventually_all.2 fun k => (bound k).2 _ (inf_div dz d) fun p x => ⟨min_le_left .., Set.mem_iInter.1 (sub p x).2 k⟩] with T rest e bound s ps dom c χ t M on
    replace t : T.IsTest (T.LiesOn (F.z ⊓ E)) c χ := t.mono (by simp)
    convert ((isTest_sum univ fun k => isTest_of_dom (thick_liesOn _) (bound k c χ t) ps (dom k)).add (rest c χ t)).le on using 1
    · simp
    · rw [sum_const, card_univ, e.1]; ring
  choose ι _ E good cover using cover
  obtain ⟨A, cA, cA', eA⟩ := F.unit
  have dA := Space.mem_div cA; have dV : V ∈ Y.Div := by simpa using Space.mem_div cV
  have concavity : -(A ⊓ V) ∈ Y.Convex := neg_inf A V ▸ Y.sup_mem cA' cV
  have low p : A p ≤ F.z p := eA ▸ le_max_left ..
  have parts (l : ℕ) := exists_parts (Y := Y) (D := (A ⊓ V - (l + 1 : ℝ)⁻¹ • (τ ⊔ 0)) ⊔ 0)
    (F := fun i : Option (ι (l + 1)) => i.elim (F.z - ∑ i, E (l + 1) i ⊔ 0) (E _) ⊔ 0) univ (by have d i := (good (l + 1) i).1; rintro (_ | i) <;> dsimp <;> divisor)
    (fun _ => le_sup_right) (by divisor) le_sup_right <| le_trans (b := F.z)
      (sup_le (fun p => (sub_le_self _ (by dsimp; positivity)).trans ((min_le_left ..).trans (low p))) F.nonneg)
      (by rw [Fintype.sum_option, ← sub_le_iff_le_add]; exact le_sup_left)
  choose D hD sum using parts
  choose dD pD le using hD
  have on {l i p} (q : 0 < D l i p) : (D l i p ≤ F.z p ∧ D l i p ≤ V p) ∧ (τ p < (l + 1 : ℕ) * F.z p ∧ τ p < (l + 1 : ℕ) * V p) ∧
      D l i p ≤ i.elim (F.z - ∑ i, E (l + 1) i ⊔ 0) (E _) p := by
    obtain ⟨x, y⟩ := le_min_iff.1 (le l i p)
    replace x : D l i p ≤ min (A p) (V p) - (l + 1 : ℝ)⁻¹ * max (τ p) 0 := (le_max_iff.1 x).resolve_right q.not_ge
    refine ⟨(le_min_iff.1 (x.trans (sub_le_self _ (by positivity)))).imp_left (·.trans (low p)), ⟨(le_max_left _ 0).trans_lt ?_, (le_max_left _ 0).trans_lt ?_⟩,
      (le_max_iff.1 y).resolve_right q.not_ge⟩
    all_goals rw [Nat.cast_succ, ← inv_mul_lt_iff₀ (by positivity)]; linarith [low p, min_le_left (A p) (V p), min_le_right (A p) (V p)]
  filter_upwards [eventually_countable_forall.2 fun l => eventually_all.2 fun i => (good l i).2, F.rich (eventually_nef concavity),
    F.rich (eventually_nef (Y.sup_mem concavity (zero_mem _))), F.rich (eventually_inf dA dV),
    eventually_countable_forall.2 fun l => eventually_all.2 fun i => F.rich ((eventually_div (dD l i)).and (eventually_inf (dD l i) dG))]
    with T good n n' inf x shallow s ps dom c χ t M lies
  have := local_to_sheaf_const_pos F; have := t.nonneg
  refine (shallow (a := (Fintype.card κ * (s * fee F * (a + 1)) + 2 * b) * c) n n' (inf M (by rw [← liesOn_sup_zero, eA]; exact lies.1) lies.2.1)
    (thick_top.exists_op t ζ).choose_spec (by positivity) fun l =>
    ⟨_, inferInstance, D l, fun i => ⟨(x l i).1, pD l i⟩, ?_, fun p => ?_, fun i N e keep => ?_⟩).trans_eq (by ring)
  · rw [sum]; exact sup_le_sup_right (sub_le_self _ (smul_nonneg (by positivity) le_sup_right)) _
  · have : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ p) 0 := by positivity
    rw [sum]
    calc _ ≤ l * ((l + 1 : ℝ)⁻¹ * max (τ p) 0) := mul_le_mul_of_nonneg_left (by dsimp; generalize _ * max (τ p) 0 = y at this; clear * - this; grind) l.cast_nonneg
      _ ≤ max (τ p) 0 := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by simp) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  obtain _ | i := i
  · have z := ((x l _).2 N e (lies.2.2 N keep (e.mono fun p q => (on q).1.2))).mass_eq fun p => not_lt.1 fun q =>
      have ⟨q, g⟩ := lt_min_iff.1 q
      (cover (l + 1) p ⟨lt_min (lt_min (q.trans_le (on q).1.1) g) (sub_pos.2 (on q).2.1.1), (on q).2.1.2⟩).not_gt (by simpa using q.trans_le (on q).2.2)
    simp [(thick_top.additive_op t.additive ζ).zero trivial z, z]
  · exact good _ i s ps dom t (e.mono fun p q => le_min (on q).1.1 (on q).2.2)

theorem Data.tiny_liesOn_wall (S : Data Y) {ζ : Tests.Poly P} {H : P → ℝ} (mem : ζ ∈ S.F.polys) (dG : G ∈ Y.Div) (cH : -H ∈ Y.Convex) (top : S.W ≤ S.τ) (h : ∀ q : ℕ, ∀ᶠ l in atTop, ∀ U, IsFinite S.F S.τ U → Level S.F S.W l U →
    (∃ n : ℕ, ∀ᶠ p in U, S.τ p < n * H p) → ‖S.F.cls (S.F.near S.F.z U) ζ‖ ≤ 1 / (l + 2) ^ q) :
    S.Tiny (fun T M => T.LiesOn H M ∧ ∀ N, Inherits T M N → T.LiesOn H N → T.LiesOn G N) ζ := fun q a p => by
  have := S.K_pos
  have small : ∀ᶠ x in S.late, 2 * S.K / (x.l + 2) ≤ a * x.s := Eventually.of_forall (f := S.F.theories) fun _ _ h _ =>
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop _).eventually_le_const (mul_pos p h.pos)
  filter_upwards [S.isLong, small, S.depth ((eventually_forall_ge_atTop.2 (h (q + 1))).mono fun l x =>
    (normOn_wall_at_depth (K := S.K) (u := Empty.elim) (b := 1 / (l + 2) ^ (q + 1)) mem nofun (S.concave cH l) (inf_div dG (S.band.deep l)) S.div le_rfl (by positivity)
      fun U fin on amid => let ⟨k, le, level⟩ := S.level_of top fin (on.mono fun _ q => (lt_min_iff.1 q).2)
        based_of_norm le_rfl ((x k le U fin level (amid.imp fun _ h => h.mono fun _ q => q.trans_le (by gcongr; exact min_le_left ..))).trans (by gcongr))).and
      (S.F.rich ((eventually_inf dG (S.band.deep l)).and (eventually_inf (neg_mem_iff.1 (Space.mem_div cH)) (S.band.deep l)))))] with x long le k c χ test M on
  exact (k.1 long.shallow _ long.pos nofun).mono (by grw [← le]; apply le_of_eq; simp [pow_succ]; field_simp) test
    ⟨on.1.1, k.2.2 M on.1.2.1 on.2, fun N i h => k.2.1 N (on.1.2.2 N i (h.mono fun _ _ => min_le_left ..)) (h.mono fun _ _ => min_le_right ..)⟩

theorem cls_X_sup_zero_eq_zero {U l} (s : Sound q F Z τ V W (E ⊔ 0) π K) (h : IsFlat Y 0 E G) (level : Level F W l U) (one : 1 ≤ l) (amid : ∃ n : ℕ, ∀ᶠ p in U, τ p < n * G p) :
    F.cls (F.near F.z U) (MvPolynomial.X (E ⊔ 0)) = 0 := by
  obtain ⟨n, on⟩ := amid
  have near := near_of (F := F) (Y.Div.smul_mem (n : ℝ) (neg_mem_iff.1 (Space.mem_div h.concave)))
    ((on.and level).mono fun p h => (le_mul_of_one_le_left (F.nonneg p) (Nat.one_le_cast.2 one)).trans (h.2.1.le.trans ((s.depth.2 p).trans h.1.le)))
  have semi {u} : Y.ConvexOn {p | 0 < G p + 0} u → F.Semi (F.near F.z U) u := fun ⟨_, c, e⟩ =>
    (semi_of_convex c).congr (near.mono fun p q => e (by simpa using pos_of_mul_pos_right q n.cast_nonneg))
  exact Setup.Flat.cls (h.flat.imp semi semi) s.tame

open MvPolynomial (rename) in
open Near (DeepNorm) in
open Near.Copy in
theorem exists_sharp {Q : Type} {Z : Space Q} {k} {z W G ξ η : Q → ℝ} {a b : Fin k → _} {Θ} (edge : Near.IsEdge Z z W G ξ η a b) (thom : Near.IsThom Z k z ξ η Θ) (band : Near.IsBand Z z W) (C K) :
    ∃ H ∈ Z.Convex, ∀ (S : Data Y) {φ : P ↪ Q} {t : ℝ}, IsCopy Y Z φ → 0 < t → z ∘ φ = t • S.F.z → W ∘ φ = S.W → S.F.C = C → S.K = K → H ∘ φ ∈ S.F.Tame →
      S.Tiny (KilledByDominatedDivisor · 1 (G ∘ φ)) (rename (· ∘ φ) Θ) → ∃ b > 0, ∃ c > 0, c ≤ 1 ∧
        ∀ s > 0, ∀ᶠ x in S.late, x.T.Dom s S.F.z → NormOn x.T (fun M => x.T.Kills (c • G ∘ φ) M ∧ KilledByDominatedDivisor x.T c (S.deep x.l) M) (rename (· ∘ φ) Θ) (b * s) := by
  obtain ⟨B, pB, H, cH, main⟩ := edge.small thom band C K one_pos
  refine ⟨H, cH, ?_⟩
  rintro S φ t copy pt ez eW rfl rfl ⟨R, pR, dom⟩ tiny
  obtain ⟨c, ⟨pos, one⟩, ⟨-, c₁⟩, -, c₂⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) ((eventually_mul t one_pos).and (eventually_mul (R * S.F.R) one_pos))).exists
  have lim : Tendsto (Near.Copy.moved · φ pos) Y.rich Z.rich := le_countableGenerate_iff_of_countableInterFilter.2 <| Set.forall_mem_image.2 fun u c =>
    (eventually_nef (copy u c)).mono fun T => T.Nef.smul_mem pos.le
  refine ⟨B / c ^ (k - 1), by positivity, c, pos, one, fun s ps => ?_⟩
  refine ((S.F.rich ((lim.eventually main).and (hasDegree_thom (pos := pos) thom copy edge.left.div edge.right.div))).and
    ((Near.Arch.eventually_dom dom pR).and (tiny.deep ps))).mono ?_
  rintro T ⟨⟨main, degree⟩, dom, top⟩ r long layers
  refine eventually_imp_distrib_left.2 fun (fibre : T.Dom s S.F.z) => ?_
  replace top : DeepNorm T (z ∘ φ) (W ∘ φ) (fun M => (Near.Copy.moved T φ pos).LiesOn z M ∧ KilledByDominatedDivisor (Near.Copy.moved T φ pos) 1 G M) (rename (· ∘ φ) Θ) (1 * s) := by
    simp only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move, ez, eW, deepNorm_smul S.F.nonneg pt, liesOn_smul pt]
    exact Eventually.mono (top r long layers) fun _ x _ _ t M ⟨⟨on, G, p, d, k, l⟩, deep⟩ =>
      NormOn.mono x (show s * r ≤ 1 * s by grw [long.le_one, mul_comm]) t ⟨⟨on, _, Near.Copy.move_nonneg φ pos p, Near.Copy.moved_dom.1 d, k, by
      simpa only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move] using l⟩, deep⟩
  obtain ⟨l, main⟩ := (main (rules_moved long.rules) (by
      rw [PointedCone.mem_comap, map_sub, move_lift, Near.Copy.move_eq]
      simpa using ((dom.smul (abs_of_pos pos).le).mono ((mul_comm ..).trans_le c₂)).2) s ps
    (Near.Copy.moved_dom.2 (by rw [Near.Copy.move_eq, ez, smul_smul, mul_comm]; simpa using fibre.smul ((abs_of_pos (mul_pos pt pos)).trans_le c₁)))
    ((degree.deepNorm.2 top).mono (by rw [one_mul]; exact mul_le_of_le_one_left ps.le (pow_le_one₀ pos.le one)))).exists
  replace main := (degree.deepNorm (z := z) (W := W) (a := B / c ^ (k - 1) * s)).1 (.of_forall fun _ _ _ t _ on => main.mono (le_of_eq (by field_simp)) t on.1)
  rw [ez, eW, deepNorm_smul S.F.nonneg pt] at main
  filter_upwards [main, tendsto_natCast_atTop_atTop.eventually_ge_atTop (l * t)] with j main le a χ test M ⟨kills, firm⟩
  have ⟨A, pA, dom, k, lies⟩ := firm
  refine main test ⟨⟨by simpa using! kills, Near.Copy.lift φ c A, Function.extend_nonneg (smul_nonneg (inv_pos.2 pos).le pA) le_rfl,
    Near.Copy.moved_dom.2 (by simpa using dom.mono one), by simpa using k, fun N on => ?_⟩, firm.liesOn⟩
  simp only [Near.Copy.moved_liesOn, move_lift] at on
  simp only [Near.Copy.moved_liesOn, Near.Copy.liesOn_move]
  refine (lies N on).mono fun p _ => sub_le_sub (congrFun eW p).ge ?_
  have : l * z (φ p) ≤ j * S.F.z p := by rw [show z (φ p) = t * S.F.z p from congrFun ez p, ← mul_assoc]; exact mul_le_mul_of_nonneg_right le (S.F.nonneg p)
  exact this

def IsWallAt (F : Setup Y) (τ W D : P → ℝ) (K L : ℝ) (C : ℕ → ℝ) (ζ : ℕ → Tests.Poly P) (u G : P → ℝ) (ε : ℝ) (l : ℕ) : Prop :=
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ A : ℝ in atTop, ∀ᶠ T in F.theories, ∀ s ≤ A⁻¹, IsLong F τ W D (fun _ : Unit => u) K T s →
  Layered T L C → ∀ᶠ j in atTop, ∀ χ, T.IsTest (fun _ => True) 1 χ → ∀ M, T.LiesOn (G ⊓ (W - (l : ℝ) • F.z)) M →
    |T.op (ζ j) χ M| ≤ s * (ε * T.mass M + A * T.mass (T.cone (θ • D) M))

set_option maxHeartbeats 1000000 in
theorem isWallAt {Φ} (s : Sound q (wider F) Z τ V W (E ⊔ 0) π K) (pt : Pointwise m (wider F) Z τ V W π Φ) (steps : Steps (wider F) Z W (E ⊔ 0) π ζ)
    (near : IsNear F τ W (E ⊔ 0) (fun _ : Unit => c • Z.1) π K B ζ) (pc : 0 < c) (pK : 0 < K) (one : 1 ≤ L) (pC : ∀ n, 0 < C n) (kinks : DominatesDeepParts (wider F) W E)
    (h : IsFlat Y 0 E G) (inside : ∀ p, 0 < G p → F.z p ≤ V p) (zero : ∀ i, (data C s pK one).ev G (E ⊔ 0) (π.cycle (E ⊔ 0) i) = 0)
    {ε : ℝ} {l₀ : ℕ} (pε : 0 < ε) (fades : Summit.Exact.DecaysFlat (wider F) Z τ V W (E ⊔ 0) (ε * c / (8 * K)) ζ l₀) (first : 1 ≤ l₀) :
    IsWallAt F τ W (E ⊔ 0) K L C ζ (c • Z.1) G ((3 * L + 1) * ε) l₀ := by
  set S := data C s pK one
  have decay (N : ℕ) := fades N (ε * c / (8 * K) / (N + 1)) (by positivity)
  obtain ⟨I, tail⟩ := ((s.summable (q + q)).mul_right (|K| * (2 * fee (wider F) + 2))).vanishing (Iic_mem_nhds pε)
  have main : S.ev G (E ⊔ 0) (∑ i ∈ I, π.c i • π.cycle (E ⊔ 0) i) = 0 := by simp [zero]
  have concavity := S.concave h.concave l₀
  filter_upwards [(Submodule.Quotient.mk_eq_zero _).1 main ε pε, Ioc_mem_nhdsGT one_pos] with θ ⟨κ, pκ, main⟩ ⟨pθ, lθ⟩
  obtain ⟨n, error⟩ := exists_nat_one_div_lt (show 0 < ε / (|B| + 1 + κ) by positivity)
  obtain ⟨r, layer⟩ := S.exists_layer kinks rfl concavity (inf_le_left.trans h.le) one pθ lθ
  have top (N) := eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 <| normOn_wall_at_depth (F := long N (wider F) Z) (K := K) (u := Empty.elim)
    (b := ε * c / (4 * K) / (N + 1)) (polys_long (near.mem j)) nofun concavity (neg_mem_iff.1 (Space.mem_div concavity)) s.div.1 le_rfl (by positivity)
  choose N many l null using near.near
  filter_upwards [eventually_ge_atTop (C n), eventually_ge_atTop L, eventually_ge_atTop c⁻¹, eventually_ge_atTop ((|B| + 1 + κ) * C n)] with A a₁ a₂ a₃ a₄
  filter_upwards [theories_wider (layer.and (main r)), theories_wider (eventually_countable_forall.2 (s.deepNorm pt)), of_long (c := c) top, near.isTest,
    F.rich (eventually_countable_forall.2 fun j => eventually_null (Ideal.mem_iInf.1 (null j) ⟨W - l j • F.z, fun _ q _ => (sub_pos.1 q).le⟩) (s.band.deep _))]
    with T layer deep top test null t small long layers
  have long' : IsLong (wider F) τ W (E ⊔ 0) Empty.elim K T t := ⟨long.1, long.2, long.3, long.4, long.5, long.6, long.7, nofun⟩
  have pt := long.pos; have := pC n
  obtain ⟨k, scale, top⟩ := top t pt (small.trans (inv_le_of_inv_le₀ pc a₃)) (long.base ())
  filter_upwards [decay k, test t long, (tendsto_finset_range.comp (tendsto_atTop_mono many tendsto_id)).eventually_ge_atTop I] with j decay test sub χ hχ M on
  obtain ⟨d, ⟨layer, main⟩, deep, far⟩ := (Eventually.and (layer t long' layers) (((range (N j)).eventually_all.2 fun i _ => deep i t long').and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (l j)))).exists
  obtain ⟨R, layer, whole⟩ := layer n M (small.trans (inv_anti₀ (pC n) a₁)) on
  have := T.mass_nonneg M; have := T.mass_nonneg (T.cone (θ • (E ⊔ 0)) M)
  dsimp only [S] at layer whole main
  replace whole := whole (T.op (ζ j) χ) ((|B| + 1) * t) (ε * t) (by positivity) ⟨(test χ hχ).1, ⟨by positivity, by positivity⟩,
    fun _ => ((test χ hχ).of_le (by gcongr; linarith [le_abs_self B])).le trivial, fun {Q} on z => by
      simpa using (top j fun U fin on amid => let ⟨k, le, level⟩ := S.level_of s.depth.2 fin (on.mono fun _ q => (lt_min_iff.1 q).2)
        based_of_norm le_rfl ((decay U k fin level (on.mono fun p q => (lt_min_iff.1 q).imp (inside p) sub_pos.1)
          (cls_X_sup_zero_eq_zero s h level (first.trans le) (amid.imp fun _ h => h.mono fun _ q => q.trans_le (by gcongr; exact min_le_left ..)))).trans_eq (by ring))) long.shallow t pt nofun |>.mono (b := ε * t)
          (by grw [← scale]; apply le_of_eq; simp; field_simp; ring) hχ ⟨z, on, fun _ _ => id⟩⟩
  replace main := main χ hχ R _ (by positivity) _ (by positivity)
    (layer_mono layer (fun _ => id) (fun _ h => h.mono fun _ _ => min_le_min_right _ (min_le_left ..)) le_rfl)
  obtain ⟨lies, -, mass⟩ := layer.piece (smul_nonneg pθ.le le_sup_right) le_rfl
    ((long.point.smul ((abs_of_pos pθ).trans_le lθ)).mono (by grw [one_mul, small, a₂]))
  replace lies : T.LiesOn (W - (d : ℝ) • F.z) _ := lies.mono fun _ _ => min_le_right ..
  change |T.op (∑ i ∈ I, π.c i • π.cycle (E ⊔ 0) i) χ (R (θ • (E ⊔ 0)))| ≤ _ at main
  generalize R (θ • (E ⊔ 0)) = Q at *
  have := T.mass_nonneg Q
  have rest : |T.op (∑ i ∈ range (N j) \ I, π.c i • π.cycle (E ⊔ 0) i) χ Q| ≤ ε * (t * (L * T.mass M)) := by
    grw [← mass, ← Set.mem_Iic.1 (tail (range (N j) \ I) sdiff_disjoint)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i m => by
      grw [abs_mul, deep i (mem_sdiff.1 m).1 hχ ⟨lies.mono fun p _ => sub_le_self _ (mul_nonneg d.cast_nonneg (F.nonneg p)), lies⟩]; apply le_of_eq; ring)
  replace null := null j (hχ.mono (by simp)) (lies.mono fun p _ => sub_le_sub_left (mul_le_mul_of_nonneg_right far (F.nonneg p)) _)
  simp only [Patches.upto, ← sum_sdiff (s₂ := range (N j)) sub, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, sub_eq_zero] at null
  have total := norm_add_le_of_le (E := ℝ) whole (norm_add_le_of_le (E := ℝ) rest main)
  rw [← null, sub_add_cancel, div_eq_mul_one_div (T.mass M)] at total
  grw [← Real.norm_eq_abs, total, error, ← a₄]; apply le_of_eq; field_simp; ring

end

open NumberField Near.Copy
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsDivisor Pair)
open Polar (large)
variable [Divisors P] {n j N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {ε δ : ℝ} {t l : Fin (frank n) → Fin n → ℤ}

set_option maxHeartbeats 800000 in
theorem eventually_isWallAt (T : Tubes j N d pr W D ε δ t l) (f : Parts n δ) (hY : IsWhole Y) (U : Tests.Flat.IsUnits fun p => (pr p).chain) (concavity : IsConvex (-W))
    {Θ ξ η c} (dξ : IsDivisor ξ) (dη : IsDivisor η) (close : ∀ q : Many n P j, max |T.data.ξ q - ξ q| |T.data.η q - η q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z))
    (thom : Near.IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) ξ η Θ) (s C : ℕ) {K : ℝ} (pK : 0 < K)
    (h : IsHalf W D E) :
    ∀ᶠ H in large P, ∀ F : Setup Y, F.z = (fun p => (pr p).chain.z) → F.H = H → F.C = C → letI π := (T.copies f hY s).patches Θ
      ∀ {m q Z τ V Φ ζ a B}, Sound q (wider F) Z τ V W D π K → Pointwise m (wider F) Z τ V W π Φ → Steps (wider F) Z W D π ζ →
        IsNear F τ W D (fun _ : Unit => a • Z.1) π K B ζ → (0 : ℝ) < a → ∀ {L A G}, 1 ≤ L → (∀ n, 0 < A n) → IsFlat Y 0 E G → (∀ p, 0 < G p → F.z p ≤ V p) → ∀ {ε : ℝ} {l : ℕ}, 0 < ε →
          Summit.Exact.DecaysFlat (wider F) Z τ V W D (ε * a / (8 * K)) ζ l → 1 ≤ l → IsWallAt F τ W D K L A ζ (a • Z.1) G ((3 * L + 1) * ε) l := by
  obtain ⟨rfl, cE, le, half⟩ := h
  have pos p := (pr p).chain.z_nonneg
  have up (q : Many n P j) := le_mul_of_one_le_left (pos q.2) (one_le_pow₀ (n := j) q.1.one_le)
  have tube := isTube_congr (isTube_mono (fun _ => Grand.Chain.z_nonneg _) (fun q => (Grand.Chain.smul_z ..).trans_le (up q)) T.data.tube)
    (isWhole.div.2 dξ) (isWhole.div.2 dη) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).1) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).2) fun _ _ => rfl
  obtain ⟨H₀, cH, edge⟩ := exists_edge (Y := Y) tube.edge thom ⟨Many.convex (convex_z U) le_rfl, fun q => (pos _).trans (up q), Many.convex_snd concavity⟩ C K
  obtain ⟨H₁, d₁, w₁⟩ := tube.weighs
  obtain ⟨H₂, d₂, w₂⟩ := tube.weighs_inf
  let π := T.copies f hY s
  have pz : 0 ≤ fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z := fun q => (pos _).trans (up q)
  choose X sub count zero using fun i => exists_negligible (Y := Y) (D := E ⊔ 0) (e := (π.patches Θ).e i) (w := (π.patches Θ).w i) (E := (π.patches Θ).G i)
    le_sup_right (fun _ => tube.edge.nonneg _) (fun _ => min_le_left ..) (fun _ => π.abs_le i _)
    (fun p ne => min_le_min_left _ (by
      have a := T.data.band _ (f.support i _ ne); have b := le_min_iff.1 (tube.edge.nonneg (π.φ i p))
      exact sub_le_iff_le_add'.2 ((mul_max_of_nonneg _ _ zero_le_two).trans_le (max_le ((half p).trans (max_le a.2 (add_nonneg b.1 b.2)))
        ((mul_zero _).trans_le (add_nonneg b.1 b.2))))))
    ((π.copy i).div tube.div.1) ((π.copy i).div tube.div.2) ((π.copy i).div tube.edge.div) fun u du pu le => by
      obtain ⟨v, dv, e⟩ := exists_ratio (hY.div.1 ((π.copy i).div (inf_div tube.div.1 tube.div.2))) (hY.div.1 ((π.copy i).div (π.div i))) (hY.div.1 du) pu 1
      convert hY.div.2 dv using 1
      exact funext fun p => (mul_comm ..).trans (e p _ (π.abs_le i _) (le p) (mul_comm ..)).symm
  have copies {v} (d : v ∈ (whole (Many n P j)).Div) := eventually_tame hY (Set.range_subset_iff.2 fun i => (π.copy i).div d) (Set.countable_range _)
  filter_upwards [eventually_tame hY (Set.iUnion_subset sub) (Set.countable_iUnion count), copies (Space.mem_div cH), copies (add_mem d₁ d₂), copies tube.edge.div,
    eventually_dominatesDeepParts hY (convex_z U).isDivisor cE le] with H tame t₀ t₁ tG kinks F ez eH eC m q Z τ V Φ ζ a B sound pt steps near pa L A G one pA flat inside _ _ small fades first
  refine isWallAt sound pt steps near pa pK one pA (kinks _ ez eH) flat inside (fun i => ?_) small fades first
  let S := data A sound pK one
  obtain ⟨e, pe, -, ee⟩ := π.fibre i
  replace ee := ee.trans (congrArg (e • ·) ez.symm)
  have dG := neg_mem_iff.1 (Space.mem_div flat.concave)
  have tiny : S.Tiny (KilledByDominatedDivisor · 1 ((π.patches Θ).G i)) ((π.patches Θ).Θ i) := fun q a p =>
    (S.infinity (sound.bounded i).mem (sound.edge i).1 sound.band.concave sound.depth.2 (pt.decay i) q a p).mono fun x h _ _ t _ on =>
      h t ⟨⟨on.1.1, on.2.mono fun p _ => sub_le_self _ (mul_nonneg x.l.cast_nonneg (F.nonneg p)), fun _ k _ => (on.1.2.inherits k).liesOn⟩, on.2⟩
  have := local_to_sheaf_const_pos (wider F)
  refine zero i (S := S) rfl sound.tame (Set.iUnion_subset_iff.1 (tame _ eH) i)
    ⟨⟨tG _ eH ⟨i, rfl⟩, fun _ => tube.edge.nonneg _, (sound.bounded i).mem, tiny, edge S (π.copy i) pe ee rfl eC rfl (t₀ _ eH ⟨i, rfl⟩) tiny⟩,
      ⟨_, t₁ _ eH ⟨i, rfl⟩, fun σ lip le => ?_⟩, _, by positivity, (sound.deepNorm pt i).mono fun _ h s long _ => Eventually.mono (h s long) fun l h _ _ t _ on =>
        h t ⟨on.2.mono fun p _ => sub_le_self _ (mul_nonneg l.cast_nonneg (F.nonneg p)), on.2⟩⟩ flat.concave
    (cls_eq_zero.1 (Space.cls_flat (flat.flat.mono fun p q => show 0 < G p + 0 from add_pos_of_pos_of_nonneg q le_rfl) (Setup.tame_div sound.tame)))
    fun q a p => (S.tiny_liesOn_wall (sound.tidy.bounded_cycle i).mem dG flat.concave sound.depth.2
      (fun q => ((sound.based_decay pt i q).and (eventually_ge_atTop 1)).mono fun _ h U _ level amid => by
        simpa [cls_X_sup_zero_eq_zero sound flat level h.2 amid] using! (h.1 U level).choose_spec.2) q a p).mono fun x h _ _ t _ on => h t ⟨⟨on.1.1, on.1.2, fun _ _ => id⟩, on.2⟩
  let w : Weight _ := .mk _ (((lip.comp ((f.gentle i).smooth.of_le one_le_two).locallyLipschitz).min_const 1).max_const (-1))
  have one (x) : |w x| ≤ 1 := abs_le.2 ⟨le_max_right .., max_le (min_le_right ..) (by simp)⟩
  have eq (p) : w (T.data.g (π.φ i p)) = σ ((π.patches Θ).w i p) := (congrArg (max · _) (min_eq_left (abs_le.1 (le p)).2)).trans (max_eq_left (abs_le.1 (le p)).1)
  have null (x) : (0 : Weight (Tests.Flat.Label n)) x = 0 := rfl
  exact ⟨(near_copy (π.copy i) pe F.nonneg ee (Data.near_add (w₁ w one) (w₂ 0 (by simp [null])))).congr fun p q => ⟨q, by
      simp only [Function.comp, Pi.add_apply, weigh, eq, null, zero_mul, add_zero]; exact add_right_comm ..⟩,
    (near_copy (π.copy i) pe F.nonneg ee (Data.near_add (w₁ 0 (by simp [null])) (w₂ w one))).congr fun p q => ⟨q, by
      simp only [Function.comp, Pi.add_apply, weigh, eq, null, zero_mul, add_zero]; exact add_assoc ..⟩⟩

end FormsAsCovers.Infinity.True.Wall
