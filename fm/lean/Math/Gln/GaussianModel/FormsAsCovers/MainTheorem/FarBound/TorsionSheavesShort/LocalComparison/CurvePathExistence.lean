import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.HalfBallCurves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Pencils

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales.Ball.Lens
open Filter Boxes
open Grand.Limit (Divisors IsConvex)
open Wild.Base (surface)

variable {P Q I E : Type} [Fintype I] [AddCommGroup E] {z V e e' : Q → ℝ} {graph : Q → ℂ} {𝒰 : Set (Q → ℝ)} {w : ℝ} {l : ℕ} {B : Ball z V graph 𝒰 w l} (L : B.Lens e e')
  (ord : E →+ Q → ℝ) (g : I → E) (a a' t : E)

structure Fibres : Prop where
  fills : L.Fills (ord <| g ·)
  units : 𝒰 ⊆ .range ord
  zeros (p) : max (ord a p) 0 = e p ∧ max (ord a' p) 0 = e' p ∧ max (ord t p) 0 = z p
  apart ⦃p⦄ : 0 < e p → 0 ≤ ord t p
  poles : ∃ C : ℕ, ∀ p, 0 < B.wide p → -ord a p ≤ C * z p ∧ -ord a' p ≤ C * z p
  legs : ∃ C : ℕ, ∀ p, 0 < e p → C * e p < V p → 4 * e p ≤ 5 * e' p

abbrev node : Bool ⊕ I → E := Sum.elim (cond · a a') g

variable {L ord g a a' t} (h : L.Fibres ord g a a' t)
include h

theorem Fibres.pull {ρ : P → Q} {val : E →+ P → ℝ} {τ : E → E} (eq : ∀ φ, val (τ φ) = ord φ ∘ ρ) : (L.pull ρ).Fibres val (τ <| g ·) (τ a) (τ a') (τ t) := by
  constructor <;> try simp only [eq]
  exacts [h.fills.imp fun _ => .imp_right (· <| ρ ·), fun _ ⟨_, m, e⟩ => let ⟨φ, k⟩ := h.units m; ⟨τ φ, by rw [eq, k]; exact e⟩, (h.zeros <| ρ ·), fun _ k => h.apart k,
    h.poles.imp fun _ h => (h <| ρ ·), h.legs.imp fun _ h => (h <| ρ ·)]

theorem Fibres.eventually_node : ∀ᶠ n in atTop, ∀ᶠ T in atTop, ∀ p, B.Ends e n T p → 0 < e p → ∀ i, e p ≤ 2 * ord (node g a a' i) p := by
  obtain ⟨⟨C, C0, fills⟩, A, legs⟩ := And.intro h.fills h.legs
  filter_upwards [L.eventually_near C] with n near
  filter_upwards [near, eventually_ge_atTop (A : ℝ), eventually_ge_atTop (C * (1 + C))] with T near x y p ends pos
  have deep := (ends.2.resolve_left fun k => (k.trans_le ((B.shape _ (by simp)).1 p)).ne' (L.apart pos)).2.1
  obtain ⟨first, second, -⟩ := h.zeros p
  replace legs := legs p pos (by grw [x]; exact deep)
  rintro ((_ | _) | i) <;> dsimp
  iterate 2 clear * - first second legs pos; grind
  replace fills := deep.trans_le (fills p (near p ends).2 i)
  grw [← y, L.apart pos, mul_assoc] at fills
  linarith [lt_of_mul_lt_mul_left fills C0.le]

theorem Fibres.vertical (i) : ∃ C : ℕ, ∀ p, 0 < B.wide p → -ord (node g a a' i) p ≤ C * z p := by
  obtain (_ | _) | i := i
  · exact h.poles.imp fun _ h => (h · · |>.2)
  · exact h.poles.imp fun _ h => (h · · |>.1)
  obtain ⟨C, C0, fills⟩ := h.fills
  refine ⟨⌈C⌉₊, fun p k => ?_⟩
  have z0 : 0 ≤ z p := L.nonneg.1 p
  have := pos_of_mul_pos_right (((mul_nonneg l.cast_nonneg z0).trans_lt (B.on k).2).trans_le (fills p (.inl k) i)) C0.le
  rw [show e p = 0 from (L.nonneg.2 p).eq_of_not_lt' ((k.trans_le ((B.shape _ (by simp)).1 p)).ne' <| L.apart ·)] at this
  grw [← Nat.le_ceil]; exact neg_le_iff_add_nonneg'.2 (by simpa using this.le)

theorem Fibres.exists_curves : ∃ u ∈ ord ⁻¹' L.units, ∃ q ∈ ord ⁻¹' L.units, ∀ j : ℕ, ∃ ψ ∈ AddSubgroup.closure {u, q, t},
    (∀ p, 0 < B.wide p → 0 < ord ψ p → ‖graph p - B.β‖ ≤ 1 / (j + 1)) ∧ ∀ᶠ n in atTop, ∃ v ∈ AddSubgroup.closure ({a, t} ∪ ord ⁻¹' L.units), ∀ᶠ T in atTop, ∀ᶠ c : ℝ in atTop,
      ∀ p, B.Ends e n T p → ord t p = z p ∧ 0 ≤ ord v p ∧ min (ord v p) (B.y n p) ≤ c * (z p + e p) ∧ ∀ i : Option I, B.y n p ≤ c * (ord v p + ord (i.elim ψ g) p) := by
  obtain ⟨C, poles⟩ := h.poles
  obtain ⟨_, mu, _, mq, all⟩ := h.fills.exists_units (φ := ord (a + (C + 1) • t))
  obtain ⟨⟨u, rfl⟩, q, rfl⟩ := And.intro (h.units (L.sub mu)) (h.units (L.sub mq))
  refine ⟨u, mu, q, mq, fun j => ?_⟩
  obtain ⟨k, M, narrow, _, mv, all⟩ := all (1 / (j + 1)) (by positivity)
  obtain ⟨v, rfl⟩ := h.units (L.sub mv)
  have fibre {p} (k : 0 < B.wide p ∨ 0 < e p) : ord t p = z p ∧ ord (a + (C + 1) • t) p ∈ Set.Icc (z p + e p) ((C + 1) * (z p + e p)) := by
    obtain ⟨x, -, y⟩ := h.zeros p
    have le : B.wide p ≤ z p := (B.shape _ (by simp)).1 p; have apart := h.apart (p := p); have off := L.apart (p := p); have pole := poles p
    have eq : ord t p = z p := by clear * - k y le apart; grind
    have : 0 ≤ C * e p := mul_nonneg C.cast_nonneg (L.nonneg.2 p)
    simp only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul _ (_ : ℝ), eq, Nat.cast_succ]; clear * - k x le off pole this; grind
  refine ⟨u - k • q - M • t, sub_mem (sub_mem (AddSubgroup.subset_closure (by simp)) (nsmul_mem (AddSubgroup.subset_closure (by simp)) _))
    (nsmul_mem (AddSubgroup.subset_closure (by simp)) _), fun p i pos => narrow p i (by simpa [(fibre (.inl i)).1] using pos), all.mono fun n ⟨b, all⟩ => ?_⟩
  refine ⟨v + b • (a + (C + 1) • t), add_mem (AddSubgroup.subset_closure (.inr mv)) (nsmul_mem (add_mem (AddSubgroup.subset_closure (by simp))
    (nsmul_mem (AddSubgroup.subset_closure (by simp)) _)) _), all.mono fun T all => (all (C + 1)).mono fun c all p ends => ?_⟩
  obtain ⟨eq, mem⟩ := fibre (ends.2.imp_right And.left)
  obtain ⟨x, y, old, new⟩ := all p ends mem
  rw [ord.map_add v, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  exact ⟨eq, x, y, Option.forall.2 ⟨by simpa using new _ eq.le, old⟩⟩

variable (ord) in
omit h in
def _root_.FormsAsCovers.Summit.Far.Boxes.AreCharts {J : Type} (C : Q → ℝ) (φ : J → E) (s : Finset J) : Prop := ∀ i p, 0 < C p → 0 ≤ ord (φ i) p ∧ (i ∈ s → C p ≤ ord (φ i) p)

set_option maxHeartbeats 1600000 in
theorem Fibres.exists_curve_path : ∃ (ψ v : ℕ → E) (u q : E), (∀ j, ψ j ∈ AddSubgroup.closure {u, q, t} ∧ ∀ p, 0 < B.wide p → 0 < ord (ψ j) p → ‖graph p - B.β‖ ≤ 1 / (j + 1)) ∧
    ∀ {P J₀ J : Type} [Graph.Meets 1 P] [Fintype J₀] [Fintype J] {M : Summit.Model P 2} (Y : M.Over) (ι : P → Q) {κ : ℝ} {slow A : P → ℝ} {φ₀ : J₀ → E} {φ : J → E} {s₀ s},
      letI val φ := ord φ ∘ ι
      (∀ φ, val φ ∈ Divisors.units P) → IsConvex (-V ∘ ι) → 0 < κ → IsPencil (surface Y ⊤) (κ • e ∘ ι) (z ∘ ι) → IsPencil (surface Y ⊤) (z ∘ ι) (κ • e ∘ ι) →
      IsConvex slow ∧ 0 ≤ slow ∧ (∀ p, 0 < V (ι p) → 0 < e (ι p) ∨ 0 < z (ι p) → slow p = 0) → IsConvex A ∧ 0 ≤ A ∧ (∀ p, 0 < z (ι p) → B.wide (ι p) = z (ι p) → A p = 0) →
      AreCharts ord (Finset.univ.inf' Finset.univ_nonempty (ord <| node g a a' ·)) φ₀ s₀ → (∀ i, ∃ C : ℕ, ∀ p, 0 < B.wide (ι p) → -val (φ₀ i) p ≤ C * z (ι p)) →
      AreCharts ord B.wide φ s →
      ∃ W, ∀ j, ∃ (R : Cross (surface Y ⊤) (z ∘ ι)) (X : Cross (surface Y ⊤) (κ • e ∘ ι)), R.Shares X ∧ (R.z = κ • e ∘ ι ∧ X.z = z ∘ ι) ∧ (slow ≤ R.A ∧ slow + A ≤ X.A) ∧
        X.width ∈ Set.Icc 0 W ∧ R.Takes (val <| φ₀ ·) s₀ (fun i : Option I => val (i.elim (ψ j) g)) (val (v j)) (val t) ∧
        X.Takes (val <| φ ·) s (fun i : Option I => val (i.elim (ψ j) g)) (val (v j)) (val t) ∧
        (∀ p, (0 < B.core (ι p) → z (ι p) ≤ X.U p) ∧ (0 < X.U p → 0 < V (ι p) ∧ (0 < z (ι p) → B.wide (ι p) = z (ι p)) ∧ (0 < e (ι p) → ∀ i, e (ι p) ≤ 2 * val (node g a a' i) p))) ∧
        ∀ 𝒞 : AddSubmonoid (P → ℝ), (∀ ⦃D E⦄, E ∈ 𝒞 → D ≤ E → D ∈ 𝒞) → slow ∈ 𝒞 → (V ∘ ι)⁻ ∈ 𝒞 → (∀ n, |B.y n ∘ ι| ∈ 𝒞) →
          (∀ φ ∈ {a, t} ∪ ord ⁻¹' L.units ∪ .range g ∪ .range φ₀, |val φ| ∈ 𝒞) → R.A ∈ 𝒞 := by
  obtain ⟨u, mu, q, mq, all⟩ := h.exists_curves
  choose ψ fixed narrow all using all
  choose n all node alone using fun j => ((all j).and (h.eventually_node.and L.alone)).exists
  choose v mv all using all
  refine ⟨ψ, v, u, q, fun j => ⟨fixed j, narrow j⟩, ?_⟩
  intro P J₀ J _ _ _ M Y ι κ slow A φ₀ φ s₀ s unit concavity κ0 first second slows poles charts₀ vertical charts
  have units : (· ∘ ι) '' 𝒰 ⊆ (Divisors.units P : Set (P → ℝ)) := by rintro _ ⟨_, m, rfl⟩; obtain ⟨φ, rfl⟩ := h.units m; exact unit φ
  obtain ⟨W, width⟩ := exists_width { B.pull ι with unit := (units <| (B.pull ι).unit ·), shape := fun C m => ((B.pull ι).shape C m).imp_right (.imp fun _ => .imp_left fun h => (units <| h ·)) }
    second.mem.1 second.nonneg.1
  refine ⟨W, fun j => ?_⟩
  obtain ⟨T, all, node⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const κ0).eventually ((all j).and (node j))).exists
  have pos {p} : 0 < (κ • e ∘ ι) p ↔ 0 < e (ι p) := mul_pos_iff_of_pos_left κ0
  obtain ⟨X, R, zX, zR, shares, lX, lR, ⟨k, bound⟩, on⟩ := exists_crosses (S := surface Y ⊤) id (B.pull ι) units concavity (n j) T (by
    obtain ⟨M, alone⟩ := alone j
    obtain ⟨N, N0, x, y⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop M).and ((tendsto_id.atTop_mul_const κ0).eventually_ge_atTop M))).exists
    exact ⟨N, fun p k deep => (alone _ (pos.1 k) (((mul_le_mul_of_nonneg_right y (pos.1 k).le).trans_eq (mul_assoc ..)).trans_lt deep)).trans
      (mul_le_mul_of_nonneg_right x ((mul_nonneg N0 k.le).trans deep.le))⟩) first second (fun _ => .rfl)
    (funext fun p => ((L.nonneg.2 (ι p)).eq_or_lt.elim (fun k => by simpa [← k] using L.nonneg.1 _) fun k => by simpa [L.apart k] using (pos.2 k).le))
    ⟨slows.1, slows.2.1, fun p x y => slows.2.2 p x (y.imp_left pos.1)⟩ poles
  have e0 p : 0 ≤ T * (κ * e (ι p)) := mul_nonneg T.cast_nonneg (first.nonneg.1 p)
  have under {p} (x : 0 < X.U p) : X.U p ≤ B.y (n j) (ι p) := le_of_add_le_of_nonneg_left ((on p).1 x).2.1 (e0 p)
  have wide {p} (x : 0 < X.U p) (y : 0 < z (ι p)) : 0 < B.wide (ι p) := y.trans_eq (((on p).1 x).2.2 y).symm
  have ends {p} (x : 0 < X.U p) (y : 0 < z (ι p) ∨ 0 < e (ι p)) : B.Ends e (n j) (T * κ) (ι p) :=
    ⟨x.trans_le (under x), y.imp (wide x) fun y => by rw [mul_assoc]; exact ⟨y, ((on p).1 x).1, (lt_add_of_pos_left _ x).trans_le ((on p).1 x).2.1⟩⟩
  have off {p} (k : 0 < z p) : e p = 0 := (L.nonneg.2 p).eq_of_not_lt' (k.ne' <| L.apart ·)
  have clears {f : P → ℝ} {r : ℝ} (r0 : 0 < r) (eq : ∀ p, 0 < f p → (0 < z (ι p) ∨ 0 < e (ι p)) ∧ r * (z (ι p) + e (ι p)) = f p) :
      Clears X.U f (fun i : Option I => ord (i.elim (ψ j) g) ∘ ι) (ord (v j) ∘ ι) (ord t ∘ ι) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually all, (tendsto_natCast_atTop_atTop.atTop_mul_const r0).eventually (all.and (eventually_ge_atTop 1))] with c a b p x y
    obtain ⟨t, v, -, kills⟩ := a _ (ends x (eq p y).1)
    rw [← (eq p y).2, ← mul_assoc]
    exact ⟨⟨(L.nonneg.1 _).trans t.ge, t.trans_le ((le_add_of_nonneg_right (L.nonneg.2 _)).trans (le_mul_of_one_le_left (add_nonneg (L.nonneg.1 _) (L.nonneg.2 _)) b.2))⟩, v,
      (min_le_min_left _ (under x)).trans (b.1 _ (ends x (eq p y).1)).2.2.1, fun i => (under x).trans (kills i)⟩
  have flat φ : IsConvex (-(ord φ ∘ ι)) := Divisors.unit_mem (neg_mem (unit φ))
  choose C vertical using vertical
  obtain ⟨R', X', r, x, both, tR, tX, cap⟩ := shares.exists_takes (φ₀ := fun i => ord (φ₀ i) ∘ ι) (φ := fun i => ord (φ i) ∘ ι) (s₀ := s₀) (s := s) .rfl
    (by rw [shares.band, zR, zX]; exact ⟨clears κ0 fun p k => ⟨.inr (pos.1 k), by simp [L.apart (pos.1 k)]⟩, clears one_pos fun p k => ⟨.inl k, by simp [off k]⟩⟩) (by
      rw [shares.band, zR, zX]
      refine ⟨(tendsto_natCast_atTop_atTop.eventually_ge_atTop (κ * 2)).mono fun c big p x y i => ?_, (eventually_ge_atTop 1).mono fun c big p x y i => ?_⟩
      · have le : e (ι p) / 2 ≤ Finset.univ.inf' Finset.univ_nonempty (ord <| Lens.node g a a' ·) (ι p) := by
          rw [Finset.inf'_apply]; exact Finset.le_inf' _ _ fun i _ => (div_le_iff₀' two_pos).2 (node _ (ends x (.inr (pos.1 y))) (pos.1 y) i)
        obtain ⟨u, v⟩ := charts₀ i _ ((half_pos (pos.1 y)).trans_le le)
        exact ⟨u, fun m => show κ * e (ι p) ≤ c * ord (φ₀ i) (ι p) by linear_combination κ * 2 * le.trans (v m) + ord (φ₀ i) (ι p) * big⟩
      obtain ⟨u, v⟩ := charts i _ (wide x y)
      exact ⟨u, fun m => ((((on p).1 x).2.2 y).ge.trans (v m)).trans (le_mul_of_one_le_left u (mod_cast big))⟩)
    ⟨flat _, fun _ => flat _, fun _ => flat _⟩ (fun _ => flat _) ⟨Finset.univ.sup C, by
      rw [zR, zX]; exact fun p x y => ⟨by simp [off y], fun i => (vertical i _ (wide x y)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ i))) y.le)⟩⟩
  refine ⟨R', X', both, ⟨r.2.trans zR, x.2.trans zX⟩, ⟨lR.trans r.3, lX.trans x.3⟩, ?_, tR, tX, ?_, fun 𝒞 down a b c d => ?_⟩
  · rw [Cross.width, x.band, (surface Y ⊤).comm, ← first.same, (surface Y ⊤).comm]
    exact width (n j) _ (by simpa using (show IsConvex _ from X.band.1).isDivisor.sub (show IsConvex _ from X.mem).isDivisor) X.U_nonneg (fun _ a b => wide b a) (on · |>.2)
  · rw [x.band]
    refine fun p => ⟨fun k => ?_, fun x => ⟨(e0 p).trans_lt ((on p).1 x).1, ((on p).1 x).2.2, fun y => node _ (ends x (.inr y)) y⟩⟩
    rw [(on p).2 ((k.trans_le ((B.shape _ (by simp)).1 _)).trans_eq (B.inside k).1.symm)]; exact le_max_of_le_left ((B.inside k).2 _)
  let G : AddSubgroup E := ⟨⟨⟨{φ | |ord φ ∘ ι| ∈ 𝒞}, fun a b => down (add_mem a b) (by rw [map_add]; exact fun _ => abs_add_le ..)⟩, down (zero_mem _) (by simp)⟩,
    fun a => down a (by rw [map_neg]; exact fun _ => (abs_neg _).le)⟩
  have old := (AddSubgroup.closure_le G).2 fun _ m => d _ (.inl (.inl m))
  have fibre {φ f} (m : φ ∈ G) (eq : ∀ p, max (ord φ p) 0 = f p) : f ∘ ι ∈ 𝒞 := down m fun _ => (eq _).ge.trans (max_le (le_abs_self _) (abs_nonneg _))
  have me : κ • e ∘ ι ∈ 𝒞 := down (nsmul_mem (fibre (d _ (by simp)) (h.zeros · |>.1)) ⌈κ⌉₊) (by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_le_smul_of_nonneg_right (Nat.le_ceil _) fun _ => L.nonneg.2 _)
  exact cap 𝒞 down ⟨down (nsmul_mem (add_mem (add_mem (add_mem (add_mem (fibre (d _ (by simp)) (h.zeros · |>.2.2)) me) a) (c _)) b) k) bound,
    down (c (n j)) (shares.band ▸ fun p => (le_or_gt _ 0).elim (·.trans (abs_nonneg _)) (under · |>.trans (le_abs_self _))), zR ▸ me⟩ (old (mv j)) (fun i => d _ (.inr ⟨i, rfl⟩))
    (Option.forall.2 ⟨old (AddSubgroup.closure_mono (Set.insert_subset (.inr mu) (Set.pair_subset (.inr mq) (by simp))) (fixed j)), fun i => d _ (.inl (.inr ⟨i, rfl⟩))⟩)

end FormsAsCovers.Summit.Far.Scales.Ball.Lens
