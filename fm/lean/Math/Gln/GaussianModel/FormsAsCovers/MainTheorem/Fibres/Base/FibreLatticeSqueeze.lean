import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.CrossingOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.BandOrder

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.GraphMeasures Real Filter Topology MeasureTheory NumberField
open GaussianFoundations.Ideles (Place)
open Grand.Limit (Divisors units)

section
variable {Y : GaussianFoundations.Flow} {𝒯 : AddSubmonoid (Y → ℝ)} {g Q : Y → ℝ} {η r : ℝ}

theorem Off.mono (h : Off g) (a : Profile Q) (l : Q ≤ g) : Off Q := ⟨a, fun m => h.2 (closure_mono (fun y (z : Q y ≠ 0) (e : g y = 0) => z (((l y).trans_eq e).antisymm (a.1 y))) m)⟩

theorem Off.add (h : Off g) (k : Off Q) : Off (g + Q) := ⟨h.1.add k.1, fun m => (tsupport_add _ _ m).elim h.2 k.2⟩

theorem Off.smul (h : Off g) (p : 0 ≤ η) : Off (η • g) := ⟨h.1.smul p, fun m => h.2 (tsupport_smul_subset_right (fun _ => η) g m)⟩

theorem Early.off (h : Early r g) (a : Profile g) (p : 0 < r) : Off g :=
  ⟨a, notMem_tsupport_iff_eventuallyEq.2 (((Y.continuous_pos.tendsto 1).eventually_le_const (by simpa)).mono fun _ => h.3)⟩

theorem Off.exists_one (h : Off g) : ∃ ω, Off ω ∧ ω ≤ 1 ∧ ∀ y ∈ tsupport g, ω y = 1 :=
  let ⟨ω, one, k, sub, range⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen h.compact isOpen_compl_singleton (Set.subset_compl_singleton_iff.2 h.2)
  ⟨ω, ⟨⟨(range · |>.1), ω.2, k⟩, (sub · rfl)⟩, (range · |>.2), fun _ m => one m⟩

theorem exists_under (h : IsDenseProfileMonoid 𝒯) (a : Profile g) (p : 0 < η) : ∃ Q ∈ 𝒯, Q ≤ g ∧ (∀ y, g y ≤ Q y + η) ∧ ∀ y ∈ tsupport Q, Q y + η / 2 ≤ g y := by
  have := a.2
  have k {t : ℝ} (p : 0 ≤ t) : Profile fun y => max (g y - t) 0 := ⟨by simp, by fun_prop, a.3.comp_left (g := fun x => max (x - t) 0) (by simpa)⟩
  have sub {t} {Q : Y → ℝ} (z : 0 ≤ Q) (l : ∀ y, Q y ≤ max (g y - t) 0) : ∀ y ∈ tsupport Q, t ≤ g y :=
    closure_minimal (t := {y | t ≤ g y}) (fun y n => le_of_lt (by simpa using ((z y).lt_of_ne' n).trans_le (l y))) (isClosed_le continuous_const a.2)
  obtain ⟨Q, m, lo, hi⟩ := h.between (k p.le) (k (half_pos p).le) fun y i => by have := sub (k p.le).1 (fun _ => le_rfl) y i; clear * - this p; grind
  refine ⟨Q, m, fun y => (hi y).trans (max_le (by linarith) (a.1 y)), fun y => sub_le_iff_le_add.1 (le_of_max_le_left (lo y)), fun y i => ?_⟩
  exact le_sub_iff_add_le.1 ((hi y).trans (max_le le_rfl (sub_nonneg.2 (sub (h.1 m).1 hi y i))))

theorem exists_thin (h : IsDenseProfileMonoid 𝒯) {σ} {p : Y × ℝ → Prop} (k : ∀ᶠ x in 𝓝 (σ, 0), p x) : ∃ φ ∈ 𝒯, 0 < φ σ ∧ ∀ x ∈ tsupport φ, p (x, φ x) := by
  obtain ⟨ε, e, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 k
  obtain ⟨φ, m, -, lo, hi⟩ := exists_under h (g := fun x => max (ε - dist x σ) 0)
    ⟨by simp, by fun_prop, .intro (isCompact_closedBall σ ε) fun x n => by simpa using le_of_not_ge n⟩ (half_pos e)
  refine ⟨φ, m, by linarith [le_of_max_le_left (lo σ), dist_self σ], fun x i => k ?_⟩
  have a := hi x i; have b := (h.1 m).1 x; have c := dist_nonneg (x := x) (y := σ)
  simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq]; clear * - a b c e; grind

end

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {g ω ψ Q : flow Γ → ℝ} (𝒯 : AddSubmonoid (flow Γ → ℝ)) {A B : L'.Place → ℝ} {η : ℝ} {P : Type}
  (c : P → Chain n) (τ : P → (flow Γ → ℝ) →ₗ[ℝ] ℝ) (w : P → (L'.Place → ℝ) →ₗ[ℝ] ℝ) (𝔭 : Place (Fld n))

def degree (Q : flow Γ → ℝ) : ℝ := ∫ v in {v | 0 < prime R 𝔭 v}, cross R Q v

def under : Set (L'.Place → ℝ) := {A ∈ gens R 𝒯 | ∃ m : ℕ, A ≤ (m : ℝ) • prime R 𝔭}

variable (n) in
def pair (A : L'.Place → ℝ) : (P → ℝ) × ℝ := ((w · A), fdeg n * ∫ v, A v)

def fibres : Submodule ℚ ((P → ℝ) × ℝ) := .span ℚ (pair n w '' under R 𝒯 𝔭)

structure Sharp [Divisors P] [IsPrincipalIdealRing (𝓞 (Fld n))] : Prop extends Lies c τ where
  le : legField L n ≤ N.field
  supply : IsDenseProfileMonoid 𝒯
  countable : Countable 𝒯
  rules (p) : IsSharp R 𝒯 (c p) (τ p) (w p)
  unit {A : L'.Place → ℝ} : A ∈ gens R 𝒯 → (fun p => w p A - (∫ v, A v) * (c p).z) ∈ units P

variable {R 𝒯 c τ w 𝔭}

theorem cross_smul (v) : cross R (η • Q) v = η * cross R Q v := by
  rw [cross, cross, ← integral_const_mul]; congr 1
  exact funext (forall_inv (Γ := Γ) (by simp [mul_left_comm]) fun _ m => by simp [band_inv_eq_zero_of_notMem Γ _ m])

theorem cross_le (a : Off Q) (b : Off g) (o : Off ω) (l : ∀ y, Q y ≤ g y + η * ω y) (v) : cross R Q v ≤ cross R g v + η * cross R ω v := by
  have i {Q : flow Γ → ℝ} (a : Off Q) := (R.curve.radon_κ v).integrable a.within
  simp only [cross, ← integral_const_mul, ← integral_add (i b) ((i o).const_mul η)]
  exact integral_mono (i a) ((i b).add ((i o).const_mul η)) (forall_inv (Γ := Γ) (fun y => by simp only [Fast.band_inv_incl_eq_finrank_mul]; grw [l y]; linarith)
    fun _ m => by simp [band_inv_eq_zero_of_notMem Γ _ m])

theorem degree_le (a : Off Q) (b : Off g) (o : Off ω) (l : ∀ y, Q y ≤ g y + η * ω y) : degree R 𝔭 Q ≤ degree R 𝔭 g + η * degree R 𝔭 ω := by
  have i {Q : flow Γ → ℝ} (a : Off Q) := (a.stable (R := R)).integrable.restrict (s := {v | 0 < prime R 𝔭 v})
  simp only [degree, ← integral_const_mul, ← integral_add (i b) ((i o).const_mul η)]
  exact integral_mono (i a) ((i b).add ((i o).const_mul η)) (cross_le a b o l)

theorem tendsto_degree (a : Off Q) : Tendsto (fun m : ℕ => ∫ v, (cross R Q ⊓ (m : ℝ) • prime R 𝔭) v) atTop (𝓝 (degree R 𝔭 Q)) := by
  have z (v) : 0 ≤ cross R Q v := integral_nonneg a.within.3
  have i := (a.stable (R := R)).integrable
  rw [degree, ← integral_indicator (measurableSet_lt measurable_const (Places.measurable_order _))]
  refine tendsto_integral_of_dominated_convergence _ (fun m => (i.inf ((Places.integrable_order _).smul (m : ℝ))).1) i (fun m => .of_forall fun v =>
    (abs_of_nonneg (le_min (z v) (mul_nonneg m.cast_nonneg (Places.order_nonneg ..)))).trans_le (min_le_left ..)) (.of_forall fun v => tendsto_nhds_of_eventually_eq ?_)
  obtain e | l := (show 0 ≤ prime R 𝔭 v from Places.order_nonneg ..).eq_or_lt'
  · simp [e, z]
  · exact ((tendsto_natCast_atTop_atTop.atTop_mul_const l).eventually_ge_atTop (cross R Q v)).mono fun m k => by simpa [l]

theorem prime_under : prime R 𝔭 ∈ under R 𝒯 𝔭 := ⟨prime_mem 𝔭, 1, by simp⟩

theorem cross_under (k : Q ∈ 𝒯) (a : Off Q) (m : ℕ) : cross R Q ⊓ (m : ℝ) • prime R 𝔭 ∈ under R 𝒯 𝔭 :=
  ⟨inf_gens (cross_mem k a) (nsmul_gens m (prime_mem 𝔭)), m, inf_le_right⟩

theorem add_under : A ∈ under R 𝒯 𝔭 → B ∈ under R 𝒯 𝔭 → A + B ∈ under R 𝒯 𝔭 := fun ⟨a, m, l⟩ ⟨b, m', k⟩ =>
  ⟨add_gens a b, m + m', by simpa only [Nat.cast_add, add_smul] using add_le_add l k⟩

theorem inf_under (a : A ∈ under R 𝒯 𝔭) (b : B ∈ under R 𝒯 𝔭) : A ⊓ B ∈ under R 𝒯 𝔭 := ⟨inf_gens a.1 b.1, a.2.imp fun _ => inf_le_of_left_le⟩

theorem smul_under {q : ℚ} (p : 0 ≤ q) : A ∈ under R 𝒯 𝔭 → (q : ℝ) • A ∈ under R 𝒯 𝔭 := fun ⟨a, m, l⟩ =>
  ⟨smul_gens p a, ⌈(q : ℝ) * m⌉₊, fun v => by have : 0 ≤ prime R 𝔭 v := Places.order_nonneg ..; dsimp; grw [← Nat.le_ceil, l v, mul_assoc]; rfl⟩

namespace Sharp
variable [Divisors P] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (h : Sharp R 𝒯 c τ w)
include h

theorem integrable (a : A ∈ under R 𝒯 𝔭) : Integrable A := (stable_gens h.le a.1).integrable

theorem pair_add (a : A ∈ under R 𝒯 𝔭) (b : B ∈ under R 𝒯 𝔭) : pair n w (A + B) = pair n w A + pair n w B := by
  ext <;> simp [pair, integral_add (h.integrable a) (h.integrable b), mul_add]

theorem exists_sub {x} (m : x ∈ fibres R 𝒯 w 𝔭) : ∃ A ∈ under R 𝒯 𝔭, ∃ B ∈ under R 𝒯 𝔭, pair n w A - pair n w B = x := by
  have smul (q : ℚ) (A) : pair n w ((q : ℝ) • A) = q • pair n w A := by ext <;> simp [pair, integral_const_mul, Rat.smul_def, mul_left_comm]
  induction m using Submodule.span_induction with
  | zero => exact ⟨_, prime_under, _, prime_under, sub_self _⟩
  | mem _ m => obtain ⟨A, a, rfl⟩ := m; exact ⟨_, add_under a a, _, a, by simp [h.pair_add a a]⟩
  | add _ _ _ _ x y =>
    obtain ⟨⟨_, a, _, b, rfl⟩, _, a', _, b', rfl⟩ := And.intro x y
    exact ⟨_, add_under a a', _, add_under b b', by rw [h.pair_add a a', h.pair_add b b']; abel⟩
  | smul q _ _ x =>
    obtain ⟨_, a, _, b, rfl⟩ := x
    obtain p | p := le_total 0 q
    · exact ⟨_, smul_under p a, _, smul_under p b, by rw [smul, smul, smul_sub]⟩
    · exact ⟨_, smul_under (neg_nonneg.2 p) b, _, smul_under (neg_nonneg.2 p) a, by rw [smul, smul]; module⟩

theorem nonneg_order (a : A ∈ gens R 𝒯) (p) : 0 ≤ w p A := by simpa using (h.rules p).mono (nsmul_gens 0 a) a (by simpa using (stable_gens h.le a).nonneg)

variable [NeZero n] [RankOne n]

theorem below (a : A ∈ under R 𝒯 𝔭) : Tests.Below (w · A) (leg c 𝔭) := by
  obtain ⟨a, m, l⟩ := a
  have : 0 < step 𝔭 := GraphBandOrders.step_pos
  refine ⟨m / step 𝔭, by positivity, fun p => ?_⟩
  grw [abs_of_nonneg (h.nonneg_order a p), (h.rules p).mono a (nsmul_gens m (prime_mem 𝔭)) (.of_forall l), map_smul, (h.rules p).prime, leg]
  exact le_of_eq (by dsimp; field_simp)

theorem order_inf (a : A ∈ under R 𝒯 𝔭) (b : B ∈ under R 𝒯 𝔭) (p) : w p (A ⊓ B) = min (w p A) (w p B) := by
  obtain z | z := (leg_nonneg c 𝔭 p).eq_or_lt'
  · have k {A} (a : A ∈ under R 𝒯 𝔭) : w p A = 0 := (h.below a).elim fun _ l => by simpa [z] using l.2 p
    rw [k a, k b, k (inf_under a b), min_self]
  · exact (h.rules p).inf _ a.1 _ b.1 (sharp_of_leg z)

theorem areFibres (𝔭) : AreFibres c 𝔭 (fibres R 𝒯 w 𝔭) where
  countable := have := h.countable; have k : (under R 𝒯 𝔭).Countable := (Set.countable_range _).mono (Set.sep_subset ..)
    ((k.image2 k (pair n w · - pair n w ·)).mono fun _ => h.exists_sub).to_subtype
  mem := Submodule.subset_span ⟨step 𝔭 • prime R 𝔭, ⟨⟨.of (.inl (.inr 𝔭)), rfl⟩, ⌈step 𝔭⌉₊, fun _ => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Places.order_nonneg ..)⟩, by
    have := (integral_const_mul ..).symm.trans (Link.integral_spot R (some 𝔭))
    ext
    · simp [pair, (h.rules _).prime, leg, mul_comm]
    · exact (congrArg _ (integral_const_mul ..)).trans ((mul_left_comm ..).trans ((congrArg _ this).trans (mul_one _)))⟩
  unit m := by
    obtain ⟨A, a, B, b, rfl⟩ := h.exists_sub m
    have := Link.field_degree_pos (n := n)
    convert sub_mem (h.unit a.1) (h.unit b.1) using 2; dsimp [pair]; field_simp; ring
  below m := by obtain ⟨A, a, B, b, rfl⟩ := h.exists_sub m; exact (h.below a).add ((h.below b).mono fun _ => (abs_neg _).le)
  inf m m' := by
    obtain ⟨⟨A, a, B, b, rfl⟩, A', a', B', b', rfl⟩ := And.intro (h.exists_sub m) (h.exists_sub m')
    have x := add_under a b'; have y := add_under a' b
    have mem {A} (a : A ∈ under R 𝒯 𝔭) : pair n w A ∈ fibres R 𝒯 w 𝔭 := Submodule.subset_span ⟨A, a, rfl⟩
    have le {C} (m : C ∈ under R 𝒯 𝔭) (l : (A + B') ⊓ (A' + B) ≤ C) : (pair n w ((A + B') ⊓ (A' + B))).2 ≤ (pair n w C).2 :=
      mul_le_mul_of_nonneg_left (integral_mono (h.integrable (inf_under x y)) (h.integrable m) l) (by simp)
    refine ⟨(pair n w ((A + B') ⊓ (A' + B)) - (pair n w B + pair n w B')).2, ?_, ?_⟩
    · have u := le x inf_le_left; have v := le y inf_le_right
      rw [h.pair_add a b'] at u; rw [h.pair_add a' b] at v
      simp only [Prod.snd_sub, Prod.snd_add, le_min_iff] at u v ⊢; constructor <;> linarith
    · refine Set.mem_of_eq_of_mem ?_ (sub_mem (mem (inf_under x y)) (add_mem (mem b) (mem b')))
      refine Prod.ext (funext fun p => ?_) rfl
      simp only [pair, Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply, Pi.inf_apply, h.order_inf x y, map_add, ← min_sub_sub_right]; congr 1 <;> ring

variable {σ : flow Γ} (a : Profile ψ) (b : Off g) (eq : ∀ y, exp ((flow Γ).pos σ) * g y = ψ (y * σ))
include a b eq

theorem exists_lower : ∃ ω, Off ω ∧ ∀ η > 0, ∃ Q ∈ 𝒯, Off Q ∧ Q ≤ g ∧ (∀ y, g y ≤ Q y + η * ω y) ∧
    ∀ m : ℕ, ∀ᶠ p in h.deep 𝔭 σ, w p (cross R Q ⊓ (m : ℝ) • prime R 𝔭) ≤ τ p ψ := by
  obtain ⟨ω, o, -, one⟩ := b.exists_one
  refine ⟨ω, o, fun η e => ?_⟩
  obtain ⟨Q, mQ, le, lo, hi⟩ := exists_under h.supply b.1 e
  obtain ⟨χ, mχ, le', lo', -⟩ := exists_under h.supply a (η := exp ((flow Γ).pos σ) * (η / 4)) (by positivity)
  have q := b.mono (h.supply.1 mQ) le; have := q.continuous; have := (h.supply.1 mχ).2
  obtain ⟨φ, mφ, pos, lt⟩ := exists_thin h.supply (σ := σ) (p := fun x => ∀ y ∈ tsupport Q, x.2 + exp ((flow Γ).pos x.1) * Q y < χ (y * x.1)) <|
    q.compact.eventually_forall_of_forall_eventually fun y i => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
      dsimp only; nlinarith [lo' (y * σ), eq y, hi y i, exp_pos ((flow Γ).pos σ)])
  refine ⟨Q, mQ, q, le, fun y => ?_, fun m => ?_⟩
  · by_cases i : y ∈ tsupport g
    · simpa [one y i] using lo y
    · exact (image_eq_zero_of_notMem_tsupport i).trans_le (add_nonneg (q.nonneg y) (mul_nonneg e.le (o.nonneg y)))
  filter_upwards [h.deep_finite 𝔭 σ, h.deep_lt 𝔭 (h.supply.1 mφ) pos m] with p fin l
  rw [(h.rules p).inf _ (cross_mem mQ q) _ (nsmul_gens m (prime_mem 𝔭)) fin.2.1, map_smul, (h.rules p).prime]
  exact (min_le_min_left _ l.le).trans ((h.rules p).lower ⟨φ, mφ⟩ ⟨χ, mχ⟩ ⟨Q, mQ⟩ q lt fin.2 |>.trans (h.mono (h.supply.1 mχ).mild a.mild le'))

theorem exists_upper {r} (early : Early r ψ) (far : (flow Γ).pos σ < r) : ∃ ω, Off ω ∧ ∀ η > 0, ∃ Q ∈ 𝒯, Off Q ∧ g ≤ Q ∧ (∀ y, Q y ≤ g y + η * ω y) ∧
    ∀ᶠ m : ℕ in atTop, ∀ᶠ p in h.deep 𝔭 σ, τ p ψ ≤ w p (cross R Q ⊓ (m : ℝ) • prime R 𝔭) := by
  obtain ⟨ω, o, -, one⟩ := b.exists_one
  obtain ⟨ω', o', -, one'⟩ := (b.add o).exists_one
  refine ⟨_, o.add o', fun η e => ?_⟩
  have s := exp_pos ((flow Γ).pos σ); have k := b.add (o.smul e.le)
  obtain ⟨Q, mQ, le, lo, -⟩ := exists_under h.supply (k.add (o'.smul e.le)).1 (half_pos e)
  obtain ⟨χ, mχ, -, lo', hi⟩ := exists_under h.supply ((k.1.right σ⁻¹).smul s.le) (mul_pos s e)
  have q := (k.add (o'.smul e.le)).mono (h.supply.1 mQ) le; have := q.continuous; have := (h.supply.1 mχ).2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at lo lo' hi
  obtain ⟨φ, mφ, pos, lt⟩ := exists_thin h.supply (σ := σ) (p := fun x => ∀ y ∈ tsupport χ, x.2 + χ y < exp ((flow Γ).pos x.1) * Q (y * x.1⁻¹)) <|
    (h.supply.1 mχ).3.eventually_forall_of_forall_eventually fun y i => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
      have x := hi y i; have z := (h.supply.1 mχ).1 y; have l := lo (y * σ⁻¹)
      rw [one' _ (subset_closure fun n => by
        obtain ⟨u, v⟩ := (add_eq_zero_iff_of_nonneg (b.nonneg _) (o.nonneg _)).1 n
        rw [u, v] at x; nlinarith)] at l
      dsimp only; nlinarith)
  have top : ψ ≤ χ := (mul_right_surjective σ).forall.2 fun y => by
    have l := lo' (y * σ)
    rw [mul_inv_cancel_right] at l; rw [← eq]
    by_cases i : y ∈ tsupport g
    · rw [one y i] at l; linarith
    · simpa [image_eq_zero_of_notMem_tsupport i] using (h.supply.1 mχ).1 _
  refine ⟨Q, mQ, q, fun y => ?_, fun y => (le y).trans_eq (by dsimp; ring), ?_⟩
  · by_cases i : y ∈ tsupport g
    · nlinarith [lo y, one y i, o'.nonneg y]
    · exact (image_eq_zero_of_notMem_tsupport i).trans_le (q.nonneg y)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.deep_le 𝔭 early far)] with m small
  filter_upwards [h.deep_finite 𝔭 σ, h.deep_lt 𝔭 (h.supply.1 mφ) pos m, small] with p fin l small
  rw [(h.rules p).inf _ (cross_mem mQ q) _ (nsmul_gens m (prime_mem 𝔭)) fin.2.1, map_smul, (h.rules p).prime]
  exact le_min ((le_min ((le_of_abs_le small).trans l.le) (h.mono a.mild (h.supply.1 mχ).mild top)).trans
    ((h.rules p).upper ⟨φ, mφ⟩ ⟨χ, mχ⟩ ⟨Q, mQ⟩ q lt fin.2)) (le_of_abs_le small)

omit b eq

theorem squeeze (𝔭) (early : Early ((flow Γ).pos σ + 1) ψ) {δ : ℝ} (pos : 0 < δ) : ∃ J ∈ fibres R 𝒯 w 𝔭, ∃ J' ∈ fibres R 𝒯 w 𝔭,
    (∀ a ∈ ({J.2, J'.2} : Set ℝ), |a - fdeg n * exp (-(flow Γ).pos σ) * degree R 𝔭 fun y => ψ (y * σ)| ≤ δ) ∧ ∀ᶠ p in h.deep 𝔭 σ, J.1 p ≤ τ p ψ ∧ τ p ψ ≤ J'.1 p := by
  have b := ((early.move σ).off (a.right σ) (by simp)).smul (exp_pos (-(flow Γ).pos σ)).le
  have eq (y) : exp ((flow Γ).pos σ) * (exp (-(flow Γ).pos σ) • fun y => ψ (y * σ)) y = ψ (y * σ) := by simp [exp_neg]
  rw [mul_assoc, show exp _ * degree R 𝔭 _ = degree R 𝔭 (exp (-(flow Γ).pos σ) • fun y => ψ (y * σ)) by simp only [degree, cross_smul, integral_const_mul]]
  generalize exp (-(flow Γ).pos σ) • (fun y => ψ (y * σ)) = g at b eq
  obtain ⟨⟨ω, o, lower⟩, ω', o', upper⟩ := And.intro (h.exists_lower (𝔭 := 𝔭) a b eq) (h.exists_upper (𝔭 := 𝔭) a b eq early (lt_add_one _))
  have d := Link.field_degree_pos (n := n)
  obtain ⟨⟨η, e, small⟩, η', e', small'⟩ := And.intro (exists_pos_mul_lt (div_pos pos d) (degree R 𝔭 ω)) (exists_pos_mul_lt (div_pos pos d) (degree R 𝔭 ω'))
  obtain ⟨⟨Q, k, q, x, y, lower⟩, Q', k', q', x', y', upper⟩ := And.intro (lower η e) (upper η' e')
  have near {Q} (q : Off Q) (l : |degree R 𝔭 Q - degree R 𝔭 g| < δ / fdeg n) :
      ∀ᶠ m : ℕ in atTop, |(pair n w (cross R (Γ := Γ) Q ⊓ (m : ℝ) • prime R 𝔭)).2 - fdeg n * degree R 𝔭 g| ≤ δ :=
    (((tendsto_degree q).sub_const _).abs.eventually_le_const l).mono fun m l => by rwa [pair, ← mul_sub, abs_mul, abs_of_pos d, ← le_div_iff₀' d]
  have mono {Q g : flow Γ → ℝ} (q : Off Q) (b : Off g) (l : Q ≤ g) := degree_le (R := R) (𝔭 := 𝔭) (η := 0) q b b (by simpa using! l)
  obtain ⟨m, upper, u, v⟩ := (upper.and ((near q (abs_lt.2 (by constructor <;> linarith [mono q b x, degree_le (R := R) (𝔭 := 𝔭) b q o y, div_pos pos d]))).and
    (near q' (abs_lt.2 (by constructor <;> linarith [mono b q' x', degree_le (R := R) (𝔭 := 𝔭) q' b o' y', div_pos pos d]))))).exists
  exact ⟨_, Submodule.subset_span ⟨_, cross_under k q m, rfl⟩, _, Submodule.subset_span ⟨_, cross_under k' q' m, rfl⟩,
    Set.forall_mem_insert.2 ⟨u, fun _ e => e ▸ v⟩, (lower m).and upper⟩

end Sharp
end FormsAsCovers.Summit.Cover
