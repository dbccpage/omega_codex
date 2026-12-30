import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.SecondEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.Existence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal LatticeTranslates
open Subquotient₃ (ScaledKernel)
open Second (cover native IsSound IsBaseLattice)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

theorem eventually_uniform {α : Type} {β : α → Type*} {F : Filter α} {p : ∀ a, β a → Prop}
    (k : ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃a : I → α⦄, Tendsto a l F → ∀ x : ∀ i, β (a i), ∀ᶠ i in l, p _ (x i)) : ∀ᶠ a in F, ∀ x, p a x :=
  (eventually_comap.1 (k (a := fun a : {a // ∃ x, ¬ p a x} => a.1) tendsto_comap (·.2.choose))).mono fun a h x => by_contra fun n =>
    have bad : ∃ x, ¬ p a x := ⟨x, n⟩; bad.choose_spec (h ⟨a, bad⟩ rfl)

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)}
  {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t a₀ : ℝ} (f : ScaledKernel κ t) (H : (convex P).Convex) (θ α : ℝ) (m ε : ℝ≥0) {l : Filter I}

theorem full_hull {A : Native X} (L : A.Limit) (V D) : L.host.Full (L.hull V D) := fun b =>
  spanned_keeps (F := X.self.wide) (w := L.w) (Summit.Model.Over.wideSec_mono (sub_self _).ge (wild_const b))

variable (X) in
structure Sample (E : B.cone) : Type 1 where
  {A : Native X}
  L : A.Limit
  V : A.Sub
  (b F : P → ℝ)
  room : IsConvex (b - θ • (H.1 + E.1))
  mem : F ∈ B.cone
  size : 𝔤 (L.hull V (b + F)) ⊥ ≤ m

def HullsTransferDivisors (h : P → ℝ) : Prop := ∀ ⦃A : Native X⦄ (L : A.Limit) (V) ⦃b F⦄, IsConvex (b - θ • h) → F ∈ B.cone → 𝔤 (L.hull V (b + F)) ⊥ ≤ m →
  letI U := cover f L.host (t • α • H.1 + t • F) (L.hull V b); letI W := cover f L.host (t • α • H.1) (L.hull V (b + F))
  Wide.IsNearlyExactOn (t • α • H.1) ε (f.scene L.host) (L.hull V (b + F)) ∧ 𝔤 U W ≤ ε ∧ 𝔤 W U ≤ ε

variable {f H θ α m ε} {𝔅 : (P → ℝ) → Set X.self.Fn} (sound : IsSound a₀ f H) (spans : B.Spans 𝔅 wide) (nonneg : ∀ E ∈ B.cone, 0 ≤ E) (pθ : 0 < θ)
include sound spans nonneg pθ

theorem isBed {E : I → B.cone} (deep : Tendsto E l B.deep) (x : ∀ i, Sample X H θ m (E i)) {F : I → P → ℝ} (le : ∀ i, F i ∈ B.cone ∧ F i ≤ (x i).F) :
    IsBaseLattice (A := (x · |>.L.host)) H.1 l f fun i => (x i).L.hull (x i).V ((x i).b + F i) := ⟨sound.pos.1, H.2, sound.large, sound.shares, nonneg _, fun _ => full_hull _ _ _,
  Second.isDeepInProduct_hull spans f (x · |>.L) _ (E := fun i => ⟨θ • (E i).1, B.cone.smul_mem pθ.le (E i).2⟩) (tendsto_atTop.2 fun G => deep.eventually (B.eventually_le G pθ))
    (fun _ => nonneg _ (Subtype.prop _)) (fun i => isConvex_congr (isConvex_add₂ (isConvex_add₂ (x i).room (isConvex_smul H.2 θ)) (B.convex (le i).1)) (by dsimp only; module))
      (.of_forall fun i => (Gauge.mono_left _ (spanned_mono (add_le_add le_rfl (le i).2))).trans (x i).size)⟩

variable (m) in
theorem eventually_trades (high : a₀ ≤ α) (pos : 0 < ε) : ∀ᶠ E : B.cone in B.deep, HullsTransferDivisors f H θ α m ε (H.1 + E.1) := by
  refine (eventually_uniform (β := Sample X H θ m) (p := fun _ x => letI U := cover f x.L.host (t • α • H.1 + t • x.F) (x.L.hull x.V x.b)
    letI W := cover f x.L.host (t • α • H.1) (x.L.hull x.V (x.b + x.F)); Wide.IsNearlyExactOn (t • α • H.1) ε (f.scene x.L.host) (x.L.hull x.V (x.b + x.F)) ∧ 𝔤 U W ≤ ε ∧ 𝔤 W U ≤ ε)
      fun I l E deep x => ?_).mono fun E k A L V b F room mem size => k ⟨L, V, b, F, room, mem, size⟩
  have bed := isBed sound spans nonneg pθ deep x fun i => ⟨(x i).mem, le_rfl⟩; have ε0 := ENNReal.coe_pos.2 pos
  have trade := Second.tendsToZero_trade (f := f) (l := l) (A := (x · |>.L.host)) H.2 sound.large (sound.room high) (W := fun i => (x i).L.hull (x i).V)
    (fun i => by simpa only [zero_add] using Second.isHull (x i).L (x i).V 0 convex_zero) sound.shares sound.pos.1
    (fun i => ⟨θ, pθ, isConvex_congr (isConvex_add₂ (x i).room (isConvex_smul (B.convex (E i).2) θ))⟩) (b := (x · |>.b)) (fun i => ⟨(x i).mem, nonneg _ (x i).mem⟩) bed.deep
  exact (Wide.HasGenericLengths.of κ.free bed.deep ((sound.room high).convex H.2) ε0).and ((Tendsto.eventually_le_const ε0 trade.1).and (Tendsto.eventually_le_const ε0 trade.2))

variable (f H α) in
abbrev block {A : MatrixSequenceModule X} (Z : A.Sub) {h : (convex P).Convex} (a : Deg h) : (native f A).Sub := cover f A (t • α • H.1 + t • a.1) Z

omit sound spans nonneg pθ in
theorem margin_of {u w r r' z z' g : ℝ≥0∞} (a : u ≤ ε + w) (b : w ≤ r' * z' + ε) (c : r' ≤ r + ε) (e : z' ≤ g + z) (size : z' ≤ m) (small : r * g ≤ ε) : u ≤ ↑((m + 3) * ε) + r * z := by
  grw [a, b, c, add_mul]; nth_grw 1 [e]; grw [size, mul_add, small]; push_cast; exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
variable (m) in
theorem exists_block (fine : IsSound a₀ f (eighth H)) (high : a₀ + 1 ≤ α) (N : ℕ) {η : ℝ≥0} (pos : 0 < η) : ∃ M : ℝ≥0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ E : B.cone in B.deep, ∀ ⦃h⦄ (dom : (eighth H).1 ∈ Deg h) ⦃A : Native X⦄ (L : A.Limit) (V),
    h.1 = H.1 + E.1 → 𝔤 (L.hull V ((2 * θ) • h.1)) ⊥ ≤ m → IsRegular N δ M η dom (block f H α (A := L.host) (L.hull V (θ • h.1))) := by
  obtain ⟨ε, pε, rfl⟩ : ∃ ε > 0, (m + 3) * ε = η := ⟨η / (m + 3), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  let r (x : ℝ) := Rk (κ.S.gen (t • (α + x) • H.1)) ⊥
  have above {x : ℝ} (p : 0 ≤ x) : a₀ ≤ α + x := by linarith only [high, p]
  have part (n : ℕ) : (0 : ℝ) ≤ n / 8 := by positivity
  have fin (n : ℕ) : r (n / 8) ≠ ∞ := κ.free.finite ((sound.room (above (part n))).convex H.2)
  have ε0 := ENNReal.coe_pos.2 pε; have up := sound.large.nonneg; have t0 := sound.pos.1
  have each (n : ℕ) : ∀ᶠ δ : ℝ in 𝓝[>] 0, r (n / 8 + δ) ≤ r (n / 8) + ε ∧ r (n / 8) * (.ofReal (2 * d * (δ / θ)) * m) ≤ ε := by
    obtain ⟨x, le, (x0 : 0 < x)⟩ := ((Second.eventually_rank κ.free H.2 sound.large (sound.room (above (part n))) ε0).and eventually_mem_nhdsWithin).exists
    refine .and (Eventually.mono (Ioc_mem_nhdsGT (div_pos x0 t0)) fun δ k => (Second.rank_mono ?_).trans (le.trans (add_le_add (Second.rank_mono (sub_le_self _ (smul_nonneg x0.le up))) le_rfl))) ?_
    · exact le_of_eq_of_le (by module) (add_le_add le_rfl (smul_le_smul_of_nonneg_right ((le_div_iff₀' t0).1 k.2) up))
    exact nhdsWithin_le_nhds ((ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (((tendsto_id (x := 𝓝 (0 : ℝ))).div_const θ).const_mul (2 * d : ℝ)))
      (.inr ENNReal.coe_ne_top)) (.inr (fin n))).eventually_le_const (by simpa))
  have fair (x : ℝ) (p : 0 ≤ x) (N) : ∀ᶠ E : B.cone in B.deep, ∀ s : Sample X H θ m E, Second.IsFinite (A := s.L.host) f (s.L.hull s.V (s.b + 0)) ∧
      PartialClassEmbedding.IsNearlyRegularLattice (X.self.all.axes (eighth H)) ((native f s.L.host).action (eighth H)).hom N (block f H (α + x) (A := s.L.host) (s.L.hull s.V (s.b + 0))) ((m + 3) * ε) := eventually_uniform fun I l E deep s =>
    have bed := isBed sound spans nonneg pθ deep s fun i => ⟨zero_mem _, nonneg _ (s i).mem⟩
    bed.finite.and (by
      have := IsBaseLattice.eventually_cover_rows_regular (H := eighth H) (α := 8 * (α + x)) { bed with convex := (eighth H).2, large := fine.large } fine (by linarith only [high, p, sound.pos.2]) N pos
      rwa [show t • (8 * (α + x)) • (eighth H).1 = t • (α + x) • H.1 by rw [val_eighth]; module] at this)
  refine ⟨(r (N / 8)).toNNReal * m + ε, ?_⟩
  filter_upwards [(Finset.Icc 1 N).eventually_all.2 fun n _ => each n, Ioc_mem_nhdsGT pθ] with δ each ⟨pδ, narrow⟩
  filter_upwards [fair 0 le_rfl N, fair (3 * d / 8) (by positivity) (PartialClassEmbedding.more d N), eventually_trades m sound spans nonneg pθ (above (part N)) pε,
    (Finset.Icc 1 N).eventually_all.2 fun n _ => eventually_trades m sound spans nonneg pθ (above (add_nonneg (part n) pδ.le)) pε] with E first second top trades h dom A L V eq size
  rw [← eq] at top trades
  have E0 := nonneg _ E.2; have room : IsConvex (θ • h.1 - θ • h.1) := isConvex_congr convex_zero
  have step : δ • E.1 ≤ δ • h.1 := smul_le_smul_of_nonneg_left ((le_add_of_nonneg_left up).trans eq.ge) pδ.le
  have big : 𝔤 (L.hull V (θ • h.1 + δ • E.1)) ⊥ ≤ m := (Gauge.mono_left _ (spanned_mono ((add_le_add le_rfl
    (step.trans (smul_le_smul_of_nonneg_right narrow ((add_nonneg up E0).trans eq.ge)))).trans_eq (by module)))).trans size
  have small : 𝔤 (L.hull V (θ • h.1 + 0)) ⊥ ≤ m := (Gauge.mono_left _ (spanned_mono (add_le_add le_rfl (smul_nonneg pδ.le E0)))).trans big
  replace first := first ⟨L, V, θ • h.1, 0, eq ▸ room, zero_mem _, small⟩; replace second := (second ⟨L, V, θ • h.1, 0, eq ▸ room, zero_mem _, small⟩).2
  replace top := (top L V room (zero_mem _) small).1.le
  simp only [add_zero] at first second top small
  have lattice := first.1.lattice t0.le ((sound.room (α := α) (by linarith only [high])).convex H.2) h
  refine ⟨lattice, first.2, (congrArg (PartialClassEmbedding.IsNearlyRegularLattice _ _ _ · _) (funext fun D => congrArg (cover f L.host · _) ?_)).mp second, fun n mem => ?_,
    le_trans (Gauge.mono_left _ (Second.cover_mono f (D' := t • (α + N / 8) • H.1) (le_of_eq ?_) le_rfl)) (top.trans ?_)⟩
  · change _ = _ + t • (D.1 + (3 * d : ℝ) • (8⁻¹ : ℝ) • H.1); module
  rotate_left
  · change _ + t • (N : ℝ) • (8⁻¹ : ℝ) • H.1 = _; module
  · push_cast; rw [ENNReal.coe_toNNReal (fin N)]; exact add_le_add (mul_le_mul_right small _) le_rfl
  obtain ⟨snug, trade, -⟩ := trades n mem L V room (B.cone.smul_mem pδ.le E.2) big
  have gap := spanned_gap L (isConvex_smul h.2 θ) (div_pos pδ pθ) ⟨le_add_of_nonneg_right (smul_nonneg pδ.le E0), add_le_add le_rfl (by rwa [smul_smul, div_mul_cancel₀ _ pθ.ne'])⟩ big
  have key := margin_of ((Gauge.triangle _ _ _ ⊥).trans (add_le_add trade le_rfl)) snug.le (each n mem).1 ((Gauge.triangle _ _ _ ⊥).trans (add_le_add gap le_rfl)) big (each n mem).2
  refine ENNReal.le_of_add_le_add_right (lattice.finite _) ((Gauge.add_of_le _ (lattice.mono (le_add_of_nonneg_right (smul_nonneg pδ.le ((add_nonneg up E0).trans eq.ge)))) bot_le).trans_le
    (le_trans (Gauge.mono_left _ (Second.cover_mono f (le_of_eq ?_) le_rfl)) (key.trans (add_le_add le_rfl (Second.le_cover (full_hull L _ _) (le_of_eq ?_))))))
  · change _ + t • ((n : ℝ) • (8⁻¹ : ℝ) • H.1 + δ • h.1) = _; rw [eq]; module
  change _ = _ + t • (n : ℝ) • (8⁻¹ : ℝ) • H.1; module

end FormsAsCovers.Summit.Far.Slow
