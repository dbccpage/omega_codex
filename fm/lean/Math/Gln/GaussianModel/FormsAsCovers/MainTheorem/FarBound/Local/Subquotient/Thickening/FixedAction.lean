import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.UniformAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.EquationPreservation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Seeds PartialClassEmbedding Pairing
open GaussianFoundations.TestsBoundedBy (even odd)
open PartialClassEmbedding.Test (next lt_next)
open scoped ENNReal NNReal Pointwise

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)}
  {F₀ : Subring X.F} (κ : Diagonal.Kernel B wide β F₀) {H : P → ℝ} {l : Filter I} {t τ m : ℝ} {ω : ℝ → ℝ}
local notation "𝔽" => X.self.Fn
local notation "𝔤" => ParametrisedFamilies.gauge _

structure ScaledKernel (t : ℝ) where
  φ : 𝔽 →ₒ 𝔽
  ψ : κ.S.Φ →+* UltraPower X.F tripleUltrafilter
  flows : κ.S.Flows B wide β F₀ t φ ψ

def Sinks (𝓓 : Deep B H l) (u : P → ℝ) (j : ℝ) (Y Z : ℝ × ℝ → ∀ i, (𝓓.A i).Sub) : Prop :=
  ∀ i a ⦃b e⦄, 0 ≤ b → j ≤ e → ∀ s ∈ secs X ((e - a) • H - u), Y (a, b) i ≤ (Z (e, b) i).comap ((𝓓.A i).y (raise s))

namespace ScaledKernel
variable {κ} (f : ScaledKernel κ t) (A : MatrixSequenceModule X) (p : κ.S.Rule)

def Space (_ : ScaledKernel κ t) := A.N

instance : AddCommGroup (Space A f) := A.group
instance : Module A.R (Space A f) := A.module
instance : Module κ.S.Φ (Space A f) := .compHom A.N (A.y.comp f.ψ)
instance : SMulCommClass κ.S.Φ A.R (Space A f) := ⟨fun s => (A.y (f.ψ s)).map_smul⟩

abbrev scene : κ.S.Scene κ.c := ⟨A.R, Space A f, ParametrisedFamilies.gauge _, _, κ.flat _⟩

abbrev zone : Zone X (.range even) := .of even f.φ f.flows.mem

abbrev AmbientQuotient := (f.scene A).T.A ⧸ (f.scene A).T.whole p.ker

abbrev act : 𝔽 → Module.End A.R (f.AmbientQuotient A p) := (f.scene A).T.onX p.ker f.zone

def row (D : P → ℝ) (Z : A.Sub) : Submodule A.R (f.AmbientQuotient A p) := ((f.scene A).row D Z).map (Submodule.mkQ _)

variable {A p}

theorem off (h : p.RuleLiesOnSites (.range odd)) : κ.S.Off (.range even) p.ker := .of_lies (h.mono (by rintro _ ⟨a, rfl⟩; simp)).rel

theorem action (h : p.RuleLiesOnSites (.range odd)) : IsAction (secs X) (f.act A p) := (f.scene A).T.isAction_left f.zone (off h)

theorem zone_mem {D s} (m : s ∈ secs X D) : f.zone.hom s ∈ secs X (t • D) := smul_mem_sections₃ _ (f.flows.secs.2 m)

theorem act_mk (h : p.RuleLiesOnSites (.range odd)) {D s} (m : s ∈ secs X D) (v) :
    f.act A p s (Submodule.mkQ _ v) = Submodule.mkQ _ ((f.scene A).T.act (κ.S.x (f.zone.hom s)) v) :=
  onQuot_mk ((f.scene A).T.whole_keeps ((off h).keeps (f.zone.x_mem m).1 (f.zone.x_mem m).2)) v

@[gcongr] theorem row_mono {D D' : P → ℝ} {Z Z' : A.Sub} (l : D ≤ D') (k : Z ≤ Z') : f.row A p D Z ≤ f.row A p D' Z' := Submodule.map_mono (Product.prod_mono _ (lat_mono l) k)

theorem map_row (h : p.RuleLiesOnSites (.range odd)) {D D' D'' s} (m : s ∈ secs X D) (le : t • D + D' ≤ D'') (Z) : ∀ v ∈ f.row A p D' Z, f.act A p s v ∈ f.row A p D'' Z :=
  fun _ ⟨v, x, e⟩ => f.row_mono le le_rfl ⟨_, (f.scene A).T.map_lat (f.zone_mem m) _ Z ⟨v, x, rfl⟩, e ▸ (f.act_mk h m v).symm⟩

theorem len_row (D Z) : 𝔤 (f.row A p D Z) ⊥ = 𝔤 ((f.scene A).row D Z) ((f.scene A).T.whole p.ker) := (Gauge.map_bot ..).trans (congrArg _ (Submodule.ker_mkQ _))

theorem full {Z} (h : A.Full Z) : κ.S.IsFull (N := Space A f) Z := fun c m v x => let ⟨a, e⟩ := f.flows.consts c m; show A.y (f.ψ c) v ∈ Z from e ▸ h a x

theorem times_le {s : Set 𝔽} {Z Z' : A.Sub} (h : ∀ a, f.φ a ∈ s → Z ≤ Z'.comap (A.y (raise a))) : κ.S.times (N := Space A f) s Z ≤ Z' :=
  iSup₂_le (f.flows.onto.forall.2 fun a m => Submodule.map_le_iff_le_comap.2 (f.flows.back a ▸ h a m :))

theorem family {𝓓 : Deep B H l} {Z} (cv : IsConvex H) (h : 𝓓.Rows wide τ m ω Z) : IsFamily (𝓢 := (f.scene <| 𝓓.A ·)) H t τ m ω l 𝓓.E Z where
  full i m := f.full (h.full i m)
  bounded := h.bounded
  gap := h.gap
  base i a b c d := f.times_le fun s m => h.base i a b c d s (f.flows.base (by rwa [smul_smul]))
  spread E a b c d := (f.flows.wide E).elim fun n m => (h.spread n a b c d).mono fun i k => iSup₂_le fun s x => Submodule.map_le_iff_le_comap.2 (k _ (m x))
  takes a b c d le ε z := by
    obtain ⟨η, z, k⟩ := h.takes a b c d ε z
    refine (f.flows.slow (Divisors.smul_mem (sub_nonneg.2 c) cv) η z).mono fun θ slow => f.flows.onto.forall.2 fun s x =>
      (k s (slow s (x.mono (le.trans_eq (smul_comm ..))))).mono fun i k => ?_
    rw [Pairing.times, iSup_singleton]; exact (f.flows.back s ▸ k :)

theorem leads {𝓓 : Deep B H l} {Y Z u j} (large : IsLarge H) (pos : 0 < t) (zj : 0 ≤ j) (lim : Tendsto ω (𝓝 0) (𝓝 0)) (rows : 𝓓.Rows wide τ m ω Z) (h : Sinks 𝓓 u j Y Z)
    (keeps : Sinks 𝓓 0 j Z Z) : Leads (𝓢 := (f.scene <| 𝓓.A ·)) l H t τ Y (j • H - u) Z j := fun a e b g za ze le top mem ε p => by
  obtain ⟨γ, pγ, small, room⟩ := (((ENNReal.tendsto_ofReal lim).eventually_le_const (u := ε) (by simpa)).and (eventually_le_nhds (sub_pos.2 top))).exists_gt
  obtain ⟨c, big⟩ := (large.eventually_le X.isConvex_first).exists
  have up := large.nonneg
  have low : (0 : ℝ × ℝ) ≤ (b, g) := ⟨show 0 ≤ b by linarith, mem.1⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const (mul_pos pos pγ))]
    with η (pη : 0 < η) (thin : η * c ≤ t * γ)
  refine f.flows.onto.forall.2 fun s slow => ?_
  obtain ⟨σ, narrow, unit, clears⟩ := f.flows.onto.exists.1 slow.den
  have slim : η • X.first ≤ t • γ • H := by grw [big, smul_smul, thin, smul_smul]
  replace narrow : σ ∈ secs X ((b + γ - b) • H - 0) := f.flows.secs.1 (sections_mono₂ (slim.trans_eq (by module)) narrow)
  replace clears : σ * s ∈ secs X ((b + γ - a) • H - u) := f.flows.secs.1 (sections_mono₂ (by grw [slim, ← le]; exact le_of_eq (by module)) ((map_mul f.φ σ s).symm ▸ clears))
  filter_upwards [rows.bounded ⟨low, top.le, mem.2⟩, rows.gap (b := (b + γ, g)) low (by simp [pγ.le]) ⟨le_sub_iff_add_le'.1 room, mem.2⟩ (by simp [pγ.le]) pγ] with i bound gap
  have inj := ((Module.End.isUnit_iff _).1 ((f.flows.back σ ▸ (unit.map κ.S.ι).map f.ψ).map (𝓓.A i).y)).1
  have same := (𝔤).map_eq inj (Z (b, g) i) ⊥
  rw [Submodule.map_bot] at same
  rw [Pairing.times, iSup_singleton]
  change 𝔤 ((Y (a, g) i).map ((𝓓.A i).y (f.ψ (κ.S.ι (f.φ s))))) (Z (b, g) i) ≤ ε
  rw [f.flows.back, ← (𝔤).map_eq inj, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
  refine (Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 (h i a mem.1 (by linarith) _ clears))).trans
    (ENNReal.le_of_add_le_add_right (same.trans_ne (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound)) ?_)
  grw [Gauge.add_of_le _ (Submodule.map_le_iff_le_comap.2 (keeps i b mem.1 (by linarith) _ narrow)) bot_le, same, Gauge.triangle _ _ (Z (b, g) i), gap, small]

theorem lattice_le_core {h T K δ m η ℓ a e t₀ D} {Γ : A.Sub} (large : IsLarge H) (pδ : 0 < δ) (seed : D + t₀ • X.first ≤ (e : ℝ) • H) (narrow : D ≤ (t * δ) • H) (whole : A.Full Γ)
    (fin : 𝔤 ((f.scene A).row ((t₀ : ℝ) • X.first) Γ) ⊥ ≠ ∞) (calm : A.TranslatesApproximateTest (h := h) T H β K δ m η Γ ℓ a) : ∀ g ∈ β, ∃ Z,
      Fits T K δ m η ((Module.toModuleEnd A.R (Space A f)).comp (κ.S.ι.comp (g.comp f.φ)).toRingHom) Z ℓ (a g) ∧ (∀ g, κ.S.IsFull (Z g)) ∧
        (f.scene A).T.prod ((κ.S.poly D D : Set κ.S.E) • κ.S.lat (t₀ • X.first)) (Z 0) ≤ (𝔤).closure ((f.scene A).row (e • H) Γ) := fun g m => by
  let Q := (f.scene A).T
  obtain ⟨Z, fits, all, into⟩ := calm g m
  refine ⟨Z, (congrArg (Fits T K δ _ η · Z ℓ _) (RingHom.ext fun s => congrArg A.y ((congrArg (f.ψ <| κ.S.ι ·) (f.flows.labels s g m)).trans (f.flows.back _)))).mpr fits,
    (f.full <| all ·), Q.prod_le.2 ?_⟩
  rintro _ ⟨_, poly, u, x, rfl⟩ v y
  refine AddSubmonoid.closure_induction (Set.forall_mem_image2.2 fun a p b q => ?_) (by simp) (fun _ _ _ _ a b => by simpa [add_smul] using add_mem a b) poly
  have k := (Gauge.map_le _ (Q.act (κ.S.x a)) ..).trans ((f.scene A).flat.y_le (t₀ • X.first) (f.full (all 0)) (f.full whole) (s := b)
    (f.times_le fun c e => into c (f.flows.secs.1 (sections_mono₂ (narrow.trans (mul_smul ..).le) (Eq.symm e ▸ q))))
    (ne_top_of_le_ne_top fin (Gauge.mono_left _ (Q.prod_mono le_rfl fun v x => by simpa using! into 1 (one_mem_secs_of_nonneg (smul_nonneg pδ.le large.nonneg)) x)))).le
  exact (Gauge.le_closure_iff _).2 (nonpos_iff_eq_zero.1 (k.trans' (Gauge.anti_right _ ((Q.map_lat p ..).trans (Q.prod_mono (lat_mono seed) le_rfl)))))
    ⟨_, ⟨_, Q.mul_mem x y, rfl⟩, by simp only [mul_smul, Q.smul_mul]; rfl⟩

variable (A p) in
abbrev rows (h : (convex P).Convex) (O : P → ℝ) (Z : A.Sub) (a : Deg h) := f.row A p (O + t • a.1) Z

theorem lattice (on : p.RuleLiesOnSites (.range odd)) (h O Z) : IsLattice (f.act A p) (f.rows A p h O Z) := fun a b _ m =>
  f.map_row on m (le_of_eq (by change t • (b.1 - a.1) + _ = _; module)) Z

end ScaledKernel

theorem gauge_le_of_add {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {U U' W W' : Submodule R V} {e : ℝ≥0∞} (l : U ≤ U') (k : W ≤ W')
    (fin : 𝔤 U' W' ≠ ∞) (h : 𝔤 U' W ≤ 𝔤 U' W' + e) : 𝔤 U W ≤ 𝔤 U W' + e := by
  have split (W) : 𝔤 U' W = 𝔤 U W + 𝔤 U' (U ⊔ W) := by rw [← Gauge.sup_left, sup_of_le_right l]
  grw [split W, split W', ← Gauge.anti_right (𝔤) (X := U') (sup_le_sup_left k U), add_right_comm] at h
  exact ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (Gauge.anti_right _ le_sup_right)) h

theorem calm_mono_constants {A : MatrixSequenceModule X} {h T K K' δ m η Γ ℓ a} (c : A.TranslatesApproximateTest (h := h) T H β K' δ m η Γ ℓ a) (l : K ≤ K') : A.TranslatesApproximateTest T H β K δ m η Γ ℓ a :=
  fun g i => (c g i).imp fun _ => .imp_left (·.mono l)

theorem weigh {μ ξ : ℝ} {x η ℓ : ℝ≥0} {z : ℝ≥0∞} (zm : 0 ≤ m) (bound : z ≤ .ofReal m) (size : z ≤ ℓ + η) (rank : μ ≤ x + 3 * ξ) (p : 0 ≤ ξ)
    (tiny : 3 * (m + η) * ξ ≤ μ * (η / 2)) : ENNReal.ofReal μ * (z + .ofReal (η / 2)) ≤ x * ℓ + ↑(2 * (x * η)) := by
  lift z to ℝ≥0 using ne_top_of_le_ne_top (by simp) bound
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff zm] at bound
  replace size : (z : ℝ) ≤ ℓ + η := mod_cast size
  simp (disch := positivity) only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add, ← ENNReal.ofReal_mul']
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left size x.coe_nonneg, mul_le_mul_of_nonneg_left bound p, mul_le_mul_of_nonneg_right rank (show 0 ≤ (z + η : ℝ) by positivity)]

theorem exists_state {S : Pairing X} {C : S.Contacts} {s : C.State} {q : S.Rule} {D μ ν} (on : q.RuleLiesOnSites (.range odd)) (apart : q.RuleLiesOnSites s.Tᶜ) (slight : C.Slight ν q.B)
    (keeps : s.Keeps D μ ν) : ∃ u : C.State, u.p = q * s.p ∧ u.Keeps D μ 0 :=
  let ⟨T, c, k⟩ := q.exists_on
  ⟨⟨s.T ∪ T ∩ .range odd, q * s.p, s.δ, s.countable.union (c.mono Set.inter_subset_left), Set.union_subset s.subset Set.inter_subset_right,
    ((k.inter on).mono Set.subset_union_right).mul (s.on.mono Set.subset_union_left), s.pos⟩, rfl, fun p o h => mul_assoc p q _ ▸
      keeps ((o.mono (Set.compl_subset_compl.2 Set.subset_union_left)).mul apart) (C.mono (by simp [add_comm]) le_rfl (C.union h slight))⟩

variable (d) in
theorem exists_far [NeZero d] (b : ℕ) : ∃ K K', Ranges d b K K' ∧ b ≤ K :=
  (exists_ranges (exists_hasAgreeingTests d) b).imp fun K => .imp fun _ h => ⟨h, by
    obtain ⟨C, _, _, -, -, -, rfl, -⟩ := h
    have := Nat.zero_lt_of_lt (lt_next : next d b < next d _); have := Nat.zero_lt_of_lt ((le_many (d := d) (C := C)).1.trans_le le_many.2)
    exact lt_next.le.trans (Nat.le_mul_of_pos_right _ (by positivity))⟩

variable (𝓓 : Deep B H l) in
structure Corner (𝓩 : Finset (ℝ × ℝ → ∀ i, (𝓓.A i).Sub)) (j : ℝ) where
  (Z Y : 𝓩)
  S : P → ℝ
  (F G : I → B.cone)
  convex : IsConvex S
  low : S ≤ j • H ∧ ∀ i, 0 ≤ (G i).1
  feeds : 𝓓.Feeds Z j (Y.1 0) G

def Corner.Takes {𝓓 : Deep B H l} {𝓩 j} (c : Corner 𝓓 𝓩 j) : Prop :=
  ∀ E : B.cone, ∀ᶠ i in l, ∀ s ∈ B.secs (c.F i + E), c.Z.1 0 i ≤ (c.Y.1 0 i).comap ((𝓓.A i).y (raise s))

set_option maxHeartbeats 1000000 in
variable (d) in
theorem exists_fixed [NeZero d] (b : ℕ) : ∃ K : ℕ, b ≤ K ∧ ∀ {P I : Type} [Divisors P] [Countable I] {X : Summit.Model P d} {B : Diagonal.Base X} {H ω} {τ m δ : ℝ} {η : ℝ≥0},
    IsConvex H → IsLarge H → 0 ≤ m → Tendsto ω (𝓝 0) (𝓝 0) → 0 < δ → K + δ + 1 ≤ τ → 0 < η → 
    ∀ u, IsConvex (H - u) → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {wide β F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ μ₀ > (0 : ℝ≥0), ∃ e ≥ (0 : ℝ), ∀ ζ > 0, ∃ ν > 0, ∀ᶠ t in atTop,
    ∀ (f : ScaledKernel κ t) {l : Filter I} (𝓓 : Deep B H l) {𝓩} {ι : Type} [Fintype ι] {k : ι → ℕ} (c : ∀ x, Corner 𝓓 𝓩 (k x + δ)), (∀ x, k x ≤ b) → (∀ Z ∈ 𝓩, 𝓓.Rows wide τ m ω Z) →
    ∃ (O : Set Site) (r : I → κ.S.Rule), O.Countable ∧ O ⊆ .range odd ∧ (∀ i, (r i).RuleLiesOnSites O ∧ κ.C.Slight ζ (r i).B) ∧ ∀ᶠ i in l, ∀ ⦃q : κ.S.Rule⦄, q.RuleLiesOnSites (.range odd \ O) →
      κ.C.Slight ν q.B → ∀ (on : (q * r i).RuleLiesOnSites (.range odd)) (T : PartialClassEmbedding.Test (X.self.all.axes (𝓓.h i))), T.IsPlain → ∀ m', ∃ (n : ℕ) (ρ : ℕ → ℝ≥0) (g : ℕ → β),
      letI μ := ∑ j ∈ .range n, ρ j; letI row := f.row (𝓓.A i) (q * r i)
      μ ∈ Set.Icc μ₀ μ₀⁻¹ ∧ ∀ (Z : 𝓩) ⦃ℓ a⦄, (𝓓.A i).TranslatesApproximateTest T H β K δ m' η (Z.1 0 i) ℓ a → (∀ n ≤ K, 𝔤 (Z.1 (n + δ, n + δ) i) ⊥ ≤ ℓ n + η) →
        letI M := f.rows (𝓓.A i) (q * r i) (𝓓.h i) (e • H + (t * δ) • (𝓓.h i).1) (Z.1 0 i)
        T.Has ((f.action on).exact _ 1).hom b M (K * (μ * η)) (∑ j ∈ .range n, ρ j * a (g j)) ∧
        (∀ n ≤ b, 𝔤 (M (n • (convex P).polar _)) ⊥ ≤ ↑(μ * ℓ n + K * (μ * η)) ∧ ↑(μ * ℓ n) ≤ 𝔤 (M (n • (convex P).polar _)) ⊥ + ↑(K * (μ * η))) ∧
        (∀ x, 1 ≤ k x → Sinks 𝓓 u (k x + δ) (c x).Z Z → Sinks 𝓓 0 (k x + δ) Z Z →
          𝔤 (row (e • H + t • ((k x + δ) • H - u) + t • ((c x).G i).1) ((c x).Y.1 0 i)) (M (k x • (convex P).polar _)) ≤ ↑(K * (μ * η))) ∧
        ∀ x, (c x).Z = Z → 𝔤 (row (e • H + (t * (k x + δ)) • H + t • ((c x).G i).1) ((c x).Y.1 0 i)) (M (k x • (convex P).polar _)) ≤ ↑(K * (μ * η)) ∧
          ((c x).Takes → 𝔤 (row (t • (c x).S + t • ((c x).F i).1) (Z.1 0 i)) ⊥ ≤ 𝔤 (row (t • (c x).S + X.first) ((c x).Y.1 0 i)) ⊥ + ↑(K * (μ * η))) := by
  classical
  obtain ⟨C, plain⟩ := exists_plain d b
  obtain ⟨K, K', ranges, far⟩ := exists_far d (C + b)
  obtain ⟨N, l₁, l₂, l₃⟩ := ((eventually_ge_atTop K).and ((eventually_ge_atTop (2 * (1 + K'))).and (eventually_ge_atTop (C * K * 2)))).exists
  refine ⟨N, by omega, fun {P I _ _ X B H ω τ m δ η} cv large zm lim pδ room pos v drop => ?_⟩
  let J := (Finset.Iic K).image fun n : ℕ => n + δ
  have memJ {n} (l : n ≤ K) : n + δ ∈ J := Finset.mem_image_of_mem _ (Finset.mem_Iic.2 l)
  have window : ∀ j ∈ J, 0 ≤ j ∧ j + 1 ≤ τ := Finset.forall_mem_image.2 fun n m => ⟨by positivity, by grw [← room, ← l₁, Finset.mem_Iic.1 m]⟩
  have pη := NNReal.coe_pos.2 pos; have pτ : 0 < τ := lt_of_lt_of_le (by positivity) room
  let 𝓧 := (J.image (· • H) ∪ J.image (· • H - v)).filter IsConvex
  have shapes (D) (m : D ∈ 𝓧) := (Finset.mem_filter.1 m).2
  obtain ⟨w, ⟨pw, thin⟩, bounds⟩ := exists_sums.{0} (B := B) large window zm (half_pos pη) lim cv shapes
  refine ⟨insert (X.first, 4⁻¹) (insert (majorant, 1) (J.image (fun j => ((j + w) • H, w)) ∪ 𝓧.image fun D => (D + w • H + (2 * w) • X.first, w))), ?_,
    fun {wide β F₀} κ cell trades => ?_⟩
  · rw [Finset.forall_mem_insert, Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image (s := J), Finset.forall_mem_image (s := 𝓧)]
    exact ⟨⟨X.isConvex_first, by simp⟩, ⟨Divisors.majorant_mem, one_pos⟩, fun j m => ⟨Divisors.smul_mem (add_nonneg (window j m).1 pw.le) cv, pw⟩,
      fun D m => ⟨Divisors.add_mem (Divisors.add_mem (shapes D m) (Divisors.smul_mem pw.le cv)) (convex_first X (by positivity)), pw⟩⟩
  rw [Finset.forall_mem_insert, Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image (s := J), Finset.forall_mem_image (s := 𝓧)] at trades
  obtain ⟨crude, sharp, trades, others⟩ := trades
  obtain ⟨t₀, halves, μ₀, pμ, bounds⟩ := bounds κ.free κ.freezes κ.base crude sharp trades others
  obtain ⟨ξ, pξ, tiny⟩ := exists_pos_mul_lt (mul_pos pμ (half_pos pη)) (3 * (m + η))
  obtain ⟨D, cvD, passes⟩ := κ.layers.exists_passes κ.free κ.plain cell ranges halves pξ
  have cv₀ := convex_first X halves.pos.le
  obtain ⟨e, seed, big, e0⟩ := ((large.eventually_le (Divisors.add_mem cvD cv₀)).and ((large.eventually_le X.isConvex_first).and (eventually_ge_atTop 0))).exists
  obtain ⟨E₀, forces⟩ := κ.base.forces (c := κ.c) κ.free
  refine ⟨min (μ₀ / 2).toNNReal ((Rk (κ.S.gen (t₀ • X.first)) ⊥).toNNReal + 1)⁻¹, by positivity, e, e0, fun ζ pζ => ?_⟩
  obtain ⟨μ, least, ν, pν, bounds⟩ := bounds _ (half_pos pζ)
  refine ⟨ν, pν, ?_⟩
  filter_upwards [bounds κ.c e, eventually_gt_atTop 0, (tendsto_id.atTop_mul_const pδ).eventually (large.eventually_le cvD)] with t bounds pt narrow f l 𝓓 𝓩 ι _ k c low rows
  let up (F : B.cone) : B.cone := ⟨_, B.cone.smul_mem pt.le F.2⟩
  have family Z (m : Z ∈ 𝓩) := f.family cv (rows Z m)
  have deep (Z : 𝓩) := (family Z Z.2).isDeep lim ⟨le_rfl, pτ.le⟩ ⟨le_rfl, pτ⟩
  have cS x : IsConvex (t • (c x).S) := Divisors.smul_mem pt.le (c x).convex
  obtain ⟨s, keeps, short⟩ := bounds (𝓢 := (f.scene <| 𝓓.A ·)) 𝓩 𝓓.deep family fun i => insert 0 (Finset.univ.image fun x => up ((c x).G i))
  let s₀ i : κ.C.State := { s i with δ := min (s i).δ (ζ / 2), pos := lt_min (s i).pos (half_pos pζ) }
  choose r later trade using fun i => Contacts.forces_all (A := .univ) (fun x _ => forces (s := s₀ i) {up ((c x).F i)} (cS x) 1 one_pos) le_rfl
  refine ⟨⋃ i, (r i).T, (r · |>.p), Set.countable_iUnion (r · |>.countable), Set.iUnion_subset (r · |>.subset), fun i => ⟨(r i).on.mono (Set.subset_iUnion (r · |>.T) i),
    κ.C.mono (sub_le_self _ (r i).pos.le) le_rfl ((later i).1.2 ζ (κ.C.mono (by linarith [min_le_right (s i).δ (ζ / 2)] : _ ≤ ζ - min (s i).δ (ζ / 2)) le_rfl (keeps i).2))⟩, ?_⟩
  filter_upwards [eventually_all.2 fun Z : 𝓩 => ((deep Z).finite κ.free cv₀).and (J.eventually_all.2 fun j n =>
      (eventually_all.2 fun Y : 𝓩 => 𝓧.eventually_all.2 fun D m => eventually_imp_distrib_left.2 (short Z.1 Z.2 j n Y.1 Y.2 D m)).and
      ((rows Z Z.2).bounded (a := (j, j)) (by have := window j n; simp only [Set.mem_Icc, Prod.le_def]; dsimp; clear * - this; grind))),
    eventually_all.2 fun x : ι => ((c x).feeds (w / 2) ⟨half_pos pw, by linarith⟩).and
      ((eventually_imp_distrib_left.2 fun h : (c x).Takes => h ⟨_, B.cone.smul_mem (inv_pos.2 pt).le E₀.2⟩).and
      (IsDeep.finite (B := B) (c := κ.c) (𝓢 := (f.scene <| 𝓓.A ·)) (Z := (c x).Z.1 0) κ.free (deep (c x).Z) (Divisors.add_mem (cS x) (convex_first X zero_le_one)))), 𝓓.deep.eventually (B.eventually_le 0 one_pos)]
    with i short extra effective q aside slight on T simple m'
  obtain ⟨a, pa, above⟩ := ((eventually_gt_atTop 0).and (large.eventually_le X.isConvex_first)).exists
  have le : H ≤ (𝓓.h i).1 := 𝓓.eq i ▸ le_add_of_nonneg_right (by simpa using effective)
  have small := X.isBig_first.smul (inv_pos.2 pa)
  have apart : q.RuleLiesOnSites (r i).Tᶜ := aside.mono fun _ m k => m.2 (Set.mem_iUnion_of_mem i k)
  obtain ⟨u, eq, keeps⟩ := exists_state (aside.mono Set.sdiff_subset) apart slight
    ((later i).2.2 fun _ o k => (keeps i).1 o (κ.C.mono (add_le_add le_rfl (min_le_left ..)) le_rfl k))
  obtain ⟨A, j, θ, n, ρ, g, unipotent, ⟨σ, moved⟩, off, rank, most, passes⟩ := passes T ⟨(𝓓.h i).2, large.nonneg.trans le,
    small.3.trans_le (Free.vol_mono X small.1 (𝓓.h i).2 (((inv_smul_le_iff_of_pos pa).2 above).trans le))⟩ simple δ pδ m' f.flows.toIsTame keeps
  rw [eq] at off passes
  refine ⟨n, ρ, g, ?_⟩
  generalize ∑ i ∈ .range n, ρ i = x at rank most passes
  replace rank : μ ≤ x + 3 * ξ := by simpa [ENNReal.toReal_add, ENNReal.mul_ne_top, pξ.le] using (ENNReal.ofReal_le_iff_le_toReal (by finiteness)).1 rank
  have half : μ₀ / 2 ≤ x := by clear * - rank least tiny pη zm pξ; nlinarith
  refine ⟨⟨inf_le_left.trans (Real.toNNReal_le_iff_le_coe.2 half), (le_add_right (ENNReal.le_toNNReal_of_coe_le (most.trans (Rk.anti_right bot_le)) (κ.free.finite cv₀))).trans
    (le_inv_of_le_inv₀ (by positivity) inf_le_right)⟩, fun Z ℓ a calm size => ?_⟩
  let Q := (f.scene (𝓓.A i)).T; let W := Q.whole (q * (r i).p).ker
  have ker : (s i).p.ker ≤ (q * (r i).p).ker := (later i).2.1.trans (Rule.le_ker_mul κ.free apart (by simpa using (r i).on))
  have total {n} (le : n ≤ K) : ENNReal.ofReal μ * (𝔤 (Z.1 (n + δ, n + δ) i) ⊥ + .ofReal (η / 2)) ≤ x * ℓ n + ↑(2 * (x * η)) :=
    weigh zm ((short Z).2 _ (memJ le)).2 (size n (le.trans l₁)) rank pξ.le (by clear * - least tiny pη; nlinarith)
  have deg (n : ℕ) : e • H + t • (n • (convex P).polar (𝓓.h i) + δ • (convex P).polar (𝓓.h i)).1 = e • H + (t * (n + δ)) • (H + (𝓓.E i).1) := by
    change _ + t • (n • (𝓓.h i).1 + δ • (𝓓.h i).1) = _; rw [𝓓.eq]; module
  let M (D : Deg (𝓓.h i)) := (f.scene (𝓓.A i)).row (e • H + t • D.1) (Z.1 0 i)
  have own {n} (le : n ≤ K) : (n + δ) • H ∈ 𝓧 ∧ Leads (𝓢 := (f.scene <| 𝓓.A ·)) l H t τ Z.1 ((n + δ) • H) Z.1 (n + δ) :=
    ⟨Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem (· • H) (memJ le)), Divisors.smul_mem (window _ (memJ le)).1 cv⟩,
    (family Z Z.2).leads (smul_nonneg pt.le large.nonneg) (window _ (memJ le)).1⟩
  have upper n (le : n ≤ K) : 𝔤 (M (n • (convex P).polar _ + δ • (convex P).polar _)) W ≤ x * ℓ n + ↑(2 * (x * η)) := by
    unfold M; rw [deg]
    exact (Gauge.anti_right _ (Q.whole_mono ker)).trans ((Gauge.mono_left _ le_sup_left).trans ((((short Z).2 _ (memJ le)).1 Z _ (own le).1 (own le).2 0
      (Finset.mem_insert_self ..) ⊥ (fun c _ _ m => (congrArg (c • ·) m).trans (smul_zero c)) bot_le (iSup₂_le fun _ _ => (Submodule.map_bot _).trans_le bot_le)).trans (total le)) :)
  obtain ⟨fills, passes⟩ := passes (Q := Q) (f.scene _).flat (f.lattice_le_core large pδ seed narrow ((rows Z Z.2).full i ⟨le_rfl, pτ.le, pτ.le⟩) (short Z).1 (calm_mono_constants (K := K') calm (by omega)))
  have starts {A} (j : Zone X A) (mem : ∀ {D s}, s ∈ secs X D → j.hom s ∈ secs X (t • D)) :
      Q.Starts j δ ((𝔤).closure ((f.scene (𝓓.A i)).row (e • H) (Z.1 0 i))) η ℓ κ.S.all (q * (r i).p).ker x (2 * (x * η)) M :=
    ⟨fun a b s m v x => Q.prod_mono (lat_mono (le_of_eq (by change t • (b.1 - a.1) + _ = _; module))) le_rfl (Q.map_lat (mem m) _ _ ⟨v, x, rfl⟩),
      fun _ => Q.prod_mono (lat_subset_all _) le_top, by have := NNReal.coe_pos.1 ((half_pos pμ).trans_le half); positivity, le_mul_of_one_le_left' one_le_two,
      by grw [inf_le_left (a := Gauge.closure ..), Gauge.closure_left]; exact (Gauge.eq_zero _ (le_sup_of_le_left (by simp [M]))).trans_le zero_le,
      by simpa only [zero_smul, zero_add] using upper 0 K.zero_le⟩
  replace fills := fills (starts j fun m => (moved _).symm ▸ smul_mem_sections₃ _ (f.flows.secs.2 m))
  have same : f.rows (𝓓.A i) (q * (r i).p) (𝓓.h i) (e • H + (t * δ) • (𝓓.h i).1) (Z.1 0 i) = fun D => (M (D + δ • (convex P).polar _)).map W.mkQ :=
    funext fun D => congrArg (f.row _ _ · _) (by change _ = _ + t • (D.1 + δ • (𝓓.h i).1); module)
  have len (U) : 𝔤 (Submodule.map W.mkQ U) ⊥ = 𝔤 U W := by rw [Gauge.map_bot, W.ker_mkQ]
  have cost : (↑(2 * (x * η)) + ↑(K' * (2 * (x * η))) : ℝ≥0∞) ≤ ↑(N * (x * η)) := by norm_cast; grw [← l₂]; push_cast; exact le_of_eq (by ring)
  have joints z {D} (low : k z ≤ K) (shape : D ∈ 𝓧) (leads : Leads (𝓢 := (f.scene <| 𝓓.A ·)) l H t τ (c z).Z.1 D Z.1 (k z + δ)) :
      𝔤 (M (k z • (convex P).polar _ + δ • (convex P).polar _) ⊔ (f.scene (𝓓.A i)).row (e • H + t • D + t • ((c z).G i).1) ((c z).Y.1 0 i))
        (Q.whole (s i).p.ker) ≤ x * ℓ (k z) + ↑(2 * (x * η)) := by
    unfold M; rw [deg]
    exact (((short Z).2 _ (memJ low)).1 (c z).Z D shape leads (up ((c z).G i)) (by simp only [Finset.mem_insert, Finset.mem_image]; exact .inr ⟨z, Finset.mem_univ _, rfl⟩)
      ((c z).Y.1 0 i) ((deep (c z).Y).full i) (le_iSup₂_of_le (c z).Y.1 (c z).Y.2 le_rfl) (f.times_le (A := 𝓓.A i) (Z := (c z).Y.1 0 i) (Z' := (c z).Z.1 (0, k z + δ + w) i) fun a m =>
        mul_div_cancel₀ w two_ne_zero ▸ (extra z).1 a (f.flows.base (by rwa [smul_add, smul_smul])))).trans (total low)
  rw [same]
  refine ⟨(plain (φ := f.φ) (mem := f.flows.mem) simple unipotent moved off (fun o _ _ a b => (passes o a b).mono (Nat.le_add_right ..) le_rfl) (ScaledKernel.off on) (starts f.zone f.zone_mem) upper).mono le_rfl
    (by grw [← l₃]; push_cast; exact le_of_eq (by ring)), fun n le => ?_, fun z one sinks lattice => ?_, ?_⟩
  · rw [len]
    exact ⟨(upper n (by omega)).trans (add_le_add le_rfl (le_self_add.trans cost)), (fills n (by omega)).trans (add_le_add le_rfl (le_add_self.trans cost))⟩
  · replace low : k z ≤ K := (low z).trans (by omega)
    have joint := (Gauge.anti_right _ (Q.whole_mono ker)).trans
      (joints z low (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (· • H - v) (memJ low)),
        (drop.add (cv.const_mul (sub_nonneg.2 (le_add_of_le_of_nonneg (Nat.one_le_cast.2 one) pδ.le)))).congr fun _ => by dsimp; ring⟩)
          (f.leads large pt (window _ (memJ low)).1 lim (rows Z Z.2) sinks lattice))
    refine (Gauge.map_map _ W.mkQ _ _).trans_le (ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (by finiteness) ((Gauge.mono_left _ le_sup_left).trans joint)) ?_)
    rw [W.ker_mkQ, ← Gauge.sup_left]
    refine joint.trans ?_
    grw [fills _ low, ← cost, add_right_comm, add_assoc]
  rintro z rfl
  replace low : k z ≤ K := (low z).trans (by omega)
  let Y := (f.scene (𝓓.A i)).row (e • H + (t * (k z + δ)) • H + t • ((c z).G i).1) ((c z).Y.1 0 i)
  have joint : 𝔤 (M (k z • (convex P).polar _ + δ • (convex P).polar _) ⊔ Y) (Q.whole (s i).p.ker) ≤ x * ℓ (k z) + ↑(2 * (x * η)) := by
    simpa only [smul_smul] using! joints z low (own low).1 (own low).2
  have lower := fills _ low
  have near : 𝔤 (M (k z • (convex P).polar _ + δ • (convex P).polar _) ⊔ Y) (Q.whole (s i).p.ker) ≤ 𝔤 (M (k z • (convex P).polar _ + δ • (convex P).polar _)) W + ↑(N * (x * η)) := by
    grw [joint, lower, ← cost, add_right_comm, add_assoc]
  have fin := ne_top_of_le_ne_top (by finiteness) ((Gauge.anti_right _ (Q.whole_mono ker)).trans joint)
  constructor
  · refine (Gauge.map_map _ W.mkQ Y _).trans_le (ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top fin (Gauge.mono_left _ le_sup_left)) ?_)
    rw [W.ker_mkQ, ← Gauge.sup_left]
    exact (Gauge.anti_right _ (Q.whole_mono ker)).trans near
  intro takes
  have := trade i _ (Rule.le_ker_mul κ.free apart (by simpa using (r i).on)) z (by simp) (f.scene (𝓓.A i)) (Z := fun _ => (c z).Z.1 0 i) ((deep (c z).Y).full i)
    fun _ m => ⟨(deep _).full i, f.times_le fun a o => (extra z).2.1 takes a (f.flows.base (by rw [Finset.mem_singleton.1 m] at o; rwa [smul_add, smul_inv_smul₀ pt.ne'])), (extra z).2.2⟩
  rw [one_smul] at this
  rw [f.len_row, f.len_row]
  refine ((Gauge.mono_left _ (le_sup_of_le_right (le_iSup₂_of_le _ (Finset.mem_singleton_self _) le_rfl))).trans this).trans
    (gauge_le_of_add (le_sup_of_le_right (Q.prod_mono (lat_mono ?_) le_rfl)) (Q.whole_mono ker) fin (near.trans (add_le_add (Gauge.mono_left _ le_sup_left) le_rfl)))
  rw [add_comm, mul_smul]
  exact le_add_of_le_of_nonneg (add_le_add big (smul_le_smul_of_nonneg_left (c z).low.1 pt.le)) (smul_nonneg pt.le ((c z).low.2 i))

end FormsAsCovers.Summit.Far.Subquotient₃
