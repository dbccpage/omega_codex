import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.RowFactorisation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Seeds PartialClassEmbedding Pairing
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ENNReal NNReal

variable {P ι J : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)}
  {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ}
local notation "𝔤" => ParametrisedFamilies.gauge _

namespace ScaledKernel
variable (f : ScaledKernel κ t) (A : MatrixSequenceModule X) (p : κ.S.Rule) (h : (convex P).Convex) (O : P → ℝ) (Z : Bool → (P → ℝ) → A.Sub) (F : ι → P → ℝ) (z : J → P → ℝ)

def blur (j : Bool) (a : Deg h) : Submodule A.R (f.AmbientQuotient A p) :=
  ⨆ x : Option ι × Option J, f.rows A p h (O - t • (x.1.elim 0 F + x.2.elim 0 z)) (Z (x.2.isSome || j) (x.1.elim 0 F)) a

variable {A p h O Z F z}

theorem lattice_blur (on : p.RuleLiesOnSites (.range odd)) (j) : IsLattice (f.act A p) (f.blur A p h O Z F z j) := fun _ b s m =>
  iSup_le (a := (f.blur A p h O Z F z j b).comap (f.act A p s)) fun x v k => Submodule.mem_iSup_of_mem x (f.lattice on h _ _ s m v k)

theorem rows_le_blur (j a) : f.rows A p h O (Z j 0) a ≤ f.blur A p h O Z F z j a := le_iSup_of_le (.none, .none) (by simp)

theorem row_le_blur {j k D} {a : Deg h} (l : D + t • F k ≤ O + t • a.1) : f.row A p D (Z j (F k)) ≤ f.blur A p h O Z F z j a :=
  le_iSup_of_le (some k, .none) (f.row_mono (by simpa [sub_add_eq_add_sub, le_sub_iff_add_le]) le_rfl)

theorem blur_le (l : Z false ≤ Z true) : f.blur A p h O Z F z false ≤ f.blur A p h O Z F z true := fun _ =>
  iSup_mono fun (_, y) => f.row_mono le_rfl (y.rec (l _) fun _ => le_rfl)

theorem blur_kills (t0 : 0 ≤ t) (z0 : 0 ≤ z) {a b : Deg h} {y} (l : a.1 + z y ≤ b.1) : f.blur A p h O Z F z true a ≤ f.blur A p h O Z F z false b :=
  iSup_le fun x => le_iSup_of_le (x.1, some y) <| f.row_mono (fun q => by
    have u := mul_le_mul_of_nonneg_left (l q) t0; have v := mul_nonneg t0 (show 0 ≤ x.2.elim 0 z q from x.2.rec le_rfl (z0 · q))
    dsimp at u ⊢; linarith) (by simp)

end ScaledKernel

structure IsRounded {h : (convex P).Convex} {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] (ρ : X.self.all.Alg h →+* Module.End R V)
    (T : PartialClassEmbedding.Test (X.self.all.axes h)) (K o : ℕ) (M : Deg h → Submodule R V) (e : ℝ≥0) (ℓ : ℕ → ℝ≥0) (a : ℝ) : Prop where
  has : ∃ (E : (X.self.all.axes h).Mod R) (f : _), Rounds (ρ := ρ) (o + K + 1) M e E f ∧ Infinity.Thickness.Thick T.ξ E ∧ |PartialClassEmbedding.value T.t E - a| ≤ e ∧
    ∀ ⦃c⦄, Ahead (X.self.all.rich h) K c → LatticeTranslates.Row M e f (o • (convex P).polar h + c)
  size : ∀ n ≤ o + K + 1, 𝔤 (M (n • (convex P).polar h)) ⊥ ≤ ↑(ℓ n + e) ∧ ℓ n ≤ 𝔤 (M (n • (convex P).polar h)) ⊥ + e

variable (d) [NeZero d]

theorem exists_enlarge (K o : ℕ) : ∃ C : ℕ, ∀ {P R V : Type} [Divisors P] {X : Summit.Model P d} {h} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V]
    {ρ : X.self.all.Alg h →+* Module.End R V} {T M N e x ℓ a}, IsThickenedLattice ρ T (o + K + 1 + d) K o M e ℓ a → Keeps (X.self.all.deg h) ρ M → Keeps (X.self.all.deg h) ρ N →
    M ≤ N → e ≤ x → 𝔤 (N ((o + K + 1) • (convex P).polar h)) (M ((o + K + 1) • (convex P).polar h)) ≤ x → IsRounded ρ T K o N (C * x) ℓ a ∧
      ∀ ⦃c⦄, Ahead (X.self.all.rich h) K c → 𝔤 (N (o • (convex P).polar h + c)) (M (o • (convex P).polar h + c)) + e ≤ ↑(C * x) := by
  obtain ⟨C, below⟩ := exists_below d (o + K + 1)
  refine ⟨1 + C + (d + 2), fun {P R V _ X h _ _ _ _ _ ρ T M N e x ℓ a} ⟨⟨E, f, rounds, thick, test, inner⟩, size⟩ first second le small top => ?_⟩
  replace below := below ⟨X.self.all.rich h, ⟨R⟩⟩ (rounds.mono le_rfl small) first second top
  have sum : e + C * x ≤ (1 + C + (d + 2) : ℕ) * x := by grw [small]; simp [add_mul]
  have more := le_self_add.trans sum
  have near ⦃c⦄ (dom : Ahead (X.self.all.rich h) K c) :
      𝔤 (N (o • (convex P).polar h + c)) (M (o • (convex P).polar h + c)) + e ≤ ↑((1 + C + (d + 2) : ℕ) * x) := by
    obtain ⟨y, l, k⟩ := inner dom
    grw [k.le second, top, l, small, ← C.zero_le]; push_cast; exact le_of_eq (by ring)
  refine ⟨⟨⟨E, f, ((rounds.mono (Nat.le_add_right ..) le_rfl).near fun n l => ⟨(Gauge.eq_zero _ (le _)).trans_le zero_le, below n l⟩).mono le_rfl sum, thick,
    test.trans more, fun c dom => ?_⟩, fun n l => ?_⟩, near⟩
  · obtain ⟨y, l, k⟩ := inner dom
    have up := ENNReal.coe_le_coe.2 (l.trans more)
    exact ⟨k.row.neg, k.row.inj, fun j p => (k.row.pos j p).trans up, (Gauge.anti_right _ (Submodule.map_mono (le _))).trans (k.row.le.trans up),
      ((Gauge.triangle ..).trans (add_le_add (Gauge.map_le ..) (k.row.ge.trans (ENNReal.coe_le_coe.2 l)))).trans (near dom)⟩
  obtain ⟨upper, lower⟩ := size n (by omega)
  refine ⟨((Gauge.triangle ..).trans (add_le_add (below n l) upper)).trans ?_, lower.trans (add_le_add (Gauge.mono_left _ (le _)) (ENNReal.coe_le_coe.2 more))⟩
  grw [← sum]; push_cast; exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
theorem eventually_blur : ∀ᶠ o : ℕ in atTop, ∀ K : ℕ, ∃ C C' : ℕ, o + K < C ∧ ∀ {P I : Type} [Divisors P] [Countable I] {X : Summit.Model P d} {B : Diagonal.Base X} {H ω}
    {m : ℝ} {δ η : ℝ≥0}, IsConvex H → IsLarge H → 0 ≤ m → Tendsto ω (𝓝 0) (𝓝 0) → 0 < δ → 6 * d * δ ≤ 1 → 0 < η →
    ∀ u, IsConvex (H - u) → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {wide β F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ μ₀ > (0 : ℝ≥0), ∃ e ≥ (0 : ℝ), ∀ ζ > 0, ∃ ν > 0, ∀ᶠ t in atTop,
    ∀ (f : ScaledKernel κ t) {l : Filter I} (𝓓 : Deep B H l) {J ι : Type} [Fintype J] [Fintype ι] (Z : Bool → ∀ i, (P → ℝ) → (𝓓.A i).Sub) (x : ι → Spot 𝓓 K o δ) (z : J → I → P → ℝ),
    (∀ i, 0 ≤ (𝓓.E i).1) → (∀ k, IsPreservedAnnihilator 𝓓 Z u (z k)) →
    (∀ j i ⦃D D'⦄, ∀ s ∈ secs X (D' - D), Z j i D ≤ (Z j i D').comap ((𝓓.A i).y (raise s))) →
    (∀ j, ∀ F ∈ insert 0 (Set.range fun k i => (o : ℝ) • (𝓓.E i).1 + (x k).c i), 𝓓.Rows wide C m ω (family 𝓓 (Z j) F)) →
    ∃ (O : Set Site) (r : I → κ.S.Rule), O.Countable ∧ O ⊆ .range odd ∧ (∀ i, (r i).RuleLiesOnSites O ∧ κ.C.Slight ζ (r i).B) ∧ ∀ᶠ i in l, ∀ ⦃q : κ.S.Rule⦄, q.RuleLiesOnSites (.range odd \ O) →
      κ.C.Slight ν q.B → ∀ (on : (q * r i).RuleLiesOnSites (.range odd)) (T : PartialClassEmbedding.Test (X.self.all.axes (𝓓.h i))), T.IsPlain → ∀ m', ∃ (n : ℕ) (ρ : ℕ → ℝ≥0) (g : ℕ → β),
      letI μ := ∑ k ∈ .range n, ρ k; letI error := C' * (Fintype.card (Option ι × Option J) * (C * (μ * η)))
      μ ∈ Set.Icc μ₀ μ₀⁻¹ ∧ ∀ j ⦃ℓ a⦄, (𝓓.A i).TranslatesApproximateTest T H β C δ m' η (Z j i 0) ℓ a → (∀ n ≤ C, 𝔤 (Z j i ((n + δ : ℝ) • (𝓓.h i).1)) ⊥ ≤ ℓ n + η ∧ δ * ℓ n ≤ η) →
        letI F k := (o : ℝ) • (𝓓.E i).1 + (x k).c i
        letI L := f.blur (𝓓.A i) (q * r i) (𝓓.h i) (e • H + (t * δ) • (𝓓.h i).1) (Z · i) F (z · i) j
        ∀ M ≥ L, IsLattice (f.act _ _) M → M ((o + K + 1) • (convex P).polar _) ≤ (𝔤).closure (L ((o + K + 1) • (convex P).polar _)) →
        IsRounded ((f.action on).exact _ 1).hom T K o M error (μ * ℓ ·) (∑ k ∈ .range n, ρ k * a (g k)) ∧
        ∀ k (c : Deg (𝓓.h i)), c.1 = (x k).s + (x k).c i → ∀ D ∈ (x k).degrees t, letI U := f.row (𝓓.A i) (q * r i) D (Z j i (F k))
          U ≤ M (o • (convex P).polar _ + c) ∧ 𝔤 (M (o • (convex P).polar _ + c)) U ≤ error := by
  filter_upwards [eventually_spots d] with o spots K
  obtain ⟨⟨C, far, spots⟩, C', enlarge⟩ := And.intro (spots K (o + K + 1 + d)) (exists_enlarge d K o)
  refine ⟨C, C', by omega, fun {P I _ _ X B H ω m δ η} cv large zm lim pδ small pos killer drop => ?_⟩
  obtain ⟨𝓣, valid, spots⟩ := spots (I := I) (B := B) cv large zm lim pδ small pos killer drop
  refine ⟨𝓣, valid, fun {wide β F₀} κ cell trades => ?_⟩
  obtain ⟨μ₀, pμ, e, e0, spots⟩ := spots κ cell trades
  refine ⟨μ₀, pμ, e, e0, fun ζ pζ => (spots ζ pζ).imp fun ν => .imp_right fun spots => ?_⟩
  filter_upwards [spots, eventually_ge_atTop 0] with t spots t0 f l 𝓓 J ι _ _ Z x z E0 kills keeps rows
  refine (spots f 𝓓 Z x z E0 kills keeps rows).imp fun O => .imp fun r => .imp_right <| .imp_right <| .imp_right fun spots => ?_
  filter_upwards [spots, eventually_all.2 fun k => 𝓓.deep.eventually (B.eventually_le (x k).slack (NNReal.coe_pos.2 pδ))] with i spots slack q aside slight on T plain m'
  refine (spots aside slight on T plain m').imp fun n => .imp fun ρ => .imp fun g => .imp_right fun spots j ℓ a calm size M more lattice last => ?_
  obtain ⟨blurred, top, spots⟩ := spots j calm size
  obtain ⟨rounded, near⟩ := enlarge (N := M) (x := Fintype.card (Option ι × Option J) * _) blurred ((IsAction.keeps _).2 fun _ _ _ m => f.lattice on _ _ _ _ (fn_mem m))
    ((IsAction.keeps _).2 fun _ _ _ m => lattice _ (fn_mem m)) (fun a => (f.rows_le_blur (Z := (Z · i)) j a).trans (more a)) (le_mul_of_one_le_left' (Nat.one_le_cast.2 Fintype.card_pos))
    (((Gauge.mono_left _ last).trans_eq (Gauge.closure_left ..)).trans ((Gauge.iSup_le_sum ..).trans ((Finset.sum_le_sum fun x _ => top x.1 x.2).trans (by simp))))
  refine ⟨rounded, fun k c eq D mem => ⟨(more _).trans' <| f.row_le_blur (Z := (Z · i)) (F := fun k => (o : ℝ) • (𝓓.E i).1 + (x k).c i) fun p => ?_,
    ((Gauge.triangle ..).trans (add_le_add le_rfl (spots k c eq D mem).2)).trans (near ((x k).dom eq))⟩⟩
  have u := mem.2 p; have v := mul_le_mul_of_nonneg_left (slack k p) t0; have y := mul_nonneg e0 (large.nonneg p)
  change _ ≤ _ + t * (o • (𝓓.h i).1 p + c.1 p)
  simp only [eq, 𝓓.eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at u v y ⊢; linarith

end FormsAsCovers.Summit.Far.Subquotient₃
