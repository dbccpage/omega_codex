import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Defs
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Tower

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers.Bands FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Real Filter Topology MeasureTheory NumberField
open GaussianFoundations.Ideles (Place)
open FormsAsCovers.Period.Fast (incl)
open scoped Pointwise

inductive Term (α : Type)
  | of (a : α)
  | add (a b : Term α)
  | inf (a b : Term α)
  | smul (q : ℚ) (a : Term α)
  deriving Countable

@[simp] def Term.eval {α X : Type} (f : α → X → ℝ) : Term α → X → ℝ
  | of a => f a
  | add a b => a.eval f + b.eval f
  | inf a b => a.eval f ⊓ b.eval f
  | smul q a => |(q : ℝ)| • a.eval f

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {φ ψ Q : flow Γ → ℝ} (𝒯 : AddSubmonoid (flow Γ → ℝ)) {J J' : L'.Place → ℝ}

abbrev prime (𝔭 : Place (Fld n)) : L'.Place → ℝ := Places.order (R.ext.div (Fast.ordinary L n 𝔭))

def cross (Q : flow Γ → ℝ) (v : L'.Place) : ℝ := integral (R.curve.κ v) (Fast.extendedProfile Γ Q ·)

structure Off {Y : GaussianFoundations.Flow} (Q : Y → ℝ) : Prop extends Profile Q where
  one : 1 ∉ tsupport Q

def gens : Set (L'.Place → ℝ) := 
  .range (Term.eval (Sum.elim (Sum.elim (prime R (n := n)) fun 𝔭 : Place (Fld n) => step 𝔭 • prime R 𝔭) fun Q : {Q : 𝒯 // Off Q.1} => cross R Q.1.1))

variable {R 𝒯}

theorem forall_inv {p : Z → Prop} (a : ∀ y, p (incl Γ y)⁻¹) (b : ∀ u ∉ Γ.group, p u⁻¹) (u) : p u := inv_inv u ▸ forall_incl Γ (p := (p ·⁻¹)) a b u⁻¹

theorem within_band_of_profile (a : Profile ψ) : Zeros.Within ((fun y => (incl Γ y)⁻¹) '' tsupport ψ) (Fast.extendedProfile Γ ψ) :=
  have w := Fast.within_band_of_profile a
  ⟨w.1, w.2, w.3, closure_minimal (forall_inv (Γ := Γ) (fun y (z : Fast.extendedProfile Γ ψ _ ≠ 0) => ⟨y, subset_closure fun e => z (by simp [e]), rfl⟩)
    fun _ m z => (z (band_inv_eq_zero_of_notMem Γ _ m)).elim) (a.3.image (Fast.isOpenEmbedding_incl Γ).continuous.inv).isClosed⟩

theorem Off.within (h : Off Q) : Zeros.Within {1}ᶜ (Fast.extendedProfile Γ Q) :=
  have w := within_band_of_profile h.1
  ⟨w.1, w.2, w.3, w.4.trans (Set.image_subset_iff.2 fun y m e => h.2 ((Subtype.ext (inv_eq_one.1 e) : y = 1) ▸ m))⟩

theorem Off.stable (h : Off Q) : Stable R (cross R Q) := stable_integral h.within.3 (R.curve.crosses_total.radon.integrable h.within)

theorem prime_mem (𝔭 : Place (Fld n)) : prime R 𝔭 ∈ gens R 𝒯 := ⟨.of (.inl (.inl 𝔭)), rfl⟩

theorem cross_mem (m : Q ∈ 𝒯) (h : Off Q) : cross R Q ∈ gens R 𝒯 := ⟨.of (.inr ⟨⟨Q, m⟩, h⟩), rfl⟩

theorem add_gens : J ∈ gens R 𝒯 → J' ∈ gens R 𝒯 → J + J' ∈ gens R 𝒯 := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a.add b, rfl⟩

theorem inf_gens : J ∈ gens R 𝒯 → J' ∈ gens R 𝒯 → J ⊓ J' ∈ gens R 𝒯 := by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a.inf b, rfl⟩

theorem smul_gens {q : ℚ} (p : 0 ≤ q) : J ∈ gens R 𝒯 → (q : ℝ) • J ∈ gens R 𝒯 := by
  rintro ⟨a, rfl⟩; exact ⟨a.smul q, by rw [Term.eval, abs_of_nonneg (mod_cast p)]⟩

theorem nsmul_gens (m : ℕ) (h : J ∈ gens R 𝒯) : (m : ℝ) • J ∈ gens R 𝒯 := by simpa using smul_gens m.cast_nonneg h

theorem stable_gens [IsGauss (Fld n)] (le : legField L n ≤ N.field) : J ∈ gens R 𝒯 → Stable R J := by
  rintro ⟨a, rfl⟩
  exact a.rec (Sum.rec (Sum.rec (stable_ordinary R le) fun 𝔭 => (stable_ordinary R le 𝔭).smul (log_natCast_nonneg _)) (·.2.stable))
    (fun _ _ => .add) (fun _ _ => .inf) fun _ _ h => h.smul (abs_nonneg _)

variable (R 𝒯) in
structure IsSharp (c : Chain n) (τ : (flow Γ → ℝ) →ₗ[ℝ] ℝ) (w : (L'.Place → ℝ) →ₗ[ℝ] ℝ) : Prop where
  mono {J J' : L'.Place → ℝ} : J ∈ gens R 𝒯 → J' ∈ gens R 𝒯 → J ≤ᵐ[volume] J' → w J ≤ w J'
  inf : ∀ J ∈ gens R 𝒯, ∀ J' ∈ gens R 𝒯, c.z = 0 → w (J ⊓ J') = min (w J) (w J')
  prime (𝔭) : w (prime R 𝔭) = c.zFin 𝔭
  lower (φ ψ Q : 𝒯) : Off Q.1 → (∀ x ∈ tsupport φ.1, ∀ y ∈ tsupport Q.1, φ.1 x + exp ((flow Γ).pos x) * Q.1 y < ψ.1 (y * x)) →
    IsFinite c → min (w (cross R Q.1)) (τ φ) ≤ τ ψ
  upper (φ ψ Q : 𝒯) : Off Q.1 → (∀ x ∈ tsupport φ.1, ∀ y ∈ tsupport ψ.1, φ.1 x + ψ.1 y < exp ((flow Γ).pos x) * Q.1 (y * x⁻¹)) →
    IsFinite c → min (τ φ) (τ ψ) ≤ w (cross R Q.1)

theorem excMod_cross (a : Profile φ) (b : Profile ψ) (q : Off Q) (l : ∀ x ∈ tsupport φ, ∀ y ∈ tsupport Q, φ x + exp ((flow Γ).pos x) * Q y < ψ (y * x)) (k) :
    GaussianFoundations.Graphs.excMod (cross R Q) (R.curve.K k (Fast.extendedProfile Γ ψ)) (R.curve.K k (Fast.extendedProfile Γ φ)) = 0 :=
  integral_eq_zero_of_ae <| R.curve.isLocal.mono fun v h => Fast.excTo_of_vanishes (h.vanishes (Fast.within_band_of_profile a) q.within (Fast.within_band_of_profile b).isOpen fun _ m _ m' => by
    obtain ⟨⟨x, i, rfl⟩, y, j, rfl⟩ := And.intro ((within_band_of_profile a).4 m) ((within_band_of_profile q.1).4 m')
    refine (Crossings.binomial _).below ((within_band_of_profile a).3 _) (div_nonneg (q.within.3 _) (Z.exp_pos _).le) ?_
    simp only [← mul_inv_rev, ← map_mul, Fast.band_inv_incl_eq_finrank_mul, Flow.exp, Flow.pos_inv, pos_incl, exp_neg, div_inv_eq_mul]
    linarith [mul_lt_mul_of_pos_left (l x i y j) (Link.field_degree_pos (n := n))]) (Fast.within_band_of_profile a).profile (Fast.within_band_of_profile b).profile k

variable {P : Type} {l : Filter P} {o : Triple L' Z →ₗ[ℝ] P → ℝ} {c : P → Chain n} {𝔼 : Submodule ℝ (Triple L' Z)}

theorem min_le_cross [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] {𝓧 : Pencil R} (h : 𝓧.Obeys l 𝔼 o) (a : Profile φ) (b : Profile ψ) (q : Off Q) (m : 𝓧.HasEquationOf 𝔼 (0, cross R Q, 0))
    (lt : ∀ x ∈ tsupport φ, ∀ y ∈ tsupport ψ, φ x + ψ y < exp ((flow Γ).pos x) * Q (y * x⁻¹)) {θ₁ θ₂} (n₁ : 𝓧.HasEquationOf 𝔼 (θ₁, 0, 0)) (n₂ : 𝓧.HasEquationOf 𝔼 (θ₂, 0, 0))
    (l₁ : θ₁ ≤ profileDivisor Γ φ) (l₂ : θ₂ ≤ profileDivisor Γ ψ) : ∀ᶠ p in l, 𝓧.IsFinite o p → min (𝓧.ord o (θ₁, 0, 0) p) (𝓧.ord o (θ₂, 0, 0) p) ≤ 𝓧.ord o (0, cross R Q, 0) p := by
  replace a := within_profileDivisor a; replace b := within_band_of_profile b
  obtain ⟨A, C, f, g, u, v, z, len, tail⟩ := Crossings.Inside.bound (c := R.curve) ⟨q.within.isOpen, ⟨a.2, a.1, a.3⟩, ⟨b.2, b.1, b.3⟩, fun _ m _ m' => by
    obtain ⟨⟨x, i, rfl⟩, y, j, rfl⟩ := And.intro (a.4 m) (b.4 m')
    refine (Crossings.binomial _).below (a.3 _) (div_nonneg (b.3 _) (Z.exp_pos _).le) ?_
    have := mul_lt_mul_of_pos_left ((inv_mul_lt_iff₀ (exp_pos _)).2 (lt x i y j)) (Link.field_degree_pos (n := n))
    simp only [show incl Γ x * (incl Γ y)⁻¹ = (incl Γ (y * x⁻¹))⁻¹ by simp, Fast.band_inv_incl_eq_finrank_mul, profileDivisor_incl, Flow.exp, pos_incl, exp_neg, div_eq_mul_inv]
    linarith⟩ (q.within.4 · rfl)
  replace u : profileDivisor Γ φ ≤ Z.adj A := Rules.Within.le ⟨a.profile, a.1, u⟩ f.fin.adj.1
  replace v : Fast.extendedProfile Γ ψ ≤ C := Rules.Within.le ⟨b.profile, b.1, v⟩ g.fin.1
  exact h.min_le ⟨.zero, q.stable, .zero⟩ m n₁ n₂ (.of_open f.fin.adj.1 .zero) (.of_open g.fin.adj.1 .zero) ⟨l₁.trans u, le_rfl⟩ ⟨l₂.trans (Rules.adj_mono v), le_rfl⟩
    fun ρ p => Eqns.spans_of_cross q.stable f.fin g.fin z p len (R.curve.isLocal.mono fun x h => tail x _ h.1)

variable [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [CountableInterFilter l] {le : legField L n ≤ N.field}

theorem eventually_sharp {𝓕 : Set (flow Γ → ℝ)} {Θ} (h : Anchored R o c le l 𝔼) (r : Ready R (trueEquationBands R n 𝔼) 𝓕 Θ) (supply : IsDenseProfileMonoid 𝒯) [Countable 𝒯]
    (has : ∀ J ∈ gens R 𝒯, (0, J, 0) ∈ named R n 𝔼) {τ : P → (Z → ℝ) →ₗ[ℝ] ℝ} (spreads : ∀ᶠ p in l, (c p).z = 0 →
      Spreads Γ.group (trueEquationBands R n 𝔼) (graph (c p)) (τ p) ∧ ∀ f ∈ trueEquationBands R n 𝔼, τ p f = (orderAt R o c p ∘ₗ .inl ..) f) :
    ∀ᶠ p in l, IsSharp R 𝒯 (c p) (τ p ∘ₗ profileDivisor Γ) (orderAt R o c p ∘ₗ .inr .. ∘ₗ .inl ..) := by
  obtain ⟨s, count, sub⟩ := h.countable
  obtain ⟨𝔮⟩ : Nonempty (Place (Fld n)) := inferInstance
  have span {f} (m : f ∈ trueEquationBands R n 𝔼) : f ∈ Submodule.span ℝ (LinearMap.fst ℝ _ _ '' s) := by
    simpa [balance] using Submodule.apply_mem_span_image_of_mem_span (.fst ℝ _ _) (sub m.2)
  suffices k : ∀ᶠ p in l, _ from k.mono fun p (k : _ ∧ _ ∧ _ ∧ _ ∧ _) => ⟨@k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩
  refine (h.nonneg.mono fun p k J J' a b l => ?_).and <| ((eventually_countable_ball (Set.countable_range _)).2 fun J a =>
    (eventually_countable_ball (Set.countable_range _)).2 fun J' b => ?_).and <| (eventually_countable_forall.2 fun 𝔭 => ?_).and (.and ?_ ?_)
  · have := k _ (sub_mem (has J' b) (has J a)) (by simp) (l.mono fun _ => sub_nonneg.2) (.of_forall (by simp))
    rwa [map_sub, sub_nonneg] at this
  · have m := has _ (inf_gens a b); replace a := has J a; replace b := has J' b
    filter_upwards [(h.obeys 𝔮).ord_inf ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ ⟨m.1, m.2⟩, h.poles 𝔮] with p k e z
    replace k : o (balance R n _) p = min (o (balance R n _) p) (o (balance R n _) p) := k (by simpa [z] using e.1)
    simpa [orderAt_eq a.1, orderAt_eq b.1, orderAt_eq m.1, z, Triple.deg₂] using k
  · have e : balance R n (0, spot R (some 𝔭), 0) = (0, (pencil R le 𝔭).div, 0) := by simp [balance, Triple.deg₁, Triple.deg₂, integral_spot, pencil]
    filter_upwards [h.legs 𝔭] with p legs
    rw [← mul_right_inj' (Link.field_degree_pos (n := n)).ne', ← smul_eq_mul, ← map_smul]
    refine (orderAt_eq (first_mem (pencil R le 𝔭).3) p).trans ?_
    erw [e, legs.1]; simp [Triple.deg₁, Triple.deg₂, Pencil.deg_zero]
  all_goals
    refine eventually_countable_forall.2 fun φ => eventually_countable_forall.2 fun ψ => eventually_countable_forall.2 fun Q =>
      eventually_imp_distrib_left.2 fun q => eventually_imp_distrib_left.2 fun lt => ?_
    have a := supply.1 φ.2; have b := supply.1 ψ.2; have m := has _ (cross_mem Q.2 q)
  · filter_upwards [spreads, eventually_pairs (count.image _) (fun _ m => span m.1) (fun _ m => span m.1.mem) (orderAt R o c · ∘ₗ .inl ..)
      (Q := fun p x y => IsFinite (c p) → min (1 * orderAt R o c p (0, cross R Q.1, 0)) x ≤ y) (fun _ => isClosed_imp isOpen_const (isClosed_le (by fun_prop) (by fun_prop)))
      (h.divides r q.stable m a b one_pos (by simpa using excMod_cross a b q lt))] with p s k fin
    obtain ⟨s, eq⟩ := s fin.1
    refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨f, m, lo, x⟩ := (r.exists_between s (h.fixed p) a (half_pos e)).1
    obtain ⟨g, m', hi, y⟩ := (r.exists_between s (h.fixed p) b (half_pos e)).2
    replace k := k f ⟨m, lo⟩ g ⟨m', hi⟩ fin
    rw [← eq f m, ← eq g m'.mem, min_le_iff] at k
    exact min_le_iff.2 (k.imp (fun _ => by dsimp; linarith) fun _ => by dsimp; linarith)
  filter_upwards [spreads, eventually_pairs (l := l) (A := {f ∈ trueEquationBands R n 𝔼 | f ≤ profileDivisor Γ φ}) (B := {f ∈ trueEquationBands R n 𝔼 | f ≤ profileDivisor Γ ψ}) (count.image _)
    (fun _ m => span m.1) (fun _ m => span m.1) (orderAt R o c · ∘ₗ .inl ..) (Q := fun p x y => IsFinite (c p) → min x y ≤ orderAt R o c p (0, cross R Q.1, 0))
    (fun _ => isClosed_imp isOpen_const (isClosed_le (by fun_prop) (by fun_prop))) fun f x g y =>
      ((h.finite 𝔮).and (min_le_cross (h.obeys 𝔮) a b q ⟨m.1, m.2⟩ lt ⟨x.1.1, x.1.2⟩ ⟨y.1.1, y.1.2⟩ x.2 y.2)).mono fun p k fin => by
        simp only [LinearMap.comp_apply, ← orderAt_finite x.1.1 fin, ← orderAt_finite y.1.1 fin, ← orderAt_finite m.1 fin]; exact k.2 (k.1 fin)] with p s k fin
  obtain ⟨s, eq⟩ := s fin.1
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨f, m, lo, x⟩ := (r.exists_between s (h.fixed p) a e).1
  obtain ⟨g, m', lo', y⟩ := (r.exists_between s (h.fixed p) b e).1
  replace k := k f ⟨m, lo⟩ g ⟨m', lo'⟩ fin
  rw [← eq f m, ← eq g m', min_le_iff] at k
  exact min_le_iff.2 (k.imp (fun _ => by dsimp; linarith) fun _ => by dsimp; linarith)

end FormsAsCovers.Summit.Cover
