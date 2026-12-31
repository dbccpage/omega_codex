import Gln.GaussianModel.FormsAsCovers.Cover.Base.DegreeEqualsMass
import Gln.GaussianModel.FormsAsCovers.Cover.Model.Tropical

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Powers.Bands FormsAsCovers.Close Link GraphMeasures Filter Topology MeasureTheory NumberField
open Over (extra Total Realises)
open Grand.Limit (units Divisors)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {P : Type} (E : (ℕ →₀ ℝ) →ₗ[ℝ] Triple L' Z) (x : P → Pair n × (ℕ → ℝ))

def IsOrderOf (T : Triple L' Z) (V : P → ℝ) : Prop :=
  T ∈ triples R ∧ ∃ χ, E χ = balance R (base n) T ∧ ∀ p, V p = extra (x p).2 χ + T.deg₁ * (x p).1.det.z + T.deg₂ * (x p).1.det.mirror.z

variable {R} [IsPrincipalIdealRing (𝓞 (Fld n))]

structure IsTrue [Divisors P] {A 𝒯} (D : Period.Base ((boxes (n := base n) R Γ).only A) (total P) 𝒯) : Prop where
  orders : HasOrders (fun p => (x p).1.det) D.order D
  obeys : GraphMeasures.Obeys ((boxes (n := base n) R Γ).only A) 𝒯 (fun p => (x p).1.det) D.order D.fibre ⊤
  nonneg {f V} : IsOrderOf R E x (f, 0, 0) V → 0 ≤ f → 0 ≤ V
  fibre (J : A) : IsOrderOf R E x (0, J.1.div, 0) ((fdeg n * ∫ v, J.1.div v) • D.fibre J)
  le {θ f V p} : θ ∈ weightDominated _ 2 → IsOrderOf R E x (f, 0, 0) V → profileDivisor (n := base n) Γ θ ≤ f → (x p).1.det.z = 0 → D.order p θ ≤ V p
  above {θ} : θ ∈ weightDominated _ 2 → Continuous θ → ∀ ε > 0, ∃ f V, IsOrderOf R E x (f, 0, 0) V ∧ profileDivisor (n := base n) Γ θ ≤ f ∧ |Rules.comass f - ∫ y, θ y| ≤ ε
  near {ψ} : ψ ∈ 𝒯 → ∀ᶠ j in atTop, ∃ θ ∈ D.thetas, (∃ V, IsOrderOf R E x (profileDivisor (n := base n) Γ θ, 0, 0) V) ∧ ∀ y, 2 * |θ y - ψ y| ≤ D.slack j y
  slack (j : ℕ) : ∃ W, Late 2 W ∧ D.slack j = 2 • (W ∘ (flow Γ).pos) ∧ ∀ t, W t ≤ 1 / (j + 1) * Real.exp (-|t| / 8)
  slack_le : ∀ ε > 0, ∀ᶠ j in atTop, ∃ f V, IsTheta R.curve.square f ∧ IsOrderOf R E x (f, 0, 0) V ∧ profileDivisor (n := base n) Γ (D.slack j) ≤ f ∧ Rules.comass f ≤ ε

variable [NeZero n] [IsGauss (Fld n)] (le : legField L (base n) ≤ N.field) (group : Γ.group = Graph.Base.fixing le)
include group

variable (R) in
theorem exists_ready (lie : Z.Lie) : ∃ (𝓕 : Set (flow Γ → ℝ)) (Θ : _) (s : Set (Z → ℝ)), Approximates 𝓕 ∧ s.Countable ∧
    ∀ 𝓔 : Submodule ℝ _, (∀ f ∈ s, IsTheta R.curve.square f → f ∈ 𝓔) → Ready (n := base n) R 𝓔 𝓕 Θ := by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  obtain ⟨_, G⟩ := Bands.exists_spectrum R
  obtain ⟨𝓕, count, near, signed⟩ := exists_approximates (n := base n) (Γ := Γ) G (group ▸ isHalf le)
  obtain ⟨⟨Θ, fast, pos, theta, -⟩, Ω, wide, big⟩ := And.intro (exists_profile le R lie le R lie) (exists_slow G)
  choose! b _ _ x y decay using fun θ m => (signed θ m).1
  have move (j : ℤ) := group ▸ (isHalf le).isTheta_move theta j
  exact ⟨𝓕, Θ, _, near, (((count.image b).union (count.image fun θ => profileDivisor (n := base n) Γ θ + b θ)).union
    (Set.countable_range fun j : ℤ => lift Γ.group (Θ <| · - j))).insert Ω, fun 𝓔 h => ⟨near, fun m => ⟨⟨_, h _ (.inr (.inl (.inl ⟨_, m, rfl⟩))) (y _ m),
      h _ (.inr (.inl (.inr ⟨_, m, rfl⟩))) (x _ m), x _ m, y _ m, decay _ m⟩, (signed _ m).2⟩, fast, pos, fun j => ⟨h _ (.inr (.inr ⟨j, rfl⟩)) (move j), move j⟩,
        Ω, h _ (.inl rfl) wide, wide, big⟩⟩

local notation "𝔽" => CoverField.of N

variable (R) in
theorem exists_true (rich : (consts R.curve).Rich) (lie : Z.Lie) (two : 2 ≤ frank n) (𝓖 : Grand.Setting L n) (𝓗 : Grand.Setting L (base n)) (𝓜 : (𝔽).Moderate)
    (𝓣 : (𝔽).Two) (S) : ∃ E u, AreEquations R E u ∧ ∀ᶠ p in R.ext.copies, ∃ U cauchy, ∀ J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u p) U cauchy) (.inr ..),
      HaveSameLegs (F := 𝔽) J.left J.third → ∃ (G : Set _) (P : Type) (_ : Meets (2 * frank n - 1) P) (x : P → _), Model.ArePlaces {q | (q.1.det, q.2) ∈ G} J x ∧
        ∃ (A : Set (Fibre R (base n))) (𝒯 : AddSubmonoid _), (A.Countable ∧ (∀ J ∈ A, J.prime ∉ S) ∧ (boxes (n := base n) R Γ).Enough S A 𝒯) ∧ Countable 𝒯 ∧ IsDenseProfileMonoid 𝒯 ∧
          ∃ D : Period.Base ((boxes (n := base n) R Γ).only A) (total P) 𝒯, IsTrue E x D := by
  obtain ⟨𝓕, Θ, s, near, count, ready⟩ := exists_ready R le group lie
  choose 𝒯 slack supplies using fun K : ℕ => near.exists_supplies (K := K + 2) (by simp)
  have few (K) := (supplies K).countable
  choose A small good enough using fun K => (boxes (n := base n) R Γ).exists_enough S (𝒯 K)
  have few' (K) := (small K).to_subtype
  have all := Set.countable_iUnion small
  obtain ⟨E, u, eqs, mem, h⟩ := Link.main le rich lie 𝓖 𝓗 𝓜 𝓣 <| (((count.image (·, 0, 0)).union (all.image fun J => (0, J.whole, 0))).union
    (all.image fun J => (0, J.whole ⊓ J.depth • crossings R, 0))).insert (0, crossings R, 0)
  replace ready := ready (trueEquationBands R (base n) E.range) fun f m t => mem _ (.inr (.inl (.inl ⟨f, m, rfl⟩))) (theta_mem_triples t)
  have cross := (exists_crossings R).choose_spec.1
  have has (K J) (m : J ∈ A K) : HasFibre E.range J := have m := Set.mem_iUnion_of_mem K m
    ⟨mem _ (.inr (.inl (.inr ⟨J, m, rfl⟩))) (first_mem J.stable), mem _ (.inl rfl) (first_mem cross),
      mem _ (.inr (.inr ⟨J, m, rfl⟩)) (first_mem (J.stable.inf (cross.smul J.depth_pos.le)))⟩
  refine ⟨E, u, eqs, h.mono fun _ ⟨U, cauchy, steady, h⟩ => ⟨U, cauchy, fun J tie => ?_⟩⟩
  obtain ⟨P₀, _, x₀, r, -⟩ := J.exists_places steady
  obtain ⟨o, h⟩ := h J tie r
  obtain ⟨τ, zero, spreads⟩ : ∃ τ : P₀ → (Z → ℝ) →ₗ[ℝ] ℝ, (∀ p, (x₀ p).1.det.z ≠ 0 → τ p = 0) ∧ ∀ᶠ p in almost P₀, (x₀ p).1.det.z = 0 →
      Spreads Γ.group (trueEquationBands R (base n) E.range) (graph (x₀ p).1.det) (τ p) ∧
        ∀ f ∈ trueEquationBands R (base n) E.range, τ p f = orderAt R o (fun p => (x₀ p).1.det) p (f, 0, 0) := by
    obtain ⟨G, full, k⟩ := h.spreads.exists_mem
    choose! τ k using k
    exact ⟨fun p => if (x₀ p).1.det.z = 0 then τ p else 0, fun _ z => ite_eq_right z, Eventually.mono full fun p m z => by rw [group]; simpa only [z, ite_true] using k p m z⟩
  choose T full obeys using fun K => (h.toAnchored.rules ready (has K) (supplies K).1 zero spreads).exists_top
  obtain ⟨G, full, facts⟩ := ((eventually_countable_forall (p := fun p K => p ∈ T K)).2 full |>.and <| h.eq.and <| h.bounded.and <| h.nonneg.and spreads).exists_mem
  obtain ⟨P, _, x, places⟩ := Model.exists_places (S := {q | (q.1.det, q.2) ∈ (fun p => ((x₀ p).1.det, (x₀ p).2)) '' G}) J steady two
    (r.lives (mem_of_superset full fun p m => ⟨p, m, rfl⟩)) fun i => ⟨(0, .single i 1), fun q ⟨p, m, e⟩ fin => by
      rw [Prod.mk.injEq] at e; simp [Over.val, extra, abs_of_nonneg (e.2 ▸ (facts p m).2.2.1 (e.1 ▸ fin) i)]⟩
  choose f m e using fun p => (places.mem p).1
  replace facts (p) := facts _ (m p)
  simp only [Prod.mk.injEq] at e
  have unit (χ) : (fun p => extra (x p).2 χ) ∈ units P := (places.mem_units _).2 ⟨(0, χ), by simp [Over.val]⟩
  have order {T V} : IsOrderOf R E x T V → T ∈ named R (base n) E.range ∧ ∀ p, V p = orderAt R o (fun p => (x₀ p).1.det) (f p) T := fun ⟨t, χ, eq, v⟩ =>
    ⟨⟨t, χ, eq⟩, fun p => by rw [v, orderAt_eq t, ← eq, (facts p).2.1, (e p).1, (e p).2]⟩
  have name {T} (m : T ∈ named R (base n) E.range) : IsOrderOf R E x T fun p => orderAt R o (fun p => (x₀ p).1.det) (f p) T :=
    ⟨m.1, m.2.imp fun χ eq => ⟨eq, fun p => ((order ⟨m.1, χ, eq, fun _ => rfl⟩).2 p).symm⟩⟩
  have under {θ g V p} (a : θ ∈ weightDominated _ 2) (v : IsOrderOf R E x (g, 0, 0) V) (l : profileDivisor (n := base n) Γ θ ≤ g) (z : (x p).1.det.z = 0) :
      τ (f p) (profileDivisor (n := base n) Γ θ) ≤ V p :=
    have s := (facts p).2.2.2.2 ((e p).1 ▸ z); (s.1.le (n := base n) a (order v).1 l).trans_eq ((s.2 _ (order v).1).trans ((order v).2 p).symm)
  obtain ⟨K, make⟩ := ((tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).eventually (GraphMeasures.exists_base (Y := flow Γ) places.dets)).exists
  replace obeys := obeys K f fun p => (facts p).1 K
  rw [show (fun p => (x₀ p).1.det) ∘ f = fun p => (x p).1.det from funext (e · |>.1)] at obeys
  have scale (J : A K) := (mul_pos (Link.field_degree_pos (n := base n)) J.1.pos).ne'
  obtain ⟨D, orders, fibre, slacks⟩ := make (supplies K) obeys (fun _ => near.1) (fun θ m => by
    obtain ⟨signed, late⟩ := ready.signed m
    obtain ⟨-, χ, -, v⟩ := name signed.mem
    refine ⟨_, unit χ, fun p fin => le_antisymm ?_ ?_⟩
    · exact (under (p := p) late (name signed.mem) le_rfl fin.1).trans_eq ((v p).trans (by simp only [fin.1, fin.2, mul_zero, add_zero]))
    have := under (p := p) (neg_mem late) (name (T := LinearMap.inl ℝ _ _ _) (neg_mem signed.mem)) (map_neg ..).le fin.1
    simpa only [map_neg, neg_le_neg_iff, v, fin.1, fin.2, mul_zero, add_zero] using! this) fun J => by
      obtain ⟨-, χ, -, v⟩ := name (has K J J.2).div
      have := Link.field_degree_pos (n := base n); have : 0 < ∫ v, J.1.div v := J.1.pos
      convert Submodule.smul_mem _ (fdeg (base n) * ∫ v, J.1.div v)⁻¹ (unit χ) using 2 with p
      simp only [Function.comp_apply, fibreAt, v, Triple.deg₁, Triple.deg₂]
      generalize ∫ v, J.1.div v = a at this; simp; field_simp; ring
  refine ⟨_, P, _, x, places, A K, 𝒯 K, ⟨small K, good K, enough K⟩, few K, (supplies K).1, D, orders.1 ▸ orders, by rwa [orders.1, fibre],
    fun v l p => ((facts p).2.2.2.1 _ (order v).1 l .rfl .rfl).trans_eq ((order v).2 p).symm, fun J => ?_, fun a v l z => orders.1 ▸ under a v l z,
    fun a c ε e => (ready.covers.exists_comass le_rfl (group ▸ isHalf le) a c e).imp fun _ k => ⟨_, name k.1, k.2⟩, fun m => ?_,
    fun j => ⟨_, (slacks j).2.1, (slacks j).1, (supplies K).small j⟩, fun ε e => ?_⟩
  · convert name (has K J J.2).div using 1; rw [fibre]; exact funext fun p => mul_div_cancel₀ _ (scale J)
  · exact ((supplies K).near m).mono fun j ⟨⟨θ, k, l⟩, _⟩ => ⟨θ, (slacks j).2.2 θ k _ m l, ⟨_, name (ready.signed k).1.mem⟩, fun y => by simpa [(slacks j).1] using l y⟩
  obtain ⟨δ, d, above⟩ := ready.covers.exists_small le_rfl (group ▸ isHalf le) e
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos d)] with j l
  obtain ⟨g, m, t, k⟩ := above _ ((slacks j).2.1.add (slacks j).2.1) fun t => by grw [Pi.add_apply, (supplies K).small, l]; linarith
  exact ⟨g, _, t, name m, by rw [(slacks j).1, two_nsmul]; exact k⟩

end FormsAsCovers.Cover
