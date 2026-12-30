import Gln.GaussianModel.AllRanks.VarietyProperties.ShtukaCover

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open scoped Pointwise

variable {J K F F₀ E I α : Type} [OpField K] [OpField F] [Consts K F] [OpField F₀] [Consts K F₀] [AddCommGroup E] [Module ℚ E] {d : ℕ} {𝒰 : Ultrafilter I}

def IsNarrow (X : Pads K E) (Q : Val E → ℝ) (ε : ℝ) (N : Set X.F) : Prop :=
  ∀ᶠ i in late, excess K (X.κ i * X.vol Q) (tens N (X.pad Q i)) (od '' X.pad (Q + Q) i) ≤ ε

def HasGrowth (X : Pads K E) (Q : Val E → ℝ) (n : ℕ) (δ : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ i in late, ∃ μ ≥ 1, ∃ R : Ray K X.F e μ δ, IsNarrow X Q δ R.prod ∧ excess K (C * μ) (tens (X.pad ((n : ℝ) • Q) i) R.prod) ∅ ≤ δ

def IsEven (X : Pads K E) : Prop := ∀ D, IsPolytope D → IsStable K late X.κ (X.pad D) (X.vol D)

theorem IsNarrow.mono {X : Pads K E} {Q ε δ N} (h : IsNarrow X Q ε N) (l : ε ≤ δ) : IsNarrow X Q δ N := Eventually.mono h fun _ => l.trans'

theorem HasGrowth.mono {X : Pads K E} {Q n ε δ e C} (h : HasGrowth X Q n ε e C) (l : ε ≤ δ) : HasGrowth X Q n δ e C :=
  Eventually.mono h fun _ ⟨μ, z, R, a, b⟩ => ⟨μ, z, R.weaken l, a.mono l, b.trans l⟩

section
variable {F' F'' : Type} [OpField F'] [OpField F''] [Consts F₀ F] [Consts F₀ F'] [Consts F₀ F'']

abbrev term (x : AddChar E F) (p : E × F₀) : F := x p.1 * emb F₀ F p.2

def Shaped (x : AddChar E F) (P : Set (E × F₀) → Prop) (N : Set F) : Prop := ∃ (g : 𝔖) (t : Set (E × F₀)), P t ∧ (g • ·) '' N ⊆ term x '' t

variable (F₀) in
def Receives (x : AddChar E F) (y : AddChar E F') : Prop := ∃ h : F →ₒ F', Surjective h ∧ (∀ φ, h (x φ) = y φ) ∧ ∀ s, h (emb F₀ F s) = emb F₀ F' s

omit [Module ℚ E] in
theorem Receives.refl (x : AddChar E F) : Receives F₀ x x := ⟨.id F, surjective_id, fun _ => rfl, fun _ => rfl⟩

omit [Module ℚ E] in
theorem Receives.trans {x : AddChar E F} {y : AddChar E F'} {z : AddChar E F''} : Receives F₀ x y → Receives F₀ y z → Receives F₀ x z
  | ⟨f, s, a, b⟩, ⟨g, t, c, d⟩ => ⟨g.comp f, t.comp s, fun φ => (congrArg g (a φ)).trans (c φ), fun s => (congrArg g (b s)).trans (d s)⟩

end

variable [Countable I] [Countable α] [Module.Finite ℚ E] [HasPoints K F] [Consts F₀ F]

set_option maxHeartbeats 600000 in
theorem Vol.exists_of_filter (A : α → Set (E × F₀)) (ℱ : Filter J) [ℱ.NeBot] (Y : Numbers E d) {x : AddChar E F} (scalar : ∀ (g : 𝔖) φ, g • x φ = x φ) {H : Val E → ℝ}
    (poly : IsPolytope H) (absorbs : ∀ φ, ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G) (big : 0 < Y.num (.of H ^ d)) {grid : J → AddSubgroup E}
    (mem : ∀ φ, ∀ᶠ j in ℱ, φ ∈ grid j) (discrete : ∀ j (D : Val E → ℝ), {φ ∈ grid j | ∀ G : Val E, G φ ≤ D G}.Finite) {base : J → Set F}
    (fin : ∀ j, (base j).Finite) {κ : J → ℕ} (pos : ∀ j, 0 < κ j) (top : Tendsto κ ℱ atTop)
    (upper : ∀ D, IsPolytope D → ∀ Λ > 0, ∀ w > Y.num (.of D ^ d) / d.factorial, ∀ᶠ j in ℱ, Λ * excess K (κ j * Λ) (padOf x (grid j) (base j) D) ∅ ≤ w)
    (lower : ∀ D, IsPolytope D → ∀ Λ > 0, Λ < Y.num (.of D ^ d) / d.factorial → ∀ c < 1, ∀ᶠ j in ℱ, c ≤ excess K (κ j * Λ) (padOf x (grid j) (base j) D) ∅)
    (Narrow : ℝ → Set F → Prop) (finite : ∀ s N, Narrow s N → N.Finite) (defect : ∀ t : ℚ, 0 < t → ∀ ε > 0, ∃ s > 0, ∀ N, Narrow s N →
      ∀ᶠ j in ℱ, excess K (κ j) (tens N (padOf x (grid j) (base j) ((t : ℝ) • H))) (od '' padOf x (grid j) (base j) (0 + (2 * t : ℝ) • H)) ≤ ε)
    (narrow : ∀ s > 0, ∀ᶠ j in ℱ, Narrow s (base j))
    (growth : ∀ s > 0, ∀ n : ℕ, ∀ δ > 0, ∃ e C, ∀ᶠ j in ℱ, ∃ μ ≥ 1, ∃ R : Ray K F e μ δ, Narrow s R.prod ∧
      excess K (C * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • H)) R.prod) ∅ ≤ δ) {u : E → I → F₀} (adjoins : Adjoins K F₀ x)
    (graded : ∀ N, Narrow 1 N → N ⊆ range x * range (emb F₀ F)) (quot : ∀ φ, ∀ s > 0, ∀ᶠ i in 𝒰, Narrow s {x (-φ) * emb F₀ F (u φ i)})
    {good : ℕ → Set (E × F₀) → Prop} (shape : ∀ m, ∀ᶠ j in ℱ, Shaped x (good m) (base j)) :
    ∃ X : Variety K E d, X.numbers = Y ∧ X.H = H ∧ ∃ _ : Consts F₀ X.F, 
      (X.Covers 𝒰 u ∧ Receives F₀ x X.x ∧ IsEven X.toPads ∧ ∀ m, ∀ᶠ i in late, Shaped X.x (good m) (X.base i)) ∧ ∀ Q (δ : ℚ), IsPolytope Q →
      let Thin N := ∀ᶠ j in ℱ, excess K (κ j * Volume.vol Y Q) (tens N (padOf x (grid j) (base j) Q)) (od '' padOf x (grid j) (base j) (Q + Q)) ≤ δ
      (∀ a, Thin (term x '' A a) → IsNarrow X.toPads Q δ (term X.x '' A a)) ∧ ∀ n e C : ℕ, (∀ᶠ j in ℱ, ∃ μ ≥ 1, ∃ R : Ray K F e μ δ, Thin R.prod ∧
        excess K (C * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • Q)) R.prod) ∅ ≤ δ) → HasGrowth X.toPads Q n δ e C := by
  obtain ⟨𝒢, _, _, two⟩ := exists_sequences ℱ
  have one {R : J → Prop} (h : ∀ᶠ a in ℱ, R a) : ∀ᶠ f in 𝒢, ∀ᶠ m in late, R (f m) := by simpa using two (R := fun a _ => R a) (by simpa)
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {D : Val E → ℝ // IsPolytope D} := by
    choose s a b using fun D : {D : Val E → ℝ // IsPolytope D} => isPolytope_iff.1 D.2
    have l D D' (e : s D = s D') : D.1 ≤ D'.1 := fun G => let ⟨φ, m, k⟩ := b D G; k ▸ a D' φ (e ▸ m) G
    exact Injective.countable (f := s) fun D D' e => Subtype.ext ((l _ _ e).antisymm (l _ _ e.symm))
  choose s z defect using fun t ε : {q : ℚ // 0 < q} => defect t t.2 ε (mod_cast ε.2)
  choose e C growth using fun t ε (δ : {q : ℚ // 0 < q}) n => growth _ (z t ε) n δ (mod_cast δ.2)
  choose N growth using fun t ε δ n => Eventually.choice (r := fun j N => Narrow (s t ε) N ∧ ∃ μ ≥ 1, ∃ R : Ray K F (e t ε δ n) μ δ.1, R.prod = N ∧
    excess K (C t ε δ n * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • H)) N) ∅ ≤ δ.1) ((growth t ε δ n).mono fun _ ⟨μ, l, R, a, b⟩ => ⟨_, a, μ, l, R, rfl, b⟩)
  have all {α : Type} [Countable α] {p : α → (ℕ → J) → Prop} (h : ∀ a, ∀ᶠ f in 𝒢, p a f) : ∀ᶠ f in 𝒢, ∀ a, p a f := eventually_countable_forall.2 h
  have imp {a : Prop} {p : (ℕ → J) → Prop} (h : a → ∀ᶠ f in 𝒢, p f) : ∀ᶠ f in 𝒢, a → p f := eventually_imp_distrib_left.2 h
  have quots : ∀ᶠ f in 𝒢, ∀ (t ε : {q : ℚ // 0 < q}) (φ : E) (i : I), Narrow (s t ε) {x (-φ) * emb F₀ F (u φ i)} → ∀ᶠ m in late,
      excess K (κ (f m)) (tens {x (-φ) * emb F₀ F (u φ i)} (padOf x (grid (f m)) (base (f m)) ((t.1 : ℝ) • H)))
        (od '' padOf x (grid (f m)) (base (f m)) (0 + (2 * t.1 : ℝ) • H)) ≤ ε.1 := by
    simp only [eventually_countable_forall, eventually_imp_distrib_left]
    intro t ε φ i h
    exact (one (defect t ε _ h) :)
  let T (Q : {D : Val E → ℝ // IsPolytope D}) (δ : ℚ) (N j) :=
    excess K (κ j * Volume.vol Y Q) (tens N (padOf x (grid j) (base j) Q)) (od '' padOf x (grid j) (base j) (Q.1 + Q.1)) ≤ δ
  have thin := all fun Q => all fun δ => all fun a => imp (one (R := T Q δ (term x '' A a)))
  have rays := all fun Q => all fun δ : ℚ => all fun n : ℕ => all fun e => all fun C : ℕ => imp fun h : ∀ᶠ j in ℱ, ∃ μ ≥ 1, ∃ R : Ray K F e μ δ,
      (∀ᶠ i in ℱ, T Q δ R.prod i) ∧ excess K (C * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • Q.1)) R.prod) ∅ ≤ δ =>
    show ∀ᶠ f in 𝒢, ∀ᶠ m in late, ∃ μ ≥ 1, ∃ R : Ray K F e μ δ, (∀ᶠ i in late, T Q δ R.prod (f i)) ∧
        excess K (C * μ) (tens (padOf x (grid (f m)) (base (f m)) ((n : ℝ) • Q.1)) R.prod) ∅ ≤ δ by
      obtain ⟨N, h⟩ := Eventually.choice (r := fun j N => (∀ᶠ i in ℱ, T Q δ N i) ∧ ∃ μ ≥ 1, ∃ R : Ray K F e μ δ, R.prod = N ∧
        excess K (C * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • Q.1)) R.prod) ∅ ≤ δ) (h.mono fun _ ⟨μ, l, R, a, b⟩ => ⟨_, a, μ, l, R, rfl, b⟩)
      filter_upwards [one h, two (h.mono fun _ => And.left)] with f a b
      filter_upwards [a, b] with m ⟨_, μ, l, R, e, few⟩ b using ⟨μ, l, R, e ▸ b, few⟩
  refine (eventually_const (f := 𝒢)).1 ?_
  filter_upwards [all fun m => one (shape m), thin, rays, one (narrow 1 one_pos), quots, all fun φ => one (mem φ), all fun n => one (top.eventually_ge_atTop n),
    all fun D : {D // IsPolytope D} => all fun Λ : ℚ => all fun w : ℚ => imp fun p => imp fun l => one (upper D.1 D.2 Λ p w l),
    all fun D : {D // IsPolytope D} => all fun Λ : ℚ => all fun c : ℚ => imp fun p => imp fun l => imp fun k => one (lower D.1 D.2 Λ p l c k),
    all fun t : {q : ℚ // 0 < q} => all fun ε : {q : ℚ // 0 < q} => two ((narrow _ (z t ε)).mono fun _ => defect t ε _),
    all fun t => all fun ε => all fun δ => all fun n => (one (growth t ε δ n)).and (two ((growth t ε δ n).mono fun _ h => defect t ε _ h.1))]
    with f shape thin rays bases quots mem top upper lower narrow growth
  let X : Pads K E := ⟨F, inferInstance, x, scalar, H, poly, absorbs, grid ∘ f, mem, fun _ => discrete _, base ∘ f, fun _ => fin _, κ ∘ f, fun _ => pos _,
    tendsto_atTop.2 top⟩
  have stable {D} (p : IsPolytope D) : IsStable K late X.κ (X.pad D) _ := isStable_of_rat (upper ⟨D, p⟩) (lower ⟨D, p⟩)
  have basis {U} (u : U ∈ X.sections 0) : ∃ t ε : {q : ℚ // 0 < q}, ∀ N : Set F, N.Finite → (∀ᶠ i in late, X.defect 0 t.1 N i ≤ ε.1) → N ∈ U := by
    obtain ⟨n, z, ε, p, h⟩ := ((eventually_gt_atTop 0).and (tendsto_inv_nat.eventually (X.eventually_basis u))).exists
    obtain ⟨q, p, l⟩ := exists_pos_rat_lt p
    exact ⟨⟨(n : ℚ)⁻¹, by simpa⟩, ⟨q, p⟩, fun N f e => h N f (e.mono fun i e => by simpa using e.trans l.le)⟩
  let ext : Consts F₀ X.F := ‹Consts F₀ F›
  have covers : X.Covers 𝒰 u := by
    refine ⟨adjoins, bases.mono fun i h => graded (base (f i)) h, fun φ => tendsto_def.2 fun U m => ?_⟩
    obtain ⟨t, ε, h⟩ := basis m
    filter_upwards [quot φ _ (z t ε)] with i n
    exact h {x (-φ) * emb F₀ F (u φ i)} (finite_singleton _) (quots t ε φ i n)
  have ax : X.Axioms := by
    refine ⟨fun t p => ⟨_, ?_, stable (poly.ratCast_smul p.le)⟩, fun U u => ?_, fun u n δ p => ?_⟩
    · rw [Chow.of_ratCast_smul poly.toric, smul_pow, map_smul, smul_eq_mul]; positivity
    · obtain ⟨t, ε, h⟩ := basis u; exact (narrow t ε).mono fun m => h _ (fin _)
    obtain ⟨t, ε, h⟩ := basis u
    obtain ⟨q, p, l⟩ := exists_pos_rat_lt p
    refine ⟨e t ε ⟨q, p⟩ n, C t ε ⟨q, p⟩ n, (eventually_and.2 (growth t ε ⟨q, p⟩ n)).mono ?_⟩
    rintro m ⟨⟨a, μ, z, R, e, few⟩, b⟩
    rw [← e] at a b few
    exact ⟨μ, z, R.weaken l.le, h _ (finite _ _ a) b, few.trans l.le⟩
  suffices vol : ∀ {D}, IsPolytope D → X.vol D = Y.num (.of D ^ d) / d.factorial from ⟨⟨X, ax, Y, vol⟩, rfl, rfl, ext, 
    ⟨covers, .refl x, fun _ p => (vol p).symm ▸ stable p, shape⟩, fun Q δ q => by
    simp only [IsNarrow, HasGrowth, vol q]; exact ⟨thin ⟨Q, q⟩ δ, rays ⟨Q, q⟩ δ⟩⟩
  intro D p
  have c : Continuous fun t : ℝ => Y.num ((.of D + t • .of H) ^ d) / d.factorial := by
    simp only [add_pow, smul_pow, mul_smul_comm, smul_mul_assoc, map_sum, map_smul]; fun_prop
  refine tendsto_nhds_unique ((ax.tendsto_dim D).comp tendsto_inv_nat) (((c.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).congr fun n => ?_)
  have s := stable (p.add (X.isPolytope_narrow n))
  have z := (le_min_iff.1 (ge_of_tendsto' (s 1 one_pos) fun _ => excess_nonneg)).2
  rw [div_one] at z
  simp only [comp_apply, Pads.dim, Pads.Rk_space s, ENNReal.toReal_ofReal z]
  rw [Chow.of_add p.toric (X.isPolytope_narrow n).toric]; congr; simpa using (Chow.of_ratCast_smul poly.toric (n : ℚ)⁻¹).symm

end FormsAsCovers.Powers
