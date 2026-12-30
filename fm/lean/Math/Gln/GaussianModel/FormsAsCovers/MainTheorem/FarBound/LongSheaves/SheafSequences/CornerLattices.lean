import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.FiniteProduct

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing Set
open GaussianFoundations.TestsBoundedBy (odd)
open scoped NNReal

variable {P P₀ I J ι K Ψ : Type} [Divisors P] [Divisors P₀] [Fintype ι] [Fintype J] {d d₀ n : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {B : Diagonal.Base X}
  {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H : P → ℝ} {l : Filter I} {O : Set Site}
  {H₀ : (Summit.convex P₀).Convex} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ} {π : Lined ι X₀ X} {δ : π.link.Lowering κ.S Λ} {g : Deg H₀}

theorem exists_findsEach {const} {A : J → P₀ → ℝ} (h : ∀ j, HasScripts π δ κ.C B const n g (A j) H) (cv : IsConvex H) (large : IsLarge H) {𝓓 : Deep B H l}
    {Z : J → ∀ i, (P → ℝ) → (𝓓.A i).Sub} {F : J → I → P → ℝ} (keeps : ∀ j i ⦃D D'⦄, ∀ s ∈ secs X (D' - D), Z j i D ≤ (Z j i D').comap ((𝓓.A i).y (Seeds.raise s)))
    (rows : ∀ j τ, ∃ m ω, Tendsto ω (𝓝 0) (𝓝 0) ∧ 𝓓.Rows wide τ m ω (Subquotient₃.family 𝓓 (Z j) (F j))) {ε : ℝ≥0} (pos : 0 < ε) :
    ∃ ζ > 0, ∀ ν > 0, ∀ᶠ t in atTop, ∀ f : ScaledKernel κ t, ∀ ⦃O : Set Site⦄, O.Countable →
      ∃ (α : J → Type) (_ : ∀ j, Fintype (α j)) (_ : ∀ j, DecidableEq (α j)) (list : ∀ j, Option (α j) → Terms X₀ X) (a : J → ℝ), ∃ μ > (0 : ℝ), ∀ θ : J → ℝ, (∀ j, 0 < θ j) →
        ∃ (s : ∀ j, Script (list j) δ n (t • g) H) (q : κ.S.Rule), q.RuleLiesOnSites (range odd \ O) ∧ κ.C.Slight ν q.B ∧ ∀ j, letI s := s j
          (s.a = a j ∧ μ ≤ s.b.n * ‖s.b.e‖ ∧ ∀ v, μ ≤ ‖s.b.act v v 1‖) ∧ s.Fits (t • A j) ∧ s.IsTied const (θ j) ∧
            ∀ᶠ i in l, ∀ r : κ.S.Rule, r.RuleLiesOnSites O → κ.C.Slight ζ r.B → s.Finds (f.scene (𝓓.A i)) (q * r) (Z j i (F j i)) (Z j i (F j i + (s.a / t) • H)) ε := by
  have least {x : J → ℝ} (p : ∀ j, x j > 0) := (eventually_all.2 fun j => eventually_le_nhds (p j)).exists_gt
  choose ζ ζ0 each using fun j => (h j).exists_finds (F := fun _ : Unit => F j) cv large (keeps j) (fun τ => (rows j τ).imp fun _ => .imp fun _ => .imp_right fun h _ => h) pos
  obtain ⟨z, z0, below⟩ := least ζ0
  refine ⟨_, half_pos z0, fun ν p => ?_⟩
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (lt_min p (half_pos z0)) (Fintype.card J)
  filter_upwards [eventually_all.2 fun j => each j η η0] with t each f O count
  obtain ⟨T, good, apart⟩ := exists_zones (fun j => each j f fun _ => f.contracts _) count
  choose sub _ α fin eq list a μ μ0 all using good
  obtain ⟨m, m0, low⟩ := least μ0
  refine ⟨α, fin, eq, list, a, m, m0, fun θ p => ?_⟩
  choose s bounds fits tied on slight finds using fun j => all j _ (p j)
  obtain ⟨q, lies, sum, parts⟩ := exists_product apart on slight .univ
  refine ⟨s, q, lies _ fun j _ => sub j, κ.C.mono (small.le.trans inf_le_left) le_rfl sum, fun j =>
    ⟨(bounds j).imp_right (.imp (low j).trans fun h v => (low j).trans (h v)), fits j, tied j, (finds j).mono fun i h r here light => ?_⟩⟩
  obtain ⟨p, off, rfl⟩ := parts j (Finset.mem_univ _)
  rw [rule_assoc]
  exact h () _ (off.mul (here.mono fun _ m k => (sub j k).2 m))
    (κ.C.mono ((add_halves z).trans_le (below j)) le_rfl (κ.C.union (κ.C.mono (small.le.trans inf_le_right) subset_union_right sum) light))

end FormsAsCovers.Summit.Far.Subquotient₃
