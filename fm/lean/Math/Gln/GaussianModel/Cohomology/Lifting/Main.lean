import Gln.GaussianModel.Cohomology.Lifting.LaurentSeries
import Gln.GaussianModel.Cohomology.Lifting.Square
import Gln.GaussianModel.Cohomology.Complexes.Limit.Main

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety ClassSpace GaussianFoundations.Laurent Filter Topology
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Unique σ] {t : σ → K} {R R' F : Type} [OpField R] [Algebra k R] [OpField R'] [Algebra k R']
  [OpField F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] (𝒳 : Family k t) [𝒳.Y.IsSmooth] (Z : Component 𝒳.P)

variable {𝒳} in
structure Successive (q : ClassSpace Z.B R) (θ : Expansion k R F t) {n : ℕ} (w : Fin n → ClassSpace 𝒳.Y F) : Prop where
  one (i) {𝒱 : Family k t} (p : 𝒱.Hom 𝒳) {μ e e₀} : Z.IsProduct q μ → (e, e₀) ∈ 𝒱.formal θ → chi (act p.gen (w i) e) = μ (push p.special e₀)
  two {i j} {𝒱 : Family k t} (p₁ p₂ : 𝒱.Hom 𝒳) : j < i → ∃ ν, Z.IsSquare q p₁.special p₂.special ν ∧
    ∀ {e e₀}, (e, e₀) ∈ 𝒱.formal θ → chi (act p₁.gen (w i) (act p₂.gen (w j) e)) = ν e₀

theorem exists_successive (c : ℝ) : ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) {R : Type} [OpField R] [Algebra k R] {q : ClassSpace Z.B R}, Z.Vanishes q → ‖q‖ ≤ c → ∃ E : Ext k R,
    ∀ {F : Type} [OpField F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] (θ : Expansion k E F t),
      ∃ w : Fin n → ClassSpace 𝒳.Y F, (∀ i, ‖w i‖ ≤ C) ∧ Successive Z q (θ.comap E.emb) w := by
  obtain ⟨A, _, test⟩ := Z.exists_test
  obtain ⟨B, lifts⟩ := 𝒳.exists_lifts
  refine ⟨|max (A * c) 1 * B|, abs_nonneg _, fun n => ?_⟩
  induction n with
  | zero => exact fun _ _ => ⟨⟨.id ..⟩, fun _ => ⟨Fin.elim0, (·.elim0), (·.elim0), @fun i => i.elim0⟩⟩
  | succ n ih => ?_
  intro R _ _ q v le
  obtain ⟨μ, prod, b⟩ := test v
  obtain ⟨E, first⟩ := lifts (μ := μ) (c := max (A * c) 1) (by positivity) fun Λ j σ e x => (b Λ j σ e x).trans (by grw [le, ← le_max_left])
  obtain ⟨μ', prod', -⟩ := test (v.map E.emb)
  obtain ⟨E', rest⟩ := ih (v.map E.emb) ((norm_map_le ..).trans le)
  refine ⟨⟨E'.emb.comp E.emb⟩, fun θ => ?_⟩
  obtain ⟨u, small, lift⟩ := first (θ.comap E'.emb)
  obtain ⟨w, small', s⟩ := rest θ
  refine ⟨Fin.cons u w, Fin.cases (small.trans (le_abs_self _)) small', fun i _ p _ _ _ h m => ?_, @fun i j 𝒱 p₁ p₂ lt => ?_⟩
  · cases i using Fin.cases with
    | zero => exact let ⟨D, d, mem⟩ := lift p; h.unique prod ▸ (Family.chi_formal (mem m)).trans (d.chi ..)
    | succ i => rw [h.unique prod'.comap]; simpa using s.one i p prod' (Family.map_formal (φ := E.emb) m)
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt lt)
  cases j using Fin.cases with
  | zero => exact let ⟨D, d, mem⟩ := lift p₂; ⟨_, prod.square prod' d _ _, fun m => s.one i p₁ prod' (mem m)⟩
  | succ j => exact let ⟨ν, h, e⟩ := s.two p₁ p₂ (Fin.succ_lt_succ_iff.1 lt); ⟨_, h.comap, fun m => e (Family.map_formal (φ := E.emb) m)⟩

theorem tendsto_mean {f : ∀ n, Fin (n + 2) → Fin (n + 2) → ℝ} {c C : ℝ} (off : ∀ n i j, j ≠ i → f n i j = c) (le : ∀ n i, |f n i i| ≤ C) :
    Tendsto (fun n : ℕ => (n + 2 : ℝ)⁻¹ * ∑ i, (n + 2 : ℝ)⁻¹ * ∑ j, f n i j) atTop (𝓝 c) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) ((tendsto_const_div_atTop_nhds_zero_nat (C + |c|)).comp (tendsto_add_atTop_nat 2)))
  have row (i) : ∑ j, (f n i j - c) = f n i i - c := Fintype.sum_eq_single i (by simp +contextual [off])
  have : |∑ i, ∑ j, (f n i j - c)| ≤ ∑ _ : Fin (n + 2), (C + |c|) := norm_sum_le_of_le (E := ℝ) _ fun i _ => row i ▸ norm_sub_le_of_le (E := ℝ) (le n i) le_rfl
  rw [show (n + 2 : ℝ)⁻¹ * ∑ i, (n + 2 : ℝ)⁻¹ * ∑ j, f n i j - c = (∑ i, ∑ j, (f n i j - c)) / (n + 2) ^ 2 by simp [← Finset.mul_sum]; field_simp,
    Real.norm_eq_abs, abs_div, abs_sq]
  grw [this]
  exact le_of_eq (by simp; field_simp)

theorem exists_lift {q : ClassSpace Z.B R} (v : Z.Vanishes q) {i : R →ₒ[k] F} (r : IsRational K i) : ∃ E q', IsLift 𝒳 Z q i E q' := by
  obtain ⟨C, _, H⟩ := exists_successive 𝒳 Z ‖q‖
  choose E H using fun n => H (n + 2) v le_rfl
  choose L _ _ θ comm using fun n => exists_expansion 𝒳.generic.vars r (E n)
  choose w small s using fun n => H n (θ n)
  obtain ⟨_, -, lim⟩ := exists_lim 𝒳.Y
  have ultra : IsFieldUltra (hyperfilter ℕ) (FieldProd.lim K (L ·) (hyperfilter ℕ)) := inferInstance
  have := ultra.toIsUltra
  obtain ⟨q', lim, -⟩ := lim (hyperfilter ℕ) (FieldProd.lim K (L ·) (hyperfilter ℕ)) (fun n => (n + 2 : ℝ)⁻¹ • ∑ i, w n i) C fun n => by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]; simpa using norm_sum_le_of_le .univ fun i _ => small n i
  let φ := FieldProd.emb (hyperfilter ℕ) fun n => (L n).emb
  have const (𝒱 : Family k t) (e : ClassSpace 𝒱.Y F) := Lim.const (U := hyperfilter ℕ) (π := FieldProd.lim K (L ·) (hyperfilter ℕ)) (fun n => (L n).emb.alg) φ.alg (fun _ => rfl) e
  have ext (𝒱 : Family k t) (n) (f : ClassSpace 𝒱.Y (L n) →L[ℝ] ℝ) (g : ClassSpace 𝒱.P R →L[ℝ] ℝ) (h : ∀ {e e₀}, (e, e₀) ∈ 𝒱.formal ((θ n).comap (E n).emb) → f e = g e₀) (a) :
      f (ClassSpace.map (L n).emb.alg (ClassSpace.generic 𝒱.j i.alg a)) = g (pull 𝒱.fromSpecial a) := by
    obtain ⟨d, m⟩ := (Family.eventually_fibres (𝒱 := 𝒱) (θ := (θ n).comap (E n).emb)).exists
    rw [map_generic, ← comm]
    exact congr($(ext_syzygy (S := f ∘L ClassSpace.generic 𝒱.j _) (T := g ∘L pull 𝒱.fromSpecial) d fun G s => h (Submodule.subset_span (m G s))) a)
  refine ⟨⟨φ⟩, q', @fun 𝒱 p => ?_, @fun 𝒱 p₁ p₂ => ?_⟩
  · obtain ⟨μ, prod, -⟩ := Z.exists_test.choose_spec.2 v
    refine ⟨μ, prod, fun a => tendsto_nhds_unique (lim.act (const 𝒱 _) p.gen).chi (tendsto_const_nhds.congr fun n => ?_)⟩
    have val j := ext 𝒱 n (chi ∘L act p.gen (w n j)) (μ ∘L push p.special) ((s n).one j p prod) a
    simp only [ContinuousLinearMap.comp_apply] at val
    simp [val]; field_simp
  obtain ⟨ν, sq, -⟩ := (s 0).two p₁ p₂ Fin.zero_lt_one
  obtain ⟨A, _, le₁⟩ := exists_norm_cap_le p₁.gen
  obtain ⟨B, _, le₂⟩ := exists_norm_cap_le p₂.gen
  refine ⟨ν, sq, fun a => tendsto_nhds_unique (lim.act (lim.act (const 𝒱 _) p₂.gen) p₁.gen).chi (.mono_left ((tendsto_mean (C := A * C * (B * C * ‖ClassSpace.generic 𝒱.j i.alg a‖))
    (f := fun n x y => chi (act p₁.gen (w n y) (act p₂.gen (w n x) (ClassSpace.map (L n).emb.alg (ClassSpace.generic 𝒱.j i.alg a))))) (fun n x y ne => ?_) fun n x => ?_).congr fun n => ?_)
      Nat.hyperfilter_le_atTop)⟩
  · refine ext 𝒱 n (chi ∘L act p₁.gen (w n y) ∘L act p₂.gen (w n x)) ν (fun m => ?_) a
    obtain l | l := ne.lt_or_gt
    · obtain ⟨ν', h, e⟩ := (s n).two p₂ p₁ l
      exact sq.unique h.symm ▸ (congrArg chi (act_comm ..)).trans (e m)
    · obtain ⟨ν', h, e⟩ := (s n).two p₁ p₂ l
      exact sq.unique h ▸ e m
  · grw [abs_chi_le, le₁, le₂, small, small, norm_map_le]
  · simp only [map_smul, map_sum, smul_apply, sum_apply, smul_eq_mul]

end GaussianCohomology.Lift
