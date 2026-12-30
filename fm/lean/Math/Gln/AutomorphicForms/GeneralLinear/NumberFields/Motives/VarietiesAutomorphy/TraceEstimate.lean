import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.GraphCycle

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open Filter Topology Module RamanujanBound GaussianCohomology GaussianFoundations.Laurent Finsupp GaussianVarieties GaussianVarieties.Fibre GaussianVarieties.Contract GaussianVarieties.Weil GaussianVarieties.Weil.Super CategoryTheory
open GaussianVarieties.Jets (rlen)
open CategoryTheory.CartesianMonoidalCategory GaussianVarieties.Fibre.Generic

variable {A F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] {γ : Germs F R} [γ.HasModels] {P : Factor} {m : ℕ} {X : Variety A} [e : Embedded X (P.power m)] [Jets.Base X]
  (Z : Variety A) [Embedded Z (curve.blocks false)] [Jets.Base Z] (g : Good (X.prod X) γ Sum.isLeft curve) (const : ∀ t x, g.move t (γ.const x) = γ.const x)
  (c : Equiv.Perm (Fin m) → ℝ)

variable [Flat A Qbar] [Transfer.Rational A] [Fact (↑g.filter ≤ (atTop : Filter ℕ))] [NeZero m] (gen : General A ((P.power m).prod (P.power m))) (spans : Spans g const)

include Z gen spans

theorem exists_traceB {f₁ : obj P ⟶ obj P} {fm : Fibre.power P m ⟶ Fibre.power P m} (pw : IsPow f₁ fm) {β : ℕ → ℝ} (h : ∀ ℓ : Dual ℂ ((super γ).A (square P m)),
      (fun t => ℓ (immanant (H.kernel ((symmetry (g.symmetry t) (const t)).onH (X := obj P)).toLinearMap).even (c ·⁻¹)
        (snd .. ≫ proj P ·) (fst .. ≫ proj P ·))) =O[g.filter] β) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ a in atTop, ∃ b ≥ a, ∃ T : Finset (((P.power m).var Qbar).Coords Qbar × (Fin m ⊕ Fin m → ℝ)), (∀ v ∈ T, 0 ≤ v.2 ∧ ∑ i, v.2 i < δ) ∧
      ∀ᶠ t in g.filter, ∀ η > 0, ∃ D r, Ord.IsMeanOfLongWords a D ∧ Ord.Thins (m * P.d) r ∧
        ∀ {Λ : Type} [Ring Λ] [BigLength Λ] (Q : (g.v t).Value Λ) (N), Q.op (g.v t).π = 0 → moduleLength Λ Q = 1 →
          Inside (X.prod X) (g.L t) (α := Unit) Q N →
          (∀ d : ℕ, a ≤ d → (g.L t).degreeDefect (X.prod X) (((g.L t).sec (X.prod X) Q).pi Unit) (N ·) d = 0 ∧
            N d ≤ (g.L t).sol (X.prod X) Q ⊤ ((fun v : ((P.power m).var Qbar).Coords Qbar × _ => (Jets.coordsMark (v.1.map ((Variety.Map.id _).pair fm.map)) v.2, fun _ => 1)) '' T) d ∧
            ∃ s : ℕ, ∀ x, Tendsto (fun i => finrank A (((X.prod X).O.sub (e.graph 1 1 ^ ⌈δ * γ.n i⌉₊)).deg
              (e.unit fun _ => d * γ.n i - s, e.unit fun _ => d * γ.n i)) / (γ.n i : ℝ) ^ (2 * (m * P.d))) γ.filter (𝓝 x) → x ≤ rlen Λ (N d)) →
          |(m * P.d).factorial * ((g.v t).q / δ) ^ (m * P.d) *
            linearCombination ℝ (fun E => E.hilbert (γ.filter.map γ.n) ((g.v t).scale Sum.isLeft) b - (g.L t).meet (X.prod X) Q (N b) b E)
              (Ord.jets (γ.filter.map γ.n) ((g.v t).scale Sum.isLeft) D (∑ σ, c σ • Ord.graph X σ 0 r)) -
            ∑ σ, c σ * (Young.cyc (fun n => H.str (((H.pull f₁).toLinearMap * ((symmetry (g.symmetry t) (const t)).onH (X := obj P)).toLinearMap) ^ n)) σ).re| ≤ ε * |β t| + η := by
  let f (t) := pairing P (g.symmetry t) (const t) c
  obtain ⟨C, _, big⟩ := (Asymptotics.IsBigO.fun_sum (s := .univ) (A := fun i t => |f t (finBasis ℝ _ i)|) fun i _ =>
    ((Complex.reCLM.isBigO_comp ..).trans (h (H.chi ∘ₗ .mulRight ℂ (toH γ (finBasis ℝ _ i)) ∘ₗ H.of.toLinearMap))).abs_left).exists_pos
  obtain ⟨p, cont, zero, eq⟩ := power_eq γ (CartesianMonoidalCategory.lift (𝟙 (Fibre.power P m)) fm) (e := m * P.d) (by simp [Obj.dim_tensor])
  obtain ⟨δ, δ0, δ1, near⟩ := ((ge_mem_nhds one_pos).and (((((finBasis ℝ _).equivFunL.continuous.comp (((cont.sub (continuous_const (y := p 0)))).const_smul
    ((m * P.d).factorial : ℝ))).norm.mul_const C).tendsto' 0 0 (by simp)).eventually_le_const (half_pos pos))).exists_gt
  obtain ⟨cyc, cl⟩ := cl_marks γ fm δ δ0
  obtain ⟨r, thin, gr⟩ := eventually_graph 0 X γ gen
  refine ⟨δ, ⟨δ0, δ1⟩, ?_⟩
  filter_upwards [eventually_large X, gr, eventually_ge_atTop (eventually_atTop.1 (meet_ofWord g moving (Generic.even g const))).choose,
    eventually_forall_ge_atTop.2 ((eventually_finrank X γ δ0 δ1).and (eventually_dim_eq γ pw δ0))] with a L gr high dim
  obtain ⟨b, le, _, h⟩ := exists_smooth g const L cyc Z spans high
  obtain ⟨ε', o, lt⟩ := exists_pos_mul_lt (half_pos pos) ((m * P.d).factorial / δ ^ (m * P.d) * C)
  obtain ⟨T, h⟩ := (h ε' o).exists
  choose v s nonneg sum mark using fun x : marks fm δ => x.2
  classical
  refine ⟨b, le, T.image fun x => (v x, s x), Finset.forall_mem_image.2 fun x _ => ⟨nonneg x, sum x⟩, (h.and big.bound).mono fun t ⟨h, big⟩ η o => ?_⟩
  obtain ⟨η', o, small⟩ := exists_pos_mul_lt o ((m * P.d).factorial * ((g.v t).q / δ) ^ (m * P.d))
  replace gr (σ) := gr _ (scale_pos g t) ⟨.inr 0, rfl⟩ σ 0 (by simp)
  obtain ⟨D, smooth, hil, -, h⟩ := h (∑ σ, c σ • Ord.graph X σ 0 r) (sum_mem fun σ _ => Submodule.smul_mem _ _ (gr σ).1) η' o
  have F (y) : (squareJetLinearisation g const L).form t (∑ σ, c σ • Ord.graph X σ 0 r) y = (((g.v t).q : ℝ) ^ (m * P.d))⁻¹ * f t y :=
    (congrArg (Generic.form _ _ · y) (by simp [(gr _).2, Λ.line, Finset.sum_range_succ'])).trans (form_graph ..)
  refine ⟨D, r, smooth, thin, fun Q N kill one graded k => ?_⟩
  replace h := h _ ⟨_, _, _, Q, N, kill, one, graded, fun d l => (k d l).imp_right <| .imp (fun h U sub => h.trans <| Local.Value.sol_anti <| Set.image_subset_iff.2 fun _ o =>
    have ⟨x, m, k⟩ := sub o; ⟨_, Finset.mem_image_of_mem _ m, Prod.ext ((mark x).trans k) rfl⟩) fun ⟨s, h⟩ => h _ ((dim d l).2 ▸ (dim d l).1 s), rfl⟩
  have q := (g.symmetry t).pos
  simp only [JetLinearisation.size, F, abs_mul, ← Finset.mul_sum, abs_of_pos (inv_pos.2 (pow_pos q (m * P.d)))] at h hil
  replace big := (le_abs_self _).trans big
  replace near := (JetLinearisation.abs_le (f t) _).trans ((mul_le_mul_of_nonneg_left big (norm_nonneg _)).trans ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right near (norm_nonneg (β t)))))
  rw [show ∀ u v G, linearCombination ℝ (fun E : Ord (X.prod X) => u E - v E) G = linearCombination ℝ u G - (linearCombination ℝ v G : ℝ) by
    simp [linearCombination_apply, mul_sub], hil, ← pairing_graph _ _ _ pw, ← zero]
  erw [cl, eq δ δ0] at h
  simp only [Pi.smul_apply, Pi.sub_apply, map_sub, map_smul, smul_eq_mul] at h near ⊢
  exact estimate (Nat.cast_nonneg _) q δ0 (abs_nonneg _) (h.trans (by grw [big]; rfl)) near lt.le small.le

end GeneralLinearForms.Link.VarietiesAutomorphy
