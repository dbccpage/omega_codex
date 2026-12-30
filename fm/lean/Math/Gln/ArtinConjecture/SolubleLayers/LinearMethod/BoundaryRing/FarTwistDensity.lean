import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
open Filter Topology
noncomputable section
namespace ArtinSoluble.L
open Chars
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {ι G k C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedField k] [NormedAlgebra ℚ_[p] k] [IsUltrametricDist k] [CompleteSpace k] [IsAlgClosed k] [NormedAlgebra k C]
include hp

theorem TorusBasis.germDense {n : ℕ} {g : Fin n → G} (hg : TorusBasis p g) {X : Set (Chars G C)} (ne : X.Nonempty)
    (mul : ∀ a ∈ X, ∀ b ∈ X, a * b ∈ X) (h : ∀ a : Fin n → C, (∀ χ ∈ X, ∑ i, padicLogarithm (χ (g i) : C) * a i = 0) → a = 0) :
    GermDense X := fun ε hε f hf z => by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨r, r0, hr⟩ := exists_between (lt_min hε (Pow.inv_p_pos p))
  obtain ⟨rε, rp⟩ := lt_min_iff.1 hr
  have r1 := rp.trans (Pow.inv_p_lt p)
  let l (χ : Chars G C) (i : Fin n) := padicLogarithm (χ (g i) : C)
  have lm (χ ψ) : l (χ * ψ) = l χ + l ψ := funext fun i => (HasLog.of_compact p χ _).padicLog_mul (.of_compact p ψ _)
  have pw {a b} (ha : a ∈ X) (hb : b ∈ X) (m : ℕ) : a * b ^ m ∈ X := by
    induction m with
    | zero => simpa
    | succ m ih => rw [pow_succ, ← mul_assoc]; exact mul _ ih _ hb
  have sm {χ} (h : χ ∈ X) : ∃ m : ℕ, m ≠ 0 ∧ χ ^ m ∈ X ∩ ball C .univ r := by
    obtain ⟨s, -, s1, hs⟩ := exists_ball χ
    obtain ⟨m, hm⟩ := (eventually_pow_mem_ball p C (.univ : Set G) s1 r0).exists
    exact ⟨p ^ m, NeZero.ne _, mul_pow_sub_one (NeZero.ne (p ^ m)) χ ▸ pw h h _, hm χ hs⟩
  have sp : ⊤ ≤ Submodule.span C (l '' (X ∩ ball C .univ r)) := fun w _ => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ w).1 fun φ hφ => by
    have := h (fun i => φ fun j => if i = j then 1 else 0) fun χ hχ => ?_
    · rw [φ.pi_apply_eq_sum_univ]; exact Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (congrFun this i)
    obtain ⟨m, m0, hm⟩ := sm hχ
    have := (Submodule.mem_dualAnnihilator _).1 hφ _ (Submodule.subset_span ⟨_, hm, rfl⟩)
    rw [φ.pi_apply_eq_sum_univ] at this
    simpa [l, (HasLog.of_compact p χ _).padicLog_pow, mul_assoc, ← Finset.mul_sum, m0] using this
  let Z (w : Fin n → C) := ∃ χ ∈ ball C .univ r, l χ = w ∧ ∀ x ∈ X ∩ ball C .univ r, f (χ * x) = 0
  have step {w y} {t : C} (hw : Z w) (hy : y ∈ l '' (X ∩ ball C .univ r)) (ht : ‖t‖ ≤ 1) : Z (w + t • y) := by
    obtain ⟨⟨χ, hχ, rfl, h⟩, η, hη, rfl⟩ := And.intro hw hy
    obtain ⟨ψ, hψ, e⟩ := exists_cpow rp hη.2 ht
    refine ⟨χ * ψ, mul_mem_ball r1 hχ hψ, (lm _ _).trans (congrArg _ (funext fun i => e _)), fun x hx => ?_⟩
    rw [mul_right_comm]
    exact ((hf.mono (ball_mono rε.le)).translate_ball r1 (mul_mem_ball r1 hχ hx.2)).strassmann_circle rp hη.2
      (Set.infinite_of_injective_forall_mem Nat.cast_injective fun m => by
        simpa [mul_assoc] using h _ ⟨pw hx.1 hη.1 m, mul_mem_ball r1 hx.2 (pow_mem_ball r1 hη.2 m)⟩) hψ ht e
  obtain ⟨I, b, hb⟩ : ∃ (I : Type) (b : Module.Basis I C (Fin n → C)), .range b ⊆ l '' (X ∩ ball C .univ r) := ⟨_, _, Module.Basis.ofSpan_subset sp⟩
  have := FiniteDimensional.fintypeBasisIndex b
  have l0 : Tendsto l (tiny G C) (𝓝 0) := tendsto_pi_nhds.2 fun i => by
    simpa using (hol_padicLog_apply (C := C) p (.of_compact (g i)) _ (affinoid_ball r1)).tendsto_tiny r0
  refine tiny_basis.eventually_iff.1 ?_
  filter_upwards [tiny_basis.mem_of_mem r0, ((b.equivFunL.continuous.tendsto 0).comp l0).norm.eventually_le_const (u := 1) (by simp)] with χ hχ le
  have : Z (l χ) := by
    rw [← b.sum_equivFun (l χ)]
    induction (Finset.univ : Finset I) using Finset.cons_induction with
    | empty => exact ⟨1, one_mem_ball r0.le, funext fun _ => HasLog.padicLog_one₃, fun x h => by rw [one_mul, z x h.1 (ball_mono rε.le h.2)]⟩
    | cons i s _ ih => rw [Finset.sum_cons, add_comm]; exact step ih (hb ⟨i, rfl⟩) ((norm_le_pi_norm (b.equivFunL (l χ)) i).trans le)
  obtain ⟨m, -, hm⟩ := sm ne.some_mem
  obtain ⟨ψ, hψ, e, h⟩ := step (t := -1) this ⟨_, hm, rfl⟩ (by simp)
  rw [neg_one_smul, eq_add_neg_iff_add_eq, ← lm] at e
  rw [← h _ hm]
  exact congrArg f (hg.ext fun i => HasLog.eq_of_padicLog_eq ((hχ _ trivial).trans_lt rp) ((mul_mem_ball r1 hψ hm.2 _ trivial).trans_lt rp) (congrFun e i).symm)

local notation "up" => Chars.map (algebraMap k C) (norm_algebraMap' C)

theorem Chars.GermDense.map [IsMulTorsionFree G] {X : Set (Chars G k)} (h : GermDense X) (mul : ∀ a ∈ X, ∀ b ∈ X, a * b ∈ X) :
    GermDense (up '' X) := by
  obtain ⟨n, g, hg⟩ := exists_torusBasis (p := p) G
  refine hg.germDense (.image _ (Set.nonempty_iff_ne_empty.2 fun e => one_ne_zero ((Hol.const (1 : k)).eq_zero h 1 (by simp [e]) 1))) ?_
    fun a z => funext fun j => (Module.forall_dual_apply_eq_zero_iff k (a j)).1 fun φ => ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, mul a ha b hb, map_mul _ _ _⟩
  choose x x1 x2 using fun i => HasLog.exists_padicLog_eq_of_isAlgClosed p (if i = j then (1 : k) else 0)
  obtain ⟨χ, hχ, -⟩ := exists_of_free hg.free x x1
  have := (Hol.sum .univ fun i _ => (hol_padicLog_apply (C := k) p (.of_compact (g i))).mul (.const (φ (a i)))).eq_zero h 1 (fun η m => by
    simpa [(HasLog.of_compact p η _).padicLog_map _ (continuous_algebraMap k C), ← Algebra.smul_def] using congrArg φ (z _ ⟨η, m, rfl⟩)) χ
  simpa [hχ, x2] using this

theorem Chars.Approx.eq_zero_of_positive [Finite ι] {c : ι → G →₀ k} (ind : LinearIndependent k fun i => logForm (c i)) (K : ℕ)
    {f : Chars G C → C} {r : ℝ} (hf : Approx (ball C .univ r) f) (r0 : 0 < r) (r1 : r < 1)
    (h : ∀ δ ∈ ball k .univ r, δ ∈ positive c K → f (up δ) = 0) : ∀ χ ∈ ball C .univ r, f χ = 0 := fun χ hχ => by
  obtain ⟨n, q, s, fin⟩ : ∃ (n : ℕ) (q : G →ₜ* Multiplicative (Fin n → ℤ_[p])) (s : Multiplicative (Fin n → ℤ_[p]) →ₜ* G),
      ∀ {F : Type} [NormedField F] (χ : Chars G F), IsOfFinOrder (χ / (χ.comp s).comp q) := by
    obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) G
    refine ⟨n, .comp (.snd _ _) ⟨e.toMonoidHom, e.continuous⟩, .comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩ (.inr _ _),
      fun χ => isOfFinOrder_of_eventually ?_⟩
    filter_upwards [(map_continuous e).fst.tendsto' 1 1 (by simp) ((isOpen_discrete {1}).mem_nhds rfl)] with u (k : (e u).1 = 1)
    rw [Chars.div_apply, div_eq_one]
    change χ u = χ (e.symm (1, (e u).2))
    rw [← k, Prod.mk.eta, e.symm_apply_apply]
  obtain ⟨ξ, fξ, e⟩ := exists_map_eq_of_finOrder (algebraMap k C) (norm_algebraMap' C) (fin χ)
  have hξ : up ξ ∈ ball C .univ r := e ▸ div_mem_ball r1 hχ fun _ _ => hχ _ trivial
  have w {ξ : Chars G k} (h : IsOfFinOrder ξ) (i ψ) : logForm ((c i).mapDomain q) ψ = logForm (c i) (ξ * ψ.comp q) := by
    rw [logForm_mul p, logForm_of_finOrder _ h, zero_add, logForm_comp]
  have ind : LinearIndependent k fun i => logForm ((c i).mapDomain q) := .of_comp (LinearMap.funLeft k k fun χ : Chars G k => χ.comp s)
    ((congrArg (fun v : ι → Chars G k → k => LinearIndependent k v) (funext₂ fun i χ => (w (fin χ) i _).trans (congrArg _ (div_mul_cancel _ _)))).mpr ind)
  rw [← eq_div_iff_mul_eq'.1 e]
  refine (hf.affine (affinoid_ball (p := p) r1) (up ξ) q fun ψ k => mul_mem_ball r1 hξ fun _ _ => k _ trivial).eq_zero (p := p) r0
    ((GermDense.positive ind K).map fun a ha b hb i => ?_) (one_mem_ball r0.le) ?_ _ fun _ _ => hχ _ trivial
  · obtain ⟨⟨x, le, hx⟩, y, -, hy⟩ := And.intro (ha i) (hb i)
    exact ⟨x + y, le_add_right le, by rw [logForm_mul p, hx, hy, Nat.cast_add]⟩
  rintro _ ⟨η, pos, rfl⟩ m
  rw [map_mem_ball] at m hξ
  rw [one_mul, ← Chars.map_comp, ← map_mul]
  exact h _ (mul_mem_ball r1 hξ fun _ _ => m _ trivial) fun i => w fξ i η ▸ pos i

theorem Edge.HolNear.eq_zero_of_positive [Finite ι] [NormedAddCommGroup A] [NormedSpace C A] [FiniteDimensional C A] {E : Edge p G}
    {f : Chars G C → A} (hf : E.HolNear f) {c : ι → G →₀ k} (ind : LinearIndependent k fun i => logForm (c i)) (K : ℕ) (z : Roots p k)
    (h : E.Far fun n δ => δ ∈ positive c K → f (up (E.θ z n * δ)) = 0) : ∀ᶠ χ in E.near C, f χ = 0 := by
  suffices ∀ φ : A →L[C] C, ∀ᶠ χ in E.near C, φ (f χ) = 0 from
    (eventually_all.2 fun i => this ((Module.finBasis C A).coord i).toContinuousLinearMap).mono fun _ => (Module.finBasis C A).forall_coord_eq_zero_iff.1
  refine fun φ => (hf.map φ).eq_zero_of_along fun δ => ?_
  obtain ⟨r, r0, r1, hδ⟩ := exists_ball δ
  have r1 := max_lt r1 (Pow.inv_p_lt p)
  obtain ⟨n, ev, h, a, -, b⟩ := (Nat.frequently_even.and_eventually ((h _ r1).and
    (((E.tendsto_θ (z.map (algebraMap k C))).eventually ((hf.map φ).approx (affinoid_ball r1))).and
      ((E.tendsto_θ_mul (z.map (algebraMap k C)) δ).eventually (hf.map φ).along_aux)))).exists
  refine (b fun η hη => ?_).filter_mono (le_of_eq (by simp +contextual [Edge.along, E.θ_eq_one]))
  rw [mul_assoc]
  exact a.eq_zero_of_positive ind K (lt_max_of_lt_left r0) r1
    (fun δ m pos => by rw [← E.map_θ _ (norm_algebraMap' C), ← map_mul, h ev δ (ball_anti (Set.subset_univ _) m) pos, map_zero])
    _ (mul_mem_ball r1 (ball_mono (le_max_left _ _) hδ) (ball_mono (le_max_right _ _) hη))

end ArtinSoluble.L
