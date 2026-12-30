import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TranslateSpan

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial Classical
open scoped Matrix
section
variable {k K G m : Type} [Field k] [Field K] [Fintype G] [Fintype m] {h : ℕ} (R : ℕ) (ρ : G → Matrix m m k) (F : MvPolynomial (m ⊕ m) k)

theorem eval_map_gridValuesAlgHom_X (x : k →+* K) (μ : GridIndex G h → Fin (R + 1)) (g : Fin h → m → K) :
    eval (fun p : Fin h × m => g p.1 p.2) (map x (gridValuesAlgHom h R ρ F (X μ))) = pb (fun q => (ρ q).map x) (map x F) g (fun y => ((μ y : ℕ) : K)) := by
  letI := x.toAlgebra
  rw [eval_map]
  change aeval (fun p : Fin h × m => g p.1 p.2) (gridValuesAlgHom h R ρ F (X μ)) = _
  rw [gridValuesAlgHom_map]
  simp only [aeval_X]
  unfold translatesPullback pb
  rw [aeval_def, eval_map]
  congr 1
  funext s
  rcases s with j | j <;> simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_left_comm]

theorem mem_gridRelations_map_iff [Infinite K] (x : k →+* K) (n : ℕ) (w : GridLabelling G h R n → K) :
    w ∈ GridRelations h R (fun q => (ρ q).map x) (map x F) n ↔ ∀ d, ∑ μ, w μ * x ((gridValuesAlgHom h R ρ F (∏ i, X (μ i))).coeff d) = 0 := by
  rw [mem_gridRelations_iff]
  have e : ∀ g : Fin h → m → K, ∑ μ, w μ * ∏ i, pb (fun q => (ρ q).map x) (map x F) g (fun y => (((μ : GridLabelling G h R n) i y : ℕ) : K)) =
      eval (fun p : Fin h × m => g p.1 p.2) (∑ μ, C (w μ) * map x (gridValuesAlgHom h R ρ F (∏ i, X (μ i)))) := by
    intro g
    simp only [map_sum, map_mul, map_prod, eval_C, eval_map_gridValuesAlgHom_X]
  have key : (∀ g : Fin h → m → K, ∑ μ, w μ * ∏ i, pb (fun q => (ρ q).map x) (map x F) g (fun y => (((μ : GridLabelling G h R n) i y : ℕ) : K)) = 0) ↔
      (∑ μ, C (w μ) * map x (gridValuesAlgHom h R ρ F (∏ i, X (μ i)))) = 0 := by
    rw [MvPolynomial.funext_iff]
    simp only [map_zero, e]
    exact ⟨fun H y => H fun a b => y (a, b), fun H g => H _⟩
  rw [key, MvPolynomial.ext_iff]
  simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_zero]

theorem gridRelations_map_eq_span [Infinite k] (x : k →+* K) (n : ℕ) :
    GridRelations h R (fun q => (ρ q).map x) (map x F) n = Submodule.span K ((x ∘ ·) '' GridRelations h R ρ F n) := by
  haveI : Infinite K := Infinite.of_injective x x.injective
  have hk : ∀ v, v ∈ GridRelations h R ρ F n ↔ ∀ d, ∑ μ, v μ * (gridValuesAlgHom h R ρ F (∏ i, X (μ i))).coeff d = 0 := by
    intro v
    have := mem_gridRelations_map_iff R ρ F (RingHom.id k) n v
    simpa [MvPolynomial.map_id] using this
  ext w
  constructor
  · intro hw
    rw [mem_gridRelations_map_iff R ρ F x n w] at hw
    letI := x.toAlgebra
    let b := Module.Basis.ofVectorSpace k K
    let S := Finset.univ.biUnion fun μ => (b.repr (w μ)).support
    have hv : ∀ i, (fun μ => b.repr (w μ) i) ∈ GridRelations h R ρ F n := by
      intro i
      rw [hk]
      intro d
      have h0 : ∑ μ, (gridValuesAlgHom h R ρ F (∏ i, X (μ i))).coeff d • w μ = 0 := by
        rw [← hw d]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Algebra.smul_def, mul_comm]
        rfl
      have h1 := congrArg (fun z => b.repr z i) h0
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
    have hw' : w = ∑ i ∈ S, b i • (x ∘ fun μ => b.repr (w μ) i) := by
      funext μ
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      conv_lhs => rw [← b.linearCombination_repr (w μ)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (w μ)) (s := S) (fun i hi => Finset.mem_biUnion.2 ⟨μ, Finset.mem_univ _, hi⟩) (fun i a => a • b i) (fun i _ => zero_smul k _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [hw']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hv i, rfl⟩)
  · intro hw
    refine Submodule.span_le.2 ?_ hw
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_gridRelations_map_iff R ρ F x n]
    intro d
    rw [SetLike.mem_coe, hk] at hv
    have := congrArg x (hv d)
    simpa [map_sum, map_mul] using this

theorem gridRelations_eq_of_linear_change (n : ℕ) {m' : Type} [Fintype m'] (ρ' : G → Matrix m' m' k) (F' : MvPolynomial (m' ⊕ m') k) (A : Matrix m' m k) (c : k) (hc : c ≠ 0)
    (hA : Function.Surjective A.mulVec) (hAρ : ∀ q, A * ρ q = ρ' q * A)
    (hF : ∀ a b, eval (Sum.elim a b) F = c * eval (Sum.elim (A *ᵥ a) (A *ᵥ b)) F') : GridRelations h R ρ F n = GridRelations h R ρ' F' n := by
  have hs : ∀ (u : G × Fin h → k) (g : Fin h → m → k), A *ᵥ (∑ y, u y • ρ y.1 *ᵥ g y.2) = ∑ y, u y • ρ' y.1 *ᵥ (A *ᵥ g y.2) := by
    intro u g
    rw [← Matrix.mulVecLin_apply, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAρ, ← Matrix.mulVec_mulVec]
  have key : ∀ (g : Fin h → m → k) (u : GridIndex G h → k), pb ρ F g u = c * pb ρ' F' (fun i => A *ᵥ g i) u := by
    intro g u
    simp only [pb, hF, hs]
  have hp : ∀ (g : Fin h → m → k) (μ : GridLabelling G h R n), ∏ i, pb ρ F g (fun y => ((μ i y : ℕ) : k)) = c ^ n * ∏ i, pb ρ' F' (fun i => A *ᵥ g i) (fun y => ((μ i y : ℕ) : k)) := by
    intro g μ
    simp only [key, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hm : ∀ (v : GridLabelling G h R n → k) (z : GridLabelling G h R n → k), ∑ μ, v μ * (c ^ n * z μ) = c ^ n * ∑ μ, v μ * z μ := by
    intro v z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  ext v
  rw [mem_gridRelations_iff, mem_gridRelations_iff]
  constructor
  · intro hv g'
    choose s hs' using hA
    have h1 := hv fun i => s (g' i)
    simp only [hp, hs'] at h1
    rw [hm] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hc)
  · intro hv g
    simp only [hp]
    rw [hm, hv, mul_zero]
end

theorem gridRelationsBaseChange_holds : GridRelationsBaseChange := by
  intro k G _ _ _ _ _ h R _ m _ ρ F n
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  exact ⟨fun K _ x => gridRelations_map_eq_span R ρ F x n, fun m' _ ρ' F' A c hc hA hAρ hF => gridRelations_eq_of_linear_change R ρ F n ρ' F' A c hc hA hAρ hF⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
