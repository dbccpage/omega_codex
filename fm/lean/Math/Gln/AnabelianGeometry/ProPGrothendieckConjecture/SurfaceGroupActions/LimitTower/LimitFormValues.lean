import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Classical
open scoped Matrix
variable {k K : Type} [Field k] [Field K] {μ : (ℕ → k) →+* K} {U : Filter ℕ}
theorem eventually_forall_of_forall_seq {X : Type} [Nonempty X] {P : ℕ → X → Prop} (h : ∀ a : ℕ → X, ∀ᶠ l in U, P l (a l)) : ∀ᶠ l in U, ∀ x, P l x := by
  have : ∀ l, ∃ a, P l a → ∀ x, P l x := fun l => by
    by_cases h : ∀ x, P l x
    · exact ⟨Classical.arbitrary X, fun _ => h⟩
    · obtain ⟨x, hx⟩ := not_forall.1 h
      exact ⟨x, fun h => absurd h hx⟩
  choose a ha using this
  exact (h a).mono fun l => ha l
theorem exists_seq_lift_of_surjective {ι : Type} (hs : Function.Surjective μ) (a' : ι → K) : ∃ a : ℕ → ι → k, a' = fun i => μ (a · i) := by
  choose f hf using fun i => hs (a' i)
  exact ⟨fun l i => f i l, funext fun i => (hf i).symm⟩
theorem ultralimit_eq_iff_eventually_eq (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (f g : ℕ → k) : μ f = μ g ↔ ∀ᶠ l in U, f l = g l := by
  rw [← sub_eq_zero, ← map_sub, hU]
  simp only [Pi.sub_apply, sub_eq_zero]
theorem ultralimit_pi_eq_iff_eventually_eq {ι : Type} [Finite ι] (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (f g : ℕ → ι → k) :
    (fun i => μ (f · i)) = (fun i => μ (g · i)) ↔ ∀ᶠ l in U, f l = g l := by
  simp only [funext_iff, ultralimit_eq_iff_eventually_eq hU, eventually_all]
theorem ultralimit_pi_eq_zero_iff {ι : Type} [Finite ι] (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (f : ℕ → ι → k) :
    (fun i => μ (f · i)) = 0 ↔ ∀ᶠ l in U, f l = 0 := by
  simp only [funext_iff, hU, eventually_all, Pi.zero_apply]
theorem ultralimit_mul (f g : ℕ → k) : μ (fun l => f l * g l) = μ f * μ g := map_mul μ f g
theorem ultralimit_add (f g : ℕ → k) : μ (fun l => f l + g l) = μ f + μ g := map_add μ f g
theorem ultralimit_sum₂ {ι : Type} (s : Finset ι) (f : ℕ → ι → k) : μ (fun l => ∑ i ∈ s, f l i) = ∑ i ∈ s, μ (f · i) := by
  rw [← map_sum]; congr 1; ext l; simp
theorem ultralimit_prod {ι : Type} (s : Finset ι) (f : ℕ → ι → k) : μ (fun l => ∏ i ∈ s, f l i) = ∏ i ∈ s, μ (f · i) := by
  rw [← map_prod]; congr 1; ext l; simp
theorem ultralimit_natCast (n : ℕ) : μ (fun _ => (n : k)) = n := map_natCast μ n
theorem ultralimit_dotProduct {ι : Type} [Fintype ι] (a y : ℕ → ι → k) : (fun i => μ (a · i)) ⬝ᵥ (fun i => μ (y · i)) = μ fun l => a l ⬝ᵥ y l := by
  simp only [dotProduct, ultralimit_sum₂, ultralimit_mul]
theorem exists_finset_mem_iff_degree_eq (σ : Type) [Fintype σ] (R : ℕ) : ∃ S : Finset (σ →₀ ℕ), ∀ d, d ∈ S ↔ d.degree = R :=
  have h : {d : σ →₀ ℕ | d.degree = R}.Finite := (Finsupp.finite_of_degree_le R).subset fun _ hd => le_of_eq hd
  ⟨h.toFinset, fun _ => h.mem_toFinset⟩
section
variable {σ : Type} [Fintype σ] {R : ℕ} {F : ℕ → MvPolynomial σ k} {F' : MvPolynomial σ K}
omit [Fintype σ] in
theorem isHomogeneous_of_coeff_eq_ultralimit (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) (hc : ∀ d, F'.coeff d = μ fun l => (F l).coeff d) :
    F'.IsHomogeneous R := by
  intro d hd
  by_contra hne
  exact hd (by (first | (unfold MvPolynomial.coeff at *; (rw [hc, hU])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [hc, hU])) | ((first | rewrite [hc] | (unfold MvPolynomial.coeff; rewrite [hc]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [hc]) | (have hh_ := hc; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @hc; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [hc] | simp only [hc] | skip); (first | rewrite [hU] | (unfold MvPolynomial.coeff; rewrite [hU]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [hU]) | (have hh_ := hU; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @hU; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [hU] | simp only [hU] | skip); (try with_reducible rfl))); exact hF.mono fun l hl => by by_contra h; exact hne (hl h))
theorem eval_eq_sum_degree_of_isHomogeneous {L : Type} [Field L] {S : Finset (σ →₀ ℕ)} (hS : ∀ d, d ∈ S ↔ d.degree = R) {P : MvPolynomial σ L} (hP : P.IsHomogeneous R) (a : σ → L) :
    eval a P = ∑ d ∈ S, P.coeff d * ∏ i, a i ^ d i := by
  rw [eval_eq']
  refine Finset.sum_subset (fun d hd => (hS d).2 ?_) fun d _ hd => by simp [notMem_support_iff.1 hd]
  by_contra h
  exact mem_support_iff.1 hd (hP.coeff_eq_zero h)
theorem eval_ultralimit_form (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) (hc : ∀ d, F'.coeff d = μ fun l => (F l).coeff d)
    (a : ℕ → σ → k) : eval (fun i => μ (a · i)) F' = μ fun l => eval (a l) (F l) := by
  obtain ⟨S, hS⟩ := exists_finset_mem_iff_degree_eq σ R
  rw [eval_eq_sum_degree_of_isHomogeneous hS (isHomogeneous_of_coeff_eq_ultralimit hU hF hc), (ultralimit_eq_iff_eventually_eq hU _ fun l => ∑ d ∈ S, (F l).coeff d * ∏ i, a l i ^ d i).2 (hF.mono fun l hl => eval_eq_sum_degree_of_isHomogeneous hS hl _)]
  simp only [ultralimit_sum₂, ultralimit_mul, ultralimit_prod, hc, ← map_pow]
  rfl
theorem exists_coeff_eq_ultralimit (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) : ∃ F' : MvPolynomial σ K, ∀ d, F'.coeff d = μ fun l => (F l).coeff d := by
  obtain ⟨S, hS⟩ := exists_finset_mem_iff_degree_eq σ R
  refine ⟨∑ d ∈ S, monomial d (μ fun l => (F l).coeff d), fun d => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact ((hU _).2 (hF.mono fun l hl => hl.coeff_eq_zero fun e => h ((hS d).2 e))).symm
end
section
variable {G m : Type} [Fintype G] [Fintype m] {R : ℕ} {ρ : ℕ → G → Matrix m m k} {F : ℕ → MvPolynomial (m ⊕ m) k} {ρ' : G → Matrix m m K} {F' : MvPolynomial (m ⊕ m) K}
omit [Fintype G] in
theorem eval_sumElim_ultralimit_form (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) (hL : IsUltralimit μ ρ F ρ' F')
    (a b : ℕ → m → k) : eval (Sum.elim (fun i => μ (a · i)) (fun i => μ (b · i))) F' = μ fun l => eval (Sum.elim (a l) (b l)) (F l) := by
  rw [← eval_ultralimit_form hU hF hL.2]
  congr 2
  ext (i | i) <;> rfl
omit [Fintype G] in
theorem isUltralimit_mulVec (hL : IsUltralimit μ ρ F ρ' F') (q : G) (a : ℕ → m → k) : ρ' q *ᵥ (fun i => μ (a · i)) = fun i => μ fun l => (ρ l q *ᵥ a l) i := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ultralimit_sum₂, ultralimit_mul, hL.1]
omit [Fintype G] in
theorem isUltralimit_vecMul (hL : IsUltralimit μ ρ F ρ' F') (q : G) (a : ℕ → m → k) : (fun i => μ (a · i)) ᵥ* ρ' q = fun i => μ fun l => (a l ᵥ* ρ l q) i := by
  ext i
  simp only [Matrix.vecMul, dotProduct, ultralimit_sum₂, ultralimit_mul, hL.1]
theorem pb_ultralimit_eq {h : ℕ} (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) (hL : IsUltralimit μ ρ F ρ' F')
    (g : ℕ → Fin h → m → k) (u : ℕ → GridIndex G h → k) :
    pb ρ' F' (fun j i => μ (g · j i)) (fun x => μ (u · x)) = μ fun l => pb (ρ l) (F l) (g l) (u l) := by
  unfold pb
  rw [← eval_sumElim_ultralimit_form hU hF hL]
  congr 3 <;> ext i <;> simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ultralimit_sum₂, ultralimit_mul, isUltralimit_mulVec hL _ fun l => g l _]
theorem mem_gridRelations_iff_forall_sum_eq_zero {L : Type} [Field L] (h R : ℕ) (ρ : G → Matrix m m L) (F : MvPolynomial (m ⊕ m) L) (n : ℕ) (v : GridLabelling G h R n → L) :
    v ∈ GridRelations h R ρ F n ↔ ∀ g : Fin h → m → L, ∑ μ, v μ * ∏ i, pb ρ F g (fun x => (μ i x : ℕ)) = 0 := by
  refine ⟨fun hv => ?_, fun hv => Submodule.subset_span hv⟩
  refine Submodule.span_induction (fun _ h => h) (by simp) (fun x y _ _ hx hy g => ?_) (fun c x _ hx g => ?_) hv
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx g, hy g, add_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx g, mul_zero]
theorem mem_Jn_iff_eventually {h R' : ℕ} (hs : Function.Surjective μ) (hU : ∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) (hF : ∀ᶠ l in U, (F l).IsHomogeneous R) (hL : IsUltralimit μ ρ F ρ' F')
    (n : ℕ) (v : ℕ → GridLabelling G h R' n → k) : (fun a => μ (v · a)) ∈ GridRelations h R' ρ' F' n ↔ ∀ᶠ l in U, v l ∈ GridRelations h R' (ρ l) (F l) n := by
  have key : ∀ g : ℕ → Fin h → m → k, (∑ a : GridLabelling G h R' n, μ (v · a) * ∏ i, pb ρ' F' (fun j i => μ (g · j i)) (fun x => (a i x : ℕ))) =
      μ fun l => ∑ a : GridLabelling G h R' n, v l a * ∏ i, pb (ρ l) (F l) (g l) (fun x => (a i x : ℕ)) := fun g => by
    simp only [ultralimit_sum₂, ultralimit_mul, ultralimit_prod, ← pb_ultralimit_eq hU hF hL, ultralimit_natCast]
  simp only [mem_gridRelations_iff_forall_sum_eq_zero]
  constructor
  · intro H
    exact eventually_forall_of_forall_seq fun g => (hU _).1 (by rw [← key]; exact H _)
  · intro H g'
    obtain ⟨g, hg⟩ := exists_seq_lift_of_surjective hs (fun x : Fin h × m => g' x.1 x.2)
    have : g' = fun j i => μ fun l => g l (j, i) := funext fun j => funext fun i => congrFun hg (j, i)
    rw [this, key fun l j i => g l (j, i), hU]
    exact H.mono fun l hl => hl _
end
end ProPGrothendieck.SurfaceActionLimitTower.C
