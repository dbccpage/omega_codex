import Mathlib
noncomputable section
namespace ArtinAllFields.Gal.GaloisPointDerivations
open Matrix Module
variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

variable (k) in
theorem exists_mean : ∃ μ : (ℕ → k) →ₗ[k] k, ∀ a : k, μ (fun j => a ^ j) = Finsupp.single a 1 1 := by
  have h : LinearIndependent k fun (a : k) (j : ℕ) => a ^ j :=
    (linearIndependent_monoidHom (Multiplicative ℕ) k).comp (powersHom k) (Equiv.injective _)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 h)
  exact ⟨Finsupp.lapply 1 ∘ₗ g, fun a => by simpa using congr($hg (Finsupp.single a 1) 1)⟩
def mean : (ℕ → k) →ₗ[k] k := (exists_mean k).choose
theorem mean_pow (a : k) : mean (fun j => a ^ j) = Finsupp.single a 1 1 := (exists_mean k).choose_spec a

theorem mean_diag (a : ι → k) (ha : ∀ s : Finset ι, s.Nonempty → ∏ i ∈ s, a i ≠ 1) (X Y : Matrix ι ι k) :
    mean (fun j => (diagonal a ^ j * X + Y).det) = Y.det := by
  have : (fun j : ℕ => (diagonal a ^ j * X + Y).det) =
      ∑ s : Finset ι, (of fun i => if i ∈ s then X i else Y i).det • fun j : ℕ => (∏ i ∈ s, a i) ^ j := by
    ext j
    rw [Finset.sum_apply]
    refine (detRowAlternating.toMultilinearMap.map_add_univ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm (det _), ← Finset.prod_pow, ← Finset.prod_ite_mem_eq, ← det_mul_column]
    refine congrArg det (funext₂ fun i l => ?_)
    by_cases h : i ∈ s <;> simp [Finset.piecewise, h, diagonal_pow]
  rw [this, map_sum, Finset.sum_eq_single ∅]
  · rw [map_smul, mean_pow]; simp; rfl
  · intro s _ h; simp [mean_pow, ha s (Finset.nonempty_iff_ne_empty.2 h)]
  · simp

open Polynomial in
theorem exists_genBasis (γ : Matrix ι ι k) (a : ι → k) (h : γ.charpoly = ∏ i, (X - C (a i))) :
    ∃ v : ι → ι → k, LinearIndependent k v ∧ ∀ i, v i ∈ End.maxGenEigenspace (toLin' γ) (a i) := by
  classical
  have e (μ) : Fintype.card {i // a i = μ} = finrank k (End.maxGenEigenspace (toLin' γ) μ) := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, charpoly_toLin', h, ← count_roots, roots_prod _ _ (h ▸ γ.charpoly_monic.ne_zero)]
    simp [Fintype.card_subtype, Multiset.count_map, Finset.card_def, eq_comm]
  have B (μ) : Basis {i // a i = μ} k (End.maxGenEigenspace (toLin' γ) μ) :=
    (finBasis k _).reindex (Fintype.equivFinOfCardEq (e μ)).symm
  have le (μ) : Submodule.span k (Set.range fun i => (B μ i).1) ≤ End.maxGenEigenspace (toLin' γ) μ :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (B μ i).2)
  have := linearIndependent_iUnion_finite (R := k) (f := fun μ i => (B μ i).1)
    (fun μ => (B μ).linearIndependent.map' _ (Submodule.ker_subtype _)) fun μ t _ ht =>
      ((End.independent_maxGenEigenspace (toLin' γ)).disjoint_biSup ht).mono (le μ) (iSup₂_mono fun μ _ => le μ)
  exact ⟨_, this.comp _ (Equiv.sigmaFiberEquiv a).symm.injective, fun i => (B _ _).2⟩

structure Contr (γ : Matrix ι ι k) : Prop where
  reg : (γ - 1).det ≠ 0
  eq : ∀ X, mean (fun j => (γ ^ j * X - 1).det) = (-1) ^ Fintype.card ι

theorem contr_of_diag {γ : Matrix ι ι k} (P : (Matrix ι ι k)ˣ) (a : ι → k) (ha : ∀ s : Finset ι, s.Nonempty → ∏ i ∈ s, a i ≠ 1)
    (h : SemiconjBy P.1 (diagonal a) γ) : Contr γ := by
  have e (j : ℕ) (X) : (γ ^ j * X - 1).det = (diagonal a ^ j * (P⁻¹.1 * X * P.1) + -1).det := by
    rw [← det_units_conj' P]
    simp only [mul_sub, sub_mul, ← mul_assoc, (h.pow_right j).units_inv_symm_left.eq, mul_one, Units.inv_mul, ← sub_eq_add_neg]
  refine ⟨?_, fun X => by simp only [e, mean_diag a ha, det_neg, det_one, mul_one]⟩
  have := e 1 1
  simp only [pow_one, mul_one, Units.inv_mul, ← sub_eq_add_neg] at this
  rw [this, ← diagonal_one, diagonal_sub, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (by simpa using ha {i})

open Polynomial in
theorem exists_contr (p : ℕ) [hp : Fact p.Prime] [CharP k p] (γ : Matrix ι ι k) (a : ι → k) (h : γ.charpoly = ∏ i, (X - C (a i)))
    (ha : ∀ s : Finset ι, s.Nonempty → ¬ IsOfFinOrder (∏ i ∈ s, a i)) {m : ℕ} (hm : 0 < m) : ∃ q : ℕ, Contr ((γ ^ m) ^ q) := by
  obtain ⟨v, li, hv⟩ := exists_genBasis γ a h
  simp only [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv
  generalize finrank k (ι → k) = N at hv
  have hu : IsUnit (of v)ᵀ := linearIndependent_cols_iff_isUnit.1 li
  have e (i) : (γ ^ p ^ N) *ᵥ v i = a i ^ p ^ N • v i := by
    have h1 := End.pow_map_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le (hv i)
    have h2 := congrArg (aeval (toLin' γ)) (sub_pow_char_pow (p := p) (X : k[X]) (C (a i)) N)
    simp only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, _root_.smul_pow, one_pow] at h2
    rw [h2, ← toLin'_pow] at h1
    exact sub_eq_zero.1 h1
  have s : SemiconjBy (of v)ᵀ (diagonal (a ^ p ^ N)) (γ ^ p ^ N) := by
    ext l i; rw [mul_diagonal, mul_comm]; exact (congrFun (e i) l).symm
  refine ⟨p ^ N, contr_of_diag hu.unit ((a ^ p ^ N) ^ m) (fun s hs e => ha s hs ?_) ?_⟩
  · exact isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ N * m, Nat.mul_pos (pow_pos hp.out.pos _) hm, by simpa [pow_mul, Finset.prod_pow] using e⟩
  · rw [← diagonal_pow, pow_right_comm γ]; exact s.pow_right m

theorem det_border (N : Matrix ι ι k) (x c : ι → k) : (N + vecMulVec (N *ᵥ x - x) c - 1).det - (N - 1).det = (N - 1).det * c ⬝ᵥ x := by
  have : N + vecMulVec (N *ᵥ x - x) c - 1 = (N - 1) * (1 + vecMulVec x c) := by
    rw [mul_add, mul_vecMulVec, sub_mulVec, one_mulVec, mul_one]; abel
  rw [this, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; ring

theorem exists_split {N : Matrix ι ι k} (h : (N - 1).det ≠ 0) (y : ι → k) : ∃ x, y = N *ᵥ x - x := by
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h.isUnit) y
  exact ⟨x, by simp [sub_mulVec]⟩

theorem exists_linear {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (P : V → W → Prop)
    (h : ∀ a, ∃ x, P a x) (hl : ∀ (t : k) a x b y, P a x → P b y → P (t • a + b) (t • x + y)) : ∃ f : V →ₗ[k] W, ∀ a, P a (f a) := by
  choose x hx using h
  have h0 : P 0 0 := by simpa using hl (-1) _ _ _ _ (hx 0) (hx 0)
  have B := Basis.ofVectorSpace k V
  refine ⟨B.constr k (x ∘ B), fun a => ?_⟩
  induction B.mem_span a using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; simpa using hx (B i)
  | zero => simpa
  | add _ _ _ _ a b => simpa using hl 1 _ _ _ _ a b
  | smul t _ _ a => simpa using hl t _ _ _ _ a h0

theorem exists_comb {V α : Type} [AddCommGroup V] [Module k V] (Q : Finset α) (L : α → V →ₗ[k] k) (f : V →ₗ[k] k)
    (h : ∀ y, (∀ w ∈ Q, L w y = 0) → f y = 0) : ∃ x : α → k, ∀ y, ∑ w ∈ Q, x w * L w y = f y := by
  have : f ∈ Submodule.span k (L '' Q) := by
    rw [Set.image_eq_range]; exact mem_span_of_iInf_ker_le_ker fun y hy => h y (by simpa using hy)
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' k).1 this
  exact ⟨x, by simp⟩

end ArtinAllFields.Gal.GaloisPointDerivations
