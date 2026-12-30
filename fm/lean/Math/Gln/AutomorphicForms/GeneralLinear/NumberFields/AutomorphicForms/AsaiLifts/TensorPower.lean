import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.LGroup

open Matrix Function
open SemidirectProduct (inl inr)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.LanglandsGroupStatements
namespace LGroupTensorPower
open WreathCycleRepresentatives
variable {Γ X : Type} [Group Γ] [Fintype X] [MulAction Γ X] {n : ℕ}

abbrev W (Γ X : Type) [Group Γ] [MulAction Γ X] (n : ℕ) : Type := CompactLGroup Γ (fun _ : Unit => X) fun _ => n

def M (G : W Γ X n) : Matrix (X → Fin n) (X → Fin n) ℂ := of fun a b => ∏ x, (G.left () x).val (a x) (b (G.right⁻¹ • x))

theorem M_mul (G H : W Γ X n) : M (G * H) = M G * M H := by
  ext a c
  simp only [M, of_apply, ml, Submonoid.coe_mul, mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine (Fintype.sum_equiv ((MulAction.toPerm G.right).arrowCongr (Equiv.refl _)) _ _ fun b => ?_).symm
  rw [Finset.prod_mul_distrib, ← Equiv.prod_comp (MulAction.toPerm G.right⁻¹) fun y => (H.left () y).val (b y) _]
  simp [mul_smul]

theorem M_inr (σ : Γ) (h : ∀ x : X, σ • x = x) : M (inr σ : W Γ X n) = 1 := by
  ext a b
  have : ∀ x : X, σ⁻¹ • x = x := fun x => inv_smul_eq_iff.2 (h x).symm
  simp [M, this, one_apply, Finset.prod_boole, funext_iff]

theorem M_one : M (1 : W Γ X n) = 1 := M_inr 1 (one_smul _)

theorem M_inv (G : W Γ X n) : M G⁻¹ = star (M G) := by
  ext a b
  have : ∀ y, (G⁻¹.left () y).val = star (G.left () (G.right⁻¹⁻¹ • y)).val := fun y => rfl
  simp only [M, of_apply, this, star_apply, star_prod, SemidirectProduct.inv_right, inv_inv]
  rw [← Equiv.prod_comp (MulAction.toPerm G.right⁻¹)]
  simp

def e (X : Type) [Fintype X] (n : ℕ) : (X → Fin n) ≃ Fin (n ^ Fintype.card X) := Fintype.equivFinOfCardEq (by simp)

def r : W Γ X n →* UnitaryMatrixGroup₂ (n ^ Fintype.card X) where
  toFun G := ⟨(M G).submatrix (e X n).symm (e X n).symm, mem_unitaryGroup_iff.2 (by
    rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose, ← M_inv, ← M_mul, mul_inv_cancel, M_one, submatrix_one_equiv])⟩
  map_one' := Subtype.ext (by simp [M_one])
  map_mul' G H := Subtype.ext (by simp [M_mul])

theorem tr (G : W Γ X n) : (r G).val.trace = ∑ a, M G a a := (e X n).symm.sum_comp fun a => M G a a

theorem cont : IsContinuousOnDual (r : W Γ X n →* _) := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => continuous_finsetProd _ fun x _ => ?_)
  have : Continuous fun U : Unit → X → UnitaryMatrixGroup₂ n => (U () x).val := by fun_prop
  exact this.matrix_elem _ ((e X n).symm j ((1 : Γ)⁻¹ • x))

theorem root (U : UnitaryMatrixGroup₂ n) {f : ℕ} (hf : 0 < f) : ∃ l : Fin n → ℂ, diagonal l ∈ unitaryGroup (Fin n) ℂ ∧ ∀ k, ∑ j, l j ^ (f * k) = (U ^ k).val.trace := by
  obtain ⟨V, l, v1, v2, h⟩ := uni_diag U
  choose m hm using fun j => IsAlgClosed.exists_pow_nat_eq (l j) hf
  have d : diagonal l = Vᴴ * U.val * V := by
    rw [h, ← mul_assoc, ← mul_assoc, v1, one_mul, mul_assoc, v1, mul_one]
  have u : diagonal l * (diagonal l)ᴴ = 1 := by
    have := U.2.2
    rw [star_eq_conjTranspose] at this
    rw [d, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc V, v2, one_mul, mul_assoc, ← mul_assoc U.val, this, one_mul, v1]
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one, diagonal_eq_diagonal_iff] at u
  refine ⟨m, mem_unitaryGroup_iff.2 ?_, fun k => ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one, diagonal_eq_diagonal_iff]
    intro j
    have := u j
    simp only [Pi.star_apply, RCLike.star_def, Complex.mul_conj, ← hm, map_pow, ← mul_pow] at this ⊢
    norm_cast at this ⊢
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hf.ne').1 this
  · rw [← uni_pow, h, roots_conj v1, Multiset.map_map]
    simp [pow_mul, hm, List.sum_ofFn]

theorem trace (G : W Γ X n) (T : Finset X) (hT : Reps (G.right • ·) Set.univ T) : (r G).val.trace = ∏ y ∈ T, cycleEntryTrace G () y (minimalPeriod (G.right • ·) y) := by
  obtain ⟨ρ, κ, h1, h2, h3⟩ := maps hT
  choose l u hl using fun y : X => root ((G ^ minimalPeriod (G.right • ·) y).left () y) (pos G.right y)
  let G' : W Γ X n := ⟨fun _ x => ⟨_, u (ρ x)⟩, G.right⟩
  have mv : ∀ (y : X) k j, G.right ^ k • y = y → cycleEntryTrace G () (G.right ^ j • y) k = cycleEntryTrace G () y k := fun y k j h => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, move _ _ _ _ (by rw [smul_smul, pow_mul_comm, mul_smul, h]), ih]
  obtain ⟨c, hc⟩ := isConj_iff.1 (WreathCycleRepresentatives.conj G' G rfl fun i x k h => by
    have h' : G.right ^ k • ρ x = ρ x := by
      refine MulAction.injective (G.right ^ κ x) ?_
      simp only
      rw [smul_smul, pow_mul_comm, mul_smul, (h1 x).2]
      exact h
    have := mv _ _ (κ x) h'
    rw [(h1 x).2] at this
    obtain ⟨m, rfl⟩ := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.1 h'
    rw [this, cycleEntryTrace, cycleEntryTrace, flat G' _ (fun _ x => by simp only [G', h3]), pow_mul G, WreathCycleRepresentatives.pow _ _ _ _ (by rw [pr, fix]), ← hl]
    simp [G', diagonal_pow])
  have t : (r G).val.trace = (r G').val.trace := by
    rw [← hc, map_mul, map_mul, map_inv, Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]
  have hy : ∀ y, cycleEntryTrace G () y (minimalPeriod (G.right • ·) y) = ∑ j, l y j ^ minimalPeriod (G.right • ·) y := fun y => by simpa [cycleEntryTrace] using (hl y 1).symm
  have h0 : ∀ y ∈ T, ρ y = y := fun y hy => by simpa using h2 y hy 0
  have h4 : ∀ x, ρ (G.right⁻¹ • x) = ρ x := fun x => by rw [← h3, smul_inv_smul]
  simp only [hy]
  rw [t, tr, ← Finset.prod_coe_sort T, Finset.prod_univ_sum, Fintype.piFinset_univ]
  symm
  refine Fintype.sum_of_injective (fun (b : T → Fin n) (x : X) => b ⟨ρ x, (h1 x).1⟩) (fun b b' h => funext fun y => ?_) _ _ (fun a ha => ?_) fun b => ?_
  · simpa [h0 y y.2] using congrFun h y
  · by_contra h
    refine ha ⟨fun y => a y, funext fun x => ?_⟩
    have s : ∀ x, a (G.right • x) = a x := fun x => by
      by_contra s
      exact h (Finset.prod_eq_zero (Finset.mem_univ (G.right • x)) (by simp [G', s]))
    have : ∀ (k : ℕ) x, a (G.right ^ k • x) = a x := fun k x => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, s, ih]
    simp only
    rw [← this (κ x), (h1 x).2]
  · simp only [M, of_apply, G', h4, diagonal_apply_eq]
    rw [WreathCycleRepresentatives.prod G.right hT ℂ _ (fun x => by simp only [h3]), ← Finset.prod_coe_sort T]
    exact Finset.prod_congr rfl fun y _ => by simp [h0 y y.2]
end LGroupTensorPower

theorem tensorPower_ten_holds : TensorRepresentationOfWreath := fun _ _ _ _ _ _ _ =>
  ⟨LGroupTensorPower.r, LGroupTensorPower.cont, fun σ h => Subtype.ext (by simp [LGroupTensorPower.r, LGroupTensorPower.M_inr σ h]), LGroupTensorPower.trace⟩

end GeneralLinearForms.Twisted
