import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ShortestGauge
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.SignedPermutations
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.LagrangianSigns
open Charts Function Matrix Module
variable {ι R κ : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field κ]

@[simps] def sl (x : ι → R) : (ι ⊕ ι → R) →ₗ[R] ι → R where
  toFun v i := v (.inl i) + x i * v (.inr i)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

def slM (x : ι → R) (M : Matrix (ι ⊕ ι) ι R) : Matrix ι ι R := of fun i j => M (.inl i) j + x i * M (.inr i) j

def phi (w : (ι → ι ⊕ ι) → R) (x : ι → R) : R := ∑ J, w (sel J) * ∏ z ∈ J, x z

omit [DecidableEq ι] in
theorem sl_mulVec (x : ι → R) (M y) : sl x (M *ᵥ y) = slM x M *ᵥ y := by
  ext; simp [slM, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem phi_smul (c : R) (w) (x : ι → R) : phi (c • w) x = c * phi w x := by simp [phi, Finset.mul_sum, mul_assoc]

theorem phi_pluck (M) (x : ι → R) : phi (pluckerVector₂ M) x = (slM x M).det := by
  have : slM x M = (fun i j => x i * M (.inr i) j) + fun i j => M (.inl i) j := funext₂ fun _ _ => add_comm ..
  rw [this]
  refine Eq.trans (Finset.sum_congr rfl fun J _ => ?_) (detRowAlternating.map_add_univ _ _).symm
  rw [mul_comm, ← Fintype.prod_ite_mem, pluckerVector₂, ← det_mul_column]
  refine congrArg det (Matrix.ext fun i j => ?_)
  by_cases h : i ∈ J <;> simp [sel, h]

variable {w w₀ : (ι → ι ⊕ ι) → κ} {x : ι → κ}

theorem isVec_of_phi (h : IsPluckerVector w) (n : phi w x ≠ 0) : IsVec w := ⟨h, fun e => n (by simp [e, phi])⟩

theorem sl_surj (h : IsVec w) (n : phi w x ≠ 0) (y) : ∃ v ∈ space w, sl x v = y := by
  obtain ⟨c, M, -, -, e⟩ := h.exists_frame
  rw [e, phi_smul, phi_pluck] at n
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul n).isUnit) y
  exact ⟨_, (h.space_eq e).ge ⟨a, rfl⟩, sl_mulVec x M a⟩

theorem sl_inj (h : IsVec w) (s : ∀ y, ∃ v ∈ space w, sl x v = y) (v) (m : v ∈ space w) (z : sl x v = 0) : v = 0 :=
  congrArg Subtype.val ((injective_iff_map_eq_zero (sl x ∘ₗ (space w).subtype)).1 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [h.finrank_space])).2 fun y => let ⟨v, m, e⟩ := s y; ⟨⟨v, m⟩, e⟩) ⟨v, m⟩ z)

theorem exists_slope [Infinite κ] {Q : Type} (f : ι → Q) (x : Q → κ) (n : phi w (x ∘ f) ≠ 0) : ∃ x : Q → κ, (∀ q, x q ≠ 0) ∧ phi w (x ∘ f) ≠ 0 := by
  contrapose! n
  have : (∑ J, .C (w (sel J)) * ∏ z ∈ J, .X (f z) : MvPolynomial Q κ) = 0 :=
    MvPolynomial.funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun x h => by simpa [phi] using n x (h · trivial)
  simpa [phi] using congrArg (MvPolynomial.eval x) this

theorem vec_eq (h : IsVec w) (h₀ : IsVec w₀) {c : ι → ι} (hc : Involutive c) (iso : ∀ v ∈ space w, ∀ v' ∈ space w, form c v v' = 0)
    (iso₀ : ∀ v ∈ space w₀, ∀ v' ∈ space w₀, form c v v' = 0) (s f : Equiv.Perm ι) (ε : ι ⊕ ι → ℤˣ)
    (hx : ∀ z, x z ≠ 0 ∧ x (c z) = x z ∧ x (s z) = x z ∧ x (f z) = x z)
    (hj : ∀ z, s (c z) = c (s z) ∧ f (c z) = c (f z) ∧ ε (.inl (c z)) = ε (.inl z) ∧ ε (.inr (c z)) = ε (.inr z))
    (le : ∀ v ∈ space w, SignedPerm.equiv κ (s.sumCongr f) ε v ∈ space w₀) (eq : phi w₀ x = phi w x) (n : phi w x ≠ 0) :
    ∃ e : ℤˣ, SignedPerm.vec (s.sumCongr f) ε w = e • w₀ := by
  obtain ⟨hv, sp⟩ := h.isVec_and_space_monomialTensorAction (s.sumCongr f).surjective fun k => isUnit_sign (ε k)
  obtain ⟨a, ha⟩ := h₀.eq_smul hv (sp.trans_le (Submodule.map_le_iff_le_comap.2 fun v m =>
    by rw [Submodule.mem_comap]; convert le v m using 1; ext; simp [Units.smul_def]))
  rw [show SignedPerm.vec (s.sumCongr f) ε w = a • w₀ by rw [← ha]; ext; simp [SignedPerm.vec, monomialTensorAction, Units.smul_def]]
  suffices phi (a • w₀) x ^ 2 = phi w x ^ 2 by
    rw [phi_smul, eq, mul_pow, mul_eq_right₀ (pow_ne_zero 2 n), sq_eq_one_iff] at this
    obtain rfl | rfl := this
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  obtain ⟨b, M, -, -, e⟩ := h.exists_frame
  have gram : ∀ M : Matrix (ι ⊕ ι) ι κ, (∀ i j, form c (M · i) (M · j) = 0) → ((hc.toPerm c).sign : ℤ) * (∏ z, (x z)⁻¹) * (slM x M).det ^ 2 =
      det (of fun i j => ∑ z, (x z)⁻¹ * (M (.inl z) i * M (.inl (c z)) j) + ∑ z, x z * (M (.inr z) i * M (.inr (c z)) j)) := fun M iso => by
    trans ((slM x M)ᵀ * (diagonal (fun z => (x z)⁻¹) * (slM x M).submatrix (hc.toPerm c) id)).det
    · rw [det_mul, det_mul, det_permute, det_diagonal, det_transpose]; ring
    congr 1; ext i j
    rw [← sub_eq_zero, ← iso i j, form_eq hc, Fintype.sum_sum_type, Matrix.mul_apply]
    simp only [of_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by have := (hx z).1; simp [slM, dual, hx]; field_simp; ring
  have m : ∀ i, (M · i) ∈ space w := fun i => (h.space_eq e).ge ⟨Pi.single i 1, by ext; simp⟩
  rw [← ha, e, monomialTensorAction_smul, monomialTensorAction_pluck, phi_smul, phi_smul, phi_pluck, phi_pluck, mul_pow, mul_pow]
  refine congrArg _ (mul_left_cancel₀ (mul_ne_zero (isUnit_sign (hc.toPerm c).sign).ne_zero
    ((Finset.prod_ne_zero_iff (s := .univ)).2 fun z _ => inv_ne_zero (hx z).1)) ?_)
  rw [gram M fun i j => iso _ (m i) _ (m j), gram]
  · refine congrArg _ (Matrix.ext fun i j => congrArg₂ (fun a b : κ => a + b) (Fintype.sum_equiv s _ _ fun z => ?_) (Fintype.sum_equiv f _ _ fun z => ?_)) <;>
      simp [hj, hx, mul_mul_mul_comm ((ε _ : ℤ) : κ) (M _ _), sign_mul_self]
  exact fun i j => by simpa [form, Units.smul_def] using iso₀ _ (le _ (m i)) _ (le _ (m j))

end ArtinSoluble.L.LagrangianBundles.LagrangianSigns
