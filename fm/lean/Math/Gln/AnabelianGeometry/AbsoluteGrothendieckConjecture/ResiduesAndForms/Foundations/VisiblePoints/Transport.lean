import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Derivations

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

section InvClose

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem transport_sum_lt {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem transport_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem transport_prod_close {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, ‖f i - 1‖ < 1) : ‖∏ i ∈ s, f i - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : ‖f a - 1‖ < 1 := hf a (Finset.mem_insert_self a s)
    have h2 : ‖∏ i ∈ s, f i - 1‖ < 1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h3 : ‖f a‖ ≤ 1 := by
      have : f a = (f a - 1) + 1 := by ring
      rw [this]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h1.le ?_)
      simp
    have : f a * ∏ i ∈ s, f i - 1 = f a * (∏ i ∈ s, f i - 1) + (f a - 1) := by ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ h1)
    rw [norm_mul]
    calc ‖f a‖ * ‖∏ i ∈ s, f i - 1‖ ≤ 1 * ‖∏ i ∈ s, f i - 1‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h2

theorem transport_sign_norm {n : Type*} [DecidableEq n] [Fintype n] (σ : Equiv.Perm n) :
    ‖((Equiv.Perm.sign σ : ℤ) : K)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem transport_det_le {n : Type*} [DecidableEq n] [Fintype n] (M : Matrix n n K)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine transport_sum_le _ _ fun σ _ => ?_
  rw [norm_mul, transport_sign_norm, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hM _ _

variable {n : ℕ}

theorem transport_entry_le (h : Matrix (Fin n) (Fin n) K)
    (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) (j l : Fin n) : ‖h j l‖ ≤ 1 := by
  have : h j l = (h j l - if j = l then 1 else 0) + (if j = l then 1 else 0) := by ring
  rw [this]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (hh j l).le ?_)
  split_ifs <;> simp

theorem transport_det_close (h : Matrix (Fin n) (Fin n) K)
    (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) : ‖h.det - 1‖ < 1 := by
  rw [Matrix.det_apply']
  have hsum : (1 : K) = ∑ σ : Equiv.Perm (Fin n), if σ = 1 then (1 : K) else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [hsum, ← Finset.sum_sub_distrib]
  refine transport_sum_lt _ _ fun σ _ => ?_
  by_cases hσ : σ = 1
  · subst hσ
    rw [if_pos rfl]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    refine transport_prod_close _ _ fun i _ => ?_
    simpa using hh i i
  · rw [if_neg hσ, sub_zero, norm_mul, transport_sign_norm, one_mul, norm_prod]
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra hc
      exact hσ (Equiv.ext fun i => not_not.1 fun hne => hc ⟨i, hne⟩)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hlt : ‖h (σ i) i‖ < 1 := by simpa [if_neg hi] using hh (σ i) i
    have hle : ∏ x ∈ Finset.univ.erase i, ‖h (σ x) x‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x _ => transport_entry_le h hh _ _
    calc ‖h (σ i) i‖ * ∏ x ∈ Finset.univ.erase i, ‖h (σ x) x‖ ≤ ‖h (σ i) i‖ * 1 :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt

theorem transport_det_ne (h : Matrix (Fin n) (Fin n) K)
    (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) : h.det ≠ 0 := by
  intro h0
  have := transport_det_close h hh
  rw [h0, zero_sub, norm_neg, norm_one] at this
  exact lt_irrefl _ this

theorem transport_det_inv_le (h : Matrix (Fin n) (Fin n) K)
    (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) : ‖h.det⁻¹‖ ≤ 1 := by
  have hc := transport_det_close h hh
  have h1 : 1 ≤ ‖h.det‖ := by
    have : (1 : K) = h.det - (h.det - 1) := by ring
    have h2 : ‖(1 : K)‖ ≤ max ‖h.det‖ ‖h.det - 1‖ := by
      conv_lhs => rw [this]
      rw [sub_eq_add_neg]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
      rw [norm_neg]
    rw [norm_one] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd hc (not_lt.2 h3)
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h1

theorem transport_inv_entry_le (h : Matrix (Fin n) (Fin n) K)
    (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) (j l : Fin n) : ‖h⁻¹ j l‖ ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul]
  have ha : ‖h.adjugate j l‖ ≤ 1 := by
    rw [Matrix.adjugate_apply]
    refine transport_det_le _ fun a b => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp
    · exact transport_entry_le h hh _ _
  calc ‖h.det⁻¹‖ * ‖h.adjugate j l‖ ≤ 1 * 1 :=
        mul_le_mul (transport_det_inv_le h hh) ha (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem inverseCongruentOne_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ)
    (h : Matrix (Fin n) (Fin n) K) (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1) :
    IsUnit h.det ∧ ∀ j l, ‖h⁻¹ j l - if j = l then 1 else 0‖ < 1 := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.2 (transport_det_ne h hh)
  refine ⟨hu, fun j l => ?_⟩
  have hm : h⁻¹ - 1 = -(h⁻¹ * (h - 1)) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul h hu, Matrix.mul_one]; abel
  have he : h⁻¹ j l - (if j = l then 1 else 0) = (h⁻¹ - 1) j l := by
    rw [Matrix.sub_apply, Matrix.one_apply]
  rw [he, hm, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  refine transport_sum_lt _ _ fun k _ => ?_
  rw [norm_mul, Matrix.sub_apply, Matrix.one_apply]
  calc ‖h⁻¹ j k‖ * ‖h k l - if k = l then 1 else 0‖ ≤ 1 * ‖h k l - if k = l then 1 else 0‖ :=
        mul_le_mul_of_nonneg_right (transport_inv_entry_le h hh j k) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hh k l

end InvClose

section Transport

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem transport_mat_comp {R : Type*} [CommRing R] (κ : K →+* R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (v : Fin n → R) (j : Fin n) :
    ∑ l, κ (A j l) * ∑ j', κ (B l j') * v j' = ∑ j', κ ((A * B) j j') * v j' := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem transport_one_mv {R : Type*} [CommRing R] (κ : K →+* R) {n : ℕ} (v : Fin n → R)
    (j : Fin n) : ∑ j', κ ((1 : Matrix (Fin n) (Fin n) K) j j') * v j' = v j := by
  simp [Matrix.one_apply, apply_ite κ]

theorem transport_swap {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (c : ι → ι → R)
    (a X : ι → R) : ∑ j, (∑ l, c l j * a l) * X j = ∑ l, a l * ∑ j, c l j * X j := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem sum_sum_sum_rotate {R : Type*} [AddCommMonoid R] {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] (F : ι → κ → μ → R) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

theorem sum_sum_sum_reverse {R : Type*} [AddCommMonoid R] {ι : Type*} [Fintype ι]
    (F : ι → ι → ι → R) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c :=
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable (K) in
def transport_T (d : ℕ) (HH : Type) [Field HH] (_φ : GaussCompletion K d ≃+* GaussCompletion K d) : Type :=
  HH

variable {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]

instance transport_field (φ : GaussCompletion K d ≃+* GaussCompletion K d) : Field (transport_T K d HH φ) :=
  inferInstanceAs (Field HH)

instance transport_alg (φ : GaussCompletion K d ≃+* GaussCompletion K d) :
    Algebra (GaussCompletion K d) (transport_T K d HH φ) :=
  ((algebraMap (GaussCompletion K d) HH).comp (φ : GaussCompletion K d →+* GaussCompletion K d)).toAlgebra

def transport_ψ (φ : GaussCompletion K d ≃+* GaussCompletion K d) : HH ≃+* transport_T K d HH φ :=
  RingEquiv.refl HH

end Transport

theorem transport_φ_sum {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}
    {ι : Type*} (φ : GaussCompletion K d ≃+* GaussCompletion K d) (s : Finset ι) (f : ι → GaussCompletion K d) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) :=
  map_sum (φ : GaussCompletion K d →+* GaussCompletion K d) f s

theorem transport_φ_div {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}
    (φ : GaussCompletion K d ≃+* GaussCompletion K d) (a b : GaussCompletion K d) : φ (a / b) = φ a / φ b :=
  map_div₀ (φ : GaussCompletion K d →+* GaussCompletion K d) a b

theorem transport_Λ {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}
    (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hl : h⁻¹ * h = 1)
    (φ : GaussCompletion K d ≃+* GaussCompletion K d) (hφκ : ∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c)
    (hφθ : ∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionVar K d l)
    (v : Fin (d + 1) → K) :
    φ (∑ l, gaussCompletionConst K d (∑ l', h l l' * v l') * gaussCompletionVar K d l) =
      ∑ mm, gaussCompletionConst K d (v mm) * gaussCompletionVar K d mm := by
  have hxm : ∀ mm, ∑ l, h⁻¹ mm l * (∑ l', h l l' * v l') = v mm := by
    intro mm
    have := congrFun (Matrix.mulVec_mulVec v h⁻¹ h) mm
    rw [hl, Matrix.one_mulVec] at this
    exact this
  calc φ (∑ l, gaussCompletionConst K d (∑ l', h l l' * v l') * gaussCompletionVar K d l)
      = ∑ l, gaussCompletionConst K d (∑ l', h l l' * v l') *
          ∑ mm, gaussCompletionConst K d (h⁻¹ mm l) * gaussCompletionVar K d mm := by
        rw [transport_φ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul φ, hφκ, hφθ]
    _ = ∑ mm, (∑ l, gaussCompletionConst K d (h⁻¹ mm l) * gaussCompletionConst K d (∑ l', h l l' * v l')) *
          gaussCompletionVar K d mm :=
        (transport_swap (fun l mm => gaussCompletionConst K d (h⁻¹ mm l))
          (fun l => gaussCompletionConst K d (∑ l', h l l' * v l')) (gaussCompletionVar K d)).symm
    _ = ∑ mm, gaussCompletionConst K d (v mm) * gaussCompletionVar K d mm :=
        Finset.sum_congr rfl fun mm _ => by
          rw [← hxm mm, map_sum (gaussCompletionConst K d)]
          simp only [map_mul (gaussCompletionConst K d)]

theorem transport_core0 {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}
    (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hl : h⁻¹ * h = 1)
    (φ : GaussCompletion K d ≃+* GaussCompletion K d) (hφκ : ∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c)
    (hφθ : ∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionVar K d l)
    {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) (j k : Fin (d + 1)) :
    ∑ j', ∑ k', gaussCompletionConst K d (h j j') * gaussCompletionConst K d (h k k') *
        (∑ c, gaussCompletionConst K d (x c j' * x c k') / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l) =
      φ (∑ c, gaussCompletionConst K d ((∑ l, h j l * x c l) * (∑ l, h k l * x c l)) /
        ∑ l, gaussCompletionConst K d (∑ l', h l l' * x c l') * gaussCompletionVar K d l) := by
  rw [transport_φ_sum]
  conv_lhs => simp only [Finset.mul_sum]
  refine (sum_sum_sum_rotate _).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [transport_φ_div, hφκ, transport_Λ h hl φ hφκ hφθ (x c), map_mul (gaussCompletionConst K d),
    map_sum (gaussCompletionConst K d), map_sum (gaussCompletionConst K d), Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [map_mul (gaussCompletionConst K d)]
  ring

theorem transport_Ab {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}
    {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH]
    (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hl : h⁻¹ * h = 1)
    (φ : GaussCompletion K d ≃+* GaussCompletion K d) (hφκ : ∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c)
    (hφθ : ∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionVar K d l)
    {Γ : Type} [Fintype Γ] (x : Γ → Fin (d + 1) → K) {I : Type} [Fintype I] (m : I → K)
    (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (hAb : ∀ j k, ∑ i, extensionConstHom K d HH (m i) * E i j k = algebraMap _ HH
      (∑ c, gaussCompletionConst K d (x c j * x c k) / ∑ l, gaussCompletionConst K d (x c l) * gaussCompletionVar K d l))
    (j k : Fin (d + 1)) :
    (∑ i, extensionConstHom K d HH (m i) * ∑ j', ∑ k', extensionConstHom K d HH (h j j') *
        extensionConstHom K d HH (h k k') * E i j' k') =
      algebraMap _ HH (φ (∑ c, gaussCompletionConst K d ((∑ l, h j l * x c l) * (∑ l, h k l * x c l)) /
          ∑ l, gaussCompletionConst K d (∑ l', h l l' * x c l') * gaussCompletionVar K d l)) := by
  have core0 := transport_core0 h hl φ hφκ hφθ x j k
  have eL : (∑ i, extensionConstHom K d HH (m i) * ∑ j', ∑ k', extensionConstHom K d HH (h j j') *
      extensionConstHom K d HH (h k k') * E i j' k') = ∑ j', ∑ k', extensionConstHom K d HH (h j j') *
      extensionConstHom K d HH (h k k') * ∑ i, extensionConstHom K d HH (m i) * E i j' k' := by
    simp only [Finset.mul_sum]
    refine (sum_sum_sum_rotate _).symm.trans (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring)
  rw [eL, ← core0, map_sum (algebraMap (GaussCompletion K d) HH)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum (algebraMap (GaussCompletion K d) HH)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hAb, map_mul (algebraMap (GaussCompletion K d) HH), map_mul (algebraMap (GaussCompletion K d) HH)]
  rfl

theorem basisChangeTransport_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (I : Type) [Fintype I] (m : I → K) (E : I → Fin (d + 1) → Fin (d + 1) → HH)
    (yv : I → Fin (d + 1) → HH) (ρ : I → HH) (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K)
    (hdat : rawFormCoeffData K d HH D' m E yv ρ x)
    (h : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hh : ∀ j l, ‖h j l - if j = l then 1 else 0‖ < 1)
    (hy : ∀ i, (∃ j k, E i j k ≠ 0) → ∀ j, ∑ l, extensionConstHom K d HH (h j l) * yv i l ≠ 0)
    (hxc : ∀ c j, ∑ l, h j l * x c l ≠ 0)
    (φ : GaussCompletion K d ≃+* GaussCompletion K d) (hφc : Continuous φ)
    (hφκ : ∀ c, φ (gaussCompletionConst K d c) = gaussCompletionConst K d c)
    (hφθ : ∀ j, φ (gaussCompletionVar K d j) = ∑ l, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionVar K d l)
    (hφD : ∀ l f, gaussCompletionPderiv K d l (φ f) = φ (∑ j, gaussCompletionConst K d (h⁻¹ l j) * gaussCompletionPderiv K d j f)) :
    ∃ (HH' : Type) (_ : Field HH') (_ : Algebra (GaussCompletion K d) HH')
      (_ : FiniteDimensional (GaussCompletion K d) HH') (_ : IsGalois (GaussCompletion K d) HH')
      (ψ : HH ≃+* HH'), (∀ f, ψ (algebraMap _ HH f) = algebraMap _ HH' (φ.symm f)) ∧
      ∃ D'' : Fin (d + 1) → Derivation ℤ HH' HH',
        (∀ j z, D'' j (ψ z) = ψ (∑ l, extensionConstHom K d HH (h j l) * D' l z)) ∧
        formCoeffData K d HH' D'' m
          (fun i j k => ψ (∑ j', ∑ k', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h k k') *
            E i j' k'))
          (fun i j => ψ (∑ l, extensionConstHom K d HH (h j l) * yv i l)) (fun i => ψ (ρ i))
          (fun c j => ∑ l, h j l * x c l) := by
  classical
  obtain ⟨hu, -⟩ := inverseCongruentOne_thm K (d + 1) h hh
  have hl : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h hu
  have hr : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h hu
  obtain ⟨hD, hE, hG, -, hAb⟩ := hdat
  have hDκ : ∀ l c, D' l (extensionConstHom K d HH c) = 0 := fun l c => by
    show D' l (algebraMap _ HH (gaussCompletionConst K d c)) = 0
    rw [hD, gaussCompletionPderiv_κ, map_zero]
  have hDc : ∀ l c z, D' l (extensionConstHom K d HH c * z) = extensionConstHom K d HH c * D' l z :=
    fun l c z => by rw [Derivation.leibniz, hDκ, smul_zero, add_zero, smul_eq_mul]
  have hDc2 : ∀ l a b z, D' l (extensionConstHom K d HH a * extensionConstHom K d HH b * z) =
      extensionConstHom K d HH a * extensionConstHom K d HH b * D' l z := fun l a b z => by
    rw [← map_mul, hDc, map_mul]
  let D0 : Fin (d + 1) → Derivation ℤ HH HH := fun j => ∑ l, extensionConstHom K d HH (h j l) • D' l
  have hD0 : ∀ j z, D0 j z = ∑ l, extensionConstHom K d HH (h j l) * D' l z := fun j z => by
    show Derivation.coeFnAddMonoidHom (∑ l, extensionConstHom K d HH (h j l) • D' l) z = _
    rw [map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
  have hκT : ∀ c, extensionConstHom K d (transport_T K d HH φ) c = extensionConstHom K d HH c := fun c => by
    show algebraMap _ HH (φ (gaussCompletionConst K d c)) = algebraMap _ HH (gaussCompletionConst K d c)
    rw [hφκ]
  have hθT : ∀ j, extensionVar K d (transport_T K d HH φ) j =
      ∑ l, extensionConstHom K d HH (h⁻¹ l j) * extensionVar K d HH l := fun j => by
    show algebraMap _ HH (φ (gaussCompletionVar K d j)) = _
    rw [hφθ, map_sum]
    simp only [map_mul]
    rfl
  have hcomp : (algebraMap (GaussCompletion K d) (transport_T K d HH φ)).comp
      (φ.symm : GaussCompletion K d →+* GaussCompletion K d) =
      ((transport_ψ φ : HH ≃+* transport_T K d HH φ) : HH →+* transport_T K d HH φ).comp
        (algebraMap (GaussCompletion K d) HH) := by
    ext f
    show algebraMap _ HH (φ (φ.symm f)) = algebraMap _ HH f
    rw [RingEquiv.apply_symm_apply]
  refine ⟨transport_T K d HH φ, inferInstance, inferInstance,
    Module.Finite.of_equiv_equiv φ.symm (transport_ψ φ) hcomp,
    IsGalois.of_equiv_equiv (F := GaussCompletion K d) (E := HH) hcomp, transport_ψ φ,
    fun f => (RingHom.congr_fun hcomp f).symm, fun j => D0 j, fun j z => hD0 j z, ?_⟩
  refine ⟨?_, ?_, ?_, hxc, ?_⟩
  · intro j f
    show D0 j (algebraMap _ HH (φ f)) = algebraMap _ HH (φ (gaussCompletionPderiv K d j f))
    rw [hD0]
    have e1 : ∀ l, extensionConstHom K d HH (h j l) * D' l (algebraMap _ HH (φ f)) =
        algebraMap _ HH (φ (gaussCompletionConst K d (h j l) *
          ∑ j', gaussCompletionConst K d (h⁻¹ l j') * gaussCompletionPderiv K d j' f)) := by
      intro l
      rw [hD, hφD, map_mul φ, hφκ, map_mul]
      rfl
    rw [Finset.sum_congr rfl fun l _ => e1 l]
    rw [show ∀ F : Fin (d + 1) → GaussCompletion K d, ∑ l, algebraMap _ HH (φ (F l)) =
        algebraMap _ HH (φ (∑ l, F l)) from fun F => by rw [map_sum, map_sum]]
    rw [transport_mat_comp, hr, transport_one_mv]
  · intro i
    by_cases hne : ∃ j k, E i j k ≠ 0
    · rcases hE i with h0 | ⟨hρ, hEρ, hy0, hθ, hcl, hpr⟩
      · exfalso
        obtain ⟨j, k, hjk⟩ := hne
        exact hjk (h0 j k)
      obtain ⟨n0, hn0⟩ : ∃ n, yv i n ≠ 0 := by
        by_contra hc
        exact hy0 (funext fun n => not_not.1 fun hne' => hc ⟨n, hne'⟩)
      let P : HH → Prop := fun a => ∀ k l, D' l a * yv i k = D' k a * yv i l
      have Padd : ∀ a b, P a → P b → P (a + b) := fun a b ha hb k l => by
        simp only [map_add]
        linear_combination ha k l + hb k l
      have Pmul : ∀ a b, P a → P b → P (a * b) := fun a b ha hb k l => by
        simp only [Derivation.leibniz, smul_eq_mul]
        linear_combination a * hb k l + b * ha k l
      have Pdiv : ∀ a b, P a → P b → P (a / b) := fun a b ha hb k l => by
        simp only [Derivation.leibniz_div, smul_eq_mul]
        linear_combination b⁻¹ ^ 2 * (b * ha k l - a * hb k l)
      have Pc : ∀ c, P (extensionConstHom K d HH c) := fun c k l => by rw [hDκ, hDκ]; ring
      have P0 : P 0 := fun k l => by simp
      have Psum : ∀ j, P (∑ m, extensionConstHom K d HH (h j m) * (yv i m / yv i n0)) := fun j =>
        Finset.sum_induction _ P Padd P0 fun m _ =>
          Pmul _ _ (Pc _) (fun k l => hpr m k l n0 hn0)
      have Pq : ∀ j, P ((∑ m, extensionConstHom K d HH (h j m) * yv i m) /
          (∑ m, extensionConstHom K d HH (h 0 m) * yv i m)) := fun j => by
        have e : ∀ j, ∑ m, extensionConstHom K d HH (h j m) * (yv i m / yv i n0) =
            (∑ m, extensionConstHom K d HH (h j m) * yv i m) / yv i n0 := fun j => by
          rw [Finset.sum_div]; simp only [mul_div_assoc]
        rw [← div_div_div_cancel_right₀ hn0, ← e j, ← e 0]
        exact Pdiv _ _ (Psum j) (Psum 0)
      right
      refine ⟨hρ, fun j k => ?_, hy i hne, ?_, fun j k l => ?_, fun j k l => ?_⟩
      · show (∑ j', ∑ k', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h k k') * E i j' k' : HH) =
          ρ i * (∑ l, extensionConstHom K d HH (h j l) * yv i l) * (∑ l, extensionConstHom K d HH (h k l) * yv i l)
        simp only [hEρ]
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        ring
      · simp only [hθT]
        show (∑ j, (∑ l, extensionConstHom K d HH (h⁻¹ l j) * extensionVar K d HH l) *
          (∑ l, extensionConstHom K d HH (h j l) * yv i l) : HH) = 0
        rw [transport_swap (fun l j => extensionConstHom K d HH (h⁻¹ l j)) (extensionVar K d HH)
          (fun j => ∑ l, extensionConstHom K d HH (h j l) * yv i l)]
        simp only [transport_mat_comp, hl, transport_one_mv]
        exact hθ
      · show D0 l (∑ j', ∑ k', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h k k') * E i j' k') =
          D0 k (∑ j', ∑ l', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h l l') * E i j' l')
        rw [hD0, hD0]
        simp only [map_sum, hDc2, Finset.mul_sum]
        refine (sum_sum_sum_reverse _).trans ?_
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun c _ => ?_
        rw [hcl a c q]
        ring
      · show D0 l ((∑ m, extensionConstHom K d HH (h j m) * yv i m) /
            (∑ m, extensionConstHom K d HH (h 0 m) * yv i m)) * (∑ m, extensionConstHom K d HH (h k m) * yv i m) =
          D0 k ((∑ m, extensionConstHom K d HH (h j m) * yv i m) /
            (∑ m, extensionConstHom K d HH (h 0 m) * yv i m)) * (∑ m, extensionConstHom K d HH (h l m) * yv i m)
        have hP := Pq j
        rw [hD0, hD0, Finset.sum_mul_sum, Finset.sum_mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        linear_combination (-(extensionConstHom K d HH (h l p) * extensionConstHom K d HH (h k q))) * hP p q
    · left
      intro j k
      have hz : ∀ j k, E i j k = 0 := fun j k => not_not.1 fun hne' => hne ⟨j, k, hne'⟩
      show (∑ j', ∑ k', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h k k') * E i j' k' : HH) = 0
      simp [hz]
  · intro σ
    let σ0 : HH ≃ₐ[GaussCompletion K d] HH :=
      { toFun := fun z => σ z
        invFun := fun z => σ.symm z
        left_inv := σ.left_inv
        right_inv := σ.right_inv
        map_mul' := fun a b => map_mul σ a b
        map_add' := fun a b => map_add σ a b
        commutes' := fun f => by
          have e := σ.commutes (φ.symm f)
          have e2 : algebraMap (GaussCompletion K d) (transport_T K d HH φ) (φ.symm f) =
              algebraMap (GaussCompletion K d) HH f := by
            show algebraMap _ HH (φ (φ.symm f)) = _
            rw [RingEquiv.apply_symm_apply]
          rw [e2] at e
          exact e }
    have hσκ : ∀ c, σ0 (extensionConstHom K d HH c) = extensionConstHom K d HH c := fun c =>
      σ0.commutes (gaussCompletionConst K d c)
    obtain ⟨π, hπ⟩ := hG σ0
    refine ⟨π, fun i => ⟨(hπ i).1, fun j k => ?_⟩⟩
    show σ0 (∑ j', ∑ k', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h k k') * E i j' k') =
      ∑ j', ∑ k', extensionConstHom K d HH (h j j') * extensionConstHom K d HH (h k k') * E (π i) j' k'
    simp only [map_sum, map_mul, hσκ, (hπ i).2]
  · intro j k
    simp only [hκT]
    show (∑ i, extensionConstHom K d HH (m i) * ∑ j', ∑ k', extensionConstHom K d HH (h j j') *
        extensionConstHom K d HH (h k k') * E i j' k' : HH) =
      algebraMap _ HH (φ (∑ c, gaussCompletionConst K d ((∑ l, h j l * x c l) * (∑ l, h k l * x c l)) /
          ∑ l, gaussCompletionConst K d (∑ l', h l l' * x c l') * gaussCompletionVar K d l))
    exact transport_Ab h hl φ hφκ hφθ x m E hAb j k

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
