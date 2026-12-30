import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
namespace AbsoluteValues
open Polynomial

section extension
variable {L : Type} [Field L] {v : AbsoluteValue L ℝ}

theorem exists_closure (hv : IsNonarchimedean v) (h : v.IsNontrivial) :
    ∃ (F E : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsUltrametricDist F)
      (_ : NormedField E) (_ : IsUltrametricDist E) (_ : NormedAlgebra F E) (_ : IsAlgClosed E)
      (_ : Algebra.IsAlgebraic F E) (_ : Algebra L F) (_ : Algebra L E) (_ : IsScalarTower L F E),
      DenseRange (algebraMap L F) ∧ ∀ x, ‖algebraMap L E x‖ = v x := by
  let := v.toNormedField
  have : IsUltrametricDist L := .isUltrametricDist_of_isNonarchimedean_norm hv
  let F := UniformSpace.Completion L
  have : IsUltrametricDist F := .of_normedAlgebra L
  obtain ⟨a, ha⟩ := h.exists_abv_gt_one
  let : NontriviallyNormedField F := ⟨a, by rwa [UniformSpace.Completion.norm_coe]⟩
  let := spectralNorm.normedField F (AlgebraicClosure F)
  let := spectralNorm.normedAlgebra F (AlgebraicClosure F)
  exact ⟨F, AlgebraicClosure F, inferInstance, inferInstance, inferInstance, inferInstance, .of_normedAlgebra F,
    inferInstance, inferInstance, AlgebraicClosure.isAlgebraic F, inferInstance, inferInstance, .of_algebraMap_eq' rfl,
    UniformSpace.Completion.denseRange_coe, fun x =>
      (norm_algebraMap' (AlgebraicClosure F) (x : F)).trans (UniformSpace.Completion.norm_coe x)⟩

theorem isNonarchimedean_comp (hv : IsNonarchimedean v) {K : Type} [Field K] (φ : K →+* L) :
    IsNonarchimedean (v.comp φ.injective) := fun x y =>
  (congrArg v (map_add φ x y)).trans_le (hv _ _)

theorem exists_extension (hv : IsNonarchimedean v) (Ω : Type) [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] :
    ∃ w : AbsoluteValue Ω ℝ, IsNonarchimedean w ∧ ∀ x, w (algebraMap L Ω x) = v x := by
  classical
  by_cases h : v.IsNontrivial
  · obtain ⟨F, E, _, _, _, _, _, _, _, _, _, _, _, -, hE⟩ := exists_closure hv h
    let φ : Ω →ₐ[L] E := IsAlgClosed.lift
    exact ⟨_, isNonarchimedean_comp (v := NormedField.toAbsoluteValue E) IsUltrametricDist.isNonarchimedean_norm
      φ.toRingHom, fun x => (congrArg norm (φ.commutes x)).trans (hE x)⟩
  · refine ⟨.trivial, fun x y => ?_, fun x => ?_⟩
    · by_cases hx : x = 0 <;> by_cases hxy : x + y = 0 <;> simp [hx, hxy]
    · by_cases hx : x = 0 <;> simp [hx, h]

theorem exists_eq_of_sum_eq_zero (hv : IsNonarchimedean v) {s : Finset ℕ} (hs : s.Nonempty) {f : ℕ → L}
    (hf : ∀ i ∈ s, f i ≠ 0) (h : ∑ i ∈ s, f i = 0) : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ v (f i) = v (f j) := by
  let := v.toNormedField
  have : IsUltrametricDist L := .isUltrametricDist_of_isNonarchimedean_norm hv
  by_contra! hne
  have := IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne (s := s) (f := f) fun i hi j hj hij e =>
    hij.lt_or_gt.elim (hne i hi j hj · (congrArg NNReal.toReal e)) (hne j hj i hi · (congrArg NNReal.toReal e.symm))
  obtain ⟨i, hi⟩ := hs
  exact hf i hi (by simpa [h] using (Finset.le_sup (f := (‖f ·‖₊)) hi).trans this.ge)

variable (v) [IsAlgClosed L]

theorem apply_eval (f : L[X]) (x : L) : v (f.eval x) = v f.leadingCoeff * (f.roots.map fun r => v (x - r)).prod := by
  rw [(IsAlgClosed.splits f).eval_eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
  rfl

theorem exists_root_near {f : L[X]} (hf : f.natDegree ≠ 0) {x : L} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : v (f.eval x) ≤ v f.leadingCoeff * δ ^ f.natDegree) : ∃ r, f.IsRoot r ∧ v (x - r) ≤ δ := by
  have card := (IsAlgClosed.splits f).natDegree_eq_card_roots
  obtain ⟨r, hr, min⟩ := f.roots.exists_min_image (fun r => v (x - r)) (fun h => hf (by simp [card, h]))
  rw [apply_eval, mul_le_mul_iff_right₀ (v.pos (leadingCoeff_ne_zero.2 (ne_zero_of_mem_roots hr)))] at h
  refine ⟨r, isRoot_of_mem_roots hr, le_of_pow_le_pow_left₀ hf hδ (le_trans ?_ h)⟩
  simpa [card] using Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => v.nonneg _) min

theorem apply_eval_le {f : L[X]} (hf : f.Monic) {x : L} {δ : ℝ} (h : ∀ r, f.IsRoot r → v (x - r) ≤ δ) :
    v (f.eval x) ≤ δ ^ f.natDegree := by
  simpa [apply_eval, hf.leadingCoeff, (IsAlgClosed.splits f).natDegree_eq_card_roots] using
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => v.nonneg _) fun r hr => h r (isRoot_of_mem_roots hr)

end extension

variable {E : Type} [NormedField E] [IsUltrametricDist E] {δ : ℝ}

def polynomialNorm (hδ : 0 < δ) : AbsoluteValue E[X] ℝ :=
  (gaussNorm_isAbsoluteValue (v := NormedField.toAbsoluteValue E) IsUltrametricDist.isNonarchimedean_norm hδ).toAbsoluteValue

theorem isNonarchimedean_polynomialNorm (hδ : 0 < δ) : IsNonarchimedean (polynomialNorm (E := E) hδ) :=
  isNonarchimedean_gaussNorm (NormedField.toAbsoluteValue E) IsUltrametricDist.isNonarchimedean_norm hδ.le

theorem le_polynomialNorm (hδ : 0 < δ) (f : E[X]) (i : ℕ) : ‖f.coeff i‖ * δ ^ i ≤ polynomialNorm hδ f :=
  le_gaussNorm (NormedField.toAbsoluteValue E) f hδ.le i

theorem exists_eq_polynomialNorm (hδ : 0 < δ) (f : E[X]) : ∃ i, polynomialNorm hδ f = ‖f.coeff i‖ * δ ^ i :=
  f.exists_eq_gaussNorm (NormedField.toAbsoluteValue E) δ

@[simp] theorem polynomialNorm_C (hδ : 0 < δ) (a : E) : polynomialNorm hδ (C a) = ‖a‖ :=
  Polynomial.gaussNorm_C (NormedField.toAbsoluteValue E) δ a

@[simp] theorem polynomialNorm_X_sub_C (hδ : 0 < δ) (a : E) : polynomialNorm hδ (X - C a) = max δ ‖a‖ := by
  refine le_antisymm ?_ (max_le (le_trans (by rw [coeff_sub]; simp) (le_polynomialNorm hδ _ 1))
    (le_trans (by rw [coeff_sub]; simp) (le_polynomialNorm hδ _ 0)))
  obtain ⟨_ | _ | i, h⟩ := exists_eq_polynomialNorm hδ (X - C a) <;> simp [h, coeff_X]

variable {p : ℕ} [Fact p.Prime]

theorem le_norm_choose (hp : ‖(p : E)‖ < 1) {n q e : ℕ} (hq : q ≤ n) (hn : n ≤ 2 ^ e) :
    ‖(p : E)‖ ^ e ≤ ‖(n.choose q : E)‖ := by
  have prime : p.Prime := Fact.out
  have unit {m : ℕ} (h : p.Coprime m) : 1 ≤ ‖(m : E)‖ := by
    obtain ⟨a, b, h⟩ := h.isCoprime
    have := IsUltrametricDist.norm_add_le_max (a * p : E) (b * m)
    rw [show (a * p + b * m : E) = 1 by simpa using congrArg (Int.cast (R := E)) h] at this
    grw [norm_mul, norm_mul, IsUltrametricDist.norm_intCast_le_one E a, IsUltrametricDist.norm_intCast_le_one E b] at this
    simpa [hp.not_ge] using this
  rw [← Nat.ordProj_mul_ordCompl_eq_self (n.choose q) p, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
  grw [← unit (Nat.coprime_ordCompl prime (Nat.choose_pos hq).ne'), mul_one]
  exact pow_le_pow_of_le_one (norm_nonneg _) hp.le <| Nat.factorization_choose_le_log.trans <|
    (Nat.log_mono_right (hn.trans (Nat.pow_le_pow_left prime.two_le e))).trans (Nat.log_pow prime.one_lt e).le

variable [IsAlgClosed E] [CharZero E]

theorem exists_root_hasseDeriv {f : E[X]} (hf : f.Monic) {m q : ℕ} (hq : q ≠ 0) (hn : f.natDegree = q + m) {x : E}
    (hδ : 0 < δ) (h : ∀ r, f.IsRoot r → ‖r - x‖ ≤ δ) {K : ℝ} (hK : 0 ≤ K)
    (hc : 1 ≤ ‖(f.natDegree.choose m : E)‖ * K ^ q) : ∃ z, (hasseDeriv m f).IsRoot z ∧ ‖x - z‖ ≤ K * δ := by
  have deg : (hasseDeriv m f).natDegree = q := by rw [natDegree_hasseDeriv, hn, Nat.add_sub_cancel]
  have norm : polynomialNorm hδ (taylor x f) = δ ^ f.natDegree := by
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hf]
    rw [taylor_apply, multiset_prod_comp, map_multiset_prod, Multiset.map_map, Multiset.map_map,
      Multiset.map_congr (g := fun _ => δ) rfl fun r hr => ?_]
    · simp [(IsAlgClosed.splits f).natDegree_eq_card_roots]
    · simp only [Function.comp, show (X - C r).comp (X + C x) = X - C (r - x) by simp; ring, polynomialNorm_X_sub_C]
      exact max_eq_left (h r (isRoot_of_mem_roots hr))
  have := le_polynomialNorm hδ (taylor x f) m
  rw [norm, hn, pow_add, mul_le_mul_iff_left₀ (by positivity), taylor_coeff] at this
  refine exists_root_near (NormedField.toAbsoluteValue E) (deg ▸ hq) (by positivity) (this.trans ?_)
  rw [leadingCoeff, deg, hasseDeriv_coeff, ← hn, hf.coeff_natDegree, mul_one, mul_pow, ← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hc

variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F] [NormedAlgebra F E]
  [Algebra.IsAlgebraic F E]

theorem exists_algebraMap_near (hp : ‖(p : E)‖ < 1) {x : E} (hδ : 0 < δ) (h : ∀ σ : E ≃ₐ[F] E, ‖σ x - x‖ ≤ δ) :
    ∃ y : F, ‖x - algebraMap F E y‖ ≤ ‖(p : E)‖⁻¹ ^ 4 * δ := by
  have : IsAlgClosure F E := ⟨‹_›, ‹_›⟩
  have : CharZero F := (algebraMap F E).charZero
  have pos : 0 < ‖(p : E)‖ := by simpa using (Fact.out : p.Prime).ne_zero
  set b := ‖(p : E)‖⁻¹
  have hb : 1 ≤ b := (one_le_inv₀ pos).2 hp.le
  suffices ∀ e : ℕ, (minpoly F x).natDegree ≤ 2 ^ e → ∃ y : F, ‖x - algebraMap F E y‖ ≤ b ^ (4 - (2 * e + 4) / 2 ^ e : ℝ) * δ by
    refine (this _ Nat.lt_two_pow_self.le).imp fun y hy => hy.trans ?_
    rw [← Real.rpow_natCast b]
    gcongr
    exact sub_le_self _ (by positivity)
  intro e he
  induction e generalizing x δ with
  | zero =>
    obtain ⟨y, rfl⟩ := minpoly.natDegree_eq_one_iff.1 (he.antisymm (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)))
    exact ⟨y, by simpa using hδ.le⟩
  | succ e ih =>
    set K := b ^ ((e + 1) / 2 ^ e : ℝ)
    have hK : δ ≤ K * δ := le_mul_of_one_le_left hδ.le (Real.one_le_rpow hb (by positivity))
    obtain ⟨z, hz, near⟩ : ∃ z, (minpoly F z).natDegree ≤ 2 ^ e ∧ ‖x - z‖ ≤ K * δ := by
      obtain hn | hn := le_total (minpoly F x).natDegree (2 ^ e)
      · exact ⟨x, hn, by simpa using hδ.le.trans hK⟩
      obtain ⟨m, hm⟩ := exists_add_of_le hn
      obtain ⟨z, hz, near⟩ := exists_root_hasseDeriv (K := K)
        ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map (algebraMap F E)) (by positivity)
        ((natDegree_map _).trans hm) hδ (fun r hr => by
          obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (x := r) (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
            (by simpa using hr)
          exact h σ) (by positivity) (by
          have : K ^ 2 ^ e = b ^ (e + 1) := by
            rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast b]; simp
          grw [natDegree_map, this, ← le_norm_choose hp (hm ▸ Nat.le_add_left ..) he, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow])
      have deg : (hasseDeriv m (minpoly F x)).natDegree = 2 ^ e := by rw [natDegree_hasseDeriv, hm, Nat.add_sub_cancel]
      refine ⟨z, deg ▸ natDegree_le_of_dvd (minpoly.dvd F z ?_) (ne_zero_of_natDegree_gt (deg ▸ Nat.two_pow_pos e)), near⟩
      rw [← eval_map_algebraMap, ← hz.eq_zero]
      congr 1; ext; simp [hasseDeriv_coeff]
    have trans {u v w : E} {r : ℝ} (h₁ : ‖u - v‖ ≤ r) (h₂ : ‖v - w‖ ≤ r) : ‖u - w‖ ≤ r := by
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂)
    obtain ⟨y, hy⟩ := ih (hδ.trans_le hK) (fun σ => trans (by
      rwa [← map_sub, NormedAlgebra.norm_eq_spectralNorm F, ← spectralNorm_eq_of_equiv,
        ← NormedAlgebra.norm_eq_spectralNorm F, norm_sub_rev]) (trans ((h σ).trans hK) near)) hz
    refine ⟨y, (trans (near.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hb ?_))) hy).trans_eq ?_⟩
    · have : (e + 1 : ℝ) ≤ 2 ^ e := mod_cast Nat.lt_two_pow_self
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith [e.cast_nonneg (α := ℝ)]
    · rw [← mul_assoc, ← Real.rpow_add (by positivity)]
      congr 2
      push_cast
      field_simp
      ring

end AbsoluteValues

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
