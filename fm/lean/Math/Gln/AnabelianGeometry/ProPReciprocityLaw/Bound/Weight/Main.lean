import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Box
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Discriminant
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Liouville

set_option autoImplicit false

open Filter MvPolynomial NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound

namespace Weight

variable {σ ι K : Type} [Fintype σ] [Field K] {H M w : ℕ}

theorem norm_eval₂_le {P : MvPolynomial σ (𝓞 K)} (hP : HasWeight X w P) (φ : K →+* ℂ) (u : σ → ℂ) :
    ‖eval₂ (φ.comp (algebraMap (𝓞 K) K)) u P‖ ≤ (2 + ‖u‖) ^ w := by
  simpa [Function.comp_def] using hP.norm_map_le (eval₂Hom (φ.comp (algebraMap (𝓞 K) K)) u)

theorem totalDegree_le_of_hasWeight [NumberField K] {P : MvPolynomial σ (𝓞 K)}
    (hP : HasWeight X w P) : P.totalDegree ≤ w := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  exact totalDegree_le_of_growth (φ := φ.comp (algebraMap (𝓞 K) K))
    (φ.injective.comp RingOfIntegers.coe_injective) zero_le_one
    (by simpa using norm_eval₂_le hP φ)

namespace MonomialBasis

variable {Ω : Type} [Field Ω] {f : 𝓞 K →+* Ω} {t : σ → Ω} {ψ : ι → Ω} (B : MonomialBasis f t H ψ)

def boxBasis (a : Fin B.rank × (σ → Fin M)) : Ω := (∏ i, t i ^ (a.2 i : ℕ)) * B.basis a.1

noncomputable def boxMatrix (x : ι) (a' a : Fin B.rank × (σ → Fin M)) : 𝓞 K :=
  (monomial (boxExponent a.2) 1 * B.matrix x a'.1 a.1).coeff (boxExponent a'.2)

theorem boxBasis_mem {V : Subring Ω} (ht : ∀ i, t i ∈ V) (hψ : ∀ x, ψ x ∈ V)
    (a : Fin B.rank × (σ → Fin M)) : B.boxBasis a ∈ V :=
  mul_mem (prod_mem fun i _ => pow_mem (ht i) _)
    ((Submonoid.closure_le (S := V.toSubmonoid)).2 (Set.range_subset_iff.2 hψ) (B.basis_mem _))

theorem hasWeight_boxBasis (a : Fin B.rank × (σ → Fin M)) :
    HasWeight t (Fintype.card σ * M + H * H) (B.boxBasis a) := by
  refine .mul ?_ (B.hasWeight_basis _)
  simpa using hasWeight_prod (s := .univ) (w := fun _ => M) fun i _ =>
    ((hasWeight_self t i).pow (a.2 i)).mono (by simp)

theorem house_boxMatrix_le (hw : 10 * H ^ 3 ≤ w) (x : ι) (a' a : Fin B.rank × (σ → Fin M))
    (φ : K →+* ℂ) : ‖φ (B.boxMatrix x a' a)‖ ≤ Real.exp w := by
  rw [boxMatrix, coeff_monomial_mul', one_mul]
  split_ifs
  · refine (norm_coeff_le_of_growth (norm_eval₂_le (B.hasWeight_matrix _ _ _) φ) _).trans ?_
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_right₀ one_le_two (by omega)).trans
      (pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le w)
  · simpa using Real.exp_nonneg _

variable [DecidableEq σ]

theorem sum_mul_boxBasis (c : Fin B.rank × (σ → Fin M) → 𝓞 K) :
    ∑ a, f (c a) * B.boxBasis a =
      ∑ a, eval₂Hom f t (∑ μ, monomial (boxExponent μ) (c (a, μ))) * B.basis a := by
  simp only [Fintype.sum_prod_type, map_sum, eval₂Hom_monomial_boxExponent, Finset.sum_mul,
    boxBasis, mul_assoc]

theorem sum_mul_boxBasis_ne_zero {c : Fin B.rank × (σ → Fin M) → 𝓞 K} (hc : c ≠ 0) :
    ∑ a, f (c a) * B.boxBasis a ≠ 0 := fun h => hc <| funext fun a => by
  have := coeff_sum_monomial_boxExponent (fun μ => c (a.1, μ)) a.2
  rw [B.independent _ ((B.sum_mul_boxBasis c).symm.trans h) a.1] at this
  exact this.symm

theorem mul_boxBasis [NumberField K] (x : ι) {a : Fin B.rank × (σ → Fin M)}
    (ha : ∀ i, a.2 i + 5 * H ^ 3 < M) : eval₂Hom f t B.denominator * ψ x * B.boxBasis a =
      ∑ a', f (B.boxMatrix x a' a) * B.boxBasis a' := by
  rw [sum_mul_boxBasis, boxBasis, mul_left_comm, B.mul_basis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [boxMatrix]
  rw [sum_monomial_boxExponent, map_mul, eval₂Hom_monomial_boxExponent, map_one, one_mul, mul_assoc]
  refine fun i => ((degreeOf_mul_le _ _ _).trans (add_le_add ?_ ?_)).trans_lt (ha i)
  · exact (degreeOf_monomial_eq _ _ one_ne_zero).le
  · exact (degreeOf_le_totalDegree _ _).trans
      (totalDegree_le_of_hasWeight (B.hasWeight_matrix _ _ _))

end MonomialBasis

variable {p s ρ : ℕ} [Fact p.Prime] {io : K →+* ℂ_[p]} {t : σ → ℂ_[p]} {ψ : ι → ℂ_[p]}
  {τ : ℂ_[p] ≃+* ℂ_[p]}

theorem le_norm_conjugate [NumberField K] (hind : AlgebraicIndependent ℚ t) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hfree : IsFree t s ρ) (hH : ((fun τ : ℂ_[p] ≃+* ℂ_[p] => ⇑τ ∘ ψ) '' fixing io t).encard ≤ H)
    (hs : 2 * (Module.finrank ℚ K * H) * w ≤ s) (hτ : τ ∈ fixing io t) {α : ℂ_[p]} (h0 : α ≠ 0)
    (hmem : ∀ V : Subring ℂ_[p], (∀ y, io y ∈ V) → (∀ i, t i ∈ V) → (∀ x, ψ x ∈ V) → α ∈ V)
    (hα : HasWeight t w α) : ((p : ℝ) ^ ρ)⁻¹ ≤ ‖τ α‖ := by
  have : HasWeight t w (τ α) := by simpa [Function.comp_def, hτ.2] using hα.map τ.toRingHom
  let g := Function.invFunOn (fun τ : ℂ_[p] ≃+* ℂ_[p] => ⇑τ ∘ ψ) (fixing io t)
  refine this.liouville (io := io) (by simpa) hind ht hfree
    (le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun z => g z α) _).trans hH)) hs
  rintro _ ⟨τ', hτ', rfl⟩
  have h : τ.trans τ' ∈ fixing io t := ⟨by simp [hτ.1, hτ'.1], by simp [hτ.2, hτ'.2]⟩
  obtain ⟨h1, h2⟩ := Function.invFunOn_pos (f := fun τ : ℂ_[p] ≃+* ℂ_[p] => ⇑τ ∘ ψ) ⟨_, h, rfl⟩
  exact ⟨_, ⟨_, h, rfl⟩, hmem ((g (τ.trans τ' ∘ ψ)).toRingHom.eqLocus (τ.trans τ').toRingHom)
    (fun y => (h1.1 y).trans (h.1 y).symm) (fun i => (h1.2 i).trans (h.2 i).symm) (congrFun h2)⟩

theorem nonempty_presentation [NumberField K] [Finite ι] {V : Subring ℂ_[p]} {H' N : ℕ}
    (hind : AlgebraicIndependent ℚ t) (hfree : IsFree t s ρ) (ht : ∀ i, ‖t i‖ ≤ 1 ∧ t i ∈ V)
    (hV : ∀ y : 𝓞 K, io y ∈ V) (hψ : ∀ x, HasWeight t H (ψ x))
    (hH : ((fun τ : ℂ_[p] ≃+* ℂ_[p] => ⇑τ ∘ ψ) '' fixing io t).encard ≤ H)
    {g : Bool → ℂ_[p] ≃+* ℂ_[p]} (hg : ∀ i, g i ∈ fixing io t) (hgV : ∀ i x, g i (ψ x) ∈ V)
    (hH' : 10 * H ^ 3 ≤ H') (hM0 : 0 < M) (hM : H' * (Fintype.card σ * (5 * H ^ 3)) ≤ M)
    (hN : H * M ^ Fintype.card σ ≤ N)
    (hs : 2 * (Module.finrank ℚ K * H) *
      (2 * H' ^ 4 + (Fintype.card σ * M + H * H) + H * M ^ Fintype.card σ) ≤ s) :
    Nonempty (Presentation io V H' N ρ fun i x => g i (ψ x)) := by
  classical
  obtain ⟨B⟩ := nonempty_monomialBasis hind hψ hH
  obtain ⟨T, hT, hinner⟩ := exists_boundary hM
  let f := io.comp (algebraMap (𝓞 K) K)
  let e : Fin B.rank × (σ → Fin M) ≃ Fin (B.rank * M ^ Fintype.card σ) :=
    Fintype.equivFinOfCardEq (by simp)
  have hrank := Nat.mul_le_mul_right (M ^ Fintype.card σ) B.rank_le
  have hmem : ∀ V : Subring ℂ_[p], (∀ y : 𝓞 K, io y ∈ V) → (∀ i, t i ∈ V) →
      eval₂Hom f t B.denominator ∈ V := fun V h1 h2 => eval₂_mem (fun _ _ => h1 _) h2
  have hfix : ∀ i, g i (eval₂Hom f t B.denominator) = eval₂Hom f t B.denominator := fun i =>
    hmem ((g i).toRingHom.eqLocus (.id _)) (fun y => (hg i).1 y) (hg i).2
  have hsum : ∀ i (c : Fin _ → 𝓞 K), ∑ a, io (c a) * g i (B.boxBasis (e.symm a)) =
      g i (∑ a, f (c (e a)) * B.boxBasis a) := fun i c => by
    rw [← e.sum_comp]
    simp [f, (hg i).1]
  have hlow := fun i α => le_norm_conjugate (α := α) hind (fun i => (ht i).1) hfree hH hs (hg i)
  refine ⟨{
    rank := _
    basis := fun i a => g i (B.boxBasis (e.symm a))
    denominator := eval₂Hom f t B.denominator
    boundary := (Finset.univ ×ˢ T).map e.toEmbedding
    matrix := fun x a' a => B.boxMatrix x (e.symm a') (e.symm a)
    rank_pos := Nat.mul_pos B.rank_pos (pow_pos hM0 _)
    rank_le := hrank.trans hN
    card_boundary := by simpa [mul_left_comm] using Nat.mul_le_mul_left B.rank hT
    basis_mem := fun i a => B.boxBasis_mem (V := V.comap (g i).toRingHom)
      (fun j => by simpa [(hg i).2] using (ht j).2) (hgV i) _
    denominator_mem := hmem V hV fun i => (ht i).2
    le_norm_denominator := ?_
    house_le := fun x a' a => B.house_boxMatrix_le hH' x _ _
    mul_basis := fun i x a ha => ?_
    le_norm_sum := fun i c hc hb => ?_ }⟩
  · rw [← hfix true]
    refine hlow _ _ B.denominator_ne_zero (fun V h1 h2 _ => hmem V (fun y => h1 y) h2) ?_
    have := Nat.le_self_pow four_ne_zero H'
    refine .mono (H := 5 * H ^ 3) ?_ (by omega)
    simpa [Function.comp_def] using B.hasWeight_denominator.map (eval₂Hom f t)
  · rw [hsum, ← hfix i, ← map_mul, ← map_mul, B.mul_boxBasis x (hinner _ (by simpa using ha))]
    simp only [e.symm_apply_apply, f]
  rw [hsum]
  refine hlow _ _ (B.sum_mul_boxBasis_ne_zero (e.surjective.injective_comp_right.ne hc))
    (fun V h1 h2 h3 => sum_mem fun a _ => mul_mem (h1 _) (B.boxBasis_mem h2 h3 a)) ?_
  refine hasWeight_sum (fun a _ => (hasWeight_of_house f fun φ => (hb _ φ).trans ?_).mul
    (B.hasWeight_boxBasis a)) (by simpa using hrank.trans Nat.lt_two_pow_self.le)
  rw [← Nat.cast_pow, ← Real.exp_one_pow, pow_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_three]) _

end Weight

theorem existsPresentation : ExistsPresentation := by
  refine fun d => ⟨9 * d + 20, fun K _ _ => ?_⟩
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop d,
    eventually_ge_atTop (Module.finrank ℚ K)] with H h10 hd hK
  intro p _ io σ ι _ _ t ρ ψ V τ hτ hσ hind hfree ht hV hψ hH
  have hpow : ∀ {a b : ℕ}, a ≤ b → H ^ a ≤ H ^ b := Nat.pow_le_pow_right (by omega)
  have hrank : H * (H ^ 9) ^ Fintype.card σ ≤ H ^ (9 * d + 17) := by
    rw [← pow_mul, ← pow_succ']
    exact hpow (by omega)
  refine ⟨H ^ 4, ⟨Nat.le_self_pow four_ne_zero H, hpow (by omega)⟩, ?_⟩
  rw [show (fun i x => cond i (τ (ψ x)) (ψ x)) = fun i x => cond i τ (.refl _) (ψ x) from
    funext (Bool.forall_bool.2 ⟨rfl, rfl⟩)]
  refine Weight.nonempty_presentation (M := H ^ 9) hind hfree ht hV (fun x => (hψ x).1) hH
    (Bool.forall_bool.2 ⟨⟨fun _ => rfl, fun _ => rfl⟩, hτ⟩)
    (Bool.forall_bool.2 ⟨fun x => (hψ x).2.1, fun x => (hψ x).2.2⟩)
    ((Nat.mul_le_mul_right _ h10).trans_eq (by ring)) (by positivity) ?_
    (hrank.trans (hpow (by omega))) ?_
  · calc _ ≤ H ^ 4 * (H * (H * H ^ 3)) := by gcongr <;> omega
      _ = _ := by ring
  have h1 : (H ^ 4) ^ 4 ≤ H ^ (9 * d + 17) := pow_mul H 4 4 ▸ hpow (by omega)
  have h2 : Fintype.card σ * H ^ 9 ≤ H ^ (9 * d + 17) :=
    (Nat.mul_le_mul_right _ (hσ.trans hd)).trans (pow_succ' H 9 ▸ hpow (by omega))
  have h3 : H * H ≤ H ^ (9 * d + 17) := sq H ▸ hpow (by omega)
  calc _ ≤ 2 * (H * H) * (5 * H ^ (9 * d + 17)) := Nat.mul_le_mul (by gcongr) (by linarith)
    _ = 10 * H ^ (9 * d + 19) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ h10).trans_eq (by ring)

end MainClauses.AnabelianReciprocity.ProP.Bound
