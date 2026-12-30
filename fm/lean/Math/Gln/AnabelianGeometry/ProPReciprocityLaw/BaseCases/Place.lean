import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Steps

set_option autoImplicit false

open scoped MatrixGroups Cardinal Topology
open UpperHalfPlane hiding I
open ModularForm (E₄ E₆ discriminant)
open EisensteinSeries (E2)
open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

namespace Place

theorem mk_le_continuum_of_denseRange {A X : Type} [MetricSpace X] {f : A → X} (hf : DenseRange f)
    (hA : #A ≤ 𝔠) : #X ≤ 𝔠 := by
  have h (x : X) : ∃ u : ℕ → A, Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 x) := by
    obtain ⟨v, hv, hx⟩ := mem_closure_iff_seq_limit.1 (hf x)
    choose u hu using hv
    exact ⟨u, by simpa only [hu] using hx⟩
  choose u hu using h
  calc #X ≤ #(ℕ → A) :=
        Cardinal.mk_le_of_injective (f := u) fun x y h => tendsto_nhds_unique (hu x) (h ▸ hu y)
    _ = #A ^ ℵ₀ := by simp
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hA
    _ = 𝔠 := Cardinal.continuum_power_aleph0

variable {q : ℕ} [Fact q.Prime]

theorem nonempty_ringEquiv : Nonempty (ℂ ≃+* ℂ_[q]) := by
  have h₁ : #ℚ_[q] ≤ 𝔠 :=
    mk_le_continuum_of_denseRange (Padic.denseRange_ratCast q)
      (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
  have h₂ : #(PadicAlgCl q) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[q] _).trans (max_le h₁ Cardinal.aleph0_le_continuum)
  have h₃ : #ℂ_[q] ≤ 𝔠 := mk_le_continuum_of_denseRange UniformSpace.Completion.denseRange_coe h₂
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero ?_ (Cardinal.eq.1 ?_)
  · simpa using Cardinal.aleph0_lt_continuum
  · exact Cardinal.mk_complex.trans
      ((continuum_le_cardinal_of_nontriviallyNormedField ℂ_[q]).antisymm h₃)

theorem exists_ringEquiv_affine {ι : Type} {t : ι → ℂ} (ht : IsTranscendenceBasis ℚ t) (a c : ι → ℚ)
    (hc : ∀ i, c i ≠ 0) : ∃ σ : ℂ ≃+* ℂ, ∀ i, σ (t i) = a i + c i * t i := by
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis t ht
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ :=
    AlgEquiv.ofAlgHom (aeval fun i => C (a i) + c i • X i) (aeval fun i => (c i)⁻¹ • (X i - C (a i)))
      (algHom_ext fun i => by simp [hc i]) (algHom_ext fun i => by simp [hc i])
  let e' := ((ht.1.aevalEquiv.symm.trans e).trans ht.1.aevalEquiv).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e', fun i => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e' (ht.1.aevalEquiv (X i))
  have he : e' (ht.1.aevalEquiv (X i)) = ht.1.aevalEquiv (e (X i)) := by simp [e']
  rw [he, ht.1.algebraMap_aevalEquiv, ht.1.algebraMap_aevalEquiv] at h
  simpa [e, Rat.smul_def] using h

theorem exists_ringEquiv_near {ι : Type} {t : ι → ℂ} (ht : IsTranscendenceBasis ℚ t) (a : ι → ℤ) :
    ∃ j : ℂ ≃+* ℂ_[q], ∀ i, ‖j (t i) - a i‖ < 1 := by
  obtain ⟨j⟩ := nonempty_ringEquiv (q := q)
  have hq : ‖(q : ℂ_[q])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have h (i : ι) : ∃ n : ℕ, ‖(q : ℂ_[q]) ^ n * j (t i)‖ < 1 :=
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const (j (t i))).norm.eventually
      (gt_mem_nhds (by simp))).exists
  choose n hn using h
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_affine ht (fun i => a i) (fun i => (q : ℚ) ^ n i)
    fun i => pow_ne_zero _ (NeZero.ne _)
  exact ⟨σ.trans j, fun i => by simpa [hσ] using hn i⟩

theorem norm_le_one_of_near {x : ℂ_[q]} {m : ℤ} (h : ‖x - m‖ < 1) : ‖x‖ ≤ 1 := by
  simpa using (IsUltrametricDist.norm_add_le_max (x - m) m).trans
    (max_le h.le (IsUltrametricDist.norm_intCast_le_one _ m))

theorem norm_aeval_sub_lt {ι : Type} (j : ℂ ≃+* ℂ_[q]) {t : ι → ℂ} {a : ι → ℤ}
    (h : ∀ i, ‖j (t i) - a i‖ < 1) (P : MvPolynomial ι ℤ) :
    ‖j (aeval t P) - (eval a P : ℤ)‖ < 1 := by
  have hadd {x y : ℂ_[q]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  have hmul {x y : ℂ_[q]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 :=
    (norm_mul x y).trans_lt ((mul_le_of_le_one_left (norm_nonneg y) hx).trans_lt hy)
  induction P using MvPolynomial.induction_on with
  | C m => simp
  | add P Q hP hQ => simpa only [map_add, Int.cast_add, add_sub_add_comm] using hadd hP hQ
  | mul_X P i hP =>
    convert hadd (hmul (norm_le_one_of_near hP) (h i))
      (hmul (IsUltrametricDist.norm_intCast_le_one _ (a i)) hP) using 2
    simp only [map_mul, aeval_X, eval_X, Int.cast_mul]
    ring

theorem norm_le_one_of_isIntegral {R : Type} [CommRing R] [Algebra R ℂ] (j : ℂ →+* ℂ_[q])
    (hR : ∀ r, ‖j (algebraMap R ℂ r)‖ ≤ 1) {x : ℂ} (hx : IsIntegral R x) : ‖j x‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := ℂ_[q]))).mem_of_integral
    (hx.map_of_comp_eq
      ((j.comp (algebraMap R ℂ)).codRestrict (NormedField.valuation (K := ℂ_[q])).integer hR) j rfl)

theorem exists_ringEquiv_integral (s : Finset ℂ) :
    ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime], C < q → ∃ j : ℂ ≃+* ℂ_[q], ∀ x ∈ s, ‖j x‖ ≤ 1 := by
  obtain ⟨ι, t, ht⟩ := exists_isTranscendenceBasis' ℤ ℂ
  have := ht.isAlgebraic
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨y, hy, hs⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin ℤ (Set.range t)) s
  obtain ⟨P, rfl⟩ := ht.1.aevalEquiv.surjective y
  obtain ⟨a, ha⟩ : ∃ a, eval a P ≠ 0 := by
    by_contra! h
    exact hy (by rw [MvPolynomial.funext (p := P) (q := 0) (by simpa using h), map_zero])
  refine ⟨(eval a P).natAbs, fun q _ hq => ?_⟩
  obtain ⟨j, hj⟩ := exists_ringEquiv_near (q := q)
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).1 ht) a
  have hunit : 1 ≤ ‖j (aeval t P)‖ := by
    by_contra! h
    have h' := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt h ((norm_sub_rev _ _).trans_lt (norm_aeval_sub_lt j hj P)))
    rw [add_sub_cancel, ← map_intCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap',
      Padic.norm_intCast_lt_one_iff, Int.natCast_dvd] at h'
    exact hq.not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 ha) h')
  refine ⟨j, fun x hx => (le_mul_of_one_le_left (norm_nonneg _) hunit).trans ?_⟩
  have h := norm_le_one_of_isIntegral j.toRingHom (fun r => ?_) (hs x hx)
  · rwa [Algebra.smul_def, ht.1.algebraMap_aevalEquiv, map_mul, norm_mul] at h
  · obtain ⟨Q, rfl⟩ := ht.1.aevalEquiv.surjective r
    rw [ht.1.algebraMap_aevalEquiv]
    exact norm_le_one_of_near (norm_aeval_sub_lt j hj Q)

theorem E₆_I : E₆ UpperHalfPlane.I = 0 := by
  have h := SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) E₆
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) ⟨_, rfl⟩ UpperHalfPlane.I
  have hS : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I :=
    (modular_S_smul _).trans (by ext; simp)
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) UpperHalfPlane.I = Complex.I :=
    ModularGroup.denom_S _
  rw [hS, hd] at h
  norm_num [zpow_ofNat] at h
  linear_combination h / 2

theorem E₄_I_ne_zero : E₄ UpperHalfPlane.I ≠ 0 := fun h =>
  ModularForm.discriminant_ne_zero UpperHalfPlane.I
    (by simp [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, h, E₆_I])

end Place

theorem placeStep : PlaceStep := by
  classical
  intro C
  obtain ⟨D, hD⟩ := Place.exists_ringEquiv_integral
    {E2 UpperHalfPlane.I, E₄ UpperHalfPlane.I, (E₄ UpperHalfPlane.I)⁻¹}
  obtain ⟨q, hlarge, hq, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (C + D + 7) (q := 4) (a := 3) (by norm_num) (by norm_num)
  have := Fact.mk hq
  obtain ⟨j, hj⟩ := hD q (by omega)
  refine ⟨q, this, j, by omega, hmod, by omega, hj _ (by simp), (hj _ (by simp)).antisymm ?_⟩
  have h := hj (E₄ UpperHalfPlane.I)⁻¹ (by simp)
  rwa [map_inv₀, norm_inv, inv_le_one₀ (by simpa using Place.E₄_I_ne_zero)] at h

end MainClauses.AnabelianReciprocity.ProP.Seeds
