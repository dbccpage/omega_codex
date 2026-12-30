import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IntermediateField DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.MultiquadraticCMField

def SqGen (s : Set Qb) : Prop := ∀ x ∈ s, ∃ c : ℚ, x ^ 2 = algebraMap ℚ Qb c

theorem sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a := by
  unfold ArtinGalois.Data.sq
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem bridge {K : Type} [Field K] (P : Algebra ℚ K → Prop) (i1 i2 : Algebra ℚ K) (h : P i1) : P i2 := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  exact h

theorem abel_adjoin' (s : Set Qb) (hs : SqGen s) :
    @IsAbelianGalois ℚ (adjoin ℚ s) _ _ (adjoin ℚ s).algebra' := by
  letI : Algebra ℚ (adjoin ℚ s) := (adjoin ℚ s).algebra'
  have hn : Normal ℚ (adjoin ℚ s) := by
    refine normal_iff_forall_map_le.2 (fun σ => ?_)
    rw [adjoin_map]
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := hs x hx
    have h : (σ x) ^ 2 = x ^ 2 := by rw [← map_pow, hc, AlgHom.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
    · rw [h1]; exact subset_adjoin ℚ s hx
    · rw [h1]; exact neg_mem (subset_adjoin ℚ s hx)
  haveI : IsGalois ℚ (adjoin ℚ s) := isGalois_iff.2 ⟨inferInstance, hn⟩
  have pm : ∀ (σ : adjoin ℚ s ≃ₐ[ℚ] adjoin ℚ s) (x : Qb) (hx : x ∈ s),
      σ ⟨x, subset_adjoin ℚ s hx⟩ = ⟨x, subset_adjoin ℚ s hx⟩ ∨
        σ ⟨x, subset_adjoin ℚ s hx⟩ = -⟨x, subset_adjoin ℚ s hx⟩ := by
    intro σ x hx
    obtain ⟨c, hc⟩ := hs x hx
    have hy : (⟨x, subset_adjoin ℚ s hx⟩ : adjoin ℚ s) ^ 2 = algebraMap ℚ (adjoin ℚ s) c :=
      Subtype.ext hc
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [← map_pow, hy, AlgEquiv.commutes]
  have comm : ∀ a b : adjoin ℚ s ≃ₐ[ℚ] adjoin ℚ s, a * b = b * a := by
    intro a b
    apply AlgEquiv.coe_toAlgHom_injective
    apply adjoin_algHom_ext
    intro x hx
    show a (b _) = b (a _)
    rcases pm a x hx with ha | ha <;> rcases pm b x hx with hb | hb <;>
      simp only [ha, hb, map_neg, neg_neg]
  haveI : IsMulCommutative (adjoin ℚ s ≃ₐ[ℚ] adjoin ℚ s) := ⟨⟨comm⟩⟩
  exact {}

theorem abel_adjoin (s : Set Qb) (hs : SqGen s) : IsAbelianGalois ℚ (adjoin ℚ s) :=
  bridge (fun i => @IsAbelianGalois ℚ (adjoin ℚ s) _ _ i) _ _ (abel_adjoin' s hs)

def multiquadraticGenerators {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) : Set Qb :=
  {ArtinGalois.Data.sq (-(d2.q1 : ℚ))} ∪ {ArtinGalois.Data.sq (-(d2.q2 : ℚ))} ∪ {ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2)}

theorem sqGen_multiquadraticGenerators {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) : SqGen (multiquadraticGenerators d2) := by
  intro x hx
  simp only [multiquadraticGenerators, Set.mem_union, Set.mem_singleton_iff] at hx
  rcases hx with (rfl | rfl) | rfl <;> exact ⟨_, sq_spec _⟩

theorem sqGen_multiquadraticGenerators_union {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) :
    SqGen (multiquadraticGenerators d2 ∪ {ArtinGalois.Data.sq (d2.l1 : ℚ)}) := by
  intro x hx
  rcases hx with hx | hx
  · exact sqGen_multiquadraticGenerators d2 x hx
  · rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨_, sq_spec _⟩

theorem k_eq {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) : d2.k = adjoin ℚ (multiquadraticGenerators d2) := by
  simp only [ArtinGalois.Data.I2.k, ArtinGalois.Data.I2.E, ArtinGalois.Data.sqrtF, multiquadraticGenerators, adjoin_union]

theorem k'_eq {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) :
    d2.k' = adjoin ℚ (multiquadraticGenerators d2 ∪ {ArtinGalois.Data.sq (d2.l1 : ℚ)}) := by
  rw [ArtinGalois.Data.I2.k', k_eq, adjoin_union]; rfl

theorem abel_k {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) : IsAbelianGalois ℚ d2.k := by
  rw [k_eq]; exact abel_adjoin _ (sqGen_multiquadraticGenerators d2)

theorem abel_k' {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) : IsAbelianGalois ℚ d2.k' := by
  rw [k'_eq]; exact abel_adjoin _ (sqGen_multiquadraticGenerators_union d2)

theorem isTotallyComplex_k {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1) : IsTotallyComplex d2.k := by
  have h1 : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ ArtinGalois.Data.sqrtF (-(d2.q1 : ℚ)) := mem_adjoin_simple_self ℚ _
  have hle : ArtinGalois.Data.sqrtF (-(d2.q1 : ℚ)) ≤ d2.k := by
    unfold ArtinGalois.Data.I2.k ArtinGalois.Data.I2.E; exact le_sup_left.trans le_sup_left
  set y : d2.k := ⟨_, hle h1⟩ with hydef
  have hy : y ^ 2 = ((-(d2.q1 : ℚ) : ℚ) : d2.k) := Subtype.ext (by simpa using sq_spec (-(d2.q1 : ℚ)))
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  rintro ⟨φ, hφ, -⟩
  rw [ComplexEmbedding.isReal_iff] at hφ
  have hc := RingHom.congr_fun hφ y
  rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_re] at hc
  have hsq : (φ y) ^ 2 = -(d2.q1 : ℂ) := by rw [← map_pow, hy]; simp
  rw [← hc] at hsq
  have hq : (2 : ℝ) ≤ d2.q1 := by exact_mod_cast d2.prime.1.two_le
  have hr : (((φ y).re ^ 2 : ℝ) : ℂ) = ((-(d2.q1 : ℝ) : ℝ) : ℂ) := by push_cast; exact hsq
  have hr' := Complex.ofReal_inj.1 hr
  nlinarith [sq_nonneg (φ y).re]

theorem isCMField_and_isGalois_abelian (d1 : ArtinGalois.Data.I1) (d2 : ArtinGalois.Data.I2 d1) : IsCMField d2.k ∧ IsGalois ℚ d2.k' ∧
    ∀ a b : d2.k' ≃ₐ[ℚ] d2.k', a * b = b * a := by
  haveI hA : IsAbelianGalois ℚ d2.k' := abel_k' d2
  haveI : IsAbelianGalois ℚ d2.k := abel_k d2
  haveI := isTotallyComplex_k d2
  refine ⟨IsCMField.of_isAbelianGalois _, inferInstance, fun a b => ?_⟩
  exact (IsMulCommutative.is_comm (M := d2.k' ≃ₐ[ℚ] d2.k')).comm a b

end ArtinGaloisProofs.MultiquadraticCMField
