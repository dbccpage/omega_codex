import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FundamentalDomain.ModifiedDomain
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z ArtinGaloisProofs.z6quo
open scoped ComplexOrder Classical

namespace ArtinGaloisProofs.PosDefFormDomain
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem part1 (hS0 : ∃ D, X.IsStrictFundamentalDomain D) {dual : Bool} {n : ℕ} (η : X.ValuedDifferentialForm n) (hη : X.Closed dual η) :
    ∃ (D : Set X.Z) (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)), X.IsStrictFundamentalDomain D ∧ IsCompact C ∧ C ⊆ X.cone ∧
      ∀ z ∈ X.slab D, η z.1 z.2.out ≠ 0 → z.1 ∈ C ∧ z.2 ∈ A := by
  obtain ⟨D₀, hD₀⟩ := hS0
  obtain ⟨C, A, hC, hC0, hη'⟩ := hη.cpt
  obtain ⟨e, he⟩ := exists_surjective_nat (GL (Fin N) K)
  choose C' hC' hC'0 hcov using fun a₀ : FiniteAdelicGeneralLinear₂ K N => slab_translate_mem_compact X hC hC0 a₀
  set A' := A.image (fun a : FiniteAdelicGeneralLinear₂ K N => (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) with hA'
  let E : Set X.Z := {z | z.1 ∈ PositiveMultiples X C ∧ z.2 ∈ A'}
  have hE : MeasurableSet E := (measurable_fst (sc_meas X hC)).inter (measurable_snd (MeasurableSet.of_discrete (s := (↑A' : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))))
  have hEc : ∀ z ∈ E, z.1 ∈ X.cone := fun z hz => sc_cone X hC0 hz.1
  have hfd := isFundamentalDomain_modifiedDomain X hD₀ hE hEc he
  refine ⟨ModifiedFundamentalDomain X D₀ E e, ⋃ a ∈ A, C' a, A', hfd, A.isCompact_biUnion fun a _ => hC' a,
    Set.iUnion₂_subset fun a _ => hC'0 a, fun z hz hne => ?_⟩
  obtain ⟨hzD, h1, h2⟩ := hz
  have hzc : z.1 ∈ X.cone := hfd.2.1 z hzD
  obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, hx, ha⟩ := hη' z.1 hzc z.2.out hne
  have hsat : ∃ h, T X h z ∈ E := by
    refine ⟨g⁻¹, ⟨r, hr, x₀, hx₀, ?_⟩, Finset.mem_image.2 ⟨a₀, ha₀, ?_⟩⟩
    · show X.act g⁻¹ z.1 = r • x₀
      rw [hx, ← coneActionLinear_apply, map_smul, coneActionLinear_apply, ← act_mul, inv_mul_cancel, act_one]
    · show (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g⁻¹ • z.2
      conv_rhs => rw [← QuotientGroup.out_eq' z.2, ha]
      show (a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = ((iK K N g⁻¹ * (iK K N g * a₀ * u) : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
      rw [map_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, QuotientGroup.mk_mul_of_mem a₀ hu]
  obtain ⟨⟨r', hr', x₁, hx₁, hz1⟩, hz2⟩ := mem_of_mem_modifiedDomain X hzD hsat
  obtain ⟨a₁, ha₁, hz2'⟩ := Finset.mem_image.1 hz2
  refine ⟨Set.mem_biUnion ha₁ ?_, hz2⟩
  have hzeq : z = (r' • x₁, (a₁ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) := Prod.ext hz1 hz2'.symm
  rw [hzeq] at h1 h2
  rw [hz1]
  exact hcov a₁ r' hr' x₁ hx₁ h1 h2

end ArtinGaloisProofs.PosDefFormDomain
