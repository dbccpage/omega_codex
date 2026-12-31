import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedDegreeExtensions.Krasner
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge LarsenPink Polynomial IntermediateField
open scoped IntermediateField Classical

noncomputable section
namespace ArtinGaloisProofs.BoundedDegreeKrasner
variable {p : ℕ} [Fact p.Prime]

lemma root_iff (g : ℚ[X]) (σ : G) (x : Qb) : x ∈ g.rootSet Qb ↔ σ x ∈ g.rootSet Qb := by
  rw [mem_rootSet, mem_rootSet]
  have : aeval (σ x) g = σ (aeval x g) := aeval_algHom_apply σ.toAlgHom x g
  rw [this, map_eq_zero_iff σ σ.injective]

def perm (g : ℚ[X]) (σ : G) : Equiv.Perm (g.rootSet Qb) :=
  Equiv.Perm.subtypePerm σ.toEquiv fun x => (root_iff g σ x).symm

lemma perm_apply (g : ℚ[X]) (σ : G) (x : g.rootSet Qb) : (perm g σ x : Qb) = σ x := rfl

lemma perm_mul (g : ℚ[X]) (a b : G) : perm g (a * b) = perm g a * perm g b := by
  ext x; rfl

lemma fix_adjoin (σ : G) (θ : Qb) (h : σ θ = θ) : ∀ x ∈ ℚ⟮θ⟯, σ x = x := by
  intro x hx
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff ℚ x).1 hx
  have e1 : σ (aeval θ r) = aeval (σ θ) r := (aeval_algHom_apply σ.toAlgHom θ r).symm
  have e2 : σ (aeval θ s) = aeval (σ θ) s := (aeval_algHom_apply σ.toAlgHom θ s).symm
  rw [map_div₀, e1, e2, h]

theorem main (d : ℕ) : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧
    ∀ α : Qp p, (minpoly ℚ_[p] α).natDegree ≤ d → α ∈ E := by
  obtain ⟨j, P, hP, hj⟩ := exists_embedding_inducing_maximal_ideal (p := p)
  have : NumberField (⊥ : Fld) := ⟨⟩
  obtain ⟨N, hN, H⟩ := Classicality.locFin_holds ⊥ P d.factorial hP
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ N
  have hNθ : N = ℚ⟮(a : Qb)⟯ := by
    rw [← IntermediateField.lift_adjoin_simple]
    conv_lhs => rw [← IntermediateField.lift_top (K := N)]
    congr 1
    exact ha.symm
  have hint : IsIntegral ℚ_[p] (j a) := Algebra.IsIntegral.isIntegral _
  refine ⟨ℚ_[p]⟮j a⟯, IntermediateField.adjoin.finiteDimensional hint, fun α hα => ?_⟩
  obtain ⟨y, hy, hxy⟩ := krasnerQ j α
  refine IntermediateField.adjoin_simple_le_iff.2 ?_ hxy
  rw [← InfiniteGalois.fixedField_fixingSubgroup (ℚ_[p]⟮j a⟯)]
  rintro ⟨γ, hγ⟩
  change γ (j y) = j y
  have hγa : γ (j a) = j a := (_root_.mem_fixingSubgroup_iff _).1 hγ (j a) (mem_adjoin_simple_self _ _)
  have hra : res j γ a = a := j.injective (by rw [res_spec, hγa])
  have hN' : res j γ ∈ Gal N := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff, hNθ]
    exact fun x hx => fix_adjoin _ _ hra x hx
  have hloc : res j γ ∈ AutomorphyLiftingStatement.loc ⊥ P :=
    Subgroup.mem_inf.2 ⟨res_dec hj γ, by simp [CharactersWithLocalConditions.Gal]⟩
  set g := minpoly ℚ y
  have hy0 : y ∈ g.rootSet Qb :=
    mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), minpoly.aeval ℚ y⟩
  have hcard : Nat.card (Equiv.Perm (g.rootSet Qb)) ≤ d.factorial := by
    rw [Nat.card_perm, Nat.card_coe_set_eq]
    exact Nat.factorial_le ((ncard_rootSet_le g Qb).trans (hy.trans hα))
  have hsm : LocalLiftingRing.Sm (AutomorphyLiftingStatement.loc ⊥ P) (perm g) := by
    refine ⟨IntermediateField.adjoin ℚ (g.rootSet Qb), ?_, fun σ _ hσ => ?_⟩
    · have : Finite (g.rootSet Qb) := (rootSet_finite g Qb).to_subtype
      exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    · ext x
      exact (_root_.mem_fixingSubgroup_iff _).1 hσ x (IntermediateField.subset_adjoin _ _ x.2)
  have := H (Equiv.Perm (g.rootSet Qb)) (perm g) hcard (fun a _ b _ => perm_mul g a b) hsm (res j γ)
    (Subgroup.mem_inf.2 ⟨hloc, hN'⟩)
  have hry : res j γ y = y := by
    have := congrArg (fun e : Equiv.Perm (g.rootSet Qb) => ((e ⟨y, hy0⟩ : g.rootSet Qb) : Qb)) this
    simpa [perm_apply] using this
  rw [← res_spec, hry]

end ArtinGaloisProofs.BoundedDegreeKrasner
