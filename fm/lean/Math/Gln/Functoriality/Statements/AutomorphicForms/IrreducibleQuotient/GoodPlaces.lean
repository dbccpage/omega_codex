import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.LocalRelations
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Places
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.TypeSpaceFiniteDim
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicRepComparison (Fin')
section gen
variable {G H : Type} [Group G] [Group H]
theorem mem_localTypeFunctions_of_invariant (Kg : Subgroup G) (J : G →* H) (c : G → G → ℂ) (hc : ∀ k, c k 1 = 1) {f : H → ℂ}
    (hf : ∀ k ∈ Kg, rt (J k) f = f) : f ∈ LocalTypeFunctions (aRel Kg J {1} c) (Kg.map J) := by
  rintro x ⟨k, hk, rfl⟩ _ ⟨k1, hk1, rfl⟩
  rw [groupAlgebraAction_eq_linearCombination, map_sub, Finset.sum_singleton, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    hc, one_smul, one_smul, hf k1 hk1, hf k hk, map_one]
  funext g; simp
theorem invariant_of_mem_localTypeFunctions (Kg : Subgroup G) (J : G →* H) (c : G → G → ℂ) (hc : ∀ k, c k 1 = 1) {f : H → ℂ}
    (hf : f ∈ LocalTypeFunctions (aRel Kg J {1} c) (Kg.map J)) : ∀ k ∈ Kg, rt (J k) f = f := fun k hk => by
  have := hf _ ⟨k, hk, rfl⟩ 1 (Subgroup.one_mem _)
  rw [groupAlgebraAction_eq_linearCombination, map_sub, Finset.sum_singleton, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    hc, one_smul, one_smul, map_one, sub_eq_zero] at this
  have e1 : rt (1 : H) f = f := by funext g; simp [SymplecticTransfer.rt]
  simp only [e1] at this
  exact this
theorem relation_of_mem_localTypeFunctions (Kg : Subgroup G) (J : G →* H) (R : H →* G) (hRJ : ∀ g, R (J g) = g) (Fl : Finset G)
    (c : G → G → ℂ) {f : H → ℂ} (hf : f ∈ LocalTypeFunctions (aRel Kg J Fl c) (Kg.map J)) :
    ∀ g, ∀ k ∈ Kg.map J, f (g * k) = ∑ p ∈ Fl.image J, c (R k) (R p) * f (g * p) := by
  rintro g _ ⟨k, hk, rfl⟩
  have h1 := congrFun (hf _ ⟨k, hk, rfl⟩ 1 (Subgroup.one_mem _)) g
  have e1 : rt (1 : H) f = f := by funext g; simp [SymplecticTransfer.rt]
  rw [e1, groupAlgebraAction_eq_linearCombination, map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h1
  simp only [Finsupp.linearCombination_single, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, sub_eq_zero] at h1
  rw [Finset.sum_image fun a _ b _ e => by simpa [hRJ] using congrArg R e, hRJ]
  simp only [hRJ]
  exact h1
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ev_inv {f : GK K n → ℂ} (hf : Fin' f) : ∀ᶠ v in cofinite, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) f = f := by
  obtain ⟨U, hU, hfix⟩ := hf.lev
  filter_upwards [LocalHarmonicAnalysis.NumberFieldFlath.ev_J hU] with v hv k hk
  funext g
  exact hfix _ (hv k hk) g
end InducedModule.TypeSpaceFiniteDim
