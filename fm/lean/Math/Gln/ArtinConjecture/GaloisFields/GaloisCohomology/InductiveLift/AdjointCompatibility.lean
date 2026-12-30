import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.FiniteModule
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.Agreement
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section act
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

abbrev A0 : Type := S.B.R ⧸ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)}

def AnnihilatingIdeal : Ideal S.B.R := 𝔟 ⊔ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)}

theorem kill (c : S.B.R) (hc : c ∈ AnnihilatingIdeal S 𝔟) (x : GradedQuotientModule S 𝔟) : c • x = 0 := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  show c * a ∈ FiltrationIdeal₂ S 𝔟 S.m
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hb2
  rw [add_mul]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hb1)) (Ideal.mem_sup_right ?_)
  exact mem_powMulIdeal_iff.2 ⟨t * a, Ideal.mul_mem_left _ _ ha, by unfold NewtonLiftingData.m; ring⟩

theorem torsA0 : Module.IsTorsionBySet S.B.R (GradedQuotientModule S 𝔟)
    (Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)} : Set S.B.R) :=
  fun x a => kill S 𝔟 a (Ideal.mem_sup_right a.2) x

instance modA0 : Module (A0 S) (GradedQuotientModule S 𝔟) := (torsA0 S 𝔟).module

theorem quotient_mk_smul_gradedQuotientModule (b : S.B.R) (x : GradedQuotientModule S 𝔟) : (Ideal.Quotient.mk _ b : A0 S) • x = b • x :=
  Module.IsTorsionBySet.mk_smul (torsA0 S 𝔟) b x

theorem finite_gradedQuotientModule (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟)) : Finite (GradedQuotientModule S 𝔟) := finM S 𝔟 hfin

theorem finite_transitionKernel (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟)) (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟))
    (k : ℕ) : Finite (TransitionKernel S 𝔟 k (k + S.m)) :=
  have := finM S 𝔟 hfin
  Finite.of_equiv _ (gradedModuleAddEquiv S 𝔟 hfree k).toEquiv

theorem le1 (k : ℕ) : FiltrationIdeal₂ S 𝔟 (k + S.m) ≤ AnnihilatingIdeal S 𝔟 := by
  refine sup_le_sup_left ?_ _
  refine (pa_antitone S.𝔞 (by unfold NewtonLiftingData.m; omega : 2 * S.ν + 1 ≤ k + S.m)).trans ?_
  exact Ideal.mul_le_left

theorem le0 : Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)} ≤ AnnihilatingIdeal S 𝔟 := le_sup_right

theorem act (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {k : ℕ} (a : S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m))
    (a0 : A0 S) (h : Ideal.Quotient.factor (le1 S 𝔟 k) a = Ideal.Quotient.factor (le0 S 𝔟) a0)
    (x : GradedQuotientModule S 𝔟) : a • gradedModuleAddEquiv S 𝔟 hfree k x = gradedModuleAddEquiv S 𝔟 hfree k (a0 • x) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective a0
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at h
  apply Subtype.ext
  rw [Submodule.coe_smul, smul_eq_mul, gradedModuleAddEquiv_coe, gradedModuleAddEquiv_coe, ← gradedEmbedding_smul, quotient_mk_smul_gradedQuotientModule]
  congr 1
  rw [← sub_eq_zero, ← sub_smul]; exact kill S 𝔟 _ h x

theorem adjointAction_map_gradedModuleAddEquiv (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {k : ℕ} (δ : Qb)
    (σ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m))) (r : Rep p (A0 S)) (g : G)
    (h : push (Ideal.Quotient.factor (le1 S 𝔟 k)) σ g = push (Ideal.Quotient.factor (le0 S 𝔟)) r g)
    (X : Matrix (Fin p) (Fin p) (GradedQuotientModule S 𝔟)) :
    adM δ σ g (X.map (gradedModuleAddEquiv S 𝔟 hfree k) : Matrix (Fin p) (Fin p) (TransitionKernel S 𝔟 k (k + S.m))) =
      ((adM δ r g X).map (gradedModuleAddEquiv S 𝔟 hfree k) : Matrix (Fin p) (Fin p) (TransitionKernel S 𝔟 k (k + S.m))) := by
  ext i j
  simp only [adM, Matrix.map_apply, map_sum]
  refine congrArg Subtype.val (Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun l _ => ?_)
  have e1 : (if g δ = δ then gradedModuleAddEquiv S 𝔟 hfree k (X k1 l) else -gradedModuleAddEquiv S 𝔟 hfree k (X l k1)) =
      gradedModuleAddEquiv S 𝔟 hfree k (if g δ = δ then X k1 l else -X l k1) := by split_ifs <;> simp
  rw [e1]
  apply act
  have h1 := congrArg (fun Y : GL (Fin p) (S.B.R ⧸ AnnihilatingIdeal S 𝔟) => Y.val i k1) h
  have h2 := congrArg (fun Y : GL (Fin p) (S.B.R ⧸ AnnihilatingIdeal S 𝔟) => (Y⁻¹).val l j) h
  simp only [push, generalLinearGroup_map_val, generalLinearGroup_map_inv_val, Matrix.map_apply] at h1 h2
  rw [map_mul, map_mul, h1, h2]

end act
end ArtinGaloisProofs.LiftingIterationStep
