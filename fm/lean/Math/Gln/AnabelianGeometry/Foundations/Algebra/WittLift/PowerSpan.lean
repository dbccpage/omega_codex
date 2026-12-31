import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiltrationStepsFreeFinite

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (g : S[X])

def RootPowerSpan (N : Submodule R S) : Submodule R (AdjoinRoot g) :=
  Submodule.span R (Set.image2 (fun c (l : ℕ) => AdjoinRoot.of g c * AdjoinRoot.root g ^ l)
    (N : Set S) (Set.Iio g.natDegree))

theorem gm_mono {N N' : Submodule R S} (h : N ≤ N') : RootPowerSpan g N ≤ RootPowerSpan g N' :=
  Submodule.span_mono (Set.image2_subset (fun _ hx => h hx) subset_rfl)

variable {g} (hg : g.Monic)
include hg

def eb : AdjoinRoot g ≃ₗ[R] (Fin (AdjoinRoot.powerBasis' hg).dim → S) :=
  ((AdjoinRoot.powerBasis' hg).basis.equivFun).restrictScalars R

theorem adjoinRootCoordinate_apply (x : AdjoinRoot g) (i) :
    eb (R := R) hg x i = (AdjoinRoot.powerBasis' hg).basis.repr x i := rfl

theorem smul_basis (c : S) (i : Fin (AdjoinRoot.powerBasis' hg).dim) :
    AdjoinRoot.of g c * AdjoinRoot.root g ^ (i : ℕ) = c • (AdjoinRoot.powerBasis' hg).basis i := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen]

theorem gm_eq (N : Submodule R S) :
    RootPowerSpan g N = Submodule.comap (eb (R := R) hg).toLinearMap (Submodule.pi Set.univ (fun _ => N)) := by
  apply le_antisymm
  · rw [RootPowerSpan, Submodule.span_le]
    rintro _ ⟨c, hc, l, hl, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
      LinearEquiv.coe_coe]
    intro i
    rw [show l = ((⟨l, hl⟩ : Fin (AdjoinRoot.powerBasis' hg).dim) : ℕ) from rfl, smul_basis hg,
      adjoinRootCoordinate_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_apply]
    split_ifs
    · simpa using hc
    · exact N.zero_mem
  · intro x hx
    simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
      LinearEquiv.coe_coe, adjoinRootCoordinate_apply] at hx
    rw [← (AdjoinRoot.powerBasis' hg).basis.sum_repr x]
    refine Submodule.sum_mem _ (fun i _ => Submodule.subset_span ?_)
    exact ⟨_, hx i, i, i.isLt, smul_basis hg _ i⟩

theorem gm_isCompl {N C : Submodule R S} (h : IsCompl N C) : IsCompl (RootPowerSpan g N) (RootPowerSpan g C) := by
  rw [gm_eq hg, gm_eq hg]
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
      LinearEquiv.coe_coe] at h1 h2
    apply (eb (R := R) hg).injective
    rw [map_zero]
    funext i
    exact (Submodule.disjoint_def.1 h.disjoint) _ (h1 i) (h2 i)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : ∀ i, ∃ a ∈ N, ∃ c ∈ C, a + c = eb (R := R) hg x i := fun i =>
      Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top)
    choose a ha c hc hac using hx
    rw [Submodule.mem_sup]
    refine ⟨(eb (R := R) hg).symm a, ?_, (eb (R := R) hg).symm c, ?_, ?_⟩
    · simpa using ha
    · simpa using hc
    · apply (eb (R := R) hg).injective
      rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      funext i
      exact hac i

def psi (N : Submodule R S) : (Fin (AdjoinRoot.powerBasis' hg).dim → N) →ₗ[R] AdjoinRoot g :=
  (eb hg).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => N.subtype ∘ₗ LinearMap.proj i)

theorem psi_inj (N : Submodule R S) : Function.Injective (psi hg N) := by
  intro v w hvw
  have := (eb hg).symm.injective hvw
  funext i
  apply Subtype.ext
  simpa using congrFun this i

theorem psi_range (N : Submodule R S) : LinearMap.range (psi hg N) = RootPowerSpan g N := by
  rw [gm_eq hg]
  ext x
  simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ,
    true_implies, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, rfl⟩ i
    simp [psi]
  · intro hx
    refine ⟨fun i => ⟨eb hg x i, hx i⟩, ?_⟩
    apply (eb (R := R) hg).injective
    simp only [psi, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply]
    rfl

theorem gm_free (N : Submodule R S) [Module.Free R N] : Module.Free R (RootPowerSpan g N) :=
  Module.Free.of_equiv ((LinearEquiv.ofInjective _ (psi_inj hg N)).trans
    (LinearEquiv.ofEq _ _ (psi_range hg N)))

theorem gm_finite (N : Submodule R S) [Module.Finite R N] : Module.Finite R (RootPowerSpan g N) :=
  Module.Finite.equiv ((LinearEquiv.ofInjective _ (psi_inj hg N)).trans
    (LinearEquiv.ofEq _ _ (psi_range hg N)))

end FiltrationStepsFreeFinite
end G
end PadicSections
