import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentCompactSetOpen
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem unipotentCompact_mul_right (h : OmApi k m) (v : Pl k) (g a : G k m) (ha : a ∈ (BoundedEntriesSet₂ 2 : Set (G k m))) (hg : NK v g) :
    NK v (g * a) := by
  obtain ⟨y, hy, hyg⟩ := hg
  refine ⟨y, hy, ?_⟩
  rw [map_mul, ← mul_assoc]
  exact Subgroup.mul_mem _ hyg (h.ko 2 a ha v)

theorem unipotentCompact_mul_right_iff (h : OmApi k m) (v : Pl k) (g a : G k m) (ha : a ∈ (BoundedEntriesSet₂ 2 : Set (G k m))) :
    NK v (g * a) ↔ NK v g := by
  refine ⟨fun hg => ?_, unipotentCompact_mul_right h v g a ha⟩
  have := unipotentCompact_mul_right h v (g * a) a⁻¹ (h.mul 2 2 a ha).1 hg
  rwa [mul_inv_cancel_right] at this

theorem open_of (h : OmApi k m) (P : G k m → Prop)
    (hP : ∀ g a, a ∈ (BoundedEntriesSet₂ 2 : Set (G k m)) → (P (g * a) ↔ P g)) : IsOpen {g | P g} := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hc : Continuous (fun x : G k m => g⁻¹ * x) := continuous_const.mul continuous_id
  have hn : (fun x : G k m => g⁻¹ * x) ⁻¹' (BoundedEntriesSet₂ 2 : Set (G k m)) ∈ 𝓝 g := by
    apply hc.continuousAt.preimage_mem_nhds
    rw [inv_mul_cancel]
    exact h.nhd
  refine Filter.mem_of_superset hn fun x hx => ?_
  have := (hP g (g⁻¹ * x) hx).2 hg
  rwa [mul_inv_cancel_left] at this

theorem main : AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef3 → UnipotentCompactSetClopen := by
  intro _ hom k _ _ m S
  have h := hom k m
  have hP : ∀ g a, a ∈ (BoundedEntriesSet₂ 2 : Set (G k m)) → ((∀ v ∉ S, NK v (g * a)) ↔ ∀ v ∉ S, NK v g) :=
    fun g a ha => forall₂_congr fun v _ => unipotentCompact_mul_right_iff h v g a ha
  refine ⟨?_, open_of h _ hP⟩
  rw [← isOpen_compl_iff, Set.compl_ofPred]
  exact open_of h _ fun g a ha => not_congr (hP g a ha)

end GeneralLinearForms.Proofs₂.UnipotentCompactSetOpen
