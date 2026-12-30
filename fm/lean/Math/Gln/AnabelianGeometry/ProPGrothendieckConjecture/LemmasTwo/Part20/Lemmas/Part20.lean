import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open ProPGrothendieck.IR Filter Topology
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
def k3c (ψ : V →* ℂ_[p]) (z : V → ℂ_[p]) (hz : z ∈ ContinuousTwistedCocycles ψ) : IR.TwistedFirstCohomology ψ := Submodule.Quotient.mk ⟨z, hz⟩
theorem cohomologyClass_smul_add_smul (ψ : V →* ℂ_[p]) (a b : ℂ_[p]) {z z' : V → ℂ_[p]} (hz : z ∈ ContinuousTwistedCocycles ψ) (hz' : z' ∈ ContinuousTwistedCocycles ψ) (h) : k3c ψ (a • z + b • z') h = a • k3c ψ z hz + b • k3c ψ z' hz' := rfl
theorem cohomologyClass_eq_zero_iff₂ {ψ : V →* ℂ_[p]} {z : V → ℂ_[p]} (hz : z ∈ ContinuousTwistedCocycles ψ) : k3c ψ z hz = 0 ↔ z ∈ TwistedCoboundaries ψ := Submodule.Quotient.mk_eq_zero _
theorem exists_eq_cohomologyClass {ψ : V →* ℂ_[p]} (ξ : IR.TwistedFirstCohomology ψ) : ∃ z hz, ξ = k3c ψ z hz := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  exact ⟨z.1, z.2, rfl⟩
section
variable {ψ ψ' : V →* ℂ_[p]} {c : V → V}
theorem comp_hom_mem_cocycles₂ (cc : Continuous c) (m : ∀ a b, c (a * b) = c a * c b) (e : ∀ y, ψ' y = ψ (c y)) {z : V → ℂ_[p]} (hz : z ∈ ContinuousTwistedCocycles ψ) : z ∘ c ∈ ContinuousTwistedCocycles ψ' :=
  mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 hz).1.comp cc, fun a b => by simp only [Function.comp_apply, m, (mem_Zc_iff_continuous_cocycle.1 hz).2, e]⟩
theorem exists_linearMap_cohomologyClass_comp (cc : Continuous c) (m : ∀ a b, c (a * b) = c a * c b) (e : ∀ y, ψ' y = ψ (c y)) :
    ∃ T : IR.TwistedFirstCohomology ψ →ₗ[ℂ_[p]] IR.TwistedFirstCohomology ψ', ∀ z hz hz', T (k3c ψ z hz) = k3c ψ' (z ∘ c) hz' := by
  let L : ContinuousTwistedCocycles ψ →ₗ[ℂ_[p]] ContinuousTwistedCocycles ψ' := { toFun := fun z => ⟨z.1 ∘ c, comp_hom_mem_cocycles₂ cc m e z.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨Submodule.mapQ _ _ L fun z hz => ?_, fun z hz hz' => rfl⟩
  obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.1 (show z.1 ∈ TwistedCoboundaries ψ from hz)
  exact Submodule.mem_span_singleton.2 ⟨κ, by
    show _ = z.1 ∘ c
    rw [← hκ]
    exact funext fun y => by simp [e]⟩
end
theorem exists_inverse_linearMaps_cohomologyClass_comp {ψ ψ' : V →* ℂ_[p]} {c c' : V → V} (cc : Continuous c) (cc' : Continuous c') (m : ∀ a b, c (a * b) = c a * c b) (m' : ∀ a b, c' (a * b) = c' a * c' b)
    (c1 : ∀ y, c (c' y) = y) (c2 : ∀ y, c' (c y) = y) (e : ∀ y, ψ' y = ψ (c y)) : ∃ (T : IR.TwistedFirstCohomology ψ →ₗ[ℂ_[p]] IR.TwistedFirstCohomology ψ') (T' : IR.TwistedFirstCohomology ψ' →ₗ[ℂ_[p]] IR.TwistedFirstCohomology ψ), (∀ ξ, T' (T ξ) = ξ) ∧ (∀ ξ, T (T' ξ) = ξ) ∧
      (∀ z hz hz', T (k3c ψ z hz) = k3c ψ' (z ∘ c) hz') ∧ ∀ z hz hz', T' (k3c ψ' z hz) = k3c ψ (z ∘ c') hz' := by
  have e' : ∀ y, ψ y = ψ' (c' y) := fun y => by rw [e, c1]
  obtain ⟨T, hT⟩ := exists_linearMap_cohomologyClass_comp cc m e
  obtain ⟨T', hT'⟩ := exists_linearMap_cohomologyClass_comp cc' m' e'
  refine ⟨T, T', fun ξ => ?_, fun ξ => ?_, hT, hT'⟩
  · obtain ⟨z, hz, rfl⟩ := exists_eq_cohomologyClass ξ
    rw [hT z hz (comp_hom_mem_cocycles₂ cc m e hz), hT' _ _ (comp_hom_mem_cocycles₂ cc' m' e' (comp_hom_mem_cocycles₂ cc m e hz))]
    congr 1
    exact funext fun y => by simp [c1]
  · obtain ⟨z, hz, rfl⟩ := exists_eq_cohomologyClass ξ
    rw [hT' z hz (comp_hom_mem_cocycles₂ cc' m' e' hz), hT _ _ (comp_hom_mem_cocycles₂ cc m e (comp_hom_mem_cocycles₂ cc' m' e' hz))]
    congr 1
    exact funext fun y => by simp [c2]
section
variable {ψ ψ' : V →* ℂ_[p]} {c c' : V → V} {T : IR.TwistedFirstCohomology ψ →ₗ[ℂ_[p]] IR.TwistedFirstCohomology ψ'} {T' : IR.TwistedFirstCohomology ψ' →ₗ[ℂ_[p]] IR.TwistedFirstCohomology ψ} (t1 : ∀ ξ, T' (T ξ) = ξ) (t2 : ∀ ξ, T (T' ξ) = ξ)
  (hT : ∀ z hz hz', T (k3c ψ z hz) = k3c ψ' (z ∘ c) hz') (hT' : ∀ z hz hz', T' (k3c ψ' z hz) = k3c ψ (z ∘ c') hz')
include hT hT' in
theorem induced_operator_conj_transport (zc : ∀ z ∈ ContinuousTwistedCocycles ψ, z ∘ c ∈ ContinuousTwistedCocycles ψ') (zc' : ∀ z ∈ ContinuousTwistedCocycles ψ', z ∘ c' ∈ ContinuousTwistedCocycles ψ) {k : V → V} {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ)} (h : IsActionOnCohomology ψ k A) : IsActionOnCohomology ψ' (c' ∘ k ∘ c) (T ∘ₗ A ∘ₗ T') := fun z => by
  obtain ⟨z0, e0, eA⟩ := h ⟨z.1 ∘ c', zc' _ z.2⟩
  refine ⟨⟨z0.1 ∘ c, zc _ z0.2⟩, congrArg (· ∘ c) e0, ?_⟩
  show T (A (T' (k3c ψ' z.1 z.2))) = k3c ψ' (z0.1 ∘ c) _
  rw [hT' _ _ (zc' _ z.2)]
  exact (congrArg T eA).trans (hT z0.1 z0.2 _)
include t1 t2 in
theorem commute_comp_of_commute_comp {P : Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ')} {A : Module.End ℂ_[p] (IR.TwistedFirstCohomology ψ)} (h : Commute P (T ∘ₗ A ∘ₗ T')) : Commute (T' ∘ₗ P ∘ₗ T) A := LinearMap.ext fun ξ => by
  have := congrArg T' (DFunLike.congr_fun h.eq (T ξ))
  simp only [Module.End.mul_apply, LinearMap.comp_apply, t1] at this ⊢
  exact this
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
