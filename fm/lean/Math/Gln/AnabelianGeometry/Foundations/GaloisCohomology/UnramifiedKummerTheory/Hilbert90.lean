import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open IntermediateField Topology

theorem hilbert90_finite {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (F : (L ≃ₐ[K] L) → Lˣ) (hF : ∀ σ τ, (F (σ * τ) : L) = (F σ : L) * σ (F τ : L)) :
    ∃ β : Lˣ, ∀ σ : L ≃ₐ[K] L, σ (β : L) / (β : L) = F σ := by
  have hc : groupCohomology.IsMulCocycle₁ F := by
    intro σ τ
    apply Units.ext
    rw [Units.val_mul, AlgEquiv.smul_units_def, Units.coe_map, hF, mul_comm]
    rfl
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units F hc
  refine ⟨β, fun σ => ?_⟩
  have := congrArg Units.val (hβ σ)
  rw [Units.val_div_eq_div_val, AlgEquiv.smul_units_def, Units.coe_map] at this
  exact this

theorem hilbert90_absolute_of_isOpen {K : Type} [Field K] {N : ℕ} (hN : 0 < N) (c : HE.GK K → HE.Cl K)
    (hcN : ∀ g, c g ^ N = 1) (hcoc : ∀ g h, c (g * h) = c g * g (c h))
    (U : Subgroup (HE.GK K)) (hU : IsOpen (U : Set (HE.GK K))) (hcU : ∀ g ∈ U, c g = 1) :
    ∃ β : HE.Cl K, β ≠ 0 ∧ ∀ g, c g = g β / β := by
  classical
  have hUn : (U : Set (HE.GK K)) ∈ 𝓝 1 := hU.mem_nhds U.one_mem
  obtain ⟨E, hEfin, -, hEU⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (HE.Cl K) _).mp hUn
  let R : IntermediateField K (HE.Cl K) :=
    adjoin K (Polynomial.nthRootsFinset N (1 : HE.Cl K) : Set (HE.Cl K))
  have : FiniteDimensional K R :=
    finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have : FiniteDimensional K E := hEfin
  let L : IntermediateField K (HE.Cl K) := normalClosure K (↥(E ⊔ R)) (HE.Cl K)
  have : FiniteDimensional K L := normalClosure.is_finiteDimensional K (↥(E ⊔ R)) (HE.Cl K)
  have : Normal K L := normalClosure.normal K (↥(E ⊔ R)) (HE.Cl K)
  have hsupL : E ⊔ R ≤ L := le_normalClosure (E ⊔ R)
  have hEL : E ≤ L := le_sup_left.trans hsupL
  have hRL : R ≤ L := le_sup_right.trans hsupL
  have hmemL : ∀ g, c g ∈ L := fun g =>
    hRL (subset_adjoin K _ ((Polynomial.mem_nthRootsFinset hN 1).mpr (hcN g)))
  have hne : ∀ g, c g ≠ 0 := fun g h0 => by
    have := hcN g
    rw [h0, zero_pow hN.ne'] at this
    exact zero_ne_one this
  have hdep : ∀ g h : HE.GK K, (∀ x ∈ L, g x = h x) → c g = c h := by
    intro g h hgh
    have hu : g⁻¹ * h ∈ U := by
      apply hEU
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      change g⁻¹ (h x) = x
      rw [← hgh x (hEL hx)]
      exact g.symm_apply_apply x
    have := hcoc g (g⁻¹ * h)
    rw [mul_inv_cancel_left, hcU _ hu, map_one, mul_one] at this
    exact this.symm
  have hlift : ∀ (σ : L ≃ₐ[K] L) (x : L),
      (σ.liftNormal (HE.Cl K)) (x : HE.Cl K) = ((σ x : L) : HE.Cl K) :=
    fun σ x => AlgEquiv.liftNormal_commutes σ (HE.Cl K) x
  let F : (L ≃ₐ[K] L) → Lˣ := fun σ =>
    Units.mk0 ⟨c (σ.liftNormal (HE.Cl K)), hmemL _⟩
      (fun h0 => hne _ (congrArg Subtype.val h0))
  have hFv : ∀ σ, ((F σ : L) : HE.Cl K) = c (σ.liftNormal (HE.Cl K)) := fun σ => rfl
  have hF : ∀ σ τ, (F (σ * τ) : L) = (F σ : L) * σ (F τ : L) := by
    intro σ τ
    apply Subtype.ext
    rw [MulMemClass.coe_mul, ← hlift σ, hFv, hFv, hFv]
    have e : c ((σ * τ).liftNormal (HE.Cl K)) =
        c (σ.liftNormal (HE.Cl K) * τ.liftNormal (HE.Cl K)) := by
      apply hdep
      intro x hx
      have h1 := hlift (σ * τ) ⟨x, hx⟩
      have h2 := hlift τ ⟨x, hx⟩
      have h3 := hlift σ (τ ⟨x, hx⟩)
      simp only at h1 h2
      rw [h1, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2, h3]
    rw [e, hcoc]
  obtain ⟨β, hβ⟩ := hilbert90_finite F hF
  refine ⟨((β : L) : HE.Cl K), fun h0 => β.ne_zero (Subtype.ext h0), fun g => ?_⟩
  have e1 : c g = c ((g.restrictNormal L).liftNormal (HE.Cl K)) := by
    apply hdep
    intro x hx
    rw [hlift _ ⟨x, hx⟩]
    exact (AlgEquiv.restrictNormal_commutes g L ⟨x, hx⟩).symm
  have e2 := congrArg (fun u : L => (u : HE.Cl K)) (hβ (g.restrictNormal L))
  simp only [IntermediateField.coe_div] at e2
  rw [e1, ← hFv, ← e2]
  congr 1
  exact AlgEquiv.restrictNormal_commutes g L (β : L)

end G
end PadicSections
