import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.InertialCommutatorStatement
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

section A
variable {l : ℕ} [Fact l.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]

def CompLeftRightLinearMap (A : Module.End ℚ_[l] W) (B : Module.End ℚ_[l] V) : (V →ₗ[ℚ_[l]] W) →ₗ[ℚ_[l]] (V →ₗ[ℚ_[l]] W) where
  toFun j := A ∘ₗ j ∘ₗ B
  map_add' x y := by ext v; simp
  map_smul' c x := by ext v; simp

theorem compLeftRightLinearMap_apply (A : Module.End ℚ_[l] W) (B : Module.End ℚ_[l] V) (j : V →ₗ[ℚ_[l]] W) :
    CompLeftRightLinearMap A B j = A ∘ₗ j ∘ₗ B := rfl

theorem mem_span_of_saturation (L : AddSubgroup (V →ₗ[ℚ_[l]] W)) {x : V →ₗ[ℚ_[l]] W} (hx : IsInSaturation L x) :
    x ∈ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W)) := by
  obtain ⟨N, hN, h⟩ := hx
  have hN' : (N : ℚ_[l]) ≠ 0 := by exact_mod_cast hN
  have e : x = (N : ℚ_[l])⁻¹ • (N • x) := by
    rw [← Int.cast_smul_eq_zsmul ℚ_[l], smul_smul, inv_mul_cancel₀ hN', one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h)

theorem map_mem_span_of_saturation (L : AddSubgroup (V →ₗ[ℚ_[l]] W)) (f : (V →ₗ[ℚ_[l]] W) →ₗ[ℚ_[l]] (V →ₗ[ℚ_[l]] W))
    (hf : ∀ j ∈ L, IsInSaturation L (f j)) : ∀ j ∈ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W)),
      f j ∈ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W)) := by
  intro j hj
  have h : Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W)) ≤
      (Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W))).comap f := by
    rw [Submodule.span_le]
    intro x hx
    exact mem_span_of_saturation L (hf x hx)
  exact h hj

theorem map_eq_zero_of_mem_span (L : AddSubgroup (V →ₗ[ℚ_[l]] W)) {U : Type} [AddCommGroup U] [Module ℚ_[l] U]
    (f : (V →ₗ[ℚ_[l]] W) →ₗ[ℚ_[l]] U) (hf : ∀ j ∈ L, f j = 0) :
    ∀ j ∈ Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W)), f j = 0 := by
  intro j hj
  have h : Submodule.span ℚ_[l] (L : Set (V →ₗ[ℚ_[l]] W)) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    intro x hx
    exact hf x hx
  exact h hj

theorem twist_commutator_eq_of_equivariant (Wu gE : (Module.End ℚ_[l] W)ˣ) (Ei : Module.End ℚ_[l] W) (Ui Gi G0 : Module.End ℚ_[l] V)
    (hW : Wu.1 = Ei * gE.1) (hU : Ui = Gi * G0) (j : V →ₗ[ℚ_[l]] W) (hj : j ∘ₗ Gi = Ei ∘ₗ j) :
    (Wu⁻¹).1 ∘ₗ j ∘ₗ Ui = (gE⁻¹).1 ∘ₗ j ∘ₗ G0 := by
  have e1 : (Wu⁻¹).1 * Ei = (gE⁻¹).1 := by
    have e2 : Ei = Wu.1 * (gE⁻¹).1 := by rw [hW, mul_assoc, Units.mul_inv, mul_one]
    rw [e2, ← mul_assoc, Units.inv_mul, one_mul]
  subst hU
  calc (Wu⁻¹).1 ∘ₗ j ∘ₗ (Gi * G0) = (Wu⁻¹).1 ∘ₗ (j ∘ₗ Gi) ∘ₗ G0 := rfl
    _ = (Wu⁻¹).1 ∘ₗ (Ei ∘ₗ j) ∘ₗ G0 := by rw [hj]
    _ = ((Wu⁻¹).1 * Ei) ∘ₗ j ∘ₗ G0 := rfl
    _ = (gE⁻¹).1 ∘ₗ j ∘ₗ G0 := by rw [e1]

end A

set_option maxHeartbeats 1000000 in
theorem commutatorNotUnipotent_isAwayFromConstantTerms (hA : CommutatorTwistNonUnipotenceLemma) (hG : CommutatorInertial) (hI : GaloisEquivariantMaps) (hL : CommutatorTwistNotUnipotent) (hS : LatticesStableUnderActions) (hR : EquivariantMapCountDataBound) : CommutatorNotUnipotent := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0 Pp p σ σ' J
    hPm hPmap hp hpl hσ hσ' hIr h h' m₂ m₃ w₂ w₃ u₂ u₃ hh hh' hW₂ hW₃ hL₂ hL₃ hcI hu₂ hu₃
  have hG1 := hG l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0 Pp p σ σ' J
    hPm hPmap hp hpl hσ hσ' hIr h h' m₂ m₃ w₂ w₃ u₂ u₃ hh hh' hW₂ hW₃ hL₂ hL₃ hcI hu₂ hu₃
  obtain ⟨hIn0, hWm0, hi', hG2⟩ := hG1
  obtain ⟨gE, hLf0, hWrel, hUrel⟩ := hG2
  have hL1 := hL l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0 Pp p σ σ' J
    hPm hPmap hp hpl hσ hσ' hIr hIn0 hWm0 gE hLf0
  obtain ⟨j0, hj0, hne⟩ := hL1
  have hS1 := hS l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0
  obtain ⟨_hS0, hS2, _hS3⟩ := hS1
  have hR1 := hR l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0
  have hI1 := hI l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0
  have hNl : FieldPairCondition k₀ k := hGc.2.1
  have hG₂ : IsIsometryFixingField k₀ (σ * h) := Gk_mul₂ hσ (Gk_of_le hNl.1 hh)
  have hG₃ : IsIsometryFixingField k₀ (σ' * h') := Gk_mul₂ hσ' (Gk_of_le hNl.1 hh')
  have hlt : (4 * ((minpoly ℚ_[l] θ).natDegree : Cardinal)) < Cardinal.aleph0 := by
    have h4 := Cardinal.natCast_lt_aleph0 (n := 4 * (minpoly ℚ_[l] θ).natDegree)
    push_cast at h4; exact h4
  have key : ∀ (V W : Type) [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
      (N : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] W)), Module.Free ℚ_[l] N :=
    fun V W _ _ _ _ N => Module.Free.of_divisionRing ℚ_[l] N
  have : Module.Free ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))) :=
    key V0 E.toSv.Z (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z)))
  have hfd : FiniteDimensional ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hR1 hlt)
  have hT₂ := map_mem_span_of_saturation (MapSubgroupAlongEmbedding X E io0) (CompLeftRightLinearMap (w₂⁻¹).1 (g0 (some (σ * h)))) (fun j hj => hS2 _ m₂ w₂ hG₂ hW₂ hL₂ j hj)
  have hT₃ := map_mem_span_of_saturation (MapSubgroupAlongEmbedding X E io0) (CompLeftRightLinearMap (w₃⁻¹).1 (g0 (some (σ' * h')))) (fun j hj => hS2 _ m₃ w₃ hG₃ hW₃ hL₃ j hj)
  have hLf0' : E.C.LiftsCoefficientMap E.C (fun c => (σ * σ' * σ⁻¹ * σ'⁻¹) c ^ l ^ 0) ρ gE.1.toAddMonoidHom := by
    have e : (fun c => (σ * σ' * σ⁻¹ * σ'⁻¹) c ^ l ^ 0) = ⇑(σ * σ' * σ⁻¹ * σ'⁻¹) := by funext c; simp
    rw [e]; exact hLf0
  have hT0 := map_mem_span_of_saturation (MapSubgroupAlongEmbedding X E io0) (CompLeftRightLinearMap (gE⁻¹).1 (g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹))))
    (fun j hj => hS2 _ 0 gE hIn0.1 hWm0 hLf0' j hj)
  have hI2 : ∀ j ∈ (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))), j ∘ₗ g0 (some (σ * h * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹)) = E.V.g (σ * h * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹) ∘ₗ j := by
    have hz := map_eq_zero_of_mem_span (MapSubgroupAlongEmbedding X E io0) (CompLeftRightLinearMap 1 (g0 (some (σ * h * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹))) - CompLeftRightLinearMap (E.V.g (σ * h * (σ' * h') * (σ * h)⁻¹ * (σ' * h')⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹)⁻¹)) 1) (fun j hj => by
      rw [LinearMap.sub_apply, compLeftRightLinearMap_apply, compLeftRightLinearMap_apply, sub_eq_zero]; exact hI1 _ hi' j hj)
    intro j hj
    have e := hz j hj
    rw [LinearMap.sub_apply, compLeftRightLinearMap_apply, compLeftRightLinearMap_apply, sub_eq_zero] at e
    exact e
  have hTeq : ∀ j ∈ (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))), ((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ j ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1 = (gE⁻¹).1 ∘ₗ j ∘ₗ g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹)) :=
    fun j hj => twist_commutator_eq_of_equivariant _ gE _ _ _ _ hWrel hUrel j (hI2 j hj)
  have hj0N : j0 ∈ (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))) := Submodule.subset_span hj0
  have hT0j : (gE⁻¹).1 ∘ₗ j0 ∘ₗ g0 (some (σ * σ' * σ⁻¹ * σ'⁻¹)) ∈ (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))) := hT0 j0 hj0N
  have hnu : ∃ j ∈ (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))), ((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ (((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ j ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1) ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1
      - 2 • (((w₂ * w₃ * w₂⁻¹ * w₃⁻¹)⁻¹).1 ∘ₗ j ∘ₗ (u₂ * u₃ * u₂⁻¹ * u₃⁻¹).1) + j ≠ 0 :=
    ⟨j0, hj0N, by rw [hTeq j0 hj0N, hTeq _ hT0j]; exact hne⟩
  have hA1 := hA l V0 E.toSv.Z (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E io0 : Set (V0 →ₗ[ℚ_[l]] E.toSv.Z))) w₂ w₃ u₂ u₃ hfd
    (fun j hj => ⟨by rw [hu₂]; exact hT₂ j hj, by rw [hu₃]; exact hT₃ j hj⟩) hnu
  obtain ⟨j1, hj1, hne1⟩ := hA1
  by_contra hcon
  apply hne1
  have hz := map_eq_zero_of_mem_span (MapSubgroupAlongEmbedding X E io0)
    (CompLeftRightLinearMap (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1 ∘ₗ CompLeftRightLinearMap (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1
      - (2 : ℕ) • CompLeftRightLinearMap (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1 + LinearMap.id)
    (fun j hj => by
      by_contra hj'
      exact hcon ⟨j, hj, hj'⟩) j1 hj1
  exact hz

end PadicSections.G.LocalCurveModels
