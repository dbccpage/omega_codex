import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.NeighbourhoodTriangulation
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.LatticeVectorStabilizer
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.OrientationInvariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TriangulationFreenessSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation

def OrbitRepresentativeData {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (R : Finset (Fin (Fintype.card X.ι) → X.Z)) : Prop :=
  (∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ g, tr X g ρ = ρ' → ρ = ρ') ∧
  (∀ ρ ∈ R, (∀ i, (ρ i).1 ∈ X.cone) ∧ ∀ i j, (ρ i).2 = (ρ j).2) ∧
  (∀ ρ ∈ R, X.orient o ρ ≠ 0) ∧
  (∀ ρ ∈ R, Small X ρ) ∧
  (∀ z : X.Z, z.1 ∈ X.cone → (covers X (orb X R) z).Finite) ∧
  (∀ᵐ z ∂X.μ, z.1 ∈ X.cone → ¬ X.Short c z → (covers X (orb X R) z).ncard = 1) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (τ : Fin (Fintype.card X.ι - 1) → X.Z),
    ¬ X.Bdc c (Finset.univ.image τ) →
    {σ | σ ∈ orb X R ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ}.Finite ∧
    ∑ᶠ σ ∈ {σ | σ ∈ orb X R ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ},
      X.orient o σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (if (fun a => σ (e ▸ k.succAbove a)) = τ then ((-1) ^ k.val : ℤ) else 0) = 0)

def RepresentativeTriangulationExists : Prop := TruncCpt → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
      ∃ R, OrbitRepresentativeData X o c R

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem scaleFreeLength_vact (X : Setup K N) (g : GL (Fin N) K) (z : X.Z) (v : Fin N → K) :
    X.scaleFreeLength (X.vertexAction₂ g z) v = X.scaleFreeLength z ((g⁻¹).val *ᵥ v) := by
  have hm : X.m (X.vertexAction₂ g z) = X.m z := ArtinGaloisProofs.z6quo.m_T X g z
  have hv : v = g.val *ᵥ ((g⁻¹).val *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  unfold Setup.scaleFreeLength
  rw [hm]
  congr 1
  conv_lhs => rw [hv]
  exact ArtinGaloisProofs.z4trunc.vector_length_act_mulVec X g z.1 _

theorem small_tr (X : Setup K N) {d : ℕ} (g : GL (Fin N) K) {σ : Fin d → X.Z} (h : Small X σ) :
    Small X (tr X g σ) := by
  intro i j v
  simp only [tr, scaleFreeLength_vact]
  exact h i j _

theorem tr_tr (X : Setup K N) {d : ℕ} (g h : GL (Fin N) K) (σ : Fin d → X.Z) :
    tr X g (tr X h σ) = tr X (g * h) σ := by
  funext i
  exact (ArtinGaloisProofs.z6quo.T_mul X g h (σ i)).symm

theorem tr_one (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) : tr X 1 σ = σ := by
  funext i
  exact ArtinGaloisProofs.z6quo.T_one X (σ i)

theorem geometricCore_of_representativeTriangulation : RepresentativeTriangulationExists → GeoCore := by
  intro hG hT K _ _ N X o hstd
  obtain ⟨c₀, hc₀, h⟩ := hG hT K N X o hstd
  refine ⟨c₀, hc₀, fun c hc hcc => ?_⟩
  obtain ⟨R, h4, h5, h6, h7, h10, h11, h12⟩ := h c hc hcc
  refine ⟨orb X R, R, ?_, ?_, ?_, h4, ?_, ?_, ?_, h10, h11, h12⟩
  · rintro g σ ⟨h', ρ, hρ, rfl⟩
    exact ⟨g * h', ρ, hρ, tr_tr X g h' ρ⟩
  · intro ρ hρ
    exact ⟨1, ρ, hρ, (tr_one X ρ).symm⟩
  · rintro σ ⟨g, ρ, hρ, rfl⟩
    exact ⟨g, ρ, hρ, rfl⟩
  · rintro σ ⟨g, ρ, hρ, rfl⟩
    refine ⟨fun i => ArtinGaloisProofs.z6quo.act_cone X g ((h5 ρ hρ).1 i), fun i j => ?_⟩
    show iK K N g • (ρ i).2 = iK K N g • (ρ j).2
    rw [(h5 ρ hρ).2 i j]
  · rintro σ ⟨g, ρ, hρ, rfl⟩
    rw [ArtinGalois.SmallTriangulationOrientation.orientInv_holds K N X o g ρ]
    exact h6 ρ hρ
  · rintro σ ⟨g, ρ, hρ, rfl⟩
    exact small_tr X g (h7 ρ hρ)

theorem triangulation_of_representativeTriangulation (h : RepresentativeTriangulationExists) : Geo := join stab_holds (geometricCore_of_representativeTriangulation h)

end ArtinGaloisProofs.TriangulationFreenessSplit
