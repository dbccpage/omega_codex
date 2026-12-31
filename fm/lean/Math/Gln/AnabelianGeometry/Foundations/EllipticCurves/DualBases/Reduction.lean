import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.QuaternionSaturation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.LinearIndependence
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.ConstantTerm
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.FrobeniusEigenspace
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GaloisEquivariance.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

set_option maxHeartbeats 2000000 in
theorem U4_of (hX2 : X2) (hU0 : U0) (hU2 : U2) (hY0 : Y0) (hY1 : Y1) (hB3 : B3) (hC3 : C3) (hG4 : G4) (hT1 : T1)
    (hW1 : W1) (hN1 : N1) (hFX : ExistsFrobeniusOfDegreeTwoMul) (hEQ : RationalPointMapEquivariant) : U4 := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X n u u' N hBl
  have key : ∀ (V W : Type) [AddCommMonoid V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W] (ι : Type) [Fintype ι]
      (I : Fin 2 → Module.End ℚ_[l] W) (J : ι → V →ₗ[ℚ_[l]] W) (J' : ι → W →ₗ[ℚ_[l]] V) (A : Set (V →ₗ[ℚ_[l]] W)),
      (∀ j ∈ A, 0 < N) → (∀ j ∈ AddSubgroup.closure A, N • j = ∑ s, j ∘ₗ J' s ∘ₗ J s) →
      (∀ j ∈ AddSubgroup.closure A, ∀ s, IsInSaturation (AddSubgroup.closure {1, I 0, I 1, I 0 * I 1}) (j ∘ₗ J' s)) →
      (LinearIndependent ℚ_[l] ![1, I 0, I 1, I 0 * I 1] → PadicSections.G.LocalCurveModels.PreservesLinearIndependence l (AddSubgroup.closure A)) ∧
      ∀ (gV : V →ₗ[ℚ_[l]] V) (gW : W →ₗ[ℚ_[l]] W), (∀ s, Commute gW (I s)) → (∀ s, J s ∘ₗ gV = gW ∘ₗ J s) →
        ∀ j ∈ AddSubgroup.closure A, j ∘ₗ gV = gW ∘ₗ j := by
    intro V W _ _ _ _ ι _ I J J' A hA hsum hSa
    by_cases hN0 : N = 0
    · have hbot : ∀ j ∈ AddSubgroup.closure A, j = 0 := by
        intro j hj
        induction hj using AddSubgroup.closure_induction with
        | mem J0 h0 => exact absurd (hA J0 h0) (by omega)
        | zero => rfl
        | add j j' _ _ h1 h2 => rw [h1, h2, add_zero]
        | neg j _ h => rw [h, neg_zero]
      refine ⟨fun _ => ?_, fun gV gW _ _ j hj => ?_⟩
      · intro m xx hxx hli
        have hm : m = 0 := by
          by_contra hm
          exact hli.ne_zero ⟨0, Nat.pos_of_ne_zero hm⟩ (hbot _ (hxx _))
        subst hm
        exact linearIndependent_empty_type
      · rw [hbot j hj, LinearMap.zero_comp, LinearMap.comp_zero]
    · refine ⟨fun hI => ?_, fun gV gW hG hB j hj => ?_⟩
      · let Φ : (V →ₗ[ℚ_[l]] W) →ₗ[ℚ_[l]] (ι → Module.End ℚ_[l] W) :=
          { toFun := fun j s => j ∘ₗ J' s
            map_add' := fun j j' => by funext s; exact LinearMap.add_comp _ _ _
            map_smul' := fun c j => by funext s; exact LinearMap.smul_comp _ _ _ }
        let Ψ : (ι → Module.End ℚ_[l] W) →ₗ[ℚ_[l]] (V →ₗ[ℚ_[l]] W) :=
          { toFun := fun w => ∑ s, w s ∘ₗ J s
            map_add' := fun w w' => by
              simp only [Pi.add_apply, LinearMap.add_comp, Finset.sum_add_distrib]
            map_smul' := fun c w => by
              simp only [Pi.smul_apply, LinearMap.smul_comp, Finset.smul_sum, RingHom.id_apply] }
        have hR : Set.range ![(1 : Module.End ℚ_[l] W), I 0, I 1, I 0 * I 1] = {1, I 0, I 1, I 0 * I 1} := by
          ext w; simp; tauto
        refine linearIndependent_of_int_linearIndependent (K := ℚ_[l]) ![(1 : Module.End ℚ_[l] W), I 0, I 1, I 0 * I 1]
          hI Φ Ψ N hN0 (AddSubgroup.closure A) (fun v hv => ?_) (fun v hv s => ?_)
        · rw [hsum v hv]; rfl
        · rw [hR]; exact hSa v hv s
      · have hcl : ∀ w ∈ AddSubgroup.closure ({1, I 0, I 1, I 0 * I 1} : Set (Module.End ℚ_[l] W)), gW * w = w * gW := by
          intro w hw
          induction hw using AddSubgroup.closure_induction with
          | mem w h0 =>
            rcases h0 with rfl | rfl | rfl | rfl
            · rw [one_mul, mul_one]
            · exact (hG 0).eq
            · exact (hG 1).eq
            · exact ((hG 0).mul_right (hG 1)).eq
          | zero => rw [mul_zero, zero_mul]
          | add w w' _ _ h1 h2 => rw [mul_add, add_mul, h1, h2]
          | neg w _ h => rw [mul_neg, neg_mul, h]
        apply LinearMap.ext
        intro z
        have h1 := LinearMap.congr_fun (hsum j hj) (gV z)
        have h2 := congrArg gW (LinearMap.congr_fun (hsum j hj) z)
        simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_nsmul, map_sum] at h1 h2
        have h3 : (N : ℚ_[l]) • j (gV z) = (N : ℚ_[l]) • gW (j z) := by
          rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h1, h2]
          refine Finset.sum_congr rfl fun s _ => ?_
          have e1 : J s (gV z) = gW (J s z) := LinearMap.congr_fun (hB s) z
          have e2 : gW (j (J' s (J s z))) = j (J' s (gW (J s z))) :=
            LinearMap.congr_fun (commute_of_isInSaturation _ gW hcl (j ∘ₗ J' s) (hSa j hj s)) (J s z)
          rw [e1, e2]
        exact (IsUnit.mk0 (N : ℚ_[l]) (Nat.cast_ne_zero.2 hN0)).smul_left_cancel.1 h3
  obtain ⟨U⟩ := hY0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X
  have hD : ∀ i, IsDualBasisOfMaps a Set.univ Set.univ (u i) (u' i) N := fun i => (hBl i).1
  choose xs hxI0 hxI1 hxf hxc hxc' hxz using fun (s : Σ i, Fin (n i)) => (hBl s.1).2 s.2
  have hU2s := fun (s : Σ i, Fin (n i)) => hU2 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U s.1 (u s.1 s.2) (xs s 0) (xs s 1)
    (hxI0 s) (hxI1 s) (fun σ hσ => ⟨hxf s σ hσ 0, hxf s σ hσ 1⟩) (hxc s) ((hD s.1).2.1 s.2).2.2.1 (hxz s)
  choose x y e J' hx hy hSh hUp hJ'π using hU2s
  have hJex := fun (s : Σ i, Fin (n i)) => (hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U s.1 (u' s.1 s.2)).2.1.exists
  choose J hJ using hJex
  have hJ'' : ∀ s z m, U.mu (J' s z) m = Pi.single s.1 (pl _ (U.up s.1 (u s.1 s.2)) (Y.β z m)) := fun s z m => (hJ'π s z).2 m
  have hπJ' : ∀ s w, S.V.π (J' s w) = J' s (E.V.π w) := fun s w => (hJ'π s w).1
  have hsum := nsmul_eq_sum_comp_dual_basis hX2 hU0 hW1 hN1 U hD J J' hJ hJ''
  have hSa : ∀ j ∈ InducedHomLattice X E, ∀ s, IsInSaturation (AddSubgroup.closure {1, Y.I 0, Y.I 1, Y.I 0 * Y.I 1}) (j ∘ₗ J' s) := by
    exact comp_isInSaturation_quaternion_span hT1 hX2 hU0 hW1 hN1 U hD J J' hJ hJ''
  have hK := @key S.Z E.toSv.Z _ S.md _ E.toSv.md (Σ i, Fin (n i)) _ Y.I J J' {J | ∃ i u, IsInducedByPoint X E i u J}
    (fun _ h0 => Exists.elim h0 fun i _ => (hD i).1) hsum hSa
  refine ⟨x, y, e, J, J', fun s => ⟨hSh s, hUp s, hJ s, fun s' => dual_basis_comp_orthogonal hX2 hU0 U hD J J' hJ hJ'' s s',
    constant_term_residue_of_pole_order_zero X E (hxc s) (hxz s) (hx s) (hy s) (hSh s)⟩, ?_, ?_, fun j hj => ⟨hsum j hj, fun q => stableUnderQuaternions_of hT1 hU0 hW1 hN1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U q j hj, ?_, hSa j hj⟩⟩
  · obtain ⟨σ, hσ, hσF⟩ := hFX l k ρ f R P
    exact smul_eq_sum_comp_of_frobenius_eigenvector hB3 hY1 hX2 hU0 hC3 hG4 σ hσ hσF U hD J J' hJ hJ'' hπJ'
      (fun i c => ⟨xs ⟨i, c⟩, fun q => hxf ⟨i, c⟩ σ hσ q, hxc ⟨i, c⟩, hxc' ⟨i, c⟩⟩)
  · exact hK.1 (hG4 l f r k ρ R Ω κ F B P b a ε E Y).2.1
  · intro σ hσ
    exact hK.2 (S.V.g σ) (E.V.g σ) (fun q => (hG4 l f r k ρ R Ω κ F B P b a ε E Y).2.2.2.1 σ q hσ)
      (fun s => hEQ l f r k ρ R Ω κ F P b a ε E M τ S X s.1 (u' s.1 s.2) (xs s 2) (xs s 3) (J s) (hxc' s)
        (fun σ' hσ' => ⟨hxf s σ' hσ' 2, hxf s σ' hσ' 3⟩) (hJ s) σ hσ) j hj
end PadicSections.G.LocalCurveModels
