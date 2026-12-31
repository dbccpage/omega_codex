import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.LiftExistence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.PullbackInSpan
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem frobenius_and_independent_periods_of_cover (hC3 : C3) (hG4 : G4) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type}
    [NormedCommRing R] [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    (E : El P b a ε) (Y : TiltedEllipticCover E B) {M : Type} [AddCommGroup M] [Module ℚ_[l] M] {I : Type}
    [Fintype I] (j : I → M →ₗ[ℚ_[l]] E.toSv.Z) (hli : LinearIndependent ℚ_[l] j) :
    (∀ x, E.V.π x = ((ε : ℤ) * l) ^ f • x) ∧ ∃ J : Finset I, Fintype.card I ≤ 2 * J.card ∧
      P.PeriodsIndependent fun i : J => (E.V.lg (0, 0)).comp (j i).toAddMonoidHom := by
  have hok := E.ok
  have hWk := hok.2.2.2.2.2.1
  have hpow : (E.la : ℂ_[l]) ^ l ^ 2 = E.la := by
    have := congrArg Subtype.val hok.2.2.1
    simpa using this
  have hlk : (E.la : ℂ_[l]) ∈ k.1 := hok.2.2.2.1 _ hpow
  have hco : ∀ p i, ((E.D.a p 0 i : IntegerSubring₃ k) : ℂ_[l]) ∈ Subring.closure {(E.la : ℂ_[l])} := by
    intro p i
    have h1 := hWk.2.1 p i
    have h2 := (Subring.mem_map (f := (IntegerSubring₃ k).subtype)).2 ⟨_, h1, rfl⟩
    rw [RingHom.map_closure, Set.image_singleton] at h2
    exact h2
  have hLf := (hG4 l f 0 k ρ R Ω κ Ω B P b a ε E Y).1
  exact hC3 l f k ρ R E.K M I P E.D E.C E.V E.la ε j hWk.1 hlk hpow hco hLf hli

theorem frobenius_eigenvector_of_linear_relation {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
    {J : Type} [Fintype J] (c0 : k.1) (hc0 : c0 ≠ 0) (c : J → k.1) (A : R) (B : J → R) (m : ℤ)
    (hB : ∀ i, P.Φ (B i) = m • B i) (h : P.al c0 * A + ∑ i, P.al (c i) * B i = 0) : P.Φ A = m • A := by
  have hΦ : ∀ c : k.1, P.Φ (P.al c) = P.al c := fun c => (P.cs c).2.1
  have h1 := congrArg P.Φ h
  simp only [map_add, map_mul, map_sum, hΦ, hB, map_zero, zsmul_eq_mul] at h1
  rw [zsmul_eq_mul]
  have e : ∑ i, P.al (c i) * ((m : R) * B i) = (m : R) * ∑ i, P.al (c i) * B i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : P.al c0 * (P.Φ A - (m : R) * A) = 0 := by linear_combination h1 - (m : R) * h - e
  have hu : IsUnit (P.al c0) := (IsUnit.mk0 c0 hc0).map P.al
  exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 h3)

set_option synthInstance.maxHeartbeats 400000 in
theorem period_frobenius_eigenvector (hC3 : C3) (hBd : Bd) (hG4 : G4) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ B : Type}
    [NormedCommRing R] [Field Ω] [Field κ] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
    (E : El P b a ε) (Y : TiltedEllipticCover E B) {M : Type} [AddCommGroup M] [Module ℚ_[l] M] [FiniteDimensional ℚ_[l] M] {I : Type}
    [Fintype I] (g : Au l → M →ₗ[ℚ_[l]] M) (j : I → M →ₗ[ℚ_[l]] E.toSv.Z)
    (hg : ∀ σ, IsIsometryFixingField k σ → Function.Bijective (g σ)) (hj : ∀ i σ, IsIsometryFixingField k σ → j i ∘ₗ g σ = E.V.g σ ∘ₗ j i)
    (hli : LinearIndependent ℚ_[l] j) (hI : 2 * Module.finrank ℚ_[l] M ≤ Fintype.card I) (w : M →+ R) (hw : P.IsPeriod₂ g w)
    (x : M) : P.Φ (w x) = (((ε : ℤ) * l) ^ f) • w x := by
  obtain ⟨hπE, J, hcard, hLiJ⟩ := frobenius_and_independent_periods_of_cover hC3 hG4 E Y j hli
  have hPeE : ∀ i : J, P.IsPeriod₂ g ((E.V.lg (0, 0)).comp (j i).toAddMonoidHom) := by
    intro i x
    obtain ⟨h1, h2, h3⟩ := (E.V.pe (0, 0)).1 (j i x)
    refine ⟨h1, fun c => ?_, fun σ hσ => ?_⟩
    · simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul]
      exact h2 c
    · simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe]
      rw [← LinearMap.comp_apply, hj i σ hσ, LinearMap.comp_apply]
      exact h3 σ hσ
  have hJ := (hBd l f k ρ R M J P g (fun i : J => (E.V.lg (0, 0)).comp (j i).toAddMonoidHom) hg hPeE hLiJ).1
  rw [Fintype.card_coe] at hJ
  have hnot : ¬ P.PeriodsIndependent (fun o : Option J => Option.casesOn' o w (fun i : J => (E.V.lg (0, 0)).comp (j i).toAddMonoidHom)) := by
    intro hL
    have h2 := (hBd l f k ρ R M (Option J) P g _ hg (fun o => by
      cases o with
      | none => exact hw
      | some i => exact hPeE i) hL).1
    rw [Fintype.card_option, Fintype.card_coe] at h2
    omega
  unfold HeightTwoPeriodRing.PeriodsIndependent at hnot
  push_neg at hnot
  obtain ⟨c, hc, hne0⟩ := hnot
  have hc0 : c none ≠ 0 := by
    intro h0
    apply hne0
    have hs : (fun i : J => c (some i)) = 0 := hLiJ _ (fun x => by
      have h5 := hc x
      rw [Fintype.sum_option] at h5
      simpa [h0] using h5)
    funext o
    cases o with
    | none => exact h0
    | some i => exact congrFun hs i
  have hx := hc x
  rw [Fintype.sum_option] at hx
  simp only [Option.casesOn'_none, Option.casesOn'_some] at hx
  refine frobenius_eigenvector_of_linear_relation P (c none) hc0 (fun i => c (some i)) (w x) (fun i : J => E.V.lg (0, 0) (j i x)) _ (fun i => ?_) hx
  rw [← ((E.V.pe (0, 0)).2 (j i x)).1, hπE, map_zsmul]

end PadicSections.G.LocalCurveModels
