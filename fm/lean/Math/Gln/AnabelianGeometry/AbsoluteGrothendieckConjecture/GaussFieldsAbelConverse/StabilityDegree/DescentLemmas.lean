import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.WedgeRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.InertConjugation

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem hom_geometricComponent (hR : RestrictionStatement) {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S)
    {res : isometricAutFixing A.H →* A.U} (hres : IsRes A res) {h : ℕ} {ρ : Rep A.U h}
    {P : isometricAutFixing A.H → Fin h → ℤ_[p]} (hP : Coc A res ρ P) (i : Fin h) :
    Hom S.FF (geometricComponent A P i) := by
  have hk := ((hR p CC S A).2.2.2.2 res hres).2.1
  refine ⟨fun σ τ => ?_, fun k => ?_⟩
  · have h1 : res (inc A σ) = 1 := (hk _).2 σ.2.2
    show P (inc A (σ * τ)) i = P (inc A σ) i + P (inc A τ) i
    rw [show inc A (σ * τ) = inc A σ * inc A τ from Subtype.ext rfl, hP.1]
    simp [h1]
  · obtain ⟨T, hT, hTz⟩ := hP.2 i k
    refine ⟨T, fun s hs => ?_, fun σ τ hστ => hTz _ _ hστ⟩
    obtain ⟨q, hq0, hqc, hqe⟩ := hT s hs
    exact ⟨q, hq0, fun n => A.H_le (hqc n), hqe⟩

theorem hom_zero_padicInt (K : Subfield CC) : Hom (p := p) K (fun _ => (0 : ℤ_[p])) :=
  ⟨fun _ _ => by simp, fun _ => ⟨∅, fun s hs => by simp at hs, fun _ _ _ => rfl⟩⟩

theorem eta_sum_mul (hEta : EtaFormProperties) (S : gaussFieldSetting p CC) (ε : ℕ → CC)
    (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]) (D : Fin S.g → CC → CC)
    (hK : isKummerData S ε r κ) (hD : isLogDerivations S D) {ι : Type} (s : Finset ι) (a : ι → ℤ_[p])
    (Q : ι → isometricAutFixing S.FF → ℤ_[p]) (hQ : ∀ i, Hom S.FF (Q i)) :
    Hom S.FF (fun σ => ∑ t ∈ s, a t * Q t σ) ∧
      ∀ j, eta S ε D (fun σ => ∑ t ∈ s, a t * Q t σ) j = ∑ t ∈ s, S.zp (a t) * eta S ε D (Q t) j := by
  classical
  have hE := hEta p CC S ε r κ D hK hD
  refine Finset.induction_on s ?_ (fun i s hi ih => ?_)
  · simp only [Finset.sum_empty]
    have h0 := hom_zero_padicInt (p := p) S.FF
    obtain ⟨-, h2⟩ := hE.2.1 _ _ 0 0 h0 h0
    refine ⟨h0, fun j => ?_⟩
    have := h2 j
    simp only [zero_mul, add_zero, map_zero] at this
    exact this
  · obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨h1, h2⟩ := hE.2.1 (Q i) _ (a i) 1 (hQ i) ih1
    rw [show (fun σ => ∑ t ∈ insert i s, a t * Q t σ) =
      (fun σ => a i * Q i σ + 1 * ∑ t ∈ s, a t * Q t σ) from
        funext fun σ => by rw [Finset.sum_insert hi, one_mul]]
    refine ⟨h1, fun j => ?_⟩
    rw [h2 j, Finset.sum_insert hi, ih2 j, map_one, one_mul]

theorem linearEquiv_apply_eq_sum_single₂ {R : Type} [CommRing R] {h : ℕ}
    (f : (Fin h → R) ≃ₗ[R] (Fin h → R)) (v : Fin h → R) (i : Fin h) :
    f v i = ∑ i', v i' * f (Pi.single i' 1) i := by
  classical
  have hv : v = ∑ i', v i' • (Pi.single i' (1 : R) : Fin h → R) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc f v i = f (∑ i', v i' • (Pi.single i' (1 : R) : Fin h → R)) i := by rw [← hv]
    _ = ∑ i', v i' * f (Pi.single i' 1) i := by simp [map_sum, map_smul, Finset.sum_apply]

theorem y_mem_H {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) (j : Fin S.g) : S.y j ∈ A.H := by
  rw [A.H_eq]
  apply Subfield.subset_closure; left
  show S.y j ∈ (A.H0 : Set CC)
  rw [A.H0_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

theorem sig_eps {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) {res : isometricAutFixing A.H →* A.U}
    (hres : IsRes A res) {ε : ℕ → CC} (hε : isCompatibleRootsOfUnity p ε) (σ : isometricAutFixing A.H) (n : ℕ) :
    σ.1 (ε n) = ε n ^ (PadicInt.toZModPow n
      ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p])).val := by
  obtain ⟨ζ, hζ⟩ := (A.memIffMemRangeEmbedding (ε n)).mp (eps_mem_C' S hε n)
  have hζ1 : ζ ^ (p ^ n) = 1 := by
    apply A.io.injective
    rw [map_pow, hζ, map_one, isCompatibleRootsOfUnity_pow_eq_one hε n]
  rw [← hζ, hres σ, inertiaCyclotomicChar_cyc n ζ hζ1, map_pow]

theorem zp_unit_mul_zp_inv (S : gaussFieldSetting p CC) (u : ℤ_[p]ˣ) :
    S.zp (u : ℤ_[p]) * S.zp ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
  rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
