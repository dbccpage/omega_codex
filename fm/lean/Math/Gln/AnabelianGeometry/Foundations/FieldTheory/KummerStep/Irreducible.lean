import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.ProductFormula

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR SpecialisationGaussData PrimeIndexKummerExtension ReducedKummerIrreducibility Polynomial ResidueFieldAlgebraicExtension ResidueMapLocalExtension

theorem reducedKummerPolynomialIrreducible_holds : ReducedKummerPolynomialIrreducible := by
  intro K _ p l n a u hl hn ha hu P m hml hex
  classical
  let xu : Fin n → u := fun i => ⟨xv a i, xv_mem_of_good hn ha hu i⟩
  let F : Polynomial u := ∏ i ∈ sF a, (X - C (xu i)) ^ m i
  have hFs : F.map u.subtype = ∏ i ∈ sF a, (X - C (xv a i)) ^ m i := by
    simp [F, Polynomial.map_prod, xu]
  have hFr : F.map (IsLocalRing.residue u) =
      ∏ i ∈ sF a, (X - C (IsLocalRing.residue u (xu i))) ^ m i := by
    simp [F, Polynomial.map_prod]
  have hfe : fP a m = algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (F.map u.subtype) := by
    rw [fP_eq, hFs]
  have hf : fP a m ∈ P.Ot := hfe ▸ GaussDataRingMembership.coeff_mem P F
  refine ⟨hf, X_pow_sub_C_irreducible_of_prime hl ?_⟩
  intro b hb
  obtain ⟨g, rfl⟩ := IsLocalRing.residue_surjective b
  have hgw : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) g ∈ P.w := mem_w P.wOver g.2
  have hfw : algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (fP a m) ∈ P.w := mem_w P.wOver hf
  have h1 := congrArg (fun z => P.j (iota P.Ot P.w P.wOver z)) hb
  simp only [map_pow] at h1
  have eg : iota P.Ot P.w P.wOver (IsLocalRing.residue P.Ot g) =
      IsLocalRing.residue P.w ⟨_, hgw⟩ := iota_residue _ _ _ _
  have ef : iota P.Ot P.w P.wOver (IsLocalRing.residue P.Ot ⟨_, hf⟩) =
      IsLocalRing.residue P.w (GaussDataRingMembership.phi P F) := by
    rw [iota_residue]
    congr 1
    apply Subtype.ext
    rw [GaussDataRingMembership.phi_coe, ← hfe]
    rfl
  rw [eg, ef, GaussDataRingMembership.j_phi] at h1
  obtain ⟨r, hr⟩ := GaussDataRingMembership.jOt P (g : RatFunc (HE.Cl K)) hgw
  rw [hr, ← map_pow] at h1
  have h2 := (algebraMap (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u)))).injective h1
  rw [hFr] at h2
  obtain ⟨i0, hi0, hm0⟩ := hex
  have hi0s : i0 ∈ sF a := by simp [sF, hi0]
  have hinj : Set.InjOn (fun i => IsLocalRing.residue u (xu i)) (sF a : Set (Fin n)) := by
    intro i hi j hj hij
    have hab : ∀ k ∈ sF a, abar u a k = some (IsLocalRing.residue u (xu k)) := by
      intro k hk
      have hk' : a k ≠ none := by simpa [sF] using hk
      simp only [abar, redPt, eq_some_xv_of_ne_none hk', dif_pos (xv_mem_of_good hn ha hu k)]
      rfl
    apply hu.2.2.2.2.2
    rw [hab i hi, hab j hj]
    exact congrArg some hij
  exact RootMultiplicityNotPower.not_pow (sF a) _ hinj m (fun i _ => hml i) hi0s hm0 r h2

end G
end PadicSections
