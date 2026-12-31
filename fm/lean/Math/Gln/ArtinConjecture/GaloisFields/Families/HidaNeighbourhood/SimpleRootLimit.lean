import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.LimitFormula
import Gln.ArtinConjecture.GaloisFields.Families.Approximation.SimpleRoots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open Filter Topology Polynomial
noncomputable section
namespace ArtinGaloisProofs.NearbyRootPoints
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem pt_of_root (hR : ArtinGalois.FA.CharpolyRootsAtPoint) {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c} {T : Type}
    [CommRing T] (W : Over b T) (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (t : T)
    (hd : (minpoly (WeightIwasawaAlgebra D b.c') (W.ρ t)).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') W.Z) (r : Ql B.p)
    (hr : ((minpoly (WeightIwasawaAlgebra D b.c') (W.ρ t)).map x).IsRoot r) :
    ∃ w : W.bar →+* Ql B.p, w.comp W.bB = x ∧ w (W.bT t) = r := by
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.F11_one.SW_isDomain_isIntegrallyClosed_isNoetherianRing (D := D) b.c'
  haveI : Module.Finite (WeightIwasawaAlgebra D b.c') W.Z := W.fin
  haveI : FaithfulSMul (WeightIwasawaAlgebra D b.c') W.Z := (faithfulSMul_iff_algebraMap_injective _ _).2 W.inj
  haveI : Algebra.IsIntegral (WeightIwasawaAlgebra D b.c') W.Z := Algebra.IsIntegral.of_finite _ _
  have hpos : 0 < (minpoly (WeightIwasawaAlgebra D b.c') (W.ρ t)).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)
  have hroot := (hR (WeightIwasawaAlgebra D b.c') W.Z (Ql B.p) (W.ρ t) x).1 r
  rw [← hd, Nat.div_self hpos, pow_one] at hroot
  obtain ⟨z, hz1, hz2⟩ := hroot.1 hr
  have hinj : Function.Injective (algebraMap W.Z W.bar) := by
    intro a a' h
    exact IsFractionRing.injective W.Z (FractionRing W.Z) (congrArg Subtype.val h)
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.F11_one.exists_lift (R := W.bar) hinj z
  refine ⟨w, ?_, ?_⟩
  · rw [Over.bB, ← RingHom.comp_assoc, hw, hz1]
  · show w (algebraMap W.Z W.bar (W.ρ t)) = r
    rw [← RingHom.comp_apply, hw, hz2]

theorem roots_near {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c} (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n))
    (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X]) (x : WeightIwasawaAlgebra D b.c' →+* Ql B.p) (r : Ql B.p) (hmon : P.Monic)
    (hc : ∀ i, Tendsto (fun n => x ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff i)) NatHyperfilter₂
      (𝓝 (x (P.coeff i))))
    (hdeg : ∀ᶠ n in NatHyperfilter₂, (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = P.natDegree)
    (hr : (P.map x).IsRoot r) (hr' : ¬ (derivative (P.map x)).IsRoot r) :
    ∃ β : ℕ → Ql B.p, (∀ᶠ n in NatHyperfilter₂, ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map x).IsRoot (β n)) ∧
      Tendsto β NatHyperfilter₂ (𝓝 r) := by
  have hmn : ∀ n, (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).Monic := by
    intro n
    haveI : Module.Finite (WeightIwasawaAlgebra D b.c') (Zn n).Z := (Zn n).fin
    haveI : Algebra.IsIntegral (WeightIwasawaAlgebra D b.c') (Zn n).Z := Algebra.IsIntegral.of_finite _ _
    exact minpoly.monic (Algebra.IsIntegral.isIntegral _)
  let Q : ℕ → (Ql B.p)[X] := fun n =>
    if (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = P.natDegree then
      (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map x else P.map x
  have hQ : ∀ n, (Q n).Monic ∧ (Q n).natDegree = P.natDegree := by
    intro n
    by_cases h : (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = P.natDegree
    · simp only [Q, if_pos h]
      exact ⟨(hmn n).map x, ((hmn n).natDegree_map x).trans h⟩
    · simp only [Q, if_neg h]
      exact ⟨hmon.map x, hmon.natDegree_map x⟩
  have hlim : PolynomialTendsto Q (P.map x) := by
    intro i
    rw [coeff_map]
    refine (hc i).congr' ?_
    filter_upwards [hdeg] with n hn
    simp only [Q, if_pos hn, coeff_map]
  obtain ⟨β, h1, h2, -⟩ := ArtinGalois.Fam.boundedSeqSimpleRootLift_holds B.p P.natDegree Q (P.map x) r hQ hlim hr hr'
  refine ⟨β, ?_, h2⟩
  filter_upwards [h1, hdeg] with n hn hd
  simpa only [Q, if_pos hd] using hn

end ArtinGaloisProofs.NearbyRootPoints
