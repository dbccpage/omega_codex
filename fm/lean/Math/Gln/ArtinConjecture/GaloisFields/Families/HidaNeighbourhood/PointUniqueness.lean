import Gln.ArtinConjecture.GaloisFields.Families.HidaNeighbourhood.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.LimitFormula
set_option autoImplicit false
set_option linter.style.haveILetI false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NearbyPoints
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.NearbyPoints
open DworkFamily.St (Ql)

section uq
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c}

omit [CanP] in
theorem eval_pt {T : Type} [CommRing T] (W : Over b T) (y : W.bar →+* Ql B.p) (t : T) (Q : (WeightIwasawaAlgebra D b.c')[X])
    (N : ℕ) (hN : Q.natDegree < N) :
    y (algebraMap W.Z W.bar (aeval (W.ρ t) Q)) = ∑ i ∈ Finset.range N, y (W.bB (Q.coeff i)) * (y (W.bT t)) ^ i := by
  rw [aeval_def, hom_eval₂, hom_eval₂, eval₂_eq_sum_range' _ hN]
  simp only [Over.bB, Over.bT, RingHom.comp_apply]

set_option maxHeartbeats 800000 in
omit [CanP] in
theorem bar_eq {T : Type} [CommRing T] (W : Over b T) (hcz : CharZero (WeightIwasawaAlgebra D b.c')) (t : T)
    (ht : (minpoly (WeightIwasawaAlgebra D b.c') (W.ρ t)).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') W.Z)
    (y1 y2 : W.bar →+* Ql B.p) (hB : y1.comp W.bB = y2.comp W.bB) (hT : y1.comp W.bT = y2.comp W.bT)
    (hne : y1 (algebraMap W.Z W.bar (aeval (W.ρ t) (derivative (minpoly (WeightIwasawaAlgebra D b.c') (W.ρ t))))) ≠ 0) :
    y1 = y2 := by
  obtain ⟨i1, i2, i3⟩ := ArtinGaloisProofs.F11_one.SW_isDomain_isIntegrallyClosed_isNoetherianRing (D := D) b.c'
  haveI : Module.Finite (WeightIwasawaAlgebra D b.c') W.Z := W.fin
  haveI : FaithfulSMul (WeightIwasawaAlgebra D b.c') W.Z := (faithfulSMul_iff_algebraMap_injective _ _).2 W.inj
  have hZ : ∀ z : W.Z, y1 (algebraMap W.Z W.bar z) = y2 (algebraMap W.Z W.bar z) := by
    intro z
    have hz : z ∈ Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range W.ρ) := by rw [W.gen]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨u, rfl⟩ := hx; exact RingHom.congr_fun hT u
    | algebraMap r => exact RingHom.congr_fun hB r
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  refine RingHom.ext fun h => ?_
  obtain ⟨g, -, hg⟩ := ArtinGaloisProofs.F11_one.dual_formula (W.ρ t) ht ((h : W.bar) : FractionRing W.Z) h.2
  have hg' : algebraMap W.Z W.bar (aeval (W.ρ t) (derivative (minpoly (WeightIwasawaAlgebra D b.c') (W.ρ t)))) * h =
      algebraMap W.Z W.bar (aeval (W.ρ t) g) := Subtype.ext hg
  have e1 := congrArg y1 hg'
  have e2 := congrArg y2 hg'
  rw [map_mul] at e1 e2
  rw [hZ (aeval (W.ρ t) (derivative (minpoly (WeightIwasawaAlgebra D b.c') (W.ρ t)))), hZ (aeval (W.ρ t) g), ← e2] at e1
  rw [hZ] at hne
  exact mul_left_cancel₀ hne e1

end uq

set_option maxHeartbeats 800000 in
theorem nearUq : ArtinGalois.Fam.NearbyPoints.ApproximantPointUnique := by
  intro _ hH _ _ _ B D c 𝔊 φ0 𝓕 b Z hZ Zn _ s P polarization_condition χ' y' Fs' hy' hne
  have hS : WeightRingProperties := hH.2.2.1
  have hcz : CharZero (WeightIwasawaAlgebra D b.c') := RingHom.charZero (y'.comp Z.bB)
  obtain ⟨-, -, hlim, hdeg⟩ := polarization_condition
  obtain ⟨f, hf, hl⟩ := hy'.2.2.2.2.1
  set r := P.natDegree with hr
  have hPd : (derivative P).natDegree < r + 1 :=
    lt_of_le_of_lt (natDegree_derivative_le P) (by omega)
  have hval : y' ((derivative P).eval₂ Z.bB (Z.bT (𝓕.π s))) =
      ∑ i ∈ Finset.range (r + 1), y' (Z.bB ((derivative P).coeff i)) * (y' (Z.bT (𝓕.π s))) ^ i := by
    rw [hom_eval₂, eval₂_eq_sum_range' _ hPd]
    simp only [RingHom.comp_apply]
  have hlimv : Tendsto (fun n => ∑ i ∈ Finset.range (r + 1),
      y' (Z.bB ((derivative (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s)))).coeff i)) * (f n (s n)) ^ i) NatHyperfilter₂
      (𝓝 (∑ i ∈ Finset.range (r + 1), y' (Z.bB ((derivative P).coeff i)) * (y' (Z.bT (𝓕.π s))) ^ i)) := by
    refine ArtinGaloisProofs.F11_one.lim_sum (fun i => ?_) (hl s)
    simp only [coeff_derivative, map_mul]
    exact (ArtinGaloisProofs.F11_one.tendsto_approximable_point_of_ultralimit hS hZ hy' (hlim (i + 1))).mul tendsto_const_nhds
  rw [← hval] at hlimv
  filter_upwards [hf, hdeg, hlimv.eventually_ne hne] with n hfn hdn hvn
  intro yn yn' hyn hyn'
  have e1 : yn.comp (Zn n).bT = f n := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS hfn.1 hyn.2 hfn.2
  have e2 : yn'.comp (Zn n).bT = f n := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS hfn.1 hyn'.2 hfn.2
  refine bar_eq (Zn n) hcz (prT D c n s) hdn.1 yn yn' (hyn.1.trans hyn'.1.symm) (e1.trans e2.symm) ?_
  have hmd : (derivative (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s)))).natDegree < r + 1 :=
    lt_of_le_of_lt (natDegree_derivative_le _) (by omega)
  rw [eval_pt (Zn n) yn _ _ (r + 1) hmd]
  have hx : ∀ a, yn ((Zn n).bB a) = y' (Z.bB a) := fun a => RingHom.congr_fun hyn.1 a
  have ht : yn ((Zn n).bT (prT D c n s)) = f n (s n) := RingHom.congr_fun e1 (prT D c n s)
  simp only [hx, ht]
  exact hvn

end ArtinGaloisProofs.NearbyPoints
