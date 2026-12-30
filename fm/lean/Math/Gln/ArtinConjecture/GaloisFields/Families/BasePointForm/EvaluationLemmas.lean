import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.Statement
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.FiniteExtensionIntegers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.TrivialEvaluation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OffPSatakeIntegrality
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep IsRep)

theorem map_charpolyRev {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (g : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    M.charpolyRev.map g = (M.map g).charpolyRev := by
  unfold Matrix.charpolyRev
  rw [← coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | hne <;> simp [Matrix.one_apply, *]

theorem coeff_charpolyRev_mem {R : Type} [CommRing R] {n : ℕ} (O : Subring R) (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, M i j ∈ O) (k : ℕ) : M.charpolyRev.coeff k ∈ O := by
  have e : M = (Matrix.of fun i j => (⟨M i j, h i j⟩ : O)).map O.subtype := by ext i j; rfl
  rw [e, ← map_charpolyRev, coeff_map]
  exact (_ : O).2

theorem det_mem {R : Type} [CommRing R] {n : ℕ} (O : Subring R) (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  have e : M = (Matrix.of fun i j => (⟨M i j, h i j⟩ : O)).map O.subtype := by ext i j; rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (_ : O).2

theorem esymm_map {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (a : Multiset R) (i : ℕ) :
    g (a.esymm i) = (a.map g).esymm i := by
  simp [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map, Function.comp_def,
    map_multiset_prod]

theorem prod_coeff {R : Type} [CommRing R] (s : Multiset R) (i : ℕ) :
    ((s.map fun t => 1 - C t * X).prod).coeff i = (-1) ^ i * s.esymm i := by
  induction s using Multiset.induction_on generalizing i with
  | empty => cases i <;> simp [Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons t s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
    cases i with
    | zero => simp [ih, Multiset.esymm]
    | succ i =>
      rw [coeff_X_mul, ih, ih]
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
        Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
      ring

variable {B : Base}

theorem esymm_hp (a : Multiset ℂ) (i : ℕ) :
    B.iC.symm (a.esymm i) = (-1) ^ i * (hp B a).coeff i := by
  have h : hp B a = ((a.map (B.iC.symm : ℂ →+* Ql B.p)).map fun t => 1 - C t * X).prod := by
    rw [Multiset.map_map]; rfl
  rw [h, prod_coeff, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_mul, ← esymm_map]
  rfl

theorem closed_Oof (c : Coef B) : IsClosed (Oof B c.Ep : Set (Ql B.p)) := by
  have := c.fin
  exact (ArtinGaloisProofs.F8R_O.compact_Oof c.Ep).isClosed

theorem lift_level {O S G : Type} [CommRing O] [CommRing S] [CommGroup G] [TopologicalSpace G] (T : Subring S)
    (f : ArtinSoluble.Iwasawa O G →+* S) (ho : ∀ o : O, f (algebraMap O (ArtinSoluble.Iwasawa O G) o) ∈ T)
    (hg : ∀ g : G, f (ArtinSoluble.Iwasawa.of O g) ∈ T) (U : OpenSubgroup G) (z : ArtinSoluble.Iwasawa.Level O U) :
    ∃ y : ArtinSoluble.Iwasawa O G, ArtinSoluble.Iwasawa.proj U y = z ∧ f y ∈ T := by
  induction z using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    refine ⟨algebraMap O (ArtinSoluble.Iwasawa O G) a * ArtinSoluble.Iwasawa.of O g, ?_, ?_⟩
    · rw [map_mul, AlgHom.commutes]
      change algebraMap O (MonoidAlgebra O (G ⧸ U.toSubgroup)) a * MonoidAlgebra.single (g : G ⧸ U.toSubgroup) 1 = _
      simp [MonoidAlgebra.coe_algebraMap]
    · rw [map_mul]; exact mul_mem (ho a) (hg g)
  | add x y hx hy =>
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨a + b, map_add _ _ _, by rw [map_add]; exact add_mem ha hb⟩

theorem closure_mem {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] (T : Subring (Ql B.p))
    (hT : IsClosed (T : Set (Ql B.p))) (f : ArtinSoluble.Iwasawa O G →+* Ql B.p)
    (ho : ∀ o : O, f (algebraMap O (ArtinSoluble.Iwasawa O G) o) ∈ T) (hg : ∀ g : G, f (ArtinSoluble.Iwasawa.of O g) ∈ T)
    (hk : ∀ k : ℕ, ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f x‖ ≤ ((B.p : ℝ)⁻¹) ^ k)
    (x : ArtinSoluble.Iwasawa O G) : f x ∈ T := by
  rw [← SetLike.mem_coe, ← hT.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one hε (show ((B.p : ℝ)⁻¹) < 1 from
    inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt))
  obtain ⟨U, hU⟩ := hk k
  obtain ⟨y, hy, hm⟩ := lift_level T f ho hg U (ArtinSoluble.Iwasawa.proj U x)
  refine ⟨f y, hm, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact (hU _ (by rw [map_sub, hy, sub_self])).trans_lt hk'

set_option maxHeartbeats 800000 in
theorem ext_mem {D : Datum B} {c : Coef B} {χ : Arith D} (hμ : χ.μ = 1) {f : WeightIwasawaAlgebra D c →+* Ql B.p} (h : IsIwasawaCharacterExtension χ f)
    (x : WeightIwasawaAlgebra D c) : f x ∈ Oof B c.Ep :=
  closure_mem (O := c.O) (G := WeightGroup D) (Oof B c.Ep) (closed_Oof c) f (fun o => (h.1 o).symm ▸ o.2)
    (fun g => by
      have e : (χ.μ g : Ql B.p) = 1 := by rw [hμ]; rfl
      exact ((h.2.1 g).trans e).symm ▸ one_mem _)
    h.2.2 x

set_option maxHeartbeats 800000 in
theorem scalar_evaluation_mem_integers {D : Datum B} {c : Coef B} {χ : Arith D} (hμ : χ.μ = 1) (hδ : χ.δ = 1) {n : ℕ}
    {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (h : EvS χ n f) (s : LevelWeightDiamondAlgebra D c n) : f s ∈ Oof B c.Ep := by
  change f (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s) ∈ _
  induction (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s) using MonoidAlgebra.induction_linear with
  | zero => rw [show f (0 : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) = 0 from map_zero f]; exact zero_mem _
  | add x y hx hy => exact (map_add f x y) ▸ add_mem hx hy
  | single d x =>
    have e : (MonoidAlgebra.single d x : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) =
        algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x * LevelWeightDiamondAlgebra.of D c d := by
      change _ = algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) x * MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) d
      simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.of_apply]
    rw [e, map_mul, h.2 d, hδ, MonoidHom.one_apply, Units.val_one, mul_one]
    exact ext_mem hμ h.1 x

theorem sqrt_pow (q : ℕ) (m : ℕ) (hm : Even m) : ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ m = (q : ℂ) ^ (m / 2) := by
  obtain ⟨k, rfl⟩ := hm
  rw [← two_mul, pow_mul, show 2 * k / 2 = k by omega, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  simp

end ArtinGaloisProofs.OffPSatakeIntegrality
