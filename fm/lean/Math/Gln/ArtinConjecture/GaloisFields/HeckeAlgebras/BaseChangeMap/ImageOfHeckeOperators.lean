import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.IwasawaMapLimit
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.SymmetricFunctionsOfPowers
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.NonAbelianNotEisenstein
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_T
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base}

def dd (B : Base) (i : ℕ) : ℕ := i * B.b - i * (i - 1) / 2

theorem half_le {i : ℕ} (hi : i ≤ 2 * B.b + 1) : i * (i - 1) / 2 ≤ i * B.b := by
  refine Nat.div_le_of_le_mul ?_
  rw [← mul_assoc, mul_comm 2 i, mul_assoc]
  exact Nat.mul_le_mul_left i (by omega)

theorem two_mul_normalizingExponent {i : ℕ} (hi : i ≤ 2 * B.b + 1) : 2 * dd B i = i * (2 * B.b + 1 - i) := by
  rw [dd, Nat.mul_sub, Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd]
  rcases i with _ | i
  · simp
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ hi)
    rw [ht, Nat.add_sub_cancel, show i + t + 1 - (i + 1) = t by omega, Nat.sub_eq_iff_eq_add]
    · have : 2 * ((i + 1) * B.b) = (i + 1) * (i + t) := by rw [← ht]; ring
      rw [this]; ring
    · have : 2 * ((i + 1) * B.b) = (i + 1) * (i + t) := by rw [← ht]; ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem normalizingExponent_rank_eq_zero (D : Datum B) : dd B D.N = 0 := by
  have h := two_mul_normalizingExponent (B := B) (i := 2 * B.b + 1) le_rfl
  simp only [Nat.sub_self, mul_zero] at h
  rw [show D.N = 2 * B.b + 1 from B.hp]
  omega

variable (D D' : Datum B) (c : Coef B)

def qT (n : ℕ) (w : PlaceOutsideLevel D n) : AbstractLevelHeckeAlgebra D c n := ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n)

def E (n : ℕ) (w : PlaceOutsideLevel D n) (i : ℕ) : AbstractLevelHeckeAlgebra D c n := Ring.inverse (qT D c n w) ^ dd B i * T D c n w i

theorem E_zero (n : ℕ) (w : PlaceOutsideLevel D n) : E D c n w 0 = 1 := by simp [E, dd, T]

theorem coeff_heckePolynomial_eq_ite_le (n : ℕ) (w : PlaceOutsideLevel D n) (k : ℕ) :
    (LevelHeckePolynomial D c n w).coeff k = if k ≤ D.N then (-1) ^ k * E D c n w k else 0 := by
  rw [LevelHeckePolynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  rcases Nat.lt_or_ge k (D.N + 1) with hk | hk
  · rw [if_pos hk, if_pos (Nat.le_of_lt_succ hk), mul_assoc]
    congr 1
    have h1 : k * (k - 1) / 2 ≤ k * B.b := half_le (by have := B.hp; unfold Datum.N at hk; omega)
    rw [E, ringZPow, dd, qT]
    congr 1
    split_ifs with h
    · have : k * (k - 1) / 2 = k * B.b := by omega
      simp [this]
    · congr 1
      omega
  · rw [if_neg (by omega), if_neg (by omega)]

theorem q_unit (ho : CoefficientRingProperties) (n : ℕ) (w : PlaceOutsideLevel D n) : IsUnit (qT D c n w) := by
  have hO : IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : c.O) := by
    obtain ⟨⟨_, _, -, -, hu, -⟩, -⟩ := ho B c
    refine (hu _).2 ?_
    rw [SubringClass.coe_natCast, ← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (ArtinGaloisProofs.F8E_7a.not_dvd w.1 w.2))
  simpa [qT] using (hO.map (algebraMap c.O (WeightIwasawaAlgebra D c))).map
    ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)))

variable {D D' : Datum B} [CanP] (L : DatumLiesOver D D')

abbrev dn {n : ℕ} (w' : PlaceOutsideLevel D' n) : RamanujanSelberg.Pl D.K := AutomorphicTensorProduct.und (hK L) w'.1

def dg {n : ℕ} (w' : PlaceOutsideLevel D' n) : ℕ := (exists_residueDegree_place_below (hK L) w'.1).choose

def gT {n : ℕ} (w' : PlaceOutsideLevel D' n) (j : Fin D.N) : AbstractLevelHeckeAlgebra D c n :=
  if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (dn L w') then
    ((Ideal.absNorm w'.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) ^ dd B (j.val + 1) *
      MvPolynomial.aeval (fun m : Fin D.N => E D c n ⟨dn L w', h⟩ (m.val + 1)) (pr D.N (dg L w') (j.val + 1))
  else 1

def gI {n : ℕ} (w' : PlaceOutsideLevel D' n) : AbstractLevelHeckeAlgebra D c n :=
  if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (dn L w') then AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr ⟨dn L w', h⟩)) ^ dg L w' else 1

theorem T_inv (n : ℕ) (w : PlaceOutsideLevel D n) : T D c n w D.N * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
  have h0 : 0 < D.N := (Fact.out : B.p.Prime).pos
  rw [T, dif_pos ⟨h0, le_rfl⟩]
  show AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * _ = 1
  refine ((Ideal.Quotient.mk (heckeRelationIdeal D c n)).map_mul _ _).symm.trans ?_
  have h : (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1 :
      MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) ∈ heckeRelationIdeal D c n := Ideal.subset_span (Set.mem_range_self w)
  exact (Ideal.Quotient.eq.2 h).trans (map_one _)

theorem heckeImage_last_mul_inv {n : ℕ} (w' : PlaceOutsideLevel D' n) : gT c L w' (lastIndex₂ D') * gI c L w' = 1 := by
  have h0 : 0 < D.N := (Fact.out : B.p.Prime).pos
  unfold gT gI
  by_cases h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (dn L w')
  · rw [dif_pos h, dif_pos h]
    have hl : (lastIndex₂ D' : Fin D.N).val + 1 = D.N := by
      show D.N - 1 + 1 = D.N
      omega
    rw [hl, normalizingExponent_rank_eq_zero D, pow_zero, one_mul, pr, dif_pos ⟨rfl, h0⟩, map_pow, MvPolynomial.aeval_X]
    show E D c n _ (D.N - 1 + 1) ^ _ * _ = 1
    rw [show D.N - 1 + 1 = D.N by omega, E, normalizingExponent_rank_eq_zero D, pow_zero, one_mul, ← mul_pow, T_inv, one_pow]
  · rw [dif_neg h, dif_neg h, mul_one]

def heckePolynomialRingMap (n : ℕ) : MvPolynomial (Gen D' n) (LevelWeightDiamondAlgebra D' c n) →+* AbstractLevelHeckeAlgebra D c n :=
  MvPolynomial.eval₂Hom ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp (sig c L n))
    (Sum.elim (fun x => gT c L x.1 x.2) fun w' => gI c L w')

theorem relations_le_ker_heckePolynomialRingMap (n : ℕ) : heckeRelationIdeal D' c n ≤ RingHom.ker (heckePolynomialRingMap c L n) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨w', rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_one, sub_eq_zero]
  simp only [heckePolynomialRingMap, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
  exact heckeImage_last_mul_inv c L w'

def tau (n : ℕ) : AbstractLevelHeckeAlgebra D' c n →+* AbstractLevelHeckeAlgebra D c n :=
  Ideal.Quotient.lift (heckeRelationIdeal D' c n) (heckePolynomialRingMap c L n) fun _ h => relations_le_ker_heckePolynomialRingMap c L n h

theorem tau_alg (n : ℕ) (s : LevelWeightDiamondAlgebra D' c n) :
    tau c L n (algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n) s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (sig c L n s) :=
  (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.eval₂Hom_C _ _ s)

theorem tau_T (n : ℕ) (w' : PlaceOutsideLevel D' n) (i : ℕ) (hi : 0 < i) (hiN : i ≤ D.N)
    (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (dn L w')) :
    tau c L n (T D' c n w' i) = ((Ideal.absNorm w'.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D c n) ^ dd B i *
      MvPolynomial.aeval (fun m : Fin D.N => E D c n ⟨dn L w', h⟩ (m.val + 1)) (pr D.N (dg L w') i) := by
  rw [T, dif_pos ⟨hi, hiN⟩]
  refine (Ideal.Quotient.lift_mk _ _ _).trans ((MvPolynomial.eval₂Hom_X' _ _ _).trans ?_)
  simp only [Sum.elim_inl, gT, dif_pos h]
  rw [show i - 1 + 1 = i by omega]

end ArtinGaloisProofs.F8R_T
