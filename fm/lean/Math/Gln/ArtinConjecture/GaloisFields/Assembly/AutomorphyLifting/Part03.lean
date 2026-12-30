import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.QuadraticCompositumBaseField
open DworkFamily.St
open ArtinGalois.Data hiding sq

theorem sqrt_rat_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = (a : Qb) := by
  simpa [ArtinGalois.Data.sq] using Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem sq_mem (a : ℚ) : ArtinGalois.Data.sq a ∈ sqrtF a :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

theorem sq_mul_mem (a b : ℚ) (F : Fld) (ha : ArtinGalois.Data.sq a ∈ F) (hb : ArtinGalois.Data.sq b ∈ F) : ArtinGalois.Data.sq (a * b) ∈ F := by
  have h : ArtinGalois.Data.sq (a * b) ^ 2 = (ArtinGalois.Data.sq a * ArtinGalois.Data.sq b) ^ 2 := by
    rw [mul_pow, sqrt_rat_sq, sqrt_rat_sq, sqrt_rat_sq]; push_cast; rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e <;> rw [e]
  · exact mul_mem ha hb
  · exact neg_mem (mul_mem ha hb)

theorem real_of_sq (φ : Qb →+* ℂ) (x : Qb) (a : ℚ) (ha : 0 ≤ a) (h : x ^ 2 = (a : Qb)) :
    (starRingEnd ℂ) (φ x) = φ x := by
  have h1 : φ x ^ 2 = ((Real.sqrt (a : ℝ) : ℝ) : ℂ) ^ 2 := by
    rw [← map_pow, h, map_ratCast, ← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast ha)]
    norm_cast
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e | e <;> rw [e] <;> simp

theorem mod8 (q n : ℕ) (h : (q : ZMod (8 * n)) = -1) : q % 8 = 7 := by
  have h1 := congrArg (ZMod.castHom (Dvd.intro n rfl : 8 ∣ 8 * n) (ZMod 8)) h
  rw [map_natCast, map_neg, map_one] at h1
  have h2 : (q : ZMod 8) = ((7 : ℕ) : ZMod 8) := by rw [h1]; decide
  simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff q 7 8).1 h2

theorem not_square_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : ¬ IsSquare (p * q) := by
  rintro ⟨r, hr⟩
  have hpr : p ∣ r := (or_self_iff).1 (hp.dvd_mul.1 ⟨q, hr.symm⟩)
  obtain ⟨s, rfl⟩ := hpr
  have : p ∣ q := ⟨s * s, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hr]; ring)⟩
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 this)

variable {d1 : I1} (d : I2 d1)

theorem m1 : ArtinGalois.Data.sq (-(d.q1 : ℚ)) ∈ d.k :=
  (le_sup_left.trans le_sup_left : d.E ≤ d.k) (sq_mem _)

theorem m2 : ArtinGalois.Data.sq (-(d.q2 : ℚ)) ∈ d.k :=
  (le_sup_right.trans le_sup_left : sqrtF (-(d.q2 : ℚ)) ≤ d.k) (sq_mem _)

theorem m3 : ArtinGalois.Data.sq ((d.l1 : ℚ) * d.l2) ∈ d.k :=
  (le_sup_right : sqrtF ((d.l1 : ℚ) * d.l2) ≤ d.k) (sq_mem _)

theorem kPlus_le_of_plus {F : CharactersWithLocalConditions.Fld} [NumberField d.k] (h : AutomorphicRepresentationsGL.Plus F d.k) : d.kp ≤ F := by
  refine sup_le ?_ ?_ <;> refine IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 ((h.2.2 _).2 ⟨?_, fun φ => ?_⟩))
  · simpa using sq_mul_mem _ _ d.k (m1 d) (m2 d)
  · exact real_of_sq φ _ _ (by positivity) (sqrt_rat_sq _)
  · exact m3 d
  · exact real_of_sq φ _ _ (by positivity) (sqrt_rat_sq _)

theorem base (hd : d.Claims) [NumberField.IsCMField d.k] : AutomorphicTensorProduct.Base d.k := by
  obtain ⟨F, hF⟩ := AutomorphicRepresentationsGL.La.ex_plus (k := d.k) inferInstance (Or.inr inferInstance)
  refine ⟨(BaseChangeAndInduction.Q.unramifiedCM_iff_inertia_le hF).2 fun P hP g hg => ?_, d.E, ?_, le_sup_left.trans le_sup_left,
    ⟨d.l1 * d.l2, ArtinGalois.Data.sq ((d.l1 : ℚ) * d.l2), ?_, m3 d, ?_⟩, d.q1, ArtinGalois.Data.sq (-(d.q1 : ℚ)), ?_, sq_mem _, ?_⟩
  · obtain ⟨gI, gF⟩ := Subgroup.mem_inf.1 hg
    have gk : g ∈ DworkFamily.St.Gal d.kp :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 gF x (kPlus_le_of_plus d hF hx)
    have hh := hd.2.2 P hP g ⟨gI, gk⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hh x ((le_sup_left : d.k ≤ d.k') hx)
  · exact ⟨d.q1, ArtinGalois.Data.sq (-(d.q1 : ℚ)), d.prime.1.pos, by rw [sqrt_rat_sq]; push_cast; rfl, rfl⟩
  · refine not_square_mul _ _ d.prime.2.2.1 d.prime.2.2.2 ?_
    have hn := d.distinct
    simp at hn
    tauto
  · rw [sqrt_rat_sq]; push_cast; rfl
  · exact mod8 _ _ d.cong.1
  · rw [sqrt_rat_sq]; push_cast; rfl

end ArtinGaloisProofs.QuadraticCompositumBaseField

theorem ArtinGalois.AutomorphyLiftingGlobalData.quadraticCompositumOfBaseData_holds : ArtinGalois.AutomorphyLiftingGlobalData.QuadraticCompositumOfBaseData := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.QuadraticCompositumOfBaseData
  intro h d1 d2 inst
  exact ArtinGaloisProofs.QuadraticCompositumBaseField.base d2 (h d1 d2)
