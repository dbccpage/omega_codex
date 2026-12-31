import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.AvoidingSubsums
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.PlaceClasses
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CharacterStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

variable (q : ℕ)

theorem TEx3Geo_of (hP : CoprimePeriodPlacesExist.{u}) (hFib : DifferenceClassFibresFinite.{u}) (hM : EffectiveDivisorPointRemoval.{u})
    (hB : TorsionFixedOfCoprimePowFixed.{u}) (hG : FrobeniusFixedClassesFinite.{u} q) (hU : PlaceHasUniformizer₂.{u}) :
    FixedClassesGeometricExistence.{u} q := by
  classical
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq hN m₁ r β κ hβ hβ1 hcomm hfix
  have hU' := hU k F hF
  have hT : m₁.T0.Finite := (hG k F hq hk hF g hg m₁).subset (fun x hx => hx.1)
  have hgood : ∀ Z : Set (HPlace k F), Z.Finite → ∃ V, V ∉ Z ∧
      ∃ b : ℕ, 0 < b ∧ b.Coprime (2 * q) ∧ (HPlace.push m₁.pi)^[b] V = V := by
    intro Z hZ
    exact hP q k F hq hk hF m₁.pi m₁.s m₁.s_pos m₁.const m₁.gen m₁.P0 m₁.P0_rat g hg hgq Z hZ
  obtain ⟨P, hPZ, b₀, hb₀, hb₀c, hb₀P⟩ :=
    hgood _ (hT.preimage (abelJacobiClass_inj hF hU' hg hN m₁.P0).injOn)
  have hc₀T : AbelJacobiClass hF m₁.P0 P ∉ m₁.T0 := hPZ
  have hβx : ∀ i, ∃ x : F, (β i).σ x ≠ x := by
    intro i
    rcases Nat.eq_zero_or_pos (κ i) with h0 | hpos
    · exact hβ1 i h0
    · exact exists_map_ne_self_of_constants_pow hq (β i) (κ i) hpos (hβ i)
  obtain ⟨p, hpg, hpI⟩ := exists_subsums_not_mem_of_finite_fibres m₁.T0 hT
    (fun V => ∃ b : ℕ, 0 < b ∧ b.Coprime (2 * q) ∧ (HPlace.push m₁.pi)^[b] V = V) hgood
    (AbelJacobiClass hF m₁.P0 P) hc₀T r
    (fun i V => PicardZero.push placeDegreeAutInvariant_holds (β i) (AbelJacobiClass hF m₁.P0 V) -
      AbelJacobiClass hF m₁.P0 V)
    (fun i s => finite_fibre_push_abelJacobiClass_sub hFib hq hF hg hg2 hN (β i) (κ i) (hβ i) (hβx i) m₁.P0 s)
  have hrep : ∀ x : PicardZero k F, ∃ (D : HDiv k F) (hD : D.deg = 0), Pic0ClassOfDegZero D hD = x := exists_pic0ClassOfDegZero_eq
  choose rep hrd hrc using hrep
  let a : Fin (r + 1) → PicardZero k F := Fin.cons (AbelJacobiClass hF m₁.P0 P) (fun i =>
    PicardZero.push placeDegreeAutInvariant_holds (β i) (AbelJacobiClass hF m₁.P0 (p i)) - AbelJacobiClass hF m₁.P0 (p i))
  let S : Set (PicardZero k F) :=
    {x | (∃ I : Finset (Fin (r + 1)), ∃ t ∈ m₁.T0, x = ∑ j ∈ I, a j + t) ∧ x ≠ 0}
  have hSf : S.Finite := by
    refine ((Set.finite_univ.prod hT).image
      (fun z : Finset (Fin (r + 1)) × PicardZero k F => ∑ j ∈ z.1, a j + z.2)).subset ?_
    rintro x ⟨⟨I, t, ht, rfl⟩, -⟩
    exact ⟨(I, t), ⟨Set.mem_univ _, ht⟩, rfl⟩
  have hC : (rep '' S).Finite := hSf.image rep
  have hCp : ∀ D ∈ rep '' S, D.deg = 0 ∧ D ∉ Prin k F := by
    rintro D ⟨x, hx, rfl⟩
    refine ⟨hrd x, fun hpr => hx.2 ?_⟩
    rw [← hrc x]
    exact (pic0ClassOfDegZero_eq_zero_iff _ _).2 hpr
  obtain ⟨E, bE, hbE, hbEc, hEeff, hEdeg, hLevelThetaFixedPoints, hEL⟩ :=
    hM q k F hq hk hF m₁.pi m₁.s m₁.s_pos m₁.const m₁.gen m₁.P0 m₁.P0_rat g hg hg2 hgq
      (rep '' S) hC hCp
  choose bp hbp hbpc hbpP using hpg
  have hBpos : 0 < bE * b₀ * ∏ i, bp i :=
    Nat.mul_pos (Nat.mul_pos hbE hb₀) (Finset.prod_pos fun i _ => hbp i)
  have hBc : (bE * b₀ * ∏ i, bp i).Coprime (2 * q) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left hbEc hb₀c) (Nat.Coprime.prod_left fun i _ => hbpc i)
  have hdE : bE ∣ bE * b₀ * ∏ i, bp i := Dvd.dvd.mul_right (dvd_mul_right bE b₀) _
  have hd₀ : b₀ ∣ bE * b₀ * ∏ i, bp i := Dvd.dvd.mul_right (dvd_mul_left b₀ bE) _
  have hdp : ∀ i, bp i ∣ bE * b₀ * ∏ i, bp i := fun i =>
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem bp (Finset.mem_univ i)) _
  have hEd := deg_sub_genus_sub_one_smul_single_eq_zero hF E hEdeg m₁.P0
  have heG : Pic0ClassOfDegZero _ hEd ∈ (m₁.pow _ hBpos).G :=
    divisorClass_mem_fixedClasses_pow m₁ g _ hBpos E (iterate_eq_self_of_dvd _ hLevelThetaFixedPoints hdE) hEd
  have hT0 := frobeniusModel_pow_T0_subset hB m₁ (by have := hq.pos; omega) hfix _ hBpos hBc
  have hkey : ∀ x ∈ S, Pic0ClassOfDegZero _ hEd + x ∉ (m₁.pow _ hBpos).W0 g := by
    intro x hx
    have hL := hEL (rep x) ⟨x, hx, rfl⟩
    have h1 := not_W0 (m₁.pow _ hBpos) g E (rep x) hEd (hrd x) hL
    rwa [hrc x] at h1
  refine ⟨_, hBpos, hBc, Pic0ClassOfDegZero _ hEd, AbelJacobiClass hF m₁.P0 P,
    fun i => AbelJacobiClass hF m₁.P0 (p i), heG,
    abelJacobiClass_mem_G_of_periodic hF m₁ _ hBpos P (iterate_eq_self_of_dvd _ hb₀P hd₀),
    fun i => abelJacobiClass_mem_G_of_periodic hF m₁ _ hBpos (p i) (iterate_eq_self_of_dvd _ (hbpP i) (hdp i)), ?_, ?_⟩
  · intro t ht
    constructor
    · intro hW
      by_contra ht0
      exact hkey t ⟨⟨∅, t, hT0 ht, by simp⟩, ht0⟩ hW
    · rintro rfl
      rw [add_zero]
      exact pic0ClassOfDegZero_mem_W0_of_frobenius_fixed (m₁.pow _ hBpos) g E hEeff hEd heG
  · intro I hI t ht
    have hsum := hpI I hI
    rw [add_assoc]
    refine hkey _ ⟨⟨I, t, hT0 ht, rfl⟩, ?_⟩
    intro h0
    apply hsum
    have h1 : ∑ j ∈ I, a j = -t := eq_neg_of_add_eq_zero_left h0
    rw [h1]
    exact T0_neg m₁ (hT0 ht)

end O
end PadicSections
