import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InertiaOnGenerators
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField DworkFamily.St ArtinGaloisProofs.InertPrimePairs

noncomputable section
namespace ArtinGaloisProofs.InertPrimePairs

theorem cop (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : IsCoprime (p : ℤ) (q : ℤ) :=
  Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)

end ArtinGaloisProofs.InertPrimePairs

namespace ArtinGalois.BNodes2

theorem splitUnramifiedFieldClaims_holds : ArtinGalois.BNodes2.SplitUnramifiedFieldClaims := by
  intro d1 d
  obtain ⟨hq1, hq2, hl1, hl2⟩ := d.cong
  obtain ⟨pq1, pq2, pl1, pl2⟩ := d.prime
  have hd := d.distinct
  have d12 : d.q1 ≠ d.q2 := by intro h; simp [h] at hd
  have d34 : d.l1 ≠ d.l2 := by intro h; simp [h] at hd
  have e1 := dvd_neg_sub_one_of_cast_eq_neg_one _ _ hq1
  have e2 := dvd_neg_sub_one_of_cast_eq_neg_one _ _ hq2
  have e3 := dvd_of_1 _ _ hl1
  have e4 := dvd_of_1 _ _ hl2
  have e34 := dvd_mul_sub_one₂ _ _ _ e3 e4
  have h4n : (4 : ℤ) ∣ ((8 * d.S.prod id : ℕ) : ℤ) := ⟨2 * ((d.S.prod id : ℕ) : ℤ), by simp only [Nat.cast_mul, Nat.cast_ofNat]; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l hl P hPm hlP g hg σ x hx
    have hg' : g • P = P := hg
    have hl4 : 4 * (l : ℤ) ∣ ((8 * d.S.prod id : ℕ) : ℤ) := by
      rcases Finset.mem_insert.1 hl with rfl | h
      · exact ⟨((d.S.prod id : ℕ) : ℤ), by simp only [Nat.cast_mul, Nat.cast_ofNat]; ring⟩
      · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem id h
        refine ⟨2 * (k : ℤ), ?_⟩
        rw [show d.S.prod id = l * k from hk]
        simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have hlP' : ((l : ℤ) : Zb) ∈ P := by rw [Int.cast_natCast]; exact hlP
    have hP := hPm.isPrime
    refine mem_fixedPreimage_iff.1 (k'_le d (ConjugateFixedField g σ) ?_ ?_ ?_ ?_ hx)
    · exact sqrtField_le_fixedPreimage g σ _ (gen_split g P hP hg' _ (-(d.q1 : ℤ)) l _ (by push_cast; ring) e1 hl4 hlP')
    · exact sqrtField_le_fixedPreimage g σ _ (gen_split g P hP hg' _ (-(d.q2 : ℤ)) l _ (by push_cast; ring) e2 hl4 hlP')
    · exact sqrtField_le_fixedPreimage g σ _ (gen_split g P hP hg' _ ((d.l1 : ℤ) * d.l2) l _ (by push_cast; ring) e34 hl4 hlP')
    · exact sqrtField_le_fixedPreimage g σ _ (gen_split g P hP hg' _ (d.l1 : ℤ) l _ (by push_cast; ring) e3 hl4 hlP')
  · haveI := d1.fdL
    haveI hQ : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
    haveI : Normal ℚ (IntermediateField.normalClosure ℚ d1.L Qb) := normalClosure.normal ℚ d1.L Qb
    haveI : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ d1.L Qb) := inferInstance
    haveI : IsGalois ℚ (IntermediateField.normalClosure ℚ d1.L Qb) := ⟨⟩
    have hfix : (IntermediateField.normalClosure ℚ d1.L Qb ⊓ d.k').fixingSubgroup = ⊤ := by
      refine ArtinSoluble.Cheb.minkowski (InfiniteGalois.fixingSubgroup_isClosed _) (fun v g hg => ?_)
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      obtain ⟨hxN, hxk⟩ := IntermediateField.mem_inf.1 hx
      have hPm : v.ideal.IsMaximal := v.isMaximal
      have hg' : g ∈ Ine v.ideal := hg
      show g x = x
      by_cases hr : (d.q1 : Zb) ∈ v.ideal ∨ (d.q2 : Zb) ∈ v.ideal ∨ (d.l1 : Zb) ∈ v.ideal ∨
          (d.l2 : Zb) ∈ v.ideal
      · obtain ⟨r, hrL, hrP⟩ : ∃ r ∈ [d.q1, d.q2, d.l1, d.l2], (r : Zb) ∈ v.ideal := by
          rcases hr with h | h | h | h
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
        have hU := d.unr r hrL v.ideal hPm hrP g hg'
        have hN : IntermediateField.normalClosure ℚ d1.L Qb ≤ ConjugateFixedField g 1 := by
          refine le_trans (IntermediateField.normalClosure_def'' (F := ℚ) (L := Qb) d1.L).le ?_
          refine iSup_le fun σ => ?_
          intro y hy
          obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
          exact hU σ z hz
        exact mem_fixedPreimage_iff.1 (hN hxN)
      · push Not at hr
        obtain ⟨n1, n2, n3, n4⟩ := hr
        have hk : d.k' ≤ ConjugateFixedField g 1 := by
          refine k'_le d _ ?_ ?_ ?_ ?_
          · refine sqrtField_le_fixedPreimage g 1 _ (gen_inert g _ hg' _ (-(d.q1 : ℤ)) (by push_cast; ring) (h4n.trans e1) ?_)
            push_cast; rwa [neg_mem_iff]
          · refine sqrtField_le_fixedPreimage g 1 _ (gen_inert g _ hg' _ (-(d.q2 : ℤ)) (by push_cast; ring) (h4n.trans e2) ?_)
            push_cast; rwa [neg_mem_iff]
          · refine sqrtField_le_fixedPreimage g 1 _ (gen_inert g _ hg' _ ((d.l1 : ℤ) * d.l2) (by push_cast; ring)
              (h4n.trans e34) ?_)
            push_cast
            intro h
            rcases hPm.isPrime.mem_or_mem h with h | h
            · exact n3 h
            · exact n4 h
          · refine sqrtField_le_fixedPreimage g 1 _ (gen_inert g _ hg' _ (d.l1 : ℤ) (by push_cast; ring) (h4n.trans e3) ?_)
            push_cast; exact n3
        exact mem_fixedPreimage_iff.1 (hk hxk)
    have hbot : IntermediateField.normalClosure ℚ d1.L Qb ⊓ d.k' = ⊥ := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.normalClosure ℚ d1.L Qb ⊓ d.k'), hfix,
        ← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]
    exact (IntermediateField.LinearDisjoint.of_inf_eq_bot hbot).finrank_sup
  · intro P hPm g hg x hx
    obtain ⟨hgI, hgk⟩ := Subgroup.mem_inf.1 hg
    have hkp : ∀ y ∈ d.kp, g y = y := fun y hy => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgk y hy
    have t1 : g (ArtinGalois.Data.sq ((d.q1 : ℚ) * d.q2)) = ArtinGalois.Data.sq ((d.q1 : ℚ) * d.q2) :=
      hkp _ (by unfold ArtinGalois.Data.I2.kp; exact le_sup_left (a := ArtinGalois.Data.sqrtF ((d.q1 : ℚ) * d.q2)) (sqrt_mem_sqrtField _))
    have t2 : g (ArtinGalois.Data.sq ((d.l1 : ℚ) * d.l2)) = ArtinGalois.Data.sq ((d.l1 : ℚ) * d.l2) :=
      hkp _ (by unfold ArtinGalois.Data.I2.kp; exact le_sup_right (b := ArtinGalois.Data.sqrtF ((d.l1 : ℚ) * d.l2)) (sqrt_mem_sqrtField _))
    have c12 := (cop _ _ pq1 pq2 d12).neg_neg
    have c21 := (cop _ _ pq2 pq1 (Ne.symm d12)).neg_neg
    have c34 := cop _ _ pl1 pl2 d34
    have hP : P ≠ ⊤ := hPm.ne_top
    have hk : d.k' ≤ ConjugateFixedField g 1 := by
      refine k'_le d _ ?_ ?_ ?_ ?_
      · exact sqrtField_le_fixedPreimage g 1 _ (gen_pair g P hP hgI _ (-(d.q2 : ℚ)) _ (-(d.q1 : ℤ)) (-(d.q2 : ℤ))
          (by push_cast; ring) (by push_cast; ring) (by ring) (h4n.trans e1) (h4n.trans e2) c12 t1)
      · exact sqrtField_le_fixedPreimage g 1 _ (gen_pair g P hP hgI _ (-(d.q1 : ℚ)) _ (-(d.q2 : ℤ)) (-(d.q1 : ℤ))
          (by push_cast; ring) (by push_cast; ring) (by ring) (h4n.trans e2) (h4n.trans e1) c21 t1)
      · exact sqrtField_le_fixedPreimage g 1 _ t2
      · exact sqrtField_le_fixedPreimage g 1 _ (gen_pair g P hP hgI _ (d.l2 : ℚ) _ (d.l1 : ℤ) (d.l2 : ℤ)
          (by push_cast; ring) (by push_cast; ring) rfl (h4n.trans e3) (h4n.trans e4) c34 t2)
    exact mem_fixedPreimage_iff.1 (hk hx)

end ArtinGalois.BNodes2
