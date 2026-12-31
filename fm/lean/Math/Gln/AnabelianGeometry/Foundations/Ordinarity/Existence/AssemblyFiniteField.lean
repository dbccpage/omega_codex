import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CharacterStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.TorsionFinitenessStatement
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FamilyForm
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TorsionWeilPairing
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CommutingPowerFiniteField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

private theorem eq_one_of_eq_mul_self_of_pow_eq_one {k : Type} [Field k] {x : k} {n : ℕ} (hn : 0 < n)
    (h : x = x * x) (hx : x ^ n = 1) : x = 1 := by
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hx
    exact zero_ne_one hx
  exact (mul_left_cancel₀ h0 (h.symm.trans (mul_one x).symm))

private theorem map_autPow_comm_of_comm {k F : Type} [Field k] [Field F] [Algebra k F] (β π : ConstantPreservingAut₃ k F)
    (h : ∀ x, β.σ (π.σ x) = π.σ (β.σ x)) (n : ℕ) (x : F) :
    β.σ ((ConstantPreservingAutPowers.pow π n).σ x) = (ConstantPreservingAutPowers.pow π n).σ (β.σ x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [ConstantPreservingAutPowers.pow_succ_apply, ConstantPreservingAutPowers.pow_succ_apply, h, ih]

variable {q : ℕ} {k F : Type} [Field k] [Field F] [Algebra k F]

private def FixedClassSubgroupFbar (m : FrobeniusModel q k F) : AddSubgroup (PicardZero k F) where
  carrier := m.G
  add_mem' := fun {a b} ha hb => by
    simp only [FrobeniusModel.G, Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb]
  zero_mem' := by simp [FrobeniusModel.G]
  neg_mem' := fun {a} ha => by
    simp only [FrobeniusModel.G, Set.mem_ofPred_eq] at *
    rw [map_neg, ha]

private def EigenTorsionSubgroupFbar (m : FrobeniusModel q k F) : AddSubgroup (PicardZero k F) where
  carrier := m.A
  add_mem' := fun {a b} ha hb => by
    simp only [FrobeniusModel.A, Set.mem_ofPred_eq] at *
    refine ⟨by rw [smul_add, ha.1, hb.1, add_zero], ?_⟩
    rw [map_add, ha.2, hb.2, smul_add]
  zero_mem' := by simp [FrobeniusModel.A]
  neg_mem' := fun {a} ha => by
    simp only [FrobeniusModel.A, Set.mem_ofPred_eq] at *
    refine ⟨by rw [smul_neg, ha.1, neg_zero], ?_⟩
    rw [map_neg, ha.2, smul_neg]

private theorem nsmul_pic0ClassOfDegZero_eq_zero_iff_mem_prin (D : HDiv k F) (hD : D.deg = 0) (n : ℕ) :
    n • Pic0ClassOfDegZero D hD = 0 ↔ n • D ∈ Prin k F := by
  unfold Pic0ClassOfDegZero
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  simp

private theorem push_pic0ClassOfDegZero_eq_nsmul_iff_mem_prin (s : ConstantPreservingAut₃ k F) (D : HDiv k F) (hD : D.deg = 0) (n : ℕ) :
    PicardZero.push placeDegreeAutInvariant_holds s (Pic0ClassOfDegZero D hD) = n • Pic0ClassOfDegZero D hD ↔
      HDiv.push s D - n • D ∈ Prin k F := by
  unfold Pic0ClassOfDegZero PicardZero.push
  rw [QuotientAddGroup.map_mk, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq,
    AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    have := (Prin k F).neg_mem h
    simpa [DegreeZeroDivisors.push, sub_eq_add_neg, add_comm] using this
  · intro h
    have := (Prin k F).neg_mem h
    simpa [DegreeZeroDivisors.push, sub_eq_add_neg, add_comm] using this

theorem eigenclassExistence_of_pairingChar_properties_finiteField (hPrep : FrobeniusPowCommutesFixesTorsion.{0} q) (hGeo : FixedClassesGeometricExistence.{0} q)
    (hSum : CharacterOrthogonalitySum.{0, 0}) (hBc : SemilinearDivisorSubNsmulPrincipal.{0} q) (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite)
    (hTF : PicTorsionFiniteCharZeroOrAlgOverFinite) (hGF : FrobeniusFixedClassesFinite.{0} q) (hNG : FixedPointsCoprimePartOrder.{0})
    (hW : PairingCharBimultiplicative.{0} q) (hK : PairingCharKernel.{0} q) (hBe : PairingCharSemilinearTrivial.{0} q)
    (hcC : CharSumEqEffectiveDivisorSum.{0} q) : EigenclassExistence.{0} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq hnd m₀ r β κ hβ hβ1
  obtain ⟨n, hn, hcomm1, hfix1⟩ := hPrep k F hq hk hF g hg m₀ r β κ hβ
  obtain ⟨b, hb, hbc, e, c₀, c, he, hc₀, hc, hWE, hWI⟩ :=
    hGeo k F hq hk hF g hg hg2 hgq hnd (m₀.pow n hn) r β κ hβ hβ1 hcomm1 hfix1
  set m := (m₀.pow n hn).pow b hb with hm
  have hcomm : ∀ i x, (β i).σ (m.pi.σ x) = m.pi.σ ((β i).σ x) := fun i x =>
    map_autPow_comm_of_comm (β i) (m₀.pow n hn).pi (hcomm1 i) b x
  have hFiniteAdelicSubgroup : m.G.Finite := hGF k F hq hk hF g hg m
  have hN0c : m.N0.Coprime (2 * q) :=
    (hNG (PicardZero k F) m.piP (2 * q) (by have := hq.pos; omega) hFiniteAdelicSubgroup).1
  have hN0pos : 0 < m.N0 := by
    rcases Nat.eq_zero_or_pos m.N0 with h | h
    · exfalso
      rw [h, Nat.coprime_zero_left] at hN0c
      have := hq.two_le
      omega
    · exact h
  have hN0k : (m.N0 : k) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k q] at h
    have h2 : Nat.Coprime m.N0 q := Nat.Coprime.coprime_dvd_right (dvd_mul_left q 2) hN0c
    have h3 := Nat.dvd_gcd h (dvd_refl q)
    rw [Nat.Coprime.gcd_eq_one h2] at h3
    exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
  have hAfin : m.A.Finite := (finite_setOf_nsmul_eq_zero_of_finite_pic0Tors m.N0 (hTF k F (isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hk) hF m.N0 hN0pos hN0k)).subset (fun x hx => hx.1)
  have hbm : ∀ M ∈ m.A, ∀ M' ∈ m.A, ∀ x ∈ m.G, ∀ x' ∈ m.G,
      m.chP (M + M') x = m.chP M x * m.chP M' x ∧ m.chP M (x + x') = m.chP M x * m.chP M x' ∧
        m.chP M x ^ m.N0 = 1 := by
    intro M hM M' hM' x hx x' hx'
    obtain ⟨y, hy⟩ := hDiv k F (isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hk) hF m.N0 hN0pos hN0k x
    obtain ⟨_, h2, h3, h4⟩ := hW k F hq hk hF m hFiniteAdelicSubgroup M M' x x' y hM hM' hx hx' hy
    exact ⟨h3, h4, h2⟩
  have h0A : (0 : PicardZero k F) ∈ m.A := (EigenTorsionSubgroupFbar m).zero_mem
  have h0G : (0 : PicardZero k F) ∈ m.G := (FixedClassSubgroupFbar m).zero_mem
  have hch0 : ∀ x ∈ m.G, m.chP 0 x = 1 := fun x hx => by
    have h1 := hbm 0 h0A 0 h0A x hx x hx
    exact eq_one_of_eq_mul_self_of_pow_eq_one hN0pos (by simpa using h1.1) h1.2.2
  have hchM0 : ∀ M ∈ m.A, m.chP M 0 = 1 := fun M hM => by
    have h1 := hbm M hM M hM 0 h0G 0 h0G
    exact eq_one_of_eq_mul_self_of_pow_eq_one hN0pos (by simpa using h1.2.1) h1.2.2
  set a : Fin (r + 1) → PicardZero k F :=
    Fin.cons c₀ (fun i => PicardZero.push placeDegreeAutInvariant_holds (β i) (c i) - c i) with ha
  have haG : ∀ j, a j ∈ m.G := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [ha] using hc₀
    · have h1 := (hBe k F hq hk hF m hFiniteAdelicSubgroup (β i) (κ i) (hβ i) (hcomm i) 0 h0A (by simp)
        (c i) (hc i)).1
      simp only [ha, Fin.cons_succ]
      exact (FixedClassSubgroupFbar m).sub_mem h1 (hc i)
  obtain ⟨M, hMA, hcM, hMa⟩ := hSum (PicardZero k F) k q (2 * q) hq inferInstance (dvd_mul_left q 2)
    (by have := hq.pos; omega) (EigenTorsionSubgroupFbar m) (FixedClassSubgroupFbar m) m.T0 (m.W0 g) m.N0 m.chP
    hAfin hFiniteAdelicSubgroup (fun x => Iff.rfl) rfl (fun M hM => hM.1) (fun x hx => hx.1)
    (fun M hM M' hM' x hx => (hbm M hM M' hM' x hx x hx).1)
    (fun M hM x hx x' hx' => (hbm M hM M hM x hx x' hx').2.1)
    hch0 hchM0 (fun x hx hx1 => hK k F hq hk hF m hFiniteAdelicSubgroup x hx hx1) e (r + 1) a he haG hWE hWI
  obtain ⟨⟨Md, hMd0⟩, hMd⟩ := QuotientAddGroup.mk_surjective M
  have hMd' : Md.deg = 0 := hMd0
  have hcl : Pic0ClassOfDegZero Md hMd' = M := hMd
  subst hcl
  set Mc := Pic0ClassOfDegZero Md hMd' with hMc
  have hMA' : Mc ∈ m.A := hMA
  have hN0M : m.N0 • Mc = 0 := hMA'.1
  have hfin : IsOfFinAddOrder Mc := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m.N0, hN0pos, hN0M⟩
  have hNpos : 0 < addOrderOf Mc := hfin.addOrderOf_pos
  have hNdvd : addOrderOf Mc ∣ m.N0 := addOrderOf_dvd_of_nsmul_eq_zero hN0M
  have hMne : Mc ≠ 0 := by
    intro h0
    apply hMa 0
    rw [h0]
    exact hch0 _ (haG 0)
  have hN1 : 1 < addOrderOf Mc := by
    rcases Nat.lt_or_ge 1 (addOrderOf Mc) with h | h
    · exact h
    · exfalso
      exact hMne (AddMonoid.addOrderOf_eq_one_iff.mp (by omega))
  refine ⟨m, addOrderOf Mc, Md, hMd', hN1, Nat.Coprime.coprime_dvd_left hNdvd hN0c,
    (nsmul_pic0ClassOfDegZero_eq_zero_iff_mem_prin Md hMd' _).mp (addOrderOf_nsmul_eq_zero Mc), ?_,
    (push_pic0ClassOfDegZero_eq_nsmul_iff_mem_prin m.pi Md hMd' m.Q).mp hMA'.2, hMA', ?_, ?_⟩
  · intro j hj1 hj2 hP
    exact nsmul_ne_zero_of_lt_addOrderOf hj1.ne' hj2 ((nsmul_pic0ClassOfDegZero_eq_zero_iff_mem_prin Md hMd' j).mpr hP)
  · rw [hcC k F hq hk hF g hg m hFiniteAdelicSubgroup Md hMd' hMA']
    exact hcM
  · rintro i f hf0 hfd ⟨h, hh⟩
    have hP := hBc k F (β i) (κ i) (addOrderOf Mc) Md f h hNpos hf0 hfd hh
    have hpush : PicardZero.push placeDegreeAutInvariant_holds (β i) Mc = (q ^ κ i) • Mc :=
      (push_pic0ClassOfDegZero_eq_nsmul_iff_mem_prin (β i) Md hMd' _).mpr hP
    have h1 := (hBe k F hq hk hF m hFiniteAdelicSubgroup (β i) (κ i) (hβ i) (hcomm i) Mc hMA' hpush (c i)
      (hc i)).2
    apply hMa i.succ
    simp only [ha, Fin.cons_succ]
    exact h1

end O
end PadicSections
