import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.ConjugateSelfDual
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data
open scoped Classical Pointwise

noncomputable section

namespace ArtinGaloisProofs.PolarizedExtensionReduction

theorem frob_pow {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] (h : k ≤ k') {P : Ideal Zb}
    [P.IsMaximal] {f : ℕ} (hf : qN k' P = qN k P ^ f) {φ : AbsGaloisRat} (hφ : IsFrob k' P φ) :
    ∃ φ₀, IsFrob k P φ₀ ∧ (φ₀ ^ f)⁻¹ * φ ∈ Ine P ⊓ Gal k := by
  obtain ⟨φ₀, h₀⟩ := WeilDeligneTheory.ex_frob k P
  refine ⟨φ₀, h₀, ?_⟩
  have w : φ ∈ WeilDeligneTheory.WW k P := WeilDeligneTheory.weilGroup_le_of_le h (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
  have d : WeilDeligneTheory.deg k P φ = f := by
    rw [WeilDeligneTheory.deg_sub h hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, mul_one]
  have := WeilDeligneTheory.frob_dec h₀ w
  rw [d, zpow_natCast] at this
  exact this

theorem gal_sup {F F' : Fld} {g : AbsGaloisRat} (h : g ∈ Gal F) (h' : g ∈ Gal F') : g ∈ Gal (F ⊔ F') := by
  rw [Gal, IntermediateField.fixingSubgroup_sup]
  exact ⟨h, h'⟩

theorem gal_le {F F' : Fld} (h : F ≤ F') {g : AbsGaloisRat} (hg : g ∈ Gal F') : g ∈ Gal F :=
  IntermediateField.fixingSubgroup_antitone h hg

theorem mem_gal {F : Fld} {g : AbsGaloisRat} : g ∈ Gal F ↔ ∀ x ∈ F, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff _ _

theorem real_sup {F F' : Fld} (h : TotReal F) (h' : TotReal F') : TotReal (F ⊔ F') := fun c hc =>
  mem_gal.1 (gal_sup (mem_gal.2 (h c hc)) (mem_gal.2 (h' c hc)))

theorem cyc_fd (n : ℕ) (hn : 0 < n) : FiniteDimensional ℚ (cyc n) := by
  have hf : {z : Qb | z ^ n = 1}.Finite :=
    (Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hn (1 : Qb))).subset fun z hz => by
      simp only [Set.mem_ofPred_eq] at hz ⊢
      simp [hz]
  have := hf.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsIntegral.isIntegral (R := ℚ) x)

theorem samePl_mono {k k' : Fld} (h : k ≤ k') {P P' : Ideal Zb} (e : LieOverSamePlace k' P P') : LieOverSamePlace k P P' := by
  unfold LieOverSamePlace at e ⊢
  ext x
  have hx : algebraMap (NumberField.RingOfIntegers k') Zb
      (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x)
      = algebraMap (NumberField.RingOfIntegers k) Zb x := Subtype.ext rfl
  rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, ← hx, ← Ideal.mem_comap, ← Ideal.mem_comap]
  exact SetLike.ext_iff.1 e _

section data

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)

include d9 in
theorem F_facts : TotReal d9.F ∧ FiniteDimensional ℚ d9.F := by
  have r2 : TotReal d7.s2 := d7.st2.1.2.2.2.1
  have r3 : TotReal d7.s3 := d7.st3.1.2.2.2.1
  have f2 : FiniteDimensional ℚ d7.s2 := d7.st2.1.2.1
  have f3 : FiniteDimensional ℚ d7.s3 := d7.st3.1.2.1
  have fQ := d1.fdQ
  have key : ∀ i ≤ d9.m, TotReal (d9.t i) ∧ FiniteDimensional ℚ (d9.t i) := by
    intro i hi
    induction i with
    | zero =>
      rw [d9.tower.1, I7.frakKPlus]
      exact ⟨real_sup (real_sup r2 r3) d1.real, inferInstance⟩
    | succ i _ =>
      have h := (d9.tower.2 i hi).1
      exact ⟨h.2.2.2.1, h.2.1⟩
  exact key _ le_rfl

theorem K_fd : FiniteDimensional ℚ d9.K := by
  have := (F_facts d9).2
  have := d1.fdL
  have := cyc_fd p (Fact.out : p.Prime).pos
  show FiniteDimensional ℚ (d1.L ⊔ d2.k ⊔ d9.F ⊔ cyc p : Fld)
  infer_instance

theorem finiteDimensional_Mt₂ : FiniteDimensional ℚ d6.Mt := by
  obtain ⟨F1, hF1, hc⟩ := d6.cont
  let N : Fld := d2.kp ⊔ F1 ⊔ sqrtF (d2.l1 : ℚ)
  have hle : Gal N ≤ Gal d6.Mt := by
    intro g hg
    have hkp := gal_le (le_sup_left.trans le_sup_left) hg
    refine (d6.hMt g).2 ⟨hkp, ?_, ?_⟩
    · have h0 : d6.c 1 = 0 := by
        simpa [I2.ω, quad] using d6.cocyc 1 (one_mem _) 1 (one_mem _)
      have := hc 1 (one_mem _) g (gal_le (le_sup_right.trans le_sup_left) hg)
      rwa [one_mul, h0] at this
    · have := mem_gal.1 (gal_le le_sup_right hg) (ArtinGalois.Data.sq (d2.l1 : ℚ))
        (IntermediateField.mem_adjoin_simple_self ℚ _)
      simp [I2.ω, quad, this]
  have h : d6.Mt ≤ N := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup N, IntermediateField.le_iff_le]
    exact hle
  have hN : FiniteDimensional ℚ N := inferInstance
  exact Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion h).injective

theorem E_le_K : d2.E ≤ d9.K :=
  le_sup_left.trans (le_sup_left.trans (le_sup_right.trans (le_sup_left.trans le_sup_left)))

theorem F_le_K : d9.F ≤ d9.K := le_sup_right.trans le_sup_left

theorem k_le_K : d2.k ≤ d9.K := le_sup_right.trans (le_sup_left.trans le_sup_left)

theorem δ_mem_K : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d9.K :=
  E_le_K d9 (IntermediateField.mem_adjoin_simple_self ℚ _)

theorem adjoin_sqrt_neg_le_sup : ArtinGalois.Lift.kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F ≤ d2.k ⊔ d9.F :=
  sup_le le_sup_right (IntermediateField.adjoin_simple_le_iff.2
    (le_sup_left (a := d2.k) ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k)
      (IntermediateField.mem_adjoin_simple_self ℚ _))))

include d9 in
theorem cc_facts {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) :
    c ∈ Gal d9.F ∧ c (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) ≠ ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∧ c * c = 1 := by
  refine ⟨mem_gal.2 ((F_facts d9).1 c hc), fun h => ?_, ArtinGaloisProofs.InducedConjugateSelfDual.cc_sq hc⟩
  have hq : (0 : ℚ) < d2.q1 := Nat.cast_pos.2 d2.prime.1.pos
  have h2 := ArtinGaloisProofs.InducedHodgeTateWeightStep.cc_neg hc (neg_lt_zero.2 hq)
  rw [h, CharZero.eq_neg_self_iff] at h2
  have hs : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ^ 2 = algebraMap ℚ Qb (-(d2.q1 : ℚ)) :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ two_pos)
  rw [h2, zero_pow two_ne_zero, eq_comm, FaithfulSMul.algebraMap_eq_zero_iff] at hs
  linarith

theorem smallV (d8 : I8 d7) : SmallV d8 d8.Pv := by
  refine ⟨d8.hPv.1, ?_, d8.hPv.2.2⟩
  have h1 : LieOverSamePlace d7.kk d8.Pv d7.fv := d8.hPv.2.1
  have hk : d2.k ≤ d7.kk := le_sup_left
  exact (samePl_mono hk h1).trans d7.hfv.2

end data

end ArtinGaloisProofs.PolarizedExtensionReduction
