import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.SingleBreak
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.Reduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.IrreducibilityCriterion
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff gal_le IsDeRhamWithHodgeTateWeights same_smul)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem pow_sub_mem' {P : Ideal Zb} {a b : Zb} (n : ℕ) (h : a - b ∈ P) : a ^ n - b ^ n ∈ P := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow a b n
  rw [hc]; exact P.mul_mem_right _ h

theorem dec_mem' {P : Ideal Zb} {g : AbsGaloisRat} (hg : g ∈ DecompositionGroupAt P) {a : Zb} (h : a ∈ P) : g • a ∈ P := by
  have : g • a ∈ g • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]; exact h
  rwa [CharactersWithLocalConditions.mem_Dec.1 hg] at this

theorem act_pow {k : Fld} (hk : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) {g : AbsGaloisRat}
    (hg : g ∈ AutomorphyLiftingStatement.loc k P) (x : Zb) : ∃ m : ℕ, g • x - x ^ m ∈ P := by
  have : NumberField k := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob k P
  have hx : IsIntegral ℚ (x : Qb) := Algebra.IsIntegral.isIntegral _
  have fN : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(x : Qb)}) :=
    IntermediateField.adjoin.finiteDimensional hx
  obtain ⟨a, σ, u, hσ, -, hu, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hk hP hφ _ fN g hg
  have hux : u • x = x := Subtype.ext (CharactersWithLocalConditions.mem_Gal_adjoin.1 hu)
  have h1 := CharactersWithLocalConditions.mem_Ine.1 hσ.1 (φ ^ a • x)
  have h2 := Ideal.Quotient.eq.1 ((CharactersWithLocalConditions.frob_pow hφ a x).trans (map_pow _ _ _).symm)
  refine ⟨Nat.card (NumberField.RingOfIntegers k ⧸ P.under (NumberField.RingOfIntegers k)) ^ a, ?_⟩
  rw [mul_smul, mul_smul, hux, ← sub_add_sub_cancel _ (φ ^ a • x)]
  exact add_mem h1 h2

theorem commutator_mem_inertia_of_mem_loc {k : Fld} (hk : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) {g h : AbsGaloisRat}
    (hg : g ∈ AutomorphyLiftingStatement.loc k P) (hh : h ∈ AutomorphyLiftingStatement.loc k P) : g * h * g⁻¹ * h⁻¹ ∈ Ine P := by
  refine CharactersWithLocalConditions.mem_Ine.2 fun x => ?_
  have key : ∀ y : Zb, (g * h) • y - (h * g) • y ∈ P := fun y => by
    obtain ⟨m, hm⟩ := act_pow hk hP hg y
    obtain ⟨n, hn⟩ := act_pow hk hP hh y
    have a1 : g • (h • y) - (y ^ m) ^ n ∈ P := by
      have e1 := dec_mem' hg.1 hn
      rw [smul_sub, smul_pow'] at e1
      simpa using add_mem e1 (pow_sub_mem' n hm)
    have a2 : h • (g • y) - (y ^ n) ^ m ∈ P := by
      have e1 := dec_mem' hh.1 hm
      rw [smul_sub, smul_pow'] at e1
      simpa using add_mem e1 (pow_sub_mem' m hn)
    have := P.sub_mem a1 a2
    rw [mul_smul, mul_smul]
    rwa [← pow_mul, ← pow_mul, mul_comm n m, sub_sub_sub_cancel_right] at this
  have := key ((g⁻¹ * h⁻¹) • x)
  rw [← mul_smul, ← mul_smul, show h * g * (g⁻¹ * h⁻¹) = 1 by group, one_smul,
    show g * h * (g⁻¹ * h⁻¹) = g * h * g⁻¹ * h⁻¹ by group] at this
  exact this

theorem notSame {F : Fld} {Q P₀ : Ideal Zb} {q : ℕ} (hq : (q : Zb) ∈ Q) (h0 : (q : Zb) ∉ P₀) : ¬ LieOverSamePlace F Q P₀ := by
  intro h
  apply h0
  have e : algebraMap (NumberField.RingOfIntegers F) Zb (q : NumberField.RingOfIntegers F) = (q : Zb) :=
    map_natCast _ q
  have : (q : NumberField.RingOfIntegers F) ∈ Q.under (NumberField.RingOfIntegers F) := by
    rw [Ideal.under, Ideal.mem_comap, e]; exact hq
  rw [h, Ideal.under, Ideal.mem_comap, e] at this
  exact this

theorem gl_one_pow_apply (x : GL (Fin 1) (Ql p)) (n : ℕ) : (x ^ n).val 0 0 = (x.val 0 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem near_mul {x y : Ql p} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have hx1 : ‖x‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hx.le le_rfl)
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hx)
  rw [norm_mul]
  calc ‖x‖ * ‖y - 1‖ ≤ 1 * ‖y - 1‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hy

theorem off_p (S : InductionData p d2) (P₀ : Ideal Zb) (h : P₀ ∈ S.B) : (p : Zb) ∉ P₀ := (S.dih.ram P₀ h).2.1

structure InducingCharacterPair (S : InductionData p d2) (d3 : I3 p d1 d2) (w : (Qb →+* Ql p) → ℤ) where
  ψ₁ : Rep p 1
  χ : Rep p 1
  h1 : IsCharacterWithWeights d2.E S.InducingField d3.j w ψ₁
  cr1 : ∀ P, Over p P → ∀ j' : Qb →+* Ql p, Ind j' P → IsCrystallineRep (localGaloisSubgroup j' S.InducingField P) (pullbackToLocalGalois j' ψ₁)
  χr : IsRep S.InducingField χ
  χp : ∃ a : ℕ, ∀ g ∈ Gal S.InducingField, χ g ^ p ^ a = 1
  χc : ∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∀ g ∈ Gal S.InducingField, χ (c' * g * c') = (χ g)⁻¹
  χu : ∀ P : Ideal Zb, P.IsMaximal → (∀ P₀ ∈ S.B, ¬ LieOverSamePlace d2.kp P P₀) → ∀ g ∈ Ine P ⊓ Gal S.InducingField, χ g = 1
  χm : ∀ P : Ideal Zb, P.IsMaximal → (∃ P₀ ∈ S.B, LieOverSamePlace d2.kp P P₀) →
    ∃ g ∈ DecompositionGroupAt P ⊓ Gal d2.k, ∃ h ∈ DecompositionGroupAt P ⊓ Gal S.InducingField, χ (g * h * g⁻¹) ≠ χ h

namespace InducingCharacterPair
variable {S : InductionData p d2} {d3 : I3 p d1 d2} {w : (Qb →+* Ql p) → ℤ} (X : InducingCharacterPair S d3 w)

def ψ₀ : Rep p 1 := mulR X.ψ₁ X.χ

theorem isRep_inducingCharacter : IsRep S.InducingField X.ψ₀ := isRep_mulR X.h1.1 X.χr

theorem norm_inducingCharacter_sub_one_lt : ∀ g ∈ Gal S.InducingField, ‖(X.ψ₀ g).val 0 0 - 1‖ < 1 := fun g hg => by
  rw [ψ₀, mulR_val]
  obtain ⟨a, ha⟩ := X.χp
  have hc : ((X.χ g).val 0 0) ^ p ^ a = 1 := by
    rw [← gl_one_pow_apply, ha g hg]; simp
  exact near_mul (X.h1.2.1 g hg) (near_of_root hc)

theorem inducingCharacter_complexConj_eq_inv : ∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → ∀ g ∈ Gal S.InducingField, X.ψ₀ (c' * g * c') = (X.ψ₀ g)⁻¹ := fun c hc g hg => by
  simp only [ψ₀, mulR]
  rw [X.h1.2.2.2.1 c hc g hg, X.χc c hc g hg, mul_inv_rev, gl_one_mul_comm₃]


theorem χ_p {Q : Ideal Zb} (hQ : Over p Q) : ∀ g ∈ Ine Q ⊓ Gal S.InducingField, X.χ g = 1 :=
  X.χu Q hQ.1 fun P₀ h => notSame hQ.2 (off_p S P₀ h)

theorem crystalline_inducingCharacter : ∀ Q j, Over p Q → Ind j Q → IsCrystallineRep (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j X.ψ₀) := fun Q j hQ hj =>
  (twist S.finiteDimensional_inducingField hj X.χr (X.χ_p hQ)).1 (X.cr1 Q hQ j hj)

theorem hodgeTate_inducingCharacter : ∀ Q j, Ind j Q → (∀ x ∈ d2.E, j x = d3.j x) →
    IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j S.InducingField Q) (pullbackToLocalGalois j X.ψ₀) fun γ => {-(w ((γ : Ql p →+* Ql p).comp j))} := fun Q j hj e => by
  have hQ := ind_max (ctx p) hj
  obtain ⟨-, -, -, -, -, ht⟩ := X.h1.2.2.2.2 Q hQ j hj e
  have d := (ctx p).law.cris_dR _ _ _ (X.cr1 Q hQ j hj)
  have T := twist S.finiteDimensional_inducingField hj X.χr (X.χ_p hQ) (ψ := X.ψ₁)
  exact ⟨T.2.1 d, fun γ => T.2.2 γ _ d (ht γ)⟩

theorem unr0 {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q) (hB : ∀ P₀ ∈ S.B, ¬ LieOverSamePlace d2.kp Q P₀) :
    ∀ g ∈ Ine Q ⊓ Gal S.InducingField, X.ψ₀ g = 1 := fun g hg => by
  simp only [ψ₀, mulR]
  rw [X.h1.2.2.1 Q hQ hp g hg, X.χu Q hQ hB g hg, one_mul]

end InducingCharacterPair
end ArtinGaloisProofs.B3tau
