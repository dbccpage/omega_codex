import Gln.ForMathlib.Modular.Galois.CentralCurve
import Gln.ForMathlib.Combinatorics.SymmDiffClosed
import Gln.ForMathlib.Modular.Galois.JInvariantPoles
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Modular NumberField Module Real IntermediateField
open scoped MatrixGroups Classical

namespace SerreUniformityTheory

structure SmallImagePoint (p : ℕ) [Fact p.Prime] where
  five_le : 5 ≤ p
  P : ℍ
  nonCM : HasNoComplexMultiplication P
  isCentral : IsCentral (jInvariant P)
  isIntegral : IsIntegral ℚ (jInvariant P)
  not_ker_det_le : ¬GeneralLinearGroup.det.ker ≤ galoisImage p P

namespace SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p)

instance : NumberField ℚ⟮jInvariant S.P⟯ where
  to_finiteDimensional := adjoin.finiteDimensional S.isIntegral

noncomputable def conjugates : Finset ℍ := Finset.univ.image fun e : ℚ⟮jInvariant S.P⟯ →+* ℂ ↦
  Function.surjInv jInvariant_surjective (e (AdjoinSimple.gen ℚ _))

theorem card_conjugates_le {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {j : F}
    (hj : algebraMap F ℂ j = jInvariant S.P) : S.conjugates.card ≤ finrank ℚ F := by
  grw [conjugates, Finset.card_image_le, Finset.card_univ, Embeddings.card,
    adjoin.finrank S.isIntegral, ← hj, minpoly.algebraMap_eq (algebraMap F ℂ).injective,
    minpoly.natDegree_le]

theorem exists_conjugate (σ : ℂ ≃+* ℂ) : ∃ Q : S.conjugates, σ (jInvariant S.P) = jInvariant Q := by
  let e := (σ : ℂ →+* ℂ).comp (algebraMap ℚ⟮jInvariant S.P⟯ ℂ)
  exact ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩, by simp [e, Function.surjInv_eq]⟩

theorem jInvariant_injOn : Set.InjOn jInvariant (S.conjugates : Set ℍ) := by
  simp +contextual [Set.InjOn, conjugates, Function.surjInv_eq]

variable (Q : S.conjugates)

theorem isConjugate : ∃ σ : ℂ ≃+* ℂ, σ (jInvariant S.P) = jInvariant Q := by
  obtain ⟨e, -, eq⟩ := Finset.mem_image.1 Q.2
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_eq (algebraMap _ ℂ) e
  exact ⟨σ, by simp [← eq, Function.surjInv_eq, ← hσ]⟩

theorem nonCM_conjugate : HasNoComplexMultiplication Q := S.nonCM.conj (S.isConjugate Q).choose_spec

noncomputable def isogenyGenerator : MatInt :=
  ((S.nonCM_conjugate Q).exists_generatesIsogenies S.P).choose

theorem generatesIsogenies : GeneratesIsogenies (S.isogenyGenerator Q) Q S.P :=
  ((S.nonCM_conjugate Q).exists_generatesIsogenies _).choose_spec

section Level

variable (N : ℕ) [NeZero N]

noncomputable def levelField : IntermediateField ℚ ℂ :=
  adjoin ℚ (.range fun f : arithmeticModularFunctions N ↦ f.1 1 S.P)

theorem finrank_levelField_le : FiniteDimensional ℚ (S.levelField N) ∧
    finrank ℚ (S.levelField N) ≤ S.conjugates.card * N ^ 4 := by
  let values (x : ℍ × MatMod N) (f : arithmeticModularFunctions N) := f.1 x.2 x.1
  let pairs : Finset (ℍ × MatMod N) := S.conjugates ×ˢ .univ
  have mem (σ : ℂ ≃+* ℂ) : σ • values (S.P, 1) ∈ pairs.image values := by
    obtain ⟨Q, hQ⟩ := S.exists_conjugate σ
    obtain ⟨Y, hY⟩ : ∃ Y : MatMod N, IsGaloisMatrix σ S.P Q Y := exists_isGaloisMatrix hQ N
    have moved : σ • values (S.P, 1) = values (Q, Y) := funext fun f ↦ by
      simpa [values] using! hY.map_apply f.2 1
    rw [moved]
    exact Finset.mem_image_of_mem _ (by simp [pairs])
  obtain ⟨finite, le_card⟩ := finrank_adjoin_le_card_of_forall_smul_mem ℚ mem
  refine ⟨finite, ?_⟩
  calc finrank ℚ (S.levelField N) ≤ (pairs.image values).card := le_card
    _ ≤ pairs.card := Finset.card_image_le
    _ = S.conjugates.card * Nat.card (MatMod N) := by simp [pairs]
    _ = S.conjugates.card * N ^ 4 := by
        rw [show Nat.card (MatMod N) = Nat.card (Fin 2 → Fin 2 → ZMod N) from rfl]
        simp [← pow_mul]

instance : NumberField (S.levelField N) where
  to_finiteDimensional := (S.finrank_levelField_le N).1

variable {N}

noncomputable def value (f : arithmeticModularFunctions N) : S.levelField N :=
  ⟨f.1 1 S.P, subset_adjoin _ _ ⟨f, rfl⟩⟩

theorem exists_isGaloisMatrix_of_embedding (τ : S.levelField N →ₐ[ℚ] ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (Q : S.conjugates) (Y : MatMod N),
      IsGaloisMatrix σ S.P Q Y ∧ ∀ f, τ (S.value f) = f.1 Y Q := by
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_eq (algebraMap _ ℂ) τ.toRingHom
  obtain ⟨Q, hQ⟩ := S.exists_conjugate σ
  obtain ⟨Y, hY⟩ := exists_isGaloisMatrix hQ N
  exact ⟨σ, Q, Y, hY, fun f ↦ (hσ _).symm.trans (by simpa using! hY.map_apply f.2 1)⟩

theorem eq_val_of_value {τ : S.levelField N →ₐ[ℚ] ℂ} (fixes : ∀ f, τ (S.value f) = f.1 1 S.P) :
    τ = val _ := adjoin_algHom_ext ℚ <| by
  rintro _ ⟨f, rfl⟩
  exact fixes f

noncomputable def lambdaField : IntermediateField ℚ ℂ := ℚ⟮modularLambda S.P⟯

theorem lambdaField_le (even : 2 ∣ N) : S.lambdaField ≤ S.levelField N := by
  obtain ⟨f, hf, f_eq⟩ := exists_apply_eq_mul_modularLambda even
  have mem : f 1 S.P ∈ S.levelField N := (S.value ⟨f, hf⟩).2
  have lam_eq : modularLambda S.P = f 1 S.P / ((6 * N) ^ 12 : ℕ) := by simp [f_eq, NeZero.ne N]
  rw [lambdaField, adjoin_simple_le_iff, lam_eq]
  exact div_mem mem (_root_.natCast_mem ..)

end Level

instance : NumberField S.lambdaField where
  to_finiteDimensional := .of_injective (inclusion (S.lambdaField_le dvd_rfl)).toLinearMap
    (inclusion_injective (S.lambdaField_le dvd_rfl))

theorem finrank_le {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {j : F}
    (hj : algebraMap F ℂ j = jInvariant S.P) : finrank ℚ S.lambdaField ≤ 16 * finrank ℚ F := by
  grw [finrank_le_of_le_right (S.lambdaField_le dvd_rfl), (S.finrank_levelField_le 2).2,
    S.card_conjugates_le hj, mul_comm]
  rfl

noncomputable def lambda : S.lambdaField := AdjoinSimple.gen ℚ _

theorem map_lambda : algebraMap _ ℂ S.lambda = modularLambda S.P := rfl

theorem map_legendreJ_lambda : algebraMap _ ℂ (legendreJ S.lambda) = jInvariant S.P := by
  rw [map_legendreJ, S.map_lambda, legendreJ_modularLambda]

theorem lambda_mul_ne_zero : S.lambda * (S.lambda - 1) ≠ 0 := by
  simpa only [← map_ne_zero (algebraMap S.lambdaField ℂ), map_mul, map_sub, map_one,
    S.map_lambda] using modularLambda_mul_ne_zero S.P

def IsIsogenousConjugate (Q : S.conjugates) : Prop := IsIsogeny (S.isogenyGenerator Q) Q S.P

noncomputable def isogenyDegree : ℕ := (S.isogenyGenerator Q).det.natAbs

def HasSmallIsogeny (Q : S.conjugates) : Prop :=
  S.IsIsogenousConjugate Q ∧ S.isogenyDegree Q ^ 2 ≤ p ^ 3

noncomputable def smallIsogenyCount : ℕ := Finset.card {Q | S.HasSmallIsogeny Q}

section Degree

variable {S Q} {Q' : S.conjugates}

theorem exists_eq_sq_mul_isogenyDegree {d : ℕ}
    (link : IsIsogenousInDegree d (jInvariant Q) (jInvariant S.P)) :
    S.IsIsogenousConjugate Q ∧ ∃ k, d = k ^ 2 * S.isogenyDegree Q := by
  obtain ⟨Y, hY, det_Y⟩ := link rfl rfl
  obtain ⟨k, rfl⟩ := S.generatesIsogenies Q Y hY
  exact ⟨(S.generatesIsogenies Q).isIsogeny hY, k.natAbs,
    by simpa [isogenyDegree, Int.natAbs_mul, -zsmul_eq_mul] using congrArg Int.natAbs det_Y.symm⟩

variable (hQ : S.IsIsogenousConjugate Q)
include hQ

theorem IsIsogenousConjugate.coe_isogenyDegree :
    S.isogenyDegree Q = (S.isogenyGenerator Q).det := Int.natAbs_of_nonneg hQ.1.le

theorem IsIsogenousConjugate.isogenyDegree_ne_zero : S.isogenyDegree Q ≠ 0 :=
  Int.natAbs_ne_zero.2 hQ.1.ne'

theorem IsIsogenousConjugate.le_isogenyDegree
    (singular : (reduce p (S.isogenyGenerator Q)).det = 0) : p ≤ S.isogenyDegree Q := by
  rw [det_reduce, ← hQ.coe_isogenyDegree, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at singular
  exact Nat.le_of_dvd hQ.isogenyDegree_ne_zero.bot_lt singular

variable (hQ' : S.IsIsogenousConjugate Q')
include hQ'

theorem IsIsogenousConjugate.isIsogenousInDegree_mul : IsIsogenousInDegree
    (S.isogenyDegree Q * S.isogenyDegree Q' : ℕ) (jInvariant Q) (jInvariant Q') := by
  simpa [hQ.coe_isogenyDegree, hQ'.coe_isogenyDegree] using
    (IsIsogeny.isIsogenousInDegree hQ).trans (IsIsogeny.isIsogenousInDegree hQ').symm

theorem IsIsogenousConjugate.eq_of_isSquare_mul
    (square : IsSquare (S.isogenyDegree Q * S.isogenyDegree Q')) : Q = Q' := by
  obtain ⟨⟨σ, hσ⟩, ρ, hρ⟩ := And.intro (S.isConjugate Q) (S.isConjugate Q')
  obtain ⟨a, ha⟩ := square
  have link : IsIsogenousInDegree (a ^ 2) (σ (jInvariant S.P)) (ρ (jInvariant S.P)) := by
    simpa [hσ, hρ, ha, sq] using hQ.isIsogenousInDegree_mul hQ'
  exact Subtype.ext (S.jInvariant_injOn Q.2 Q'.2 (by rw [← hσ, ← hρ, S.isCentral.map_eq_map link]))

theorem IsIsogenousConjugate.exists_isSquare_mul : ∃ R, S.IsIsogenousConjugate R ∧
    IsSquare (S.isogenyDegree Q * S.isogenyDegree Q' * S.isogenyDegree R) := by
  obtain ⟨⟨σ, hσ⟩, ρ, hρ⟩ := And.intro (S.isConjugate Q) (S.isConjugate Q')
  obtain ⟨R, hR⟩ := S.exists_conjugate (σ.trans ρ.symm)
  have link : IsIsogenousInDegree (S.isogenyDegree Q * S.isogenyDegree Q' : ℕ) (jInvariant R)
      (jInvariant S.P) := by
    simpa [← hσ, ← hρ, ← hR] using (hQ.isIsogenousInDegree_mul hQ').map ρ.symm
  obtain ⟨linked, k, eq⟩ := exists_eq_sq_mul_isogenyDegree link
  exact ⟨R, linked, k * S.isogenyDegree R, by grind⟩

end Degree

open Finset in
theorem smallIsogenyCount_le_mul {T E : ℝ} (hT : ∀ d : ℕ, d ^ 2 ≤ p ^ 3 → #d.divisors ≤ T)
    (hE : 0 ≤ E) (hK : finrank ℚ S.lambdaField ≤ E ^ 8) : S.smallIsogenyCount ≤ T ^ 4 * E := by
  let s : Finset S.conjugates := {Q | S.IsIsogenousConjugate Q}
  let d := S.isogenyDegree
  have mem {Q} : Q ∈ s ↔ S.IsIsogenousConjugate Q := mem_filter_univ Q
  have ne_zero (Q) (hQ : Q ∈ s) : d Q ≠ 0 := (mem.1 hQ).isogenyDegree_ne_zero
  have closed : ∀ Q ∈ s, ∀ Q' ∈ s, ∃ R ∈ s, IsSquare (d Q * d Q' * d R) := by
    intro Q hQ Q' hQ'
    simpa only [mem] using (mem.1 hQ).exists_isSquare_mul (mem.1 hQ')
  have distinct : ∀ Q ∈ s, ∀ Q' ∈ s, IsSquare (d Q * d Q') → Q = Q' :=
    fun Q hQ Q' hQ' ↦ (mem.1 hQ).eq_of_isSquare_mul (mem.1 hQ')
  have card_le : #s ≤ E ^ 8 :=
    calc (#s : ℝ) ≤ #S.conjugates := by simpa using card_le_univ s
      _ ≤ finrank ℚ S.lambdaField := mod_cast S.card_conjugates_le S.map_legendreJ_lambda
      _ ≤ E ^ 8 := hK
  have few_divisors (Q) (small : S.HasSmallIsogeny Q) : Q ∈ s ∧ #(d Q).divisors ≤ T :=
    ⟨mem.2 small.1, hT _ small.2⟩
  calc (S.smallIsogenyCount : ℝ) ≤ #{Q ∈ s | #(d Q).divisors ≤ T} :=
        mod_cast card_le_card fun Q hQ ↦ mem_filter.2 (few_divisors Q (mem_filter.1 hQ).2)
    _ ≤ T ^ 4 * E := card_filter_card_divisors_le ne_zero closed distinct T hE card_le

noncomputable def poleModulus : ℕ :=
  (exists_jInvariant_integral_away_log_le S.map_legendreJ_lambda S.not_ker_det_le).choose

theorem poleModulus_spec : S.poleModulus ≠ 0 ∧
    (∀ O : ValuationSubring ℂ, O.valuation S.poleModulus = 1 → jInvariant S.P ∈ O) ∧
    log S.poleModulus ≤ finrank ℚ S.lambdaField / p *
    (3 * absLogHeight₁ (jInvariant S.P) + (14 * log p + 76)) :=
  (exists_jInvariant_integral_away_log_le S.map_legendreJ_lambda S.not_ker_det_le).choose_spec

noncomputable def badModulus : ℕ :=
  12 * p * S.poleModulus * ∏ Q with S.HasSmallIsogeny Q, S.isogenyDegree Q

instance : NeZero S.badModulus := ⟨by
  simpa [badModulus, S.poleModulus_spec.1, NeZero.ne p, Finset.prod_eq_zero_iff]
    using fun _ _ hQ ↦ hQ.1.isogenyDegree_ne_zero⟩

theorem mul_dvd_badModulus : 12 * p ∣ S.badModulus := (dvd_mul_right ..).mul_right _

theorem two_dvd_badModulus : 2 ∣ S.badModulus := .trans (by omega) S.mul_dvd_badModulus

theorem dvd_badModulus : p ∣ S.badModulus := dvd_of_mul_left_dvd S.mul_dvd_badModulus

theorem HasSmallIsogeny.dvd_badModulus {S : SmallImagePoint p} {Q} (hQ : S.HasSmallIsogeny Q) :
    4 * S.isogenyDegree Q ∣ S.badModulus :=
  mul_dvd_mul ⟨3 * p * S.poleModulus, by ring⟩ (Finset.dvd_prod_of_mem _ (by simpa))

section Good

variable {O : ValuationSubring ℂ} (unit : O.valuation S.badModulus = 1)
include unit

theorem valuation_six_mul_badModulus : O.valuation (6 * S.badModulus) = 1 := by
  have six_dvd : 6 ∣ S.badModulus := .trans (by omega) S.mul_dvd_badModulus
  simpa [unit] using O.valuation.map_natCast_eq_one_of_dvd six_dvd unit

theorem jInvariant_mem : jInvariant S.P ∈ O :=
  S.poleModulus_spec.2.1 O
    (O.valuation.map_natCast_eq_one_of_dvd ((dvd_mul_left ..).mul_right _) unit)

theorem jInvariant_conjugate_mem : jInvariant Q ∈ O := by
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  exact hσ ▸ S.jInvariant_mem (O := O.comap σ)
    ((O.isEquiv_valuation_comap _).eq_one_iff_eq_one.2 (by simpa))

end Good

noncomputable def referenceHeight : ℝ :=
  absLogHeight₁ (jInvariant S.P) + (1 + log p) ^ 2 + log S.badModulus

theorem referenceHeight_nonneg : 0 ≤ S.referenceHeight := by
  unfold referenceHeight
  positivity [absLogHeight₁_nonneg (jInvariant S.P)]

theorem log_badModulus_le : log S.badModulus ≤ 12 * (1 + S.smallIsogenyCount) * (1 + log p) +
    finrank ℚ S.lambdaField / p * (79 * S.referenceHeight) := by
  obtain ⟨pole_ne, -, log_pole_le⟩ := S.poleModulus_spec
  have le : S.badModulus ≤ 12 * p * S.poleModulus * (p ^ 3) ^ S.smallIsogenyCount :=
    Nat.mul_le_mul_left _ <| Finset.prod_le_pow_card _ _ _ fun Q hQ ↦
      (Nat.le_self_pow two_ne_zero _).trans (Finset.mem_filter.1 hQ).2.2
  have pole_le : log S.poleModulus ≤ finrank ℚ S.lambdaField / p * (79 * S.referenceHeight) := by
    grw [log_pole_le, referenceHeight]
    gcongr
    nlinarith [absLogHeight₁_nonneg (jInvariant S.P), log_natCast_nonneg S.badModulus,
      log_natCast_nonneg p]
  calc _ ≤ log 12 + log p + log S.poleModulus + S.smallIsogenyCount * (3 * log p) := by
        have pos := NeZero.pos S.badModulus
        grw [le]
        simp [log_mul, pole_ne, NeZero.ne p]
    _ ≤ _ := by
        grw [pole_le, log_le_self (x := 12) (by norm_num)]
        nlinarith [log_natCast_nonneg p, S.smallIsogenyCount.cast_nonneg (α := ℝ)]

open arithmeticModularFunctions

noncomputable instance : Algebra S.lambdaField (S.levelField S.badModulus) :=
  (inclusion (S.lambdaField_le S.two_dvd_badModulus)).toAlgebra

variable (O : ValuationSubring ℂ)

structure IsCongruentIsogeny (X : MatInt) (R : ℍ) : Prop where
  isIsogeny : IsIsogeny X Q R
  isCongruent : IsCongruent O S.badModulus (1, R) (1, S.P)
  exists_isGaloisMatrix : ∃ σ, IsGaloisMatrix σ Q S.P (reduce S.badModulus X)

def congruentValues (d : ℕ) : Set ℂ :=
  {y | y ≠ modularLambda S.P ∧
    ∃ Q X R, modularLambda R = y ∧ S.IsCongruentIsogeny Q O X R ∧ X.det ≤ d}

variable {S Q O} {d : ℕ} (unit : O.valuation S.badModulus = 1)
include unit

theorem exists_mem_congruentValues {σ Y B z} (hY : IsGaloisMatrix σ S.P Q Y) (hB : IsIsogeny B Q z)
    (le : B.det ≤ d) (near : IsCongruent O S.badModulus (reduce _ B * Y, z) (1, S.P))
    (ne : ¬∀ f ∈ arithmeticModularFunctions S.badModulus, f (reduce _ B * Y) z = f 1 S.P) :
    ∃ R, modularLambda R ∈ S.congruentValues O d ∧
      ∀ f ∈ arithmeticModularFunctions S.badModulus, f (reduce _ B * Y) z = f 1 R := by
  have root (r : ZMod S.badModulus) : ZMod.stdAddChar r ^ S.badModulus = 1 := by
    simp [← AddChar.map_nsmul_eq_pow]
  have det_eq : (reduce _ B * Y).det = 1 := ZMod.injective_stdAddChar <|
    O.valuation.eq_of_pow_eq_one_of_map_sub_lt_one unit (root _) (root _)
      (by simpa only [det_one] using near _ stdAddChar_det_mem)
  obtain ⟨g, hg⟩ :=
    exists_reduce_eq (M := (reduce _ B * Y).adjugate) (by simp [det_adjugate, det_eq])
  have cancel : reduce _ g * (reduce _ B * Y) = 1 := by simp [hg, adjugate_mul, det_eq]
  have same (f) (hf : f ∈ arithmeticModularFunctions S.badModulus) :
      f (reduce _ B * Y) z = f 1 (g • z) := by rw [← cancel, apply_smul hf]
  have image : S.IsCongruentIsogeny Q O (g * B) (g • z) :=
    { isIsogeny := (isIsogeny_coe g z).mul hB
      isCongruent f hf := by simpa only [same f hf] using near f hf
      exists_isGaloisMatrix := ⟨σ.symm, by
        simpa only [reduce_mul, inv_eq_left_inv ((mul_assoc ..).trans cancel)] using hY.symm⟩ }
  refine ⟨g • z, ⟨fun eq ↦ ne fun f hf ↦ ?_, Q, g * B, _, rfl, image, by simpa⟩, same⟩
  obtain ⟨γ, hγ, smul_eq⟩ : ∃ γ : SL(2, ℤ), reduce _ γ = 1 ∧ γ • g • z = S.P :=
    IsCongruent.exists_smul_eq S.two_dvd_badModulus (S.valuation_six_mul_badModulus unit)
      (by simp [IsCongruent]) image.isCongruent (S.jInvariant_mem unit) S.nonCM eq
  rw [same f hf, ← apply_smul hf 1 γ, hγ, one_mul, smul_eq]

theorem apply_mem_congruentValues {τ : S.levelField S.badModulus →ₐ[ℚ] ℂ}
    (ne : τ ≠ val _) (near : ∀ f, O.valuation (τ (S.value f) - S.value f) < 1) :
    τ (algebraMap _ _ S.lambda) ∈ S.congruentValues O 1 := by
  obtain ⟨σ, Q, Y, hY, conj : ∀ f, τ (S.value f) = f.1 Y Q⟩ :=
    S.exists_isGaloisMatrix_of_embedding τ
  have distinct : ¬∀ f ∈ arithmeticModularFunctions S.badModulus, f Y Q = f 1 S.P := fun same ↦
    ne (S.eq_val_of_value fun f ↦ (conj f).trans (same f f.2))
  have congruent : IsCongruent O S.badModulus (Y, Q) (1, S.P) := fun f hf ↦ by
    simpa only [conj] using! near ⟨f, hf⟩
  obtain ⟨R, mem, same⟩ : ∃ R, modularLambda R ∈ S.congruentValues O 1 ∧
      ∀ f ∈ arithmeticModularFunctions S.badModulus, f Y Q = f 1 R := by
    have identity : IsIsogeny 1 Q Q := ⟨by simp, moebiusAct_one _⟩
    have Y_eq : Y = reduce S.badModulus 1 * Y := by simp [reduce]
    rw [Y_eq] at congruent distinct ⊢
    exact exists_mem_congruentValues unit hY identity (by simp) congruent distinct
  obtain ⟨f, hf, f_eq⟩ := exists_apply_eq_mul_modularLambda S.two_dvd_badModulus
  have value_eq : S.value ⟨f, hf⟩ = (6 * S.badModulus) ^ 12 * algebraMap _ _ S.lambda :=
    Subtype.ext (f_eq S.P)
  have moved : τ (S.value ⟨f, hf⟩) = f 1 R := (conj _).trans (same f hf)
  have lam_eq : τ (algebraMap _ _ S.lambda) = modularLambda R := by
    simpa [value_eq, f_eq, map_ofNat, NeZero.ne S.badModulus] using moved
  rwa [lam_eq]

end SmallImagePoint

end SerreUniformityTheory
