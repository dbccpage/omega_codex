import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Contraction
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.HermitianCommutant
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.CongruenceSubgroup
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Reduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.HermitianNorms
section
open Matrix Polynomial NumberField
open scoped Classical
open UnitaryLift (OddUnitaryIndex ixE)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open UnitaryBaseChange.LocalDoubleCosetMatching SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem iwahori_exponent_eq_int (n : ℕ) : (fun a b : OddUnitaryIndex n => if ixE n b < ixE n a then 1 else 0) =
    fun a b => if ((ixE n b : ℕ) : ℤ) < ((ixE n a : ℕ) : ℤ) then 1 else 0 := by
  funext a b; simp only [Fin.lt_def, Nat.cast_lt]

theorem JL_eq_comap_iwahori {w : Pl E} [StarRing (Fv E w)] (n : ℕ) :
    NormCongruenceLevel (s0 n) (fun a b => if ixE n b < ixE n a then 1 else 0) (unif w).val =
      (OrderedIwahoriSubgroup w (fun a : OddUnitaryIndex n => ((ixE n a : ℕ) : ℤ))).comap (tg (s0 n)).toMonoidHom := by
  ext g; rw [iwahori_exponent_eq_int]; exact mem_JL_iff_mem_iwahori

theorem setup_iwahori (hI : ContractionIwahori) {w : Pl E} (hw : AutomorphyLiftingStatement.conjPlace E w = w) (n : ℕ) (τ : OddUnitaryIndex n → (Fv E w)ˣ)
    (t : (PermutedInvolutionMatrix (s0 n) (Fv E w))ˣ) (ht : t.val.m = diagonal fun a => (τ a).val)
    (ν : OddUnitaryIndex n → ℤ) (hν : ∀ a, ν ((s0 n).σ a) = -ν a) (h6 : ∀ a b, ixE n a ≤ ixE n b → ν b ≤ ν a)
    (hinj : ∀ a b, ν a = ν b → a = b)
    (c1 : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (qv w)⁻¹) (b1 : ∀ a b, ν a = ν b → τ a = τ b) :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
    (∀ a b, ν b < ν a → ‖(τ a * (star (τ ((s0 n).σ a)))⁻¹).val‖ *
      ‖((τ b * (star (τ ((s0 n).σ b)))⁻¹)⁻¹).val‖ ≤ (qv w)⁻¹) →
    (∀ a b, ν a = ν b → τ a * (star (τ ((s0 n).σ a)))⁻¹ = τ b * (star (τ ((s0 n).σ b)))⁻¹) →
    Setup (s0 n) (OrderedIwahoriSubgroup w (fun a : OddUnitaryIndex n => ((ixE n a : ℕ) : ℤ))) ν hν τ
      (fun a => τ a * (star (τ ((s0 n).σ a)))⁻¹) t 0 := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
  intro c2 b2
  have hst := star_norm_at_conjFixed_place hw
  have htg : tg (s0 n) t = dgI τ := Units.ext (by rw [toGeneralLinear_val₂, ht]; rfl)
  have bl : ∀ X ∈ weightLeviGL w ν, Blk ν X.val := fun X hX => mem_weightLeviGL.1 hX
  have o1 : ∀ a b : OddUnitaryIndex n, ‖(1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w)) a b‖ ≤ 1 := fun a b => by
    rw [one_apply]; split_ifs <;> simp
  have o1' : ∀ a b : I0 ν, ‖(1 : Matrix (I0 ν) (I0 ν) (Fv E w)) a b‖ ≤ 1 := fun a b => by
    rw [one_apply]; split_ifs <;> simp
  have sub1 : ∀ x y : Fv E w, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun x y hx hy => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy))
  have anti : ∀ a b : OddUnitaryIndex n, ((ixE n a : ℕ) : ℤ) ≤ ((ixE n b : ℕ) : ℤ) → ν b ≤ ν a := fun a b h =>
    h6 a b (by rw [Fin.le_def]; exact_mod_cast h)
  have ho : ∀ a b : OddUnitaryIndex n, ((ixE n b : ℕ) : ℤ) < ((ixE n a : ℕ) : ℤ) →
      ((ixE n ((s0 n).σ a) : ℕ) : ℤ) < ((ixE n ((s0 n).σ b) : ℕ) : ℤ) := fun a b h => by
    rw [ixE_sigma, ixE_sigma]; have := (ixE n a).2; have := (ixE n b).2; omega
  have hs1 : ∀ a b : OddUnitaryIndex n, ν a = 0 → ν b = 0 → a = b := fun a b ha hb => hinj a b (ha.trans hb.symm)
  have low : ∀ (Z : Matrix (I0 ν) (I0 ν) (Fv E w)) (a b : OddUnitaryIndex n),
      ((ixE n b : ℕ) : ℤ) < ((ixE n a : ℕ) : ℤ) → ‖ext ν Z a b‖ ≤ (qv w)⁻¹ := fun Z a b h => by
    have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ h
    rw [ext_apply', dif_neg (fun h' => hab (hs1 a b h'.1 h'.2)), one_apply_ne hab, norm_zero]
    exact inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  refine ⟨hst, htg, normElement_eq_diagonal_of_diagonal _ τ t htg, hI E w (OddUnitaryIndex n) _ ν τ anti c1 b1, hI E w (OddUnitaryIndex n) _ ν _ anti c2 b2,
    fun g h => star_mem_orderedIwahoriSubgroup hst ho h, ?_, ?_, ?_, ?_⟩
  · intro A B C hA hB hC
    obtain ⟨hA1, hA2⟩ := mem_orderedIwahoriSubgroup_iff.1 hA.1
    obtain ⟨hB1, hB2⟩ := mem_orderedIwahoriSubgroup_iff.1 hB.1
    obtain ⟨hC1, hC2⟩ := mem_orderedIwahoriSubgroup_iff.1 hC.1
    refine ⟨threeBlockUnit A B C (bl _ hA.2) (bl _ hB.2) (bl _ hC.2) (bl _ (inv_mem hA.2)) (bl _ (inv_mem hB.2))
      (bl _ (inv_mem hC.2)), mem_orderedIwahoriSubgroup_iff.2 ⟨mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩, fun a b h => ?_⟩, rfl⟩
    · exact threeBlockMatrix_entry_rel_one A.val B.val C.val a b (fun x _ => ‖x‖ ≤ 1) ((mem_integralGLSubgroup.1 hA1).1 a b) ((mem_integralGLSubgroup.1 hB1).1 a b)
        ((mem_integralGLSubgroup.1 hC1).1 a b)
    · exact threeBlockMatrix_entry_rel_one _ _ _ a b (fun x _ => ‖x‖ ≤ 1) ((mem_integralGLSubgroup.1 hA1).2 a b) ((mem_integralGLSubgroup.1 hB1).2 a b)
        ((mem_integralGLSubgroup.1 hC1).2 a b)
    · exact threeBlockMatrix_entry_rel_one A.val B.val C.val a b (fun x _ => ‖x‖ ≤ (qv w)⁻¹) (hA2 a b h) (hB2 a b h) (hC2 a b h)
  · intro Z
    rw [mem_normCongruenceLevel_const_iff]
    constructor
    · rintro ⟨z1, z2, -⟩
      let ZU : (Matrix (I0 ν) (I0 ν) (Fv E w))ˣ := ⟨Z.val.m, (Z⁻¹).val.m, Z.mul_inv, Z.inv_mul⟩
      refine ⟨middleBlockExtensionUnit ZU, mem_orderedIwahoriSubgroup_iff.2 ⟨mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩, fun a b h => low _ a b h⟩, rfl⟩
      · show ‖ext ν Z.val.m a b‖ ≤ 1
        rw [ext_apply']; split_ifs with h
        · exact z1 _ _
        · exact o1 a b
      · show ‖ext ν (Z⁻¹).val.m a b‖ ≤ 1
        rw [ext_apply']; split_ifs with h
        · exact z2 _ _
        · exact o1 a b
    · rintro ⟨X, hX, e⟩
      obtain ⟨x1, x2⟩ := mem_integralGLSubgroup.1 (mem_orderedIwahoriSubgroup_iff.1 hX).1
      have hXinv : (X⁻¹).val = ext ν (Z⁻¹).val.m := by
        have h0 : X.val * ext ν (Z⁻¹).val.m = 1 := by
          rw [e, ext_mul]
          have : Z.val.m * (Z⁻¹).val.m = 1 := Z.mul_inv
          rw [this, ext_one]
        exact Units.inv_eq_of_mul_eq_one_right h0
      have z1 : ∀ a b : I0 ν, ‖Z.val.m a b‖ ≤ 1 := fun a b => by
        have := x1 a.1 b.1; rwa [e, ext_apply', dif_pos ⟨a.2, b.2⟩] at this
      refine ⟨z1, fun a b => ?_, fun a b => ?_⟩
      · have := x2 a.1 b.1; rwa [hXinv, ext_apply', dif_pos ⟨a.2, b.2⟩] at this
      · rw [pow_zero, Matrix.sub_apply]; exact sub1 _ _ (z1 a b) (o1' a b)
  · intro X hX
    obtain ⟨x1, x2⟩ := mem_integralGLSubgroup.1 (mem_orderedIwahoriSubgroup_iff.1 hX.1).1
    refine ⟨⟨res ν X.val, res ν (X⁻¹).val,
      by show (res ν X.val * res ν (X⁻¹).val : Matrix (I0 ν) (I0 ν) (Fv E w)) = 1
         rw [← res_mul (bl _ hX.2), X.mul_inv, res_one],
      by show (res ν (X⁻¹).val * res ν X.val : Matrix (I0 ν) (I0 ν) (Fv E w)) = 1
         rw [← res_mul (bl _ (inv_mem hX.2)), X.inv_mul, res_one]⟩, ?_, rfl⟩
    rw [mem_normCongruenceLevel_const_iff]
    refine ⟨fun a b => x1 a.1 b.1, fun a b => x2 a.1 b.1, fun a b => ?_⟩
    rw [pow_zero]
    show ‖(res ν X.val - 1) a b‖ ≤ 1
    rw [Matrix.sub_apply]; exact sub1 _ _ (x1 a.1 b.1) (o1' a b)
  · intro X _ _
    have hσi : (s0 n).σ (.inr ()) = .inr () := rfl
    have hν0 : ν (.inr ()) = 0 := by have := hν (.inr ()); rw [hσi] at this; omega
    have hc : Fintype.card (I0 ν) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨.inr (), hν0⟩, fun y => Subtype.ext (hs1 _ _ y.2 hν0)⟩
    have hm := charpoly_monic (res ν X.val)
    have hd : (res ν X.val).charpoly.natDegree = 1 := by rw [charpoly_natDegree_eq_dim, hc]
    rw [hm.eq_X_add_C hd]; exact separable_X_add_C _

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open Matrix NumberField
open scoped Classical
open UnitaryLift (OddUnitaryIndex ixE)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open UnitaryBaseChange.LocalDoubleCosetMatching SymplecticTransfer AdelicSymplecticBasics

theorem localMatchingNonidentity_of_reduction (hM : LocalMatchingReduction) : LocalMatchingNonidentity := by
  intro E _ _ _ w hw hu n hn
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
  intro e t τ ht hk γ hsep hh
  have hK : (∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖) ∨
      ((∀ a b, ixE n a ≤ ixE n b → ‖(τ a).val‖ ≤ ‖(τ b).val‖) ∧ (∀ a b, ‖(τ a).val‖ = ‖(τ b).val‖ → τ a = τ b) ∧
        τ (.inr ()) = 1 ∧ ∀ a b, τ a = τ b → τ (Sum.map Sum.swap id a) = τ (Sum.map Sum.swap id b)) := by
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨ν, hν, c1, b1, c2, b2, h6, h7⟩ := slope hw n τ hK
  have T0 := t1W (s0 n) hw hu (SymplecticTransfer.norm_unif w) 0
  rcases hk with ⟨rfl, hKI⟩ | ⟨⟨j, hj, rfl⟩, hKJ⟩
  · have S := setup_iwahori UnitaryBaseChange.contraction_iwahori hw n τ t ht ν hν h6 (h7 hKI) c1 b1 c2 b2
    obtain ⟨d, hd⟩ := hM E w (OddUnitaryIndex n) (s0 n) _ ν hν τ _ t 0 S (t1W (zeroWeightInvolution (s0 n) hν) hw hu (SymplecticTransfer.norm_unif w) 0) T0
      γ hsep hh
    refine ⟨d, ?_, fun h => absurd h (JL_ne_JL_zero n hn _ (Or.inr rfl))⟩
    rw [JL_eq_comap_iwahori]; exact hd
  · have S := setup_congruenceSubgroup UnitaryBaseChange.contraction_congruenceSubgroup hw n j hj τ t ht hKJ.2.2.1 ν hν c1 b1 c2 b2
    obtain ⟨d, hd⟩ := hM E w (OddUnitaryIndex n) (s0 n) _ ν hν τ _ t j S (t1W (zeroWeightInvolution (s0 n) hν) hw hu (SymplecticTransfer.norm_unif w) j) T0
      γ hsep hh
    refine ⟨d, ?_, fun h => absurd h (JL_ne_JL_zero n hn _ (Or.inl ⟨j, hj, rfl⟩))⟩
    rw [JL_const_eq_comap_principalCongruence]; exact hd

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
