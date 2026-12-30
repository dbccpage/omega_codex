import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Contraction
open Matrix Polynomial NumberField
open scoped Classical
open UnitaryLift (OddUnitaryIndex ixE)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open UnitaryBaseChange.LocalDoubleCosetMatching SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem setup_congruenceSubgroup (hK : ContractionCongruenceSubgroup) {w : Pl E} (hw : AutomorphyLiftingStatement.conjPlace E w = w) (n j : ℕ) (hj : 1 ≤ j) (τ : OddUnitaryIndex n → (Fv E w)ˣ)
    (t : (PermutedInvolutionMatrix (s0 n) (Fv E w))ˣ) (ht : t.val.m = diagonal fun a => (τ a).val) (h1 : τ (.inr ()) = 1)
    (ν : OddUnitaryIndex n → ℤ) (hν : ∀ a, ν ((s0 n).σ a) = -ν a)
    (c1 : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (qv w)⁻¹) (b1 : ∀ a b, ν a = ν b → τ a = τ b) :
    letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
    (∀ a b, ν b < ν a → ‖(τ a * (star (τ ((s0 n).σ a)))⁻¹).val‖ *
      ‖((τ b * (star (τ ((s0 n).σ b)))⁻¹)⁻¹).val‖ ≤ (qv w)⁻¹) →
    (∀ a b, ν a = ν b → τ a * (star (τ ((s0 n).σ a)))⁻¹ = τ b * (star (τ ((s0 n).σ b)))⁻¹) →
    Setup (s0 n) (PrincipalCongruenceSubgroupGL w (OddUnitaryIndex n) j) ν hν τ (fun a => τ a * (star (τ ((s0 n).σ a)))⁻¹) t j := by
  letI := DefiniteUnitaryGroup.placeCompletionStarRing (UnitaryLift.cA E) hw
  intro c2 b2
  have hst := star_norm_at_conjFixed_place hw
  have htg : tg (s0 n) t = dgI τ := Units.ext (by rw [toGeneralLinear_val₂, ht]; rfl)
  have bl : ∀ X ∈ weightLeviGL w ν, Blk ν X.val := fun X hX => mem_weightLeviGL.1 hX
  have o1 : ∀ a b : OddUnitaryIndex n, ‖(1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w)) a b‖ ≤ 1 := fun a b => by
    rw [one_apply]; split_ifs <;> simp
  have one0 : ∀ a b : I0 ν, (1 : Matrix (I0 ν) (I0 ν) (Fv E w)) a b = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w)) a.1 b.1 :=
    fun a b => by simp [one_apply, Subtype.ext_iff]
  refine ⟨hst, htg, normElement_eq_diagonal_of_diagonal _ τ t htg, hK E w (OddUnitaryIndex n) j hj ν τ c1 b1, hK E w (OddUnitaryIndex n) j hj ν _ c2 b2,
    fun g h => star_K hst h, ?_, ?_, ?_, ?_⟩
  · intro A B C hA hB hC
    obtain ⟨a1, a2, a3⟩ := entries_of_mem_congruenceGL hA.1
    obtain ⟨b1', b2', b3'⟩ := entries_of_mem_congruenceGL hB.1
    obtain ⟨c1', c2', c3'⟩ := entries_of_mem_congruenceGL hC.1
    refine ⟨threeBlockUnit A B C (bl _ hA.2) (bl _ hB.2) (bl _ hC.2) (bl _ (inv_mem hA.2)) (bl _ (inv_mem hB.2))
      (bl _ (inv_mem hC.2)), mem_congruenceGL_of_entries _ (fun a b => ?_) (fun a b => ?_) (fun a b => ?_), rfl⟩
    · exact threeBlockMatrix_entry_rel_one A.val B.val C.val a b (fun x _ => ‖x‖ ≤ 1) (a1 a b) (b1' a b) (c1' a b)
    · exact threeBlockMatrix_entry_rel_one _ _ _ a b (fun x _ => ‖x‖ ≤ 1) (a2 a b) (b2' a b) (c2' a b)
    · exact threeBlockMatrix_entry_rel_one A.val B.val C.val a b (fun x y => ‖x - y‖ ≤ (qv w)⁻¹ ^ j) (a3 a b) (b3' a b) (c3' a b)
  · intro Z
    rw [mem_normCongruenceLevel_const_iff, norm_unif]
    constructor
    · rintro ⟨z1, z2, z3⟩
      let ZU : (Matrix (I0 ν) (I0 ν) (Fv E w))ˣ := ⟨Z.val.m, (Z⁻¹).val.m, Z.mul_inv, Z.inv_mul⟩
      refine ⟨middleBlockExtensionUnit ZU, mem_congruenceGL_of_entries _ (fun a b => ?_) (fun a b => ?_) (fun a b => ?_), rfl⟩
      · show ‖ext ν Z.val.m a b‖ ≤ 1
        rw [ext_apply']; split_ifs with h
        · exact z1 _ _
        · exact o1 a b
      · show ‖ext ν (Z⁻¹).val.m a b‖ ≤ 1
        rw [ext_apply']; split_ifs with h
        · exact z2 _ _
        · exact o1 a b
      · show ‖ext ν Z.val.m a b - _‖ ≤ _
        rw [ext_apply']; split_ifs with h
        · have := z3 ⟨a, h.1⟩ ⟨b, h.2⟩
          rwa [Matrix.sub_apply, one0] at this
        · rw [sub_self, norm_zero]; exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _
    · rintro ⟨X, hX, e⟩
      obtain ⟨x1, x2, x3⟩ := entries_of_mem_congruenceGL hX
      have hXinv : (X⁻¹).val = ext ν (Z⁻¹).val.m := by
        have h0 : X.val * ext ν (Z⁻¹).val.m = 1 := by
          rw [e, ext_mul]
          have : Z.val.m * (Z⁻¹).val.m = 1 := Z.mul_inv
          rw [this, ext_one]
        exact Units.inv_eq_of_mul_eq_one_right h0
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · have := x1 a.1 b.1; rwa [e, ext_apply', dif_pos ⟨a.2, b.2⟩] at this
      · have := x2 a.1 b.1; rwa [hXinv, ext_apply', dif_pos ⟨a.2, b.2⟩] at this
      · have := x3 a.1 b.1
        rwa [e, ext_apply', dif_pos ⟨a.2, b.2⟩, ← one0, ← Matrix.sub_apply] at this
  · intro X hX
    obtain ⟨x1, x2, x3⟩ := entries_of_mem_congruenceGL hX.1
    refine ⟨⟨res ν X.val, res ν (X⁻¹).val,
      by show (res ν X.val * res ν (X⁻¹).val : Matrix (I0 ν) (I0 ν) (Fv E w)) = 1
         rw [← res_mul (bl _ hX.2), X.mul_inv, res_one],
      by show (res ν (X⁻¹).val * res ν X.val : Matrix (I0 ν) (I0 ν) (Fv E w)) = 1
         rw [← res_mul (bl _ (inv_mem hX.2)), X.inv_mul, res_one]⟩, ?_, rfl⟩
    rw [mem_normCongruenceLevel_const_iff, norm_unif]
    refine ⟨fun a b => x1 a.1 b.1, fun a b => x2 a.1 b.1, fun a b => ?_⟩
    show ‖(res ν X.val - 1) a b‖ ≤ _
    rw [Matrix.sub_apply, one0]; exact x3 a.1 b.1
  · intro X hX hs
    have hσi : (s0 n).σ (.inr ()) = .inr () := rfl
    have hν0 : ν (.inr ()) = 0 := by have := hν (.inr ()); rw [hσi] at this; omega
    have hτs : ∀ a, ν a = 0 → τ a * (star (τ ((s0 n).σ a)))⁻¹ = 1 := fun a ha => by
      rw [b1 a (.inr ()) (by rw [ha, hν0]), b1 ((s0 n).σ a) (.inr ()) (by rw [hν, ha, hν0, neg_zero]), h1]
      simp
    have e : res ν (dgI (fun a => τ a * (star (τ ((s0 n).σ a)))⁻¹) * X).val = res ν X.val := by
      refine Matrix.ext fun a b => ?_
      show ((dgI (fun a => τ a * (star (τ ((s0 n).σ a)))⁻¹)).val * X.val) a.1 b.1 = X.val a.1 b.1
      rw [show (dgI (fun a => τ a * (star (τ ((s0 n).σ a)))⁻¹)).val =
        diagonal (fun a => (τ a * (star (τ ((s0 n).σ a)))⁻¹).val) from rfl, diagonal_mul, hτs a.1 a.2,
        Units.val_one, one_mul]
    have hB : Blk ν (dgI (fun a => τ a * (star (τ ((s0 n).σ a)))⁻¹) * X).val := by
      rw [Units.val_mul]; exact (Blk.diag _).mul (bl _ hX)
    exact hs.of_dvd (e ▸ res_charpoly_dvd hB)

theorem JL_const_eq_comap_principalCongruence {w : Pl E} [StarRing (Fv E w)] (n j : ℕ) :
    NormCongruenceLevel (s0 n) (fun _ _ => j) (unif w).val = (PrincipalCongruenceSubgroupGL w (OddUnitaryIndex n) j).comap (tg (s0 n)).toMonoidHom := by
  ext g; exact mem_JL_iff_mem_principalCongruence

end UnitaryBaseChange.LocalMatchingReduction₂
