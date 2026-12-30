import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.AuxiliaryPrimeCondition
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section fin2
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem cmp_pt {k k' l : ℕ} (hk' : S.m ≤ k') (hkk : k' ≤ k) (hl : k' ≤ l) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (σ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l)) (g : G)
    (hρ : push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hk'.trans hkk))) ρ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g)
    (hσ : push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hl)) σ g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hkk)) ρ g) :
    push (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 (hk'.trans hl))) σ g =
      push (Ideal.Quotient.factor (le0 S 𝔟)) S.rb g := by
  have e1 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 hl) (Ik_le_Kc_of_le S 𝔟 hk') σ) g
  have e2 := congrFun (push_factor (filtrationIdeal_antitone S 𝔟 hkk) (Ik_le_Kc_of_le S 𝔟 hk') ρ) g
  have h2 := congrArg (Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (Ik_le_Kc_of_le S 𝔟 hk'))) hσ
  simp only [push] at e1 e2 h2 hρ ⊢
  rw [← e1, h2, e2, hρ]

theorem push_pt {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) (σ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 a)) (g : G) :
    push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hbc)) (push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hab)) σ) g =
      push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (hbc.trans hab))) σ g :=
  congrFun (push_factor _ _ σ) g

theorem cong_op {n : ℕ} {A : Type} [CommRing A] {J : Ideal A} (hJ : J ≤ Ring.jacobson A)
    (w : Matrix (Fin n) (Fin n) J) {Y T : Matrix (Fin n) (Fin n) A} (h : Cong (Ring.jacobson A) Y T) :
    Cong (Ring.jacobson A) (op J w * Y) T := by
  intro a b
  have : (op J w * Y) a b - T a b = ((w.map fun x => (x : A)) * Y) a b + (Y a b - T a b) := by
    simp only [op_val, add_mul, one_mul, Matrix.add_apply]; ring
  rw [this]
  refine Ideal.add_mem _ ?_ (h a b)
  simp only [Matrix.mul_apply, Matrix.map_apply]
  exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_right _ _ (hJ (w a c).2)

theorem J_le_jac (h𝔟 : 𝔟 ≠ ⊤) {j : ℕ} (hj : 1 ≤ j) :
    (FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m))) ≤ Ring.jacobson (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m)) := by
  rw [← jac_quot _ (Ik_ne_top_of_one_le S 𝔟 h𝔟 (by omega)), IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact Ideal.map_mono (IsLocalRing.le_maximalIdeal (Ik_ne_top_of_one_le S 𝔟 h𝔟 hj))

theorem op_factor {j : ℕ} (w : Matrix (Fin p) (Fin p) ((FiltrationIdeal₂ S 𝔟 j).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (j + S.m)))))
    (Y : GL (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m))) (X : GL (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (j + S.m)))
    (h : X.val = op _ w * Y.val) :
    Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) X =
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) Y := by
  have h1 : (op _ w).map (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) = 1 := by
    ext c d
    have hw := (w c d).2
    obtain ⟨t, ht, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hw
    simp only [op_val, Matrix.map_apply, Matrix.add_apply, map_add, ← e, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 ht, add_zero]
    by_cases hcd : c = d
    · subst hcd; simp
    · simp [hcd]
  have h2 : X.val.map (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) =
      Y.val.map (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 (Nat.le_add_right j S.m))) := by
    rw [h, Matrix.map_mul, h1, one_mul]
  ext a b
  exact congrFun (congrFun h2 a) b

end fin2
end ArtinGaloisProofs.LiftingIterationStep
