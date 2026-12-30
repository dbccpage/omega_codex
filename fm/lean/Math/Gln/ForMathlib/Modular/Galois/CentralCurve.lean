import Gln.ForMathlib.Modular.Galois.Matrix
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix

namespace Modular

variable {τ τ' z' : ℍ} {X : MatInt} {σ ρ : ℂ ≃+* ℂ} {m n a : ℤ} {x y y' : ℂ}

def IsIsogenousInDegree (m : ℤ) (y y' : ℂ) : Prop :=
  ∀ ⦃τ τ'⦄, jInvariant τ = y → jInvariant τ' = y' → ∃ X, IsIsogeny X τ τ' ∧ X.det = m

theorem IsIsogeny.isIsogenousInDegree (hX : IsIsogeny X τ τ') (σ : ℂ ≃+* ℂ := .refl ℂ) :
    IsIsogenousInDegree X.det (σ (jInvariant τ)) (σ (jInvariant τ')) := fun _ _ h h' => by
  obtain ⟨M, hM⟩ := exists_isGaloisMatrix h.symm 1
  obtain ⟨X', hX', det_eq, -⟩ := hM.exists_isIsogeny_map_apply_reduce_eq hX h'.symm
  exact ⟨X', hX', det_eq⟩

namespace IsIsogenousInDegree

theorem sq (ha : a ≠ 0) (y : ℂ) : IsIsogenousInDegree (a ^ 2) y y := by
  obtain ⟨τ, rfl⟩ := jInvariant_surjective y
  simpa [↓det_smul] using ((isIsogeny_smul_iff ha).2 (isIsogeny_coe 1 τ)).isIsogenousInDegree

variable (h : IsIsogenousInDegree m y y')
include h

theorem symm : IsIsogenousInDegree m y' y := fun _ _ h₁ h₂ =>
  (h h₂ h₁).elim fun _ hX => ⟨_, hX.1.adjugate, by simp [det_adjugate, hX.2]⟩

theorem trans (h' : IsIsogenousInDegree n y' x) : IsIsogenousInDegree (m * n) y x := by
  intro _ _ h₁ h₂
  obtain ⟨τ, hτ⟩ := jInvariant_surjective y'
  obtain ⟨⟨X, hX, rfl⟩, X', hX', rfl⟩ := And.intro (h h₁ hτ) (h' hτ h₂)
  exact ⟨_, hX'.mul hX, by rw [det_mul, mul_comm]⟩

theorem pos : 0 < m := by
  obtain ⟨X, hX, rfl⟩ :=
    h (jInvariant_surjective y).choose_spec (jInvariant_surjective y').choose_spec
  exact hX.1

theorem map (σ : ℂ ≃+* ℂ) : IsIsogenousInDegree m (σ y) (σ y') := by
  obtain ⟨⟨τ, rfl⟩, τ', rfl⟩ := And.intro (jInvariant_surjective y) (jInvariant_surjective y')
  obtain ⟨X, hX, rfl⟩ := h rfl rfl
  exact hX.isIsogenousInDegree σ

end IsIsogenousInDegree

def IsCentral (y : ℂ) : Prop := ∀ ⦃σ : ℂ ≃+* ℂ⦄ ⦃a⦄, IsIsogenousInDegree (a ^ 2) y (σ y) → σ y = y

def IsCommonIsogenySource (y x : ℂ) (m : ℕ) : Prop :=
  ∀ ⦃σ : ℂ ≃+* ℂ⦄ ⦃a⦄, IsIsogenousInDegree (a ^ 2) y (σ y) → IsIsogenousInDegree m x (σ y)

theorem exists_isCommonIsogenySource (algebraic : IsAlgebraic ℚ y) :
    ∃ m x, IsCommonIsogenySource y x m := by
  classical
  choose! a link using fun y' (h : ∃ a, IsIsogenousInDegree (a ^ 2) y y') => h
  let s := {y' ∈ ((minpoly ℚ y).aroots ℂ).toFinset | ∃ a, IsIsogenousInDegree (a ^ 2) y y'}
  let n := ∏ y' ∈ s, a y'
  have ne : n ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun y' mem => by grind [(link y' (Finset.mem_filter.1 mem).2).pos]
  refine ⟨n.natAbs ^ 2, y, fun σ b h => ?_⟩
  have mem : σ y ∈ s := by
    simpa [s, minpoly.ne_zero algebraic.isIntegral] using
      ⟨minpoly.aeval_algHom ℚ (σ : ℂ →+* ℂ).toRatAlgHom y, b, h⟩
  obtain ⟨c, hc⟩ : a (σ y) ∣ n := Finset.dvd_prod_of_mem a mem
  simpa [hc, mul_pow] using (link _ ⟨b, h⟩).trans (.sq (a := c) (by grind) _)

variable {m : ℕ}

theorem IsCommonIsogenySource.self (apex : IsCommonIsogenySource y x m) :
    IsIsogenousInDegree m x y :=
  apex (σ := .refl ℂ) (.sq one_ne_zero y)

theorem IsCommonIsogenySource.conj (apex : IsCommonIsogenySource y x m)
    (link : IsIsogenousInDegree (a ^ 2) x (σ x)) : IsCommonIsogenySource y (σ x) m := by
  intro ρ b h
  have back : IsIsogenousInDegree (a ^ 2 * m) x (σ.symm (ρ y)) := by
    simpa using (link.symm.trans (apex h)).map σ.symm
  have square : IsIsogenousInDegree ((a * m) ^ 2) y (ρ.trans σ.symm y) := by
    simpa [mul_pow, sq (m : ℤ), mul_left_comm] using apex.self.symm.trans back
  simpa using (apex square).map σ

theorem IsCommonIsogenySource.jInvariant_eq (apex : IsCommonIsogenySource y x m)
    (apex' : IsCommonIsogenySource y (jInvariant z') m) (hz' : HasNoComplexMultiplication z')
    (least : ∀ n < m, ¬∃ x, IsCommonIsogenySource y x n) : x = jInvariant z' := by
  obtain ⟨z, rfl⟩ := jInvariant_surjective x
  obtain ⟨R, generator⟩ := hz'.exists_generatesIsogenies z
  have hR := generator.isIsogeny (apex'.self.trans apex.self.symm rfl rfl).choose_spec.1
  refine hR.jInvariant_eq (by_contra fun ne => ?_)
  obtain ⟨l, hl, dvd⟩ := Nat.exists_prime_and_dvd (n := R.det.natAbs) (by grind [hR.1])
  have := Fact.mk hl
  obtain ⟨u, hu⟩ : ∃ u, reduce l R *ᵥ u ≠ 0 := by
    simpa [ext_iff_mulVec, -mulVec_fin_two] using generator.reduce_ne_zero hR hl.one_lt
  obtain ⟨B, B_mem, -, kernel⟩ := exists_mem_heckeReps_mulVec_eq_zero_iff hu
  have det_B := det_of_mem_heckeReps B_mem
  have hB : IsIsogeny B z (moebiusAct B z) := ⟨by simpa [det_B] using hl.pos, rfl⟩
  have lt : m / l < m := Nat.div_lt_self (mod_cast apex.self.pos) hl.one_lt
  refine least _ lt ⟨jInvariant (moebiusAct B z), fun σ a link => ?_⟩
  obtain ⟨τ', hτ'⟩ := jInvariant_surjective (σ y)
  obtain ⟨A, hA, det_A⟩ := apex link rfl hτ'
  obtain ⟨A', hA', det_A'⟩ := apex' link rfl hτ'
  obtain ⟨x, mul_eq, sq_eq⟩ : ∃ x : ℤ, A * R = x • A' ∧ x ^ 2 = R.det :=
    hz'.exists_eq_smul_of_dvd hA' (hA.mul hR) (by rw [det_mul, det_A, det_A', mul_comm])
  have x_eq : (x : ZMod l) = 0 := by
    rwa [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sq_eq, Int.cast_pow,
      sq_eq_zero_iff] at dvd
  have kills : reduce l A *ᵥ reduce l R *ᵥ u = 0 := by
    rw [mulVec_mulVec, ← reduce_mul, mul_eq, reduce_smul, x_eq, zero_smul, zero_mulVec]
  obtain ⟨C, rfl⟩ := exists_eq_mul_of_mul_adjugate det_B hl.ne_zero ((kernel _).1 kills)
  simpa [← det_A, det_B, hl.ne_zero, hτ'] using (hA.of_mul hB).isIsogenousInDegree

theorem HasNoComplexMultiplication.exists_isCentral (hτ : HasNoComplexMultiplication τ) (algebraic : IsAlgebraic ℚ (jInvariant τ)) :
    ∃ z B, IsIsogeny B τ z ∧ IsCentral (jInvariant z) := by
  classical
  obtain ⟨m, ⟨x, apex⟩, least⟩ := Nat.findX (exists_isCommonIsogenySource algebraic)
  obtain ⟨z, rfl⟩ := jInvariant_surjective x
  obtain ⟨B, hB, -⟩ := apex.self.symm rfl rfl
  exact ⟨z, B, hB, fun σ a link => (apex.conj link).jInvariant_eq apex (hτ.of_isIsogeny hB) least⟩

theorem IsCentral.map_eq_map (central : IsCentral y)
    (link : IsIsogenousInDegree (a ^ 2) (σ y) (ρ y)) : ρ y = σ y :=
  σ.symm_apply_eq.1 (central (σ := ρ.trans σ.symm) (by simpa using link.map σ.symm))

theorem IsCentral.map_eq (central : IsCentral y) (link : IsIsogenousInDegree n x y) (hσ : σ x = x) :
    σ y = y :=
  central (a := n) (by simpa [sq, hσ] using (link.symm.trans (by simpa [hσ] using link.map σ)))

end Modular
