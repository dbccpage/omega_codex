import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part03
import Gln.AbelianVarieties.ThetaFunctions.Ramification.InertiaField
import Gln.AbelianVarieties.ThetaFunctions.Galois.CoprimePart
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Defs
import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.PadicNorms

namespace ConjugateThetaModels

open Five TorusPolarisation ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Fld} [NumberField M] {E : ℚ → Qb} {θ : RationalVectorPair n → Qb}
  {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalVectorPair n)} {R : Finset (RationalVectorPair n)} {F : V n → ℂ}
set_option linter.unusedSectionVars false

def fixesTorsion (Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)) (g : Gal M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem exists_acts_level_lift (h : AlgebraicThetaWithGaloisLaw E θ Φ) (g : Gal M) {N : ℕ} (hN : N ≠ 0) : ∃ U, Acts E θ g.1 N U ∧
    (∀ a : RationalVectorPair n, N • a ∈ IntegralVectors₂ n → Φ g a = U a) ∧
      ∀ A, A ∣ N → fixesTorsion Φ g A → ∀ a, A • a ∈ IntegralVectors₂ n → U a - a ∈ IntegralVectors₂ n := by
  obtain ⟨U, u1, u2⟩ := h.law g N hN
  refine ⟨U, u1, u2, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← u2 a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem nsmul_mem_lattice_of_dvd {A B : ℕ} (h : A ∣ B) {a : RationalVectorPair n} (ha : A • a ∈ IntegralVectors₂ n) : B • a ∈ IntegralVectors₂ n :=
  WSup.T_le h ha

theorem galois_fixes_theta_of_fixesTorsion (h : AlgebraicThetaWithGaloisLaw E θ Φ) {g : Gal M} {m : ℕ} (hm : m ≠ 0) (f : fixesTorsion Φ g (2 * m ^ 2))
    {a : RationalVectorPair n} (ha : m • a ∈ IntegralVectors₂ n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, u3⟩ := exists_acts_level_lift h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, y1, y2, y3⟩ := exists_lattice_shift_exp_eq_one (h.tht 2 le_rfl) hm (u3 _ dvd_rfl f) ha
  rw [(u1.2 a (nsmul_mem_lattice_of_dvd ⟨2 * m, by ring⟩ ha)).1, y2, (h.tht 2 le_rfl).per _ _ y1, y3, one_mul]

theorem fixesTorsion_mul_two_pow {g : Gal M} {A : ℕ} (hA : A ≠ 0) (h₁ : fixesTorsion Φ g A)
    (h₂ : ∀ j, fixesTorsion Φ g (2 ^ j)) (j : ℕ) : fixesTorsion Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := T.CoprimePart.part (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem exists_numberField_fixesTorsion (h : AlgebraicThetaWithGaloisLaw E θ Φ) {A : ℕ} (hA : A ≠ 0) : ∃ (K : Fld) (_ : NumberField K) (le : M ≤ K),
    ∀ g : Gal K, fixesTorsion Φ (res le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set Qb)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set Qb), ⟨⟩, le_sup_left, fun g => hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem exists_two_torsion_max_norm_theta (h : AlgebraicThetaWithGaloisLaw E θ Φ) (k : ComplexPlaceModel e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : Qb →+* PadicAlgCl l) (u : ∀ g : Gal M, IsFrob ι 1 g.1 → ∀ j, fixesTorsion Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ IntegralVectors₂ n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ IntegralVectors₂ n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, mx⟩ := (theta_relations_map_ringHom (h.tht 2 le_rfl) ι).supp le_rfl (padicAlgCl_norm_natCast_eq_one_of_not_dvd h2)
    (low_Th k.sg le_rfl e k.th ι) fun N N0 => by
      obtain ⟨K, _, le, hK⟩ := exists_numberField_fixesTorsion h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ1, hρ⟩ := WAll.disc ι K
      refine ⟨ρ, ρ1, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := ArithmeticLemmas.inertiaField K l ι (θ a) fun g hg =>
        galois_fixes_theta_of_fixesTorsion h (g := res le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact fixesTorsion_mul_two_pow (by positivity) (hK g) (u _ hg) _) ha
      by_cases w0 : w = 0
      · left
        simpa [w0] using hw
      · exact Or.inr (hw ▸ hρ w w0)
  obtain ⟨b, b1, b2⟩ := (mx 0).2
  rw [zero_add] at b2
  refine ⟨b, b1, fun d => z0 (norm_eq_zero.1 (by rw [← b2, d, map_zero, norm_zero])), ?_⟩
  rwa [b2]

end ConjugateThetaModels
