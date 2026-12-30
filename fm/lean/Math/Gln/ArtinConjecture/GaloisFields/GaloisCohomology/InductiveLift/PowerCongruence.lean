import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.LocalLiftsAboveP
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.AdjointCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section qplace_primeOf_iUnion_eq
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p)

theorem phi_fix {ι : Type} {φ : ι → G} (hf : S.Full φ) (i : ι) : φ i S.δ = S.δ ∧ φ i S.s ≠ S.s := by
  obtain ⟨g, ⟨hgF, hgW, hgs⟩, h2⟩ := hf.1 i
  have h1 := h2.1.1
  have hδ : S.δ ∈ compositumField S.δ S.s S.F := le_sup_right (a := S.F) (IntermediateField.subset_adjoin ℚ _ (by simp))
  have hs : S.s ∈ compositumField S.δ S.s S.F := le_sup_right (a := S.F) (IntermediateField.subset_adjoin ℚ _ (by simp))
  have e1 := (mem_fixingSubgroup_iff _).1 h1 _ hδ
  have e2 := (mem_fixingSubgroup_iff _).1 h1 _ hs
  have hgδ : g S.δ = S.δ := by
    have : g ∈ Gal (kF S.δ S.F) := gal_anti (S.mod.w.k.trans le_sup_left) hgW
    exact (mem_gal_adjoinField_iff.1 this).2
  have e : φ i = g * (g⁻¹ * φ i) := by group
  refine ⟨?_, ?_⟩
  · rw [e, AlgEquiv.mul_apply]
    rw [show (g⁻¹ * φ i) S.δ = S.δ from e1, hgδ]
  · rw [e, AlgEquiv.mul_apply, show (g⁻¹ * φ i) S.s = S.s from e2]
    exact hgs

theorem pow_fix {x : Qb} {y : G} (h : y x = x) (a : ℕ) : (y ^ a) x = x := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem inv_fix {x : Qb} {y : G} (h : y x = x) : y⁻¹ x = x := by
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, h]

theorem apply_delta_eq_of_mem_loc {ι : Type} {Q : FrobeniusTameData ι} {n : ℕ} (hQ : Q.Ok p n S.F) (hf : S.Full Q.φ) (i : ι) :
    ∀ x ∈ loc S.F (Q.P i), x S.δ = S.δ := by
  intro x hx
  obtain ⟨a, σ, u, hσ, -, hu, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul S.mod.ok.tr.1 (hQ.max i).1 (hQ.frob i) (kF S.δ S.F)
    (finiteDimensional_adjoinField S.mod.ok.tr.1) x hx
  have h1 : σ S.δ = S.δ := (S.unr (Q.P i) (hQ.max i).1 (hQ.max i).2 σ hσ).2
  have h2 : ((Q.φ i)⁻¹ ^ a) S.δ = S.δ := pow_fix (inv_fix (phi_fix S hf i).1) a
  have h3 : u S.δ = S.δ := (mem_gal_adjoinField_iff.1 hu).2
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h3, h2, h1]

theorem loc_le_Gal_kF {ι : Type} {Q : FrobeniusTameData ι} {n : ℕ} (hQ : Q.Ok p n S.F) (hf : S.Full Q.φ) (i : ι) :
    loc S.F (Q.P i) ≤ Gal (kF S.δ S.F) := fun x hx => mem_gal_adjoinField_iff.2 ⟨hx.2, apply_delta_eq_of_mem_loc S hQ hf i x hx⟩

theorem inertia_fixes_of_prime_notMem {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) :
    ∀ g ∈ Ine P ⊓ Gal S.F, g S.s = S.s := by
  intro g hg
  by_contra hgs
  have hc := S.mod.ringComplete
  have := hc.loc
  have h1 := (S.mod.unr P hP hp g hg).1
  have h2 := S.mod.lift.red g hg.2
  rw [h1, chi_neg hgs] at h2
  have hp7 := S.mod.p7
  have hlt : p - 1 < p := by omega
  have h3 := h2 ⟨p - 1, hlt⟩ ⟨p - 1, hlt⟩
  have hgt : ¬ (p - 1 ≤ p / 2) := by omega
  simp only [sg, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq, hgt, if_false,
    Units.val_neg, Int.cast_neg, Int.cast_one, sub_neg_eq_add] at h3
  have hpj := hc.ch
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | h
    · omega
    · exact h
  have h4 : (1 : S.B.R ⧸ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)}) ∈ Ring.jacobson _ := by
    have : (1 : S.B.R ⧸ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)}) = (p : _) - (k : _) * (1 + 1) := by
      have e := congrArg (fun x : ℕ => (x : S.B.R ⧸ Ideal.span {(p : S.B.R) ^ (2 * S.ν + 1)})) hk
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at e
      rw [e]; ring
    rw [this]
    exact Ideal.sub_mem _ hpj (Ideal.mul_mem_left _ _ h3)
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at h4
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h4)

theorem one_add_pow_prime_sub_one_mem_powMulIdeal {B : Type} [CommRing B] (𝔞 : Ideal B) {a : ℕ} (ha : 1 ≤ a) {x : B}
    (hx : x ∈ pa p a 𝔞) : (1 + x) ^ p - 1 ∈ pa p (a + 1) 𝔞 := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : B) x
  rw [hr, one_pow]
  have e : 1 + x ^ p + (p : B) * 1 * x * r - 1 = x ^ p + (p : B) ^ 1 * (x * r) := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ ?_
  · have h2 : x * x ∈ pa p (a + 1) 𝔞 := pa_antitone 𝔞 (by omega) (mul_mem_powMulIdeal 𝔞 a a x x hx hx)
    have : x ^ p = x * x * x ^ (p - 2) := by
      rw [← pow_two, ← pow_add]; congr 1; have := hp.two_le; omega
    rw [this]; exact Ideal.mul_mem_right _ _ h2
  · have := pow_mul_mem_powMulIdeal 𝔞 1 a (x * r) (Ideal.mul_mem_right _ _ hx)
    rwa [add_comm] at this

theorem one_add_pow_prime_pow_sub_one_mem_powMulIdeal {B : Type} [CommRing B] (𝔞 : Ideal B) {a : ℕ} (ha : 1 ≤ a) {x : B}
    (hx : x ∈ pa p a 𝔞) (n : ℕ) : (1 + x) ^ (p ^ n) - 1 ∈ pa p (a + n) 𝔞 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := one_add_pow_prime_sub_one_mem_powMulIdeal 𝔞 (a := a + n) (by omega) ih
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at this
    rwa [← add_assoc]

end qplace_primeOf_iUnion_eq
end ArtinGaloisProofs.LiftingIterationStep
