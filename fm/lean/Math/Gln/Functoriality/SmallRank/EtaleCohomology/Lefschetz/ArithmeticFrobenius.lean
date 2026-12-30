import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
open CategoryTheory Limits AlgebraicGeometry CharactersWithLocalConditions NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace EtaleCohomologyTheory
namespace Frob
def psi (P : Ideal Zb) [P.IsPrime] : Zb →+* UnitarySimilitudeShimura.primeResidueField P :=
  (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)).comp (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P))
theorem psi_eq_zero {P : Ideal Zb} [P.IsPrime] {x : Zb} (hx : x ∈ P) : psi P x = 0 :=
  (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.ClosureValuationRing P) P _).2 hx)
theorem psi_surj (P : Ideal Zb) [hP : P.IsMaximal] : Function.Surjective (psi P) := by
  intro r
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  obtain ⟨t, i, hi, ht⟩ := Ideal.IsMaximal.exists_inv hP s.2
  refine ⟨a * t, ?_⟩
  change IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P) (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) (a * t)) = _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hs := IsLocalization.mk'_spec (UnitarySimilitudeShimura.ClosureValuationRing P) (1 : Zb) s
  rw [map_one] at hs
  have e : algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) (a * t) - IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) a s =
      IsLocalization.mk' (UnitarySimilitudeShimura.ClosureValuationRing P) (1 : Zb) s * algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) (a * t * s - a) := by
    rw [IsLocalization.mk'_eq_mul_mk'_one a s]
    simp only [map_sub, map_mul]
    linear_combination (-(algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) a * algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) t)) * hs
  rw [e]
  refine Ideal.mul_mem_left _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff (UnitarySimilitudeShimura.ClosureValuationRing P) P _).2 ?_)
  have : a * t * (s : Zb) - a = -(a * i) := by linear_combination a * ht
  rw [this]
  exact P.neg_mem (P.mul_mem_left a hi)
theorem card_ne_zero {k : Fld} {P : Ideal Zb} (hP : P ≠ ⊤) {φ : G} (hφ : IsFrob k P φ) :
    Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ≠ 0 := by
  intro h
  have h0 := hφ.2 0
  rw [h, pow_zero, smul_zero, zero_sub, neg_mem_iff] at h0
  exact hP ((Ideal.eq_top_iff_one _).2 h0)
theorem psi_smul {k : Fld} {P : Ideal Zb} [P.IsPrime] {φ : G} (hφ : IsFrob k P φ) (x : Zb) :
    psi P (φ • x) = psi P x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) := by
  rw [← sub_eq_zero, ← map_pow, ← map_sub]
  exact psi_eq_zero (hφ.2 x)
theorem psi_pow_smul {k : Fld} {P : Ideal Zb} [P.IsPrime] {φ : G} (hφ : IsFrob k P φ) (r : ℕ) (x : Zb) :
    psi P ((φ ^ r : G) • x) = psi P x ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) ^ r := by
  induction r generalizing x with
  | zero => simp
  | succ r ih => rw [pow_succ, mul_smul, ih, psi_smul hφ, ← pow_mul, pow_succ, mul_comm (_ ^ r)]
theorem frob_mem_dec {k : Fld} {P : Ideal Zb} [hP : P.IsMaximal] {φ : G} (hφ : IsFrob k P φ) : φ ∈ Dec P := by
  have hq := card_ne_zero hP.ne_top hφ
  have le : ∀ x ∈ P, φ • x ∈ P := fun x hx => by
    have := P.add_mem (hφ.2 x) (P.pow_mem_of_mem hx _ (Nat.pos_of_ne_zero hq))
    rwa [sub_add_cancel] at this
  have hm : (φ • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
  refine MulAction.mem_stabilizer_iff.2 (hm.eq_of_le hP.ne_top fun y hy => ?_)
  have := le _ (Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hy)
  rwa [smul_inv_smul] at this
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w)
theorem frob_data' [FiniteDimensional ℚ k] : ∃ p e : ℕ, p.Prime ∧ (p : UnitarySimilitudeShimura.primeResidueField v.P) = 0 ∧
    Nat.card (𝓞 k ⧸ w.asIdeal) = p ^ e ∧ 0 < e := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  obtain ⟨p, hc⟩ := CharP.exists (𝓞 k ⧸ w.asIdeal)
  obtain ⟨n, hp, hn⟩ := FiniteField.card (𝓞 k ⧸ w.asIdeal) p
  refine ⟨p, n, hp, ?_, by rw [Nat.card_eq_fintype_card, hn], n.pos⟩
  have h1 : (p : 𝓞 k) ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ p
  rw [v.ov, Ideal.mem_comap, map_natCast] at h1
  have := psi_eq_zero h1
  rwa [map_natCast] at this
theorem frob_dec' (φ : G) (hφ : IsFrob k v.P φ) (r : ℕ) : (φ⁻¹ ^ r : G) ∈ Dec v.P ⊓ Gal k :=
  Subgroup.pow_mem _ (Subgroup.inv_mem _ (show φ ∈ Dec v.P ⊓ Gal k from ⟨frob_mem_dec hφ, hφ.1⟩)) r
theorem frob_inv' (φ : G) (hφ : IsFrob k v.P φ) (r : ℕ) (σ : UnitarySimilitudeShimura.primeResidueField v.P →+* UnitarySimilitudeShimura.primeResidueField v.P)
    (hσ : ∀ x : Zb, σ (IsLocalRing.residue _ (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) x)) =
      IsLocalRing.residue _ (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) ((φ⁻¹ ^ r : G) • x))) (a : UnitarySimilitudeShimura.primeResidueField v.P) :
    σ a ^ (Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) = a := by
  obtain ⟨x, rfl⟩ := psi_surj v.P a
  have hw : w.asIdeal = v.P.under (𝓞 k) := v.ov
  have h := psi_pow_smul hφ r ((φ⁻¹ ^ r : G) • x)
  rw [smul_smul, inv_pow, mul_inv_cancel, one_smul, ← inv_pow] at h
  change σ (IsLocalRing.residue _ (algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing v.P) x)) ^ _ = psi v.P x
  rw [hσ, hw]
  exact h.symm
end Frob
end EtaleCohomologyTheory
