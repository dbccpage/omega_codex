import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Pointwise IsLocalRing
noncomputable section
variable {L M : Type} [Field L] [Field M] [Algebra L M] {O : ValuationSubring M}

theorem mem_valuationSubring_of_mem_R (r : M) (hr : r ∈ valuationRingsOverInter L O) : r ∈ O := hr O fun _ _ h ↦ h

theorem algEquiv_mem_valuationSubring [Algebra.IsAlgebraic L M] (δ : M ≃ₐ[L] M)
    (hc : ∀ r : valuationRingsOverInter L O, O.valuation (δ r) < 1 → O.valuation (r : M) < 1) {z : M} (hz : z ∈ O) : δ z ∈ O := by
  obtain ⟨c, hc1, d, hd1, hc0, hci, e⟩ := exists_fraction_valuationRingsOverInter (L := L) (O := O) (fun _ _ h ↦ h) hz
  have h1 : (δ c)⁻¹ ∈ O := by
    by_contra hn
    exact (valuation_lt_one_iff_inv_not_mem₃ O hc0).1 (hc ⟨c, hc1⟩ ((valuation_lt_one_iff_inv_not_mem₃ O (by simpa using hc0)).2 hn)) hci
  have h2 : δ z = δ d * (δ c)⁻¹ := by
    rw [← e, map_mul, mul_inv_cancel_right₀ (by simpa using hc0)]
  rw [h2]
  exact mul_mem (mem_valuationSubring_of_mem_R _ (algEquiv_mem_valuationRingsOverInter δ hd1)) h1

variable (L O) in
def residueMapOnSubring : valuationRingsOverInter L O →+* ResidueField O :=
  (residue O).comp (Subring.inclusion (S := valuationRingsOverInter L O) (T := O.toSubring) mem_valuationSubring_of_mem_R)

theorem rho_eq_residue (r : valuationRingsOverInter L O) : residueMapOnSubring L O r = residue O ⟨r, mem_valuationSubring_of_mem_R _ r.2⟩ := rfl

theorem rho_eq_zero_iff_valuation_lt_one (r : valuationRingsOverInter L O) : residueMapOnSubring L O r = 0 ↔ O.valuation (r : M) < 1 := by
  rw [rho_eq_residue, residue_eq_zero_iff]
  exact ValuationSubring.valuation_lt_one_iff O ⟨r, mem_valuationSubring_of_mem_R _ r.2⟩

theorem exists_residue_mul_rho_eq [Algebra.IsAlgebraic L M] (z : O) : ∃ c d : valuationRingsOverInter L O, residueMapOnSubring L O c ≠ 0 ∧ (z : M) * c = d ∧
    residue O z * residueMapOnSubring L O c = residueMapOnSubring L O d := by
  obtain ⟨c, hc1, d, hd1, hc0, hci, e⟩ := exists_fraction_valuationRingsOverInter (L := L) (O := O) (fun _ _ h ↦ h) z.2
  refine ⟨⟨c, hc1⟩, ⟨d, hd1⟩, fun h => (valuation_lt_one_iff_inv_not_mem₃ O hc0).1 ((rho_eq_zero_iff_valuation_lt_one _).1 h) hci, e, ?_⟩
  rw [rho_eq_residue, rho_eq_residue, ← map_mul]
  congr 1
  exact Subtype.ext e

variable (L O) in
abbrev galoisInvariantSubring : Subring (valuationRingsOverInter L O) := FixedPoints.subring (valuationRingsOverInter L O) (M ≃ₐ[L] M)

theorem exists_algebraMap_eq_of_A [IsGalois L M] (a : galoisInvariantSubring L O) : ∃ x : L, algebraMap L M x = ((a : valuationRingsOverInter L O) : M) :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun g ↦ congrArg Subtype.val (a.2 g)

theorem ker_rho_under_isMaximal [IsGalois L M] : ((RingHom.ker (residueMapOnSubring L O)).under (galoisInvariantSubring L O)).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J a _ ha haJ => ?_⟩
  · have h1 : residueMapOnSubring L O 1 = 0 := h
    rw [map_one] at h1
    exact one_ne_zero h1
  · have h1 : ¬ O.valuation ((a : valuationRingsOverInter L O) : M) < 1 := fun h => ha ((rho_eq_zero_iff_valuation_lt_one _).2 h)
    obtain ⟨x, hx⟩ := exists_algebraMap_eq_of_A a
    have h0 : ((a : valuationRingsOverInter L O) : M) ≠ 0 := fun h => h1 (by rw [h]; simp)
    have h2 : ((a : valuationRingsOverInter L O) : M)⁻¹ ∈ O := by
      by_contra hn
      exact h1 ((valuation_lt_one_iff_inv_not_mem₃ O h0).2 hn)
    have h3 : ((a : valuationRingsOverInter L O) : M)⁻¹ ∈ valuationRingsOverInter L O := fun V hV => hV _ ⟨x⁻¹, by rw [map_inv₀, hx]⟩ h2
    let b : galoisInvariantSubring L O := ⟨⟨_, h3⟩, fun g => Subtype.ext (by
      show g ((a : valuationRingsOverInter L O) : M)⁻¹ = ((a : valuationRingsOverInter L O) : M)⁻¹
      rw [← hx, ← map_inv₀, g.commutes])⟩
    have h4 : b * a = 1 := Subtype.ext (Subtype.ext (inv_mul_cancel₀ h0))
    rw [← h4]
    exact J.mul_mem_left b haJ

theorem rho_surjective_of_ker_isMaximal [Algebra.IsAlgebraic L M] (hQ : (RingHom.ker (residueMapOnSubring L O)).IsMaximal) :
    Function.Surjective (residueMapOnSubring L O) := by
  intro y
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨c, d, hc, -, e⟩ := exists_residue_mul_rho_eq (L := L) z
  obtain ⟨u, i, hi, hu⟩ := hQ.exists_inv (show c ∉ RingHom.ker (residueMapOnSubring L O) from hc)
  have h1 := congrArg (residueMapOnSubring L O) hu
  rw [map_add, (RingHom.mem_ker).1 hi, add_zero, map_mul, map_one] at h1
  refine ⟨u * d, ?_⟩
  rw [map_mul, ← e, mul_left_comm, h1, mul_one]

end
end AbsoluteGrothendieck.ThricePuncturedLine
