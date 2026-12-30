import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.UnramifiedSection

noncomputable section
namespace ProPGrothendieck.MarkedLine
open AbsoluteGrothendieck PowerSeries LaurentSeries IntermediateField
variable {K Ω C' : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {O : ValuationSubring K} [Field C'] {ε : F →ₐ[K] K⸨X⸩}
theorem integralSeriesToLaurent_injective : Function.Injective (io O) := by
  rw [io, RingHom.coe_comp]; exact HahnSeries.ofPowerSeries_injective.comp (PowerSeries.map_injective O.subtype Subtype.val_injective)
theorem algebraMap_laurentSeries_eq_ofPowerSeries_C (c : K) : algebraMap K K⸨X⸩ c = HahnSeries.ofPowerSeries ℤ K (C c) := rfl
theorem sum_algebraMap_mul_eq_zero_of_coeff_sum_eq_zero {I : Type} [Fintype I] (β : I → K) (w : I → O⟦X⟧) (h : ∀ n, ∑ i, β i * (coeff n (w i)).1 = 0) : ∑ i, algebraMap K K⸨X⸩ (β i) * io O (w i) = 0 := by
  simp only [algebraMap_laurentSeries_eq_ofPowerSeries_C, io, RingHom.comp_apply, ← map_mul, ← map_sum]
  rw [show ∑ i, C (β i) * PowerSeries.map O.subtype (w i) = 0 from PowerSeries.ext fun n => by simpa using h n, map_zero]
theorem exists_common_denominator_of_isOpenDiscChart (ch : IsOpenDiscChart O ε) {I : Type} [Fintype I] (f : I → F) : ∃ b ≠ 0, ∀ i, ∃ a, ε (f i) * io O b = io O a := by
  choose a b h e using ch.2
  refine ⟨∏ i, b (f i), Finset.prod_ne_zero_iff.2 fun i _ => h _, fun i => ?_⟩
  obtain ⟨d, o⟩ := Finset.dvd_prod_of_mem (fun i => b (f i)) (Finset.mem_univ i)
  exact ⟨a (f i) * d, by rw [o, map_mul, map_mul, ← mul_assoc, e]⟩
theorem exists_ringHom_extending_fractions [IsAlgClosed C'] [Algebra.IsAlgebraic F Ω] (ch : IsOpenDiscChart O ε) (Φ : O⟦X⟧ →+* C') (h : Function.Injective Φ) (j : K →+* C') (hj : ∀ a, Φ (C a) = j a) :
    ∃ ω : Ω →+* C', (∀ (f : F) a b, ε f * io O b = io O a → ω f * Φ b = Φ a) ∧ ∀ c, ω (algebraMap K Ω c) = j c := by
  let l := IsFractionRing.lift (K := FractionRing O⟦X⟧) (integralSeriesToLaurent_injective (O := O))
  obtain ⟨k, hk⟩ := ClosedSurfaceTowers.PuncturedCurveTower.exists_ringHom_factor_of_range_le ε.toRingHom l fun f => let ⟨a, b, o, e⟩ := ch.2 f
    ⟨algebraMap _ _ a / algebraMap _ _ b, by rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, ← e, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ integralSeriesToLaurent_injective).2 o)]; rfl⟩
  obtain ⟨ω, hω⟩ := GaussFieldAbelConverse.Mx.exists_ringHom_extension_of_algebraic₂ (algebraMap F Ω) Algebra.IsAlgebraic.isAlgebraic ((IsFractionRing.lift h).comp k)
  have e : ∀ (f : F) a b, ε f * io O b = io O a → ω f * Φ b = Φ a := fun f a b e => by
    have : k f * algebraMap _ _ b = algebraMap _ _ a := l.injective (by rw [map_mul, hk, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]; exact e)
    simpa [← show _ = IsFractionRing.lift h (k f) from hω f] using congrArg (IsFractionRing.lift h) this
  have : ∀ c : O, ω (algebraMap K Ω c) = j c := fun c => by simpa [hj] using e (algebraMap K F c) (C c) 1 (by simp [io, algebraMap_laurentSeries_eq_ofPowerSeries_C])
  exact ⟨ω, e, fun c => (O.mem_or_inv_mem c).elim (this ⟨c, ·⟩) fun o => inv_injective (by simpa using this ⟨_, o⟩)⟩
theorem exists_sum_eq_of_mem_adjoin {k : Type} [Field k] [Algebra k Ω] [Algebra.IsAlgebraic F Ω] {T : Set Ω} (hT : T ⊆ F) {z} (hz : z ∈ adjoin k T) :
    ∃ (n : ℕ) (α : Fin n → k) (f : Fin n → F), z = ∑ i, algebraMap k Ω (α i) * f i := by
  have : z ∈ (adjoin F ((algebraMap k Ω).range.toSubmonoid : Set Ω)).toSubalgebra.toSubmodule := Subfield.closure_mono
    (Set.union_subset Set.subset_union_right fun y o => Or.inl (Set.mem_range_self (f := algebraMap F Ω) ⟨y, hT o⟩)) hz
  rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x, Algebra.adjoin_eq_span, Submonoid.closure_eq] at this
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 this
  choose α e using fun i => (g i).2
  exact ⟨n, α, f, Finset.sum_congr rfl fun i _ => by rw [e, mul_comm]; rfl⟩
end ProPGrothendieck.MarkedLine
