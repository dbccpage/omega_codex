import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.InertPlaces
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {k : Fld} [NumberField k] [IsCMField k]
abbrev cO (k : Fld) [NumberField k] [IsCMField k] : 𝓞 k →+* 𝓞 k :=
  RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom
theorem exists_nonreal : ∃ θ : 𝓞 k, cO k θ ≠ θ := by
  by_contra h
  push Not at h
  apply IsCMField.complexConj_ne_one k
  ext x
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) x
  have e : ∀ c : 𝓞 k, IsCMField.complexConj k (algebraMap (𝓞 k) k c) = algebraMap (𝓞 k) k c := fun c =>
    congrArg (algebraMap (𝓞 k) k) (h c)
  simp [map_div₀, e]
theorem mem_of_fixed {v : Pl k} (h : cv v = v) (hp : (Ideal.absNorm v.asIdeal).Prime) (θ : 𝓞 k) : cO k θ - θ ∈ v.asIdeal := by
  obtain ⟨f, hf, e⟩ := UnitaryConverseTheorem.UnitaryConverseAssembly.card_eq v
  rw [← absNorm_eq_card] at e
  have f1 : f = 1 := by
    by_contra c
    rw [e] at hp
    exact Nat.Prime.not_prime_pow (by omega) hp
  subst f1
  rw [pow_one] at e
  have : Fact (UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ v).Prime := ⟨UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ v⟩
  let _ := Ideal.Quotient.field v.asIdeal
  have := UnitaryConverseTheorem.UnitaryConverseAssembly.fin_res v
  have inj : Function.Injective (ZMod.castHom (dvd_refl (UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ v)) (𝓞 k ⧸ v.asIdeal)) := (ZMod.castHom _ _).injective
  have bij := inj.bijective_of_nat_card_le (by rw [← absNorm_eq_card, e, Nat.card_zmod])
  obtain ⟨m, hm⟩ := bij.2 (Ideal.Quotient.mk v.asIdeal θ)
  have hi : θ - (m.val : 𝓞 k) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hm, map_natCast, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
  have h2 : cO k (θ - (m.val : 𝓞 k)) ∈ v.asIdeal := by
    have : θ - (m.val : 𝓞 k) ∈ (cv v).asIdeal := by rw [h]; exact hi
    exact (mem_below _ v _).1 this
  rw [map_sub, map_natCast] at h2
  have := v.asIdeal.sub_mem h2 hi
  simpa using this
theorem nonsplit_sq : ∃ D : Finset (Pl k), ∀ v ∉ D, ¬ Split v → ((UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ v : ℕ) : ℝ) ^ 2 ≤ SymplecticTransfer.qv v := by
  obtain ⟨θ, hθ⟩ := exists_nonreal (k := k)
  have ne : cO k θ - θ ≠ 0 := sub_ne_zero.2 hθ
  have fin := Ideal.finite_factors (I := Ideal.span {cO k θ - θ}) (by simpa using ne)
  refine ⟨fin.toFinset, fun v hv hs => ?_⟩
  have hc : cv v = v := not_not.1 hs
  obtain ⟨f, hf, e⟩ := UnitaryConverseTheorem.UnitaryConverseAssembly.card_eq v
  have p1 := (UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ v).one_lt
  rcases Nat.lt_or_ge f 2 with h | h
  · exfalso
    obtain rfl : f = 1 := by omega
    rw [pow_one, ← absNorm_eq_card] at e
    refine hv (fin.mem_toFinset.2 ?_)
    rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
    exact mem_of_fixed hc (e ▸ UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ v) θ
  · rw [SymplecticTransfer.residueCard_eq_card_quotient₂, e, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast p1.le) h
theorem exists_summable_majorant_nonsplit : ∃ (D : Finset (Pl k)) (d : Pl k → ℝ), Summable d ∧ (∀ v, 0 ≤ d v) ∧ ∀ v ∉ D, ¬ Split v → (SymplecticTransfer.qv v : ℝ)⁻¹ ≤ d v := by
  obtain ⟨D, hD⟩ := nonsplit_sq (k := k)
  refine ⟨D, fun w => ((UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ w : ℕ) : ℝ) ^ (-(2 : ℝ)), UnitaryConverseTheorem.UnitaryConverseAssembly.summable_residueChar_rpow_neg (E := k) one_lt_two, fun v => by positivity, fun v hv hs => ?_⟩
  have p1 : (0 : ℝ) < (UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ v : ℕ) := by exact_mod_cast (UnitaryConverseTheorem.UnitaryConverseAssembly.residueChar_prime₂ v).pos
  have := hD v hv hs
  show _ ≤ ((UnitaryConverseTheorem.UnitaryConverseAssembly.placeResidueChar₂ v : ℕ) : ℝ) ^ (-(2 : ℝ))
  rw [Real.rpow_neg p1.le, Real.rpow_two]
  exact inv_anti₀ (by positivity) this
end AutomorphicTensorProduct
