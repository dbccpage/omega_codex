import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem below_ex (f : k →+* k') (w : AutomorphicTensorProduct.Pl k') : ∃ v : AutomorphicTensorProduct.Pl k,
    ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := by
  have hp : (w.asIdeal.comap (RingOfIntegers.mapRingHom f)).IsPrime := Ideal.comap_isPrime _ _
  have hN : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have hb : w.asIdeal.comap (RingOfIntegers.mapRingHom f) ≠ ⊥ := by
    intro e
    have : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) ∈ w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.absNorm_mem _
    rw [e, Ideal.mem_bot] at this
    exact hN (by exact_mod_cast this)
  exact ⟨⟨_, hp, hb⟩, fun x => Iff.rfl⟩
theorem below_spec (f : k →+* k') (w : AutomorphicTensorProduct.Pl k') :
    (below f w).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
  have := Classical.epsilon_spec (below_ex f w)
  ext x; exact this x
theorem below_eq {f : k →+* k'} {w : AutomorphicTensorProduct.Pl k'} {v : AutomorphicTensorProduct.Pl k} :
    below f w = v ↔ v.asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
  rw [← below_spec]; exact ⟨fun e => by rw [e], fun e => HeightOneSpectrum.ext e.symm⟩
theorem placeUnder_eq_iff_comap₂ {h : k ≤ k'} {w : AutomorphicTensorProduct.Pl k'} {v : AutomorphicTensorProduct.Pl k} :
    und h w = v ↔ v.asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom (incl h)) := below_eq
theorem mem_placesOver₆ {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} : w ∈ ov h v ↔ und h w = v := by
  letI := (incl h).toAlgebra
  rw [ov, AutomorphicRepresentationsGL.mem_placesOver_iff₃, placeUnder_eq_iff_comap₂, eq_comm]
  exact Iff.rfl
theorem placeUnder_trans₂ (h : k ≤ k') (h' : k' ≤ k'') (w : AutomorphicTensorProduct.Pl k'') : und (h.trans h') w = und h (und h' w) := by
  rw [placeUnder_eq_iff_comap₂, below_spec, below_spec, Ideal.comap_comap]; rfl
theorem below_comp (f : k →+* k') (g : k' →+* k'') (w : AutomorphicTensorProduct.Pl k'') : below (g.comp f) w = below f (below g w) := by
  rw [below_eq, below_spec, below_spec, Ideal.comap_comap]; rfl
theorem placesOver_nonempty (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : (ov h v).Nonempty := by
  let _ := (incl h).toAlgebra
  obtain ⟨Q, hQ⟩ := (Ideal.nonempty_primesOver (S := 𝓞 k') v.asIdeal)
  have hb : Q ≠ ⊥ := fun e => v.ne_bot (by
    have := hQ.2.over; rw [this, e]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
  refine ⟨⟨Q, hQ.1, hb⟩, ?_⟩
  rw [ov, AutomorphicRepresentationsGL.mem_placesOver_iff₃]; exact hQ.2.over.symm
theorem exists_placeUnder_eq₂ (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : ∃ w, und h w = v := by
  obtain ⟨w, hw⟩ := placesOver_nonempty h v; exact ⟨w, mem_placesOver₆.1 hw⟩
theorem placeUnder_surjective (h : k ≤ k') : Function.Surjective (und h) := exists_placeUnder_eq₂ h
theorem fib_finite (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) : {w | und h w = v}.Finite :=
  (ov h v).finite_toSet.subset fun _ hw => mem_placesOver₆.2 hw
theorem eventually_placeUnder {h : k ≤ k'} {P : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ v in cofinite, P v) : ∀ᶠ w in cofinite, P (und h w) := by
  rw [Filter.eventually_cofinite] at *
  exact (H.biUnion fun v _ => fib_finite h v).subset fun w hw => Set.mem_biUnion (x := und h w) hw rfl
theorem eventually_iff_forall_placesOver {h : k ≤ k'} {Q : AutomorphicTensorProduct.Pl k' → Prop} : (∀ᶠ w in cofinite, Q w) ↔ ∀ᶠ v in cofinite, ∀ w ∈ ov h v, Q w := by
  constructor
  · intro H
    rw [Filter.eventually_cofinite] at *
    refine (H.image (und h)).subset fun v hv => ?_
    simp only [Set.mem_setOf_eq, not_forall] at hv
    obtain ⟨w, hw, q⟩ := hv
    exact ⟨w, q, mem_placesOver₆.1 hw⟩
  · intro H
    filter_upwards [eventually_placeUnder (h := h) H] with w hw using hw w (mem_placesOver₆.2 rfl)
theorem ev_ov' {h : k ≤ k'} {Q : AutomorphicTensorProduct.Pl k' → Prop} : (∀ᶠ w in cofinite, Q w) ↔ ∀ᶠ v in cofinite, ∀ w, und h w = v → Q w :=
  eventually_iff_forall_placesOver.trans ⟨fun H => H.mono fun _ hv w hw => hv w (mem_placesOver₆.2 hw), fun H => H.mono fun _ hv w hw => hv w (mem_placesOver₆.1 hw)⟩
end BaseChangeAndInduction
