import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroupSurjectivity.InertiaLift

namespace AbsoluteGrothendieck.ThricePuncturedLine
open NumberField
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)

theorem exists_inertia_not_mem_of_index_prime {l : ℕ} [Fact l.Prime] (hR : Reg l) (K : IntermediateField ℚ (Kb ℚ)) [NumberField K]
    [IsCyclotomicExtension {l} ℚ K] (M : Subgroup (Kb ℚ ≃ₐ[K] Kb ℚ)) (hn : M.Normal)
    (ho : IsOpen (M : Set (Kb ℚ ≃ₐ[K] Kb ℚ))) (hi : M.index = l) :
    ∃ (q : ℕ) (O : ValuationSubring (Kb ℚ)) (φ : Kb ℚ ≃ₐ[K] Kb ℚ),
      q.Prime ∧ (q : Kb ℚ) ∈ O.nonunits ∧ φ ∉ M ∧ on_r K φ ∈ Inr O := by
  have := isGalois_algClosure_rat_intermediateField K
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField K (Kb ℚ), L.fixingSubgroup = M :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨M, Subgroup.isClosed_of_isOpen M ho⟩⟩
  subst hL
  have : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).1 hn
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).1 ho
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨P, hP, h⟩ := hR K L ((IntermediateField.finrank_eq_fixingSubgroup_index _ L).trans hi)
  obtain ⟨g, g1, g2, g3⟩ := on_ram K L P h
  let j : L →+* Kb ℚ := algebraMap L (Kb ℚ)
  obtain ⟨O, o1, o2⟩ := on_val (j.comp (algebraMap (𝓞 L) L))
    (j.injective.comp RingOfIntegers.coe_injective) P
  obtain ⟨q, hq, hqP⟩ := on_prime P
  have k1 : ∀ z : L, j z ∈ O → j (g z) - j z ∈ O.nonunits := fun z hz =>
    on_keep j o1 o2 (g : L →+* L) g2 hz
  have k2 : ∀ z : L, j z ∈ O → j (g⁻¹ z) - j z ∈ O.nonunits := fun z hz =>
    on_keep j o1 o2 ((g⁻¹ : L ≃ₐ[K] L) : L →+* L) g3 hz
  have c : ∀ z : L, on_r K (g.liftNormal (Kb ℚ)) (j z) = j (g z) := fun z => g.liftNormal_commutes (Kb ℚ) z
  obtain ⟨τ, t1, t2⟩ := on_lift (L.restrictScalars ℚ) O (on_r K (g.liftNormal (Kb ℚ)))
    (fun z hz => by
      have e := c ⟨z, hz⟩
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · have h2 := O.add_mem _ _ (O.nonunits_subset (k1 ⟨z, hz⟩ h1)) h1
        rw [← e] at h2
        simpa [j] using h2
      · have h3 : j (g ⟨z, hz⟩) ∈ O := by rw [← e]; exact h1
        have h2 := O.add_mem _ _ (O.nonunits_subset (k2 _ h3)) h3
        have h4 : g⁻¹ (g ⟨z, hz⟩) = ⟨z, hz⟩ := g.symm_apply_apply _
        rw [sub_add_cancel, h4] at h2
        exact h2)
    (fun z hz h1 => by
      have h2 := k1 ⟨z, hz⟩ h1
      rw [← c] at h2
      exact h2)
  obtain ⟨φ, rfl⟩ := (on_r_mem K τ).2 fun z hz =>
    (t2 z (L.algebraMap_mem ⟨z, hz⟩)).trans ((g.liftNormal (Kb ℚ)).commutes ⟨z, hz⟩)
  refine ⟨q, O, φ, hq, by simpa using (o2 q).2 hqP, fun hφ => g1 (AlgEquiv.ext fun z => j.injective ?_), t1⟩
  rw [← c]
  exact (t2 z z.2).symm.trans ((IntermediateField.mem_fixingSubgroup_iff L φ).1 hφ z z.2)

theorem on_K (l : ℕ) [hl : Fact l.Prime] : ∃ (K : IntermediateField ℚ (Kb ℚ)) (_ : NumberField K),
    IsCyclotomicExtension {l} ℚ K ∧ (on_r K).range = Hmu ℚ l := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  have := isGalois_rat_Kb
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb ℚ) l
  have h1 := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have h0 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨IntermediateField.adjoin ℚ {ζ}, ⟨⟩, h1, ?_⟩
  ext σ
  rw [on_r_mem]
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact h _ (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i)
  · induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h ζ hζ.pow_eq_one
    | algebraMap x => simp only [eq_ratCast, map_ratCast]
    | add x y _ _ h2 h3 => rw [map_add, h2, h3]
    | inv x _ h2 => rw [map_inv₀, h2]
    | mul x y _ _ h2 h3 => rw [map_mul, h2, h3]

end AbsoluteGrothendieck.ThricePuncturedLine
