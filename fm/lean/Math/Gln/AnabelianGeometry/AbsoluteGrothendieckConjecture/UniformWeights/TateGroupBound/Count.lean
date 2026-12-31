import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.InvariantCharacters

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {U : Subgroup G} {x : G} {χ : G → ZMod p}
variable {d : ℕ} {a : Fin d → U} {ρ : Fin d → MonoidAlgebra (ZMod p) U}

omit [CompactSpace G] in
theorem mk_mem_subgroupInvariants_of_translate (l : G → ZMod p) (f : locConstFuns p G (ZMod p)) (h : ∀ u ∈ U, ∀ y, f.1 (y * u) = f.1 y + l u) :
    (Submodule.Quotient.mk f : locConstQuotient (trivialZModRep p G)) ∈ subgroupInvariants p U (locConstQuotientRep (trivialZModRep p G)) := by
  intro u hu
  rw [rQ_mk₂, Submodule.Quotient.eq]
  refine ⟨l u, fun y => ?_⟩
  show f.1 (y * u) - f.1 y = l u
  rw [h u hu]; ring

theorem tateGroupBound_pair (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G))
    (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤) (hF : foxSecondClause (p := p) a ρ)
    (hT : tateVanishingClass p U x (ZMod p) (trivialZModRep p G)) (l l' : G → ZMod p) (hl : IsLocallyConstantCharacter₂ p U l) (hl' : IsLocallyConstantCharacter₂ p U l')
    (hx : ∀ y ∈ U, l (x * y * x⁻¹) = l y) (hx' : ∀ y ∈ U, l' (x * y * x⁻¹) = l' y)
    (h0 : l (x ^ p) = 0) (h0' : l' (x ^ p) = 0) :
    ∃ (s t : ZMod p) (μ : G → ZMod p), (s ≠ 0 ∨ t ≠ 0) ∧ IsLocallyConstantCharacter₂ p U μ ∧
      ∀ y ∈ U, s * l y + t * l' y = ∑ j ∈ Finset.range p, μ (x ^ j * y * (x ^ j)⁻¹) := by
  obtain ⟨f, hf, hfx⟩ := exists_fixed_fun_of_invariant_character hc hUo l hl hx h0
  obtain ⟨f', hf', hfx'⟩ := exists_fixed_fun_of_invariant_character hc hUo l' hl' hx' h0'
  have fx : ∀ g : locConstFuns p G (ZMod p), (∀ y, g.1 (y * x) = g.1 y) →
      locConstQuotientRep (trivialZModRep p G) x (Submodule.Quotient.mk g) = Submodule.Quotient.mk g := fun g hg => by
    rw [rQ_mk₂]; congr 1; exact Subtype.ext (funext hg)
  obtain ⟨s, t, hst, z₁, hz⟩ := fixed_invariants_dependent_mod_norms hc hUo hD hF hT ⟨_, mk_mem_subgroupInvariants_of_translate l f hf⟩ ⟨_, mk_mem_subgroupInvariants_of_translate l' f' hf'⟩
    (Subtype.ext (fx f hfx)) (Subtype.ext (fx f' hfx'))
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ z₁.1
  have hCo : ∀ u ∈ U, ∀ y, g.1 (y * u) - g.1 y = g.1 u - g.1 1 :=
    fun u hu y => isClassFixedModOrbitFuns_of_mem_invariants (U := U) (trivialZModRep p G) g (by rw [hg]; exact z₁.2) u hu y
  have h1 := congrArg Subtype.val hz
  rw [operatorPowSum_actionOnInvariants, ← hg] at h1
  have h2 : (orbitFuns (trivialZModRep p G)).mkQ (s • f + t • f') =
      (orbitFuns (trivialZModRep p G)).mkQ (∑ j ∈ Finset.range p, locConstRep p G (ZMod p) (x ^ j) g) := by
    rw [map_add, map_smul, map_smul, map_sum]; exact h1
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h2
  obtain ⟨m, hm⟩ := h2
  have h3 : ∀ y, s * f.1 y + t * f'.1 y - ∑ j ∈ Finset.range p, g.1 (y * x ^ j) = m := fun y => by
    have := hm y
    rw [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply] at this
    exact this
  refine ⟨s, t, fun v => g.1 ((x ^ (p - 1))⁻¹ * v * x ^ (p - 1)) - g.1 1, hst, ⟨?_, fun y hy z hz => ?_⟩,
    fun y hy => ?_⟩
  · have h4 : IsLocallyConstant (fun u : U => g.1 ((x ^ (p - 1))⁻¹ * u.1 * x ^ (p - 1))) :=
      g.2.comp_continuous ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    exact h4.comp (fun v => v - g.1 1)
  · have hz' : (x ^ (p - 1))⁻¹ * z * x ^ (p - 1) ∈ U := by
      have := conj_mem_of_isCharacterWithKernel hc (x ^ (p - 1))⁻¹ hz; rwa [inv_inv] at this
    have e : (x ^ (p - 1))⁻¹ * (y * z) * x ^ (p - 1) =
        (x ^ (p - 1))⁻¹ * y * x ^ (p - 1) * ((x ^ (p - 1))⁻¹ * z * x ^ (p - 1)) := by
      generalize x ^ (p - 1) = w; group
    have := hCo _ hz' ((x ^ (p - 1))⁻¹ * y * x ^ (p - 1))
    beta_reduce
    rw [e]; linear_combination this
  · have h5 : ∀ j ∈ Finset.range p,
        g.1 ((x ^ (p - 1))⁻¹ * (x ^ j * y * (x ^ j)⁻¹) * x ^ (p - 1)) - g.1 1 =
        (fun i => g.1 (y * x ^ i) - g.1 (1 * x ^ i)) (p - 1 - j) := by
      intro j hj
      obtain ⟨k, hk⟩ : ∃ k, p - 1 = j + k := ⟨p - 1 - j, by have := Finset.mem_range.1 hj; omega⟩
      have hk2 : p - 1 - j = k := by omega
      have hy' : (x ^ k)⁻¹ * y * x ^ k ∈ U := by
        have := conj_mem_of_isCharacterWithKernel hc (x ^ k)⁻¹ hy; rwa [inv_inv] at this
      have e : (x ^ (j + k))⁻¹ * (x ^ j * y * (x ^ j)⁻¹) * x ^ (j + k) = (x ^ k)⁻¹ * y * x ^ k := by
        rw [pow_add]; generalize x ^ j = v; generalize x ^ k = w; group
      have e2 : y * x ^ k = x ^ k * ((x ^ k)⁻¹ * y * x ^ k) := by generalize x ^ k = w; group
      simp only [hk2]
      rw [hk, e, e2, one_mul, hCo _ hy']
    beta_reduce
    rw [Finset.sum_congr rfl h5, Finset.sum_range_reflect (fun i => g.1 (y * x ^ i) - g.1 (1 * x ^ i)) p,
      Finset.sum_sub_distrib]
    have a1 := h3 y
    have a2 := h3 1
    have a3 := hf y hy 1
    have a4 := hf' y hy 1
    rw [one_mul] at a3 a4
    linear_combination a1 - a2 - s * a3 - t * a4

theorem tate_group_count (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G))
    (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤) (hF : foxSecondClause (p := p) a ρ)
    (hT : tateVanishingClass p U x (ZMod p) (trivialZModRep p G)) : TateLe p U x := by
  intro l hl
  obtain ⟨v, v', hv, hv', hind⟩ := exists_independent_pair_sum_mul_eq_zero (fun i => l i (x ^ p))
  have hch : ∀ w : Fin 3 → ZMod p, IsLocallyConstantCharacter₂ p U (fun y => ∑ i, w i * l i y) := fun w => by
    refine ⟨?_, fun y hy z hz => ?_⟩
    · simp only [Fin.sum_univ_three]
      exact (((hl 0).1.1.comp (w 0 * ·)).add ((hl 1).1.1.comp (w 1 * ·))).add ((hl 2).1.1.comp (w 2 * ·))
    · simp only [(hl _).1.2 y hy z hz, mul_add, Finset.sum_add_distrib]
  have hin : ∀ w : Fin 3 → ZMod p, ∀ y ∈ U, ∑ i, w i * l i (x * y * x⁻¹) = ∑ i, w i * l i y :=
    fun w y hy => by simp only [(hl _).2 y hy]
  obtain ⟨s, t, μ, hst, hμ, e⟩ := tateGroupBound_pair hc hUo hD hF hT _ _ (hch v) (hch v') (hin v) (hin v') hv hv'
  refine ⟨s • v + t • v', μ, hind s t hst, hμ, fun y hy => ?_⟩
  rw [← e y hy]
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
