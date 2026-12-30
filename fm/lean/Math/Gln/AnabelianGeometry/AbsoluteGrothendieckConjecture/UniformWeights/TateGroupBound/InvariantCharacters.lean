import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.DoubleQuotientInvariants

namespace AbsoluteGrothendieck.UniformWeights.TateGroupBound
open Classical Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {U : Subgroup G} {x : G} {χ : G → ZMod p}
variable {d : ℕ} {a : Fin d → U} {ρ : Fin d → MonoidAlgebra (ZMod p) U}

abbrev trivialZModRep (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : Representation (ZMod p) G (ZMod p) :=
  Representation.trivial (ZMod p) G (ZMod p)

theorem tateGroupBound_dep (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G))
    (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤) (hF : foxSecondClause (p := p) a ρ)
    (φ φ' : subgroupInvariants p U (locConstQuotientRep (locConstQuotientRep (trivialZModRep p G)))) : ∃ s t : ZMod p, (s ≠ 0 ∨ t ≠ 0) ∧
      ∃ q ∈ subgroupInvariants p U (locConstRep p G (locConstQuotient (trivialZModRep p G))), (orbitFuns (locConstQuotientRep (trivialZModRep p G))).mkQ q = s • φ.1 + t • φ'.1 := by
  obtain ⟨F, hFe⟩ := Submodule.Quotient.mk_surjective _ φ.1
  obtain ⟨F', hFe'⟩ := Submodule.Quotient.mk_surjective _ φ'.1
  have hCo := isClassFixedModOrbitFuns_of_mem_invariants (U := U) _ F (by rw [hFe]; exact φ.2)
  have hCo' := isClassFixedModOrbitFuns_of_mem_invariants (U := U) _ F' (by rw [hFe']; exact φ'.2)
  obtain ⟨e, m, he, hm⟩ := tateGroupBound_datA hF _ F hCo
  obtain ⟨e', m', he', hm'⟩ := tateGroupBound_datA hF _ F' hCo'
  obtain ⟨s, t, hst, h0⟩ : ∃ s t : ZMod p, (s ≠ 0 ∨ t ≠ 0) ∧ s * m + t * m' = 0 := by
    by_cases h : m = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨-m', m, Or.inr h, by ring⟩
  have hmk : (orbitFuns (locConstQuotientRep (trivialZModRep p G))).mkQ (s • F + t • F') = s • φ.1 + t • φ'.1 := by
    rw [map_add, map_smul, map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, hFe, hFe']
  have hCo2 := isClassFixedModOrbitFuns_of_mem_invariants (U := U) _ (s • F + t • F') (by
    rw [← Submodule.mkQ_apply, hmk]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ φ.2) (Submodule.smul_mem _ _ φ'.2))
  obtain ⟨q, hq, hqe⟩ := tateGroupBound_datB hc hUo hD hF _ _ hCo2 (fun i => s • e i + t • e' i)
    (fun i => by
      rw [map_add, map_smul, map_smul, he, he']
      show _ = (s • F.1 (a i) + t • F'.1 (a i)) - (s • F.1 1 + t • F'.1 1)
      rw [smul_sub, smul_sub]; abel)
    (by
      simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      refine Subtype.ext (funext fun y => ?_)
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, hm, hm']
      exact h0)
  exact ⟨s, t, hst, q, hq, hqe.trans hmk⟩

theorem fixed_invariants_dependent_mod_norms (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G))
    (hD : (Subgroup.closure (Set.range a)).topologicalClosure = ⊤) (hF : foxSecondClause (p := p) a ρ)
    (hT : tateVanishingClass p U x (ZMod p) (trivialZModRep p G)) (z z' : subgroupInvariants p U (locConstQuotientRep (trivialZModRep p G)))
    (hz : actionOnInvariants _ (Nor_of hc) z = z) (hz' : actionOnInvariants _ (Nor_of hc) z' = z') :
    ∃ s t : ZMod p, (s ≠ 0 ∨ t ≠ 0) ∧ ∃ z₁, s • z + t • z' = operatorPowSum p (actionOnInvariants _ (Nor_of hc)) z₁ := by
  have hs := smooth_locConstQuotientRep (trivialZModRep p G)
  have e1 := ioL_eq _ hs
  have e2 : ∀ (y : G) (v : locConstFuns p G (locConstQuotient (trivialZModRep p G))),
      (orbitFuns (locConstQuotientRep (trivialZModRep p G))).mkQ (locConstRep p G (locConstQuotient (trivialZModRep p G)) y v) =
      locConstQuotientRep (locConstQuotientRep (trivialZModRep p G)) y ((orbitFuns (locConstQuotientRep (trivialZModRep p G))).mkQ v) := fun _ _ => rfl
  refine exists_combination_eq_operatorPowSum _ (actionOnInvariants (locConstRep p G (locConstQuotient (trivialZModRep p G))) (Nor_of hc)) (actionOnInvariants (locConstQuotientRep (locConstQuotientRep (trivialZModRep p G))) (Nor_of hc))
    (actionOnInvariants_pow_prime _ _ (pow_prime_mem_of_indexCharacter hc)) (invariantsMap₂ _ _ _ e1) (invariantsMap₂ _ _ _ e2) (Im_inj _ _ _ e1 (ioL_inj _ hs))
    (Im_exact _ _ _ _ _ e1 e2 (ioL_inj _ hs) (ioL_exact _ hs)) (Im_t _ _ _ e1 _)
    (Im_t _ _ _ e2 _) (hasE_TT hc _ (hasE_E hc hUo)) (hT _) (fun φ φ' => ?_) z z' hz hz'
  obtain ⟨s, t, hst, q, hq, e⟩ := tateGroupBound_dep hc hUo hD hF φ φ'
  exact ⟨s, t, hst, ⟨q, hq⟩, Subtype.ext e⟩

theorem exists_fixed_fun_of_invariant_character (hc : isCharacterWithKernel₂ p U x χ) (hUo : IsOpen (U : Set G)) (l : G → ZMod p) (hl : IsLocallyConstantCharacter₂ p U l)
    (hx : ∀ y ∈ U, l (x * y * x⁻¹) = l y) (h0 : l (x ^ p) = 0) :
    ∃ f : locConstFuns p G (ZMod p), (∀ u ∈ U, ∀ y, f.1 (y * u) = f.1 y + l u) ∧ ∀ y, f.1 (y * x) = f.1 y := by
  let K : ZMod p → locConstFuns p G (ZMod p) := fun s => ⟨fun _ => s, IsLocallyConstant.const s⟩
  obtain ⟨g, hg⟩ := H1_E hc hUo (fun u : U => K (l u))
    ⟨hl.1.comp K, fun y z => Subtype.ext (funext fun _ => hl.2 y y.2 z z.2)⟩
  have hg1 : ∀ u ∈ U, ∀ y, g.1 (y * u) = g.1 y + l u := fun u hu y => by
    have : l u = g.1 (y * u) - g.1 y := congrArg (fun F : locConstFuns p G (ZMod p) => F.1 y) (hg ⟨u, hu⟩)
    rw [this]; ring
  have hI : locConstRep p G (ZMod p) x g - g ∈ subgroupInvariants p U (locConstRep p G (ZMod p)) := fun u hu =>
    Subtype.ext (funext fun y => by
      show g.1 (y * u * x) - g.1 (y * u) = g.1 (y * x) - g.1 y
      have e : y * u * x = y * x * (x⁻¹ * u * x) := by group
      have e2 : l (x⁻¹ * u * x) = l u := by
        rw [← hx _ (Nor_of hc u hu)]; congr 1; group
      rw [e, hg1 _ (Nor_of hc u hu), hg1 u hu, e2]; ring)
  obtain ⟨w, hw⟩ := (hasE_TT hc _ (hasE_E (M := ZMod p) hc hUo)).2 ⟨_, hI⟩ (Subtype.ext (by
    rw [operatorPowSum_actionOnInvariants]
    refine Subtype.ext (funext fun y => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply]
    show ∑ j ∈ Finset.range p, (g.1 (y * x ^ j * x) - g.1 (y * x ^ j)) = 0
    simp only [mul_assoc, ← pow_succ]
    rw [Finset.sum_range_sub (fun j => g.1 (y * x ^ j)), hg1 _ (pow_prime_mem_of_indexCharacter hc), h0]; simp))
  refine ⟨g - w.1, fun u hu y => ?_, fun y => ?_⟩
  · have : w.1.1 (y * u) = w.1.1 y := congrArg (fun F : locConstFuns p G (ZMod p) => F.1 y) (w.2 u hu)
    show g.1 (y * u) - w.1.1 (y * u) = g.1 y - w.1.1 y + l u
    rw [this, hg1 u hu]; ring
  · have : g.1 (y * x) - g.1 y = w.1.1 (y * x) - w.1.1 y :=
      congrArg (fun F : subgroupInvariants p U (locConstRep p G (ZMod p)) => F.1.1 y) hw
    show g.1 (y * x) - w.1.1 (y * x) = g.1 y - w.1.1 y
    linear_combination this

end
end AbsoluteGrothendieck.UniformWeights.TateGroupBound
