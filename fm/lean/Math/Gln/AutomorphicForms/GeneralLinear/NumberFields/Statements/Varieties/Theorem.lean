import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.HasseWeil
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.Reciprocity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Polynomial
open scoped ComplexConjugate

namespace GeneralLinearForms.MainStatements₂.Varieties

theorem onGood [Footing] (K : Type) [Field K] [NumberField K] (g : Good K) : OnGood Good K := by
  have G := goodOf.fields K g
  refine ⟨fun X P h i l π m τ z hz => ?_, fun X P h i l => G.foundations.unique _ _ ?_, fun X P α h c i l => ?_, fun ℓ _ j n r h => ?_⟩
  · have : z ∈ (P i).exponents τ := Multiset.mem_bind.2 ⟨π, m, by simpa [Isobaric.exponents] using hz⟩
    rw [h.hodge i l τ] at this
    obtain ⟨a, ha, e⟩ := Multiset.mem_sum.1 this
    exact ⟨a, Nat.lt_succ_iff.1 (Finset.mem_range.1 ha), Multiset.eq_of_mem_replicate e⟩
  · have su := (GoodField₂.formProperties_of_good g).sum
    filter_upwards [h.integral i l, (su.has (P i)).1.2] with v ⟨f, e⟩ s
    rw [(G.functoriality.1.of_dual _ v _ ((su.sat _ _ _).1 s)).2]
    have := congrArg (Polynomial.map conj) e
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom ℂ), e, Recip.monic_map] at this
    replace := congrArg Polynomial.roots this
    simp only [monic, roots_multiset_prod_X_sub_C] at this
    refine Multiset.map_injective (mul_right_injective₀ (pow_ne_zero i (Var.sqrt_ne v))) (.trans ?_ this.symm)
    simp
  · obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv 2
    obtain ⟨b, H, -, k⟩ := (free.fields K).cohomology X 2
    obtain ⟨ar, p⟩ := (inDegree X α c i l).adic 2 j b H (k j)
    obtain ⟨Q, f, -⟩ := Recip.form g j _ _ _ _ ar (p j).1
    rwa [G.foundations.unique _ _ ((counts G.ramanujan.1 G.foundations h c i l).trans f.roots.symm)]
  · obtain ⟨ar, w, p⟩ := geometric h
    obtain ⟨a, p⟩ := p j
    obtain ⟨Q, f, -⟩ := Recip.form g j _ _ _ _ ar p
    exact ⟨w, a, Q, p, f⟩

end GeneralLinearForms.MainStatements₂.Varieties
