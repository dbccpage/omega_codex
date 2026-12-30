import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CanonicalMap.HyperellipticCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem dx_ne_zero_of_transcendental {v : F} (hv : Transcendental k v) : dx k F v ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := exists_const_of_dx_eq_zero h
  exact hv (hc ▸ isAlgebraic_algebraMap c)

theorem rat_field (E : IntermediateField k F) (h2 : Module.finrank E F = 2) {u : F} (hu : E = k⟮u⟯)
    {v : F} (hvE : v ∈ E) (hv : Transcendental k v) {ω : F} (hω : ω ∈ WW (0 : Dv k F)) (hω0 : ω ≠ 0)
    (hw : ω / dx k F v ∈ E) : False := by
  obtain ⟨hfin, A, h1, h2', h3⟩ := subfield_functionField_of_nonconstant_mem E hvE hv
  letI := A
  haveI := h1
  haveI := h2'
  haveI := hfin
  have huE : u ∈ E := hu ▸ IntermediateField.mem_adjoin_simple_self k u
  have hg0 : gen k E = 0 := (g0 (k := k) (F := E)).mpr ⟨⟨u, huE⟩, by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
    exact hu.symm⟩
  let w : E := ⟨ω / dx k F v, hw⟩
  have hdv := dx_ne_zero_of_transcendental hv
  have hw0 : w ≠ 0 := fun h => by
    have : ω / dx k F v = 0 := congrArg Subtype.val h
    rcases div_eq_zero_iff.mp this with h' | h'
    · exact hω0 h'
    · exact hdv h'
  have hX : algebraMap E F (algebraMap (RatFunc k) E RatFunc.X) = v := h3
  have hωe : algebraMap E F w * dx k F (algebraMap E F (algebraMap (RatFunc k) E RatFunc.X)) = ω := by
    rw [hX]
    show ω / dx k F v * dx k F v = ω
    exact div_mul_cancel₀ ω hdv
  have hfund := fund (k := k) (F := E) F
  have hwW : w ∈ WW (0 : Dv k E) := Or.inr fun V => by
    rw [Finsupp.coe_zero, Pi.zero_apply]
    obtain ⟨t, ht⟩ := exists_isUnif_thm V
    obtain ⟨-, he1, hsum⟩ := hfund.2 V t ht
    have hne : ∃ V' : Place k F, V'.1.comap (algebraMap E F) = V.1 := by
      by_contra hc
      push Not at hc
      have hempty : {V' : Place k F | V'.1.comap (algebraMap E F) = V.1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun V' h => hc V' h
      rw [hempty, finsum_mem_empty] at hsum
      omega
    obtain ⟨V', hV'⟩ := hne
    have hl := formOrder_pullback (F := E) (F' := F) hV' ht hw0
    rw [hωe] at hl
    have hωV : 0 ≤ formOrder₂ V' ω := by
      have := (hω.resolve_left hω0) V'
      simpa using this
    have he := he1 V' hV'
    nlinarith
  have hdm : 0 < Module.finrank k (FormSubspaceOfDivisor (0 : Dv k E)) := by
    have := finiteDimensional_WS (0 : Dv k E)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨w, Submodule.subset_span hwW⟩, fun h => hw0 (congrArg Subtype.val h)⟩
  rw [← genus_eq_finrank_formSubspace_zero] at hdm
  omega

theorem adjoin_ratios_union_forms_div_dx_eq_top (hg : 2 ≤ gen k F) : IntermediateField.adjoin k
    (rat k F ∪ {z | ∃ f ∈ WW (0 : Dv k F), ∃ v ∈ rat k F, z = f / dx k F v}) = ⊤ := by
  have hcG : can k F ≤ IntermediateField.adjoin k
      (rat k F ∪ {z | ∃ f ∈ WW (0 : Dv k F), ∃ v ∈ rat k F, z = f / dx k F v}) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  rcases canonicalSubfield_eq_top_or_finrank_eq_two hg with htop | ⟨h2, u, hu⟩
  · rw [htop] at hcG
    exact top_le_iff.mp hcG
  obtain ⟨r, hr, hrg, f, hf, hW, hs⟩ := exists_spanning_family_regular_forms hg
  have h0 := hf.ne_zero
  have hvrat : f ⟨1, by omega⟩ / f 0 ∈ rat k F := ⟨_, hW _, _, hW 0, rfl⟩
  have hvE : f ⟨1, by omega⟩ / f 0 ∈ can k F := IntermediateField.subset_adjoin k (rat k F) hvrat
  have hvt : Transcendental k (f ⟨1, by omega⟩ / f 0) := transcendental_ratio_of_linearIndependent f hr hf
  have hwG : f 0 / dx k F (f ⟨1, by omega⟩ / f 0) ∈ IntermediateField.adjoin k
      (rat k F ∪ {z | ∃ f ∈ WW (0 : Dv k F), ∃ v ∈ rat k F, z = f / dx k F v}) :=
    IntermediateField.subset_adjoin k _ (Or.inr ⟨f 0, hW 0, _, hvrat, rfl⟩)
  have hwE : f 0 / dx k F (f ⟨1, by omega⟩ / f 0) ∉ can k F := fun h =>
    rat_field (can k F) h2 hu hvE hvt (hW 0) (h0 0) h
  have : FiniteDimensional (can k F) F := Module.finite_of_finrank_pos (by omega)
  have hli : LinearIndependent (can k F) ![1, f 0 / dx k F (f ⟨1, by omega⟩ / f 0)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp at hst
      exact ⟨hst, rfl⟩
    · exfalso
      apply hwE
      have ht' : (t : F) ≠ 0 := fun h => ht (Subtype.ext h)
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_one] at hst
      have e : f 0 / dx k F (f ⟨1, by omega⟩ / f 0) = -(s : F) / (t : F) := by
        field_simp
        linear_combination hst
      rw [e]
      exact div_mem (neg_mem s.2) t.2
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simp [h2])
  rw [eq_top_iff]
  intro z _
  have hz : z ∈ Submodule.span (can k F) (Set.range ![1, f 0 / dx k F (f ⟨1, by omega⟩ / f 0)]) := by
    rw [hsp]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, rfl⟩ := hz
  rw [Fin.sum_univ_two]
  show c 0 • (1 : F) + c 1 • (f 0 / dx k F (f ⟨1, by omega⟩ / f 0)) ∈ _
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  exact add_mem (hcG (c 0).2) (mul_mem (hcG (c 1).2) hwG)

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
