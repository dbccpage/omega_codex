import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.KummerNorms.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.KummerNorms.NormSymmetryGeneral

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem kummerSymbolOnInertiaFixedField_holds₂ : InertiaSubgroupProperty p := by
  intro H ζ α β hζ hζK haK hbK hα hβ hN
  obtain ⟨g, hgc, hge⟩ := hN
  have hp : p.Prime := Fact.out
  let K := inertiaSubgroupFixedField p H
  let ζ' : K := ⟨ζ, hζK⟩
  let a' : K := ⟨α ^ p, haK⟩
  let b' : K := ⟨β ^ p, hbK⟩
  have hinj : Function.Injective (algebraMap K (PadicAlgebraicClosure p)) := (algebraMap K (PadicAlgebraicClosure p)).injective
  have hζ' : IsPrimitiveRoot ζ' p := IsPrimitiveRoot.of_map_of_injective (f := algebraMap K (PadicAlgebraicClosure p)) hζ hinj
  have hα' : α ∉ Set.range (algebraMap K (PadicAlgebraicClosure p)) := by
    rintro ⟨c, hc⟩
    exact hα (hc ▸ c.2)
  have hβ' : β ∉ Set.range (algebraMap K (PadicAlgebraicClosure p)) := by
    rintro ⟨c, hc⟩
    exact hβ (hc ▸ c.2)
  have hlift : g ∈ lifts (algebraMap K (PadicAlgebraicClosure p)) :=
    (lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hgc n⟩, rfl⟩
  obtain ⟨g', hg'⟩ := (mem_lifts g).1 hlift
  have hg : ∏ j ∈ Finset.range p, aeval (algebraMap K (PadicAlgebraicClosure p) ζ' ^ j * α) g' =
      algebraMap K (PadicAlgebraicClosure p) b' := by
    simp only [← eval_map_algebraMap, hg']
    exact hge
  obtain ⟨h, hh⟩ := kummer_norm_symm hp hζ' (a := a') (b := b') rfl rfl hα' hβ' g' hg
  refine ⟨h.map (algebraMap K (PadicAlgebraicClosure p)), fun i => ?_, ?_⟩
  · rw [coeff_map]
    exact (h.coeff i).2
  · simp only [eval_map_algebraMap]
    exact hh

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
