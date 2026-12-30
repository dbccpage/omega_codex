import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.BilinearForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Splittings.LinearPart

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Module MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem nf_of (ko : ProPGrothendieck.MarkedExtensions₂.B.LowOrderTerms) : ProPGrothendieck.MarkedExtensions₂.B.CohomologyNotFreeAtOrigin := by
  rintro p _ E _ _ _ W - - L o Φ _ rfl
  have c0 : ∀ x, constantCoeff (Φ.θ x) = 1 := nf_lat (constantCoeff.toMonoidHom.comp Φ.θ) ((WithPiTopology.continuous_constantCoeff o).comp Φ.ct.1) L.l L.onto fun x =>
    ⟨fun e => by simp [(Φ.val x).1 e], fun i e => by simp [(Φ.val x).2 i e]⟩
  have l1 : nfL o.subtype L.d 1 = 0 := LinearMap.ext fun y => by simp [nf_l]
  let T : (Fin L.d → PadicAlgCl p) →ₗ[PadicAlgCl p] _ := .pi fun i => nfL o.subtype L.d (Φ.θ (L.z i) - 1)
  have hT : Function.Injective T := (injective_iff_map_eq_zero _).2 fun y e => funext fun i => by
    obtain ⟨x, hx⟩ := L.onto (ofAdd (Pi.single i 1))
    have := nf_gen (G := Multiplicative (PadicAlgCl p)) (.mk' (fun x => ofAdd (nfL o.subtype L.d (Φ.θ x) y)) fun u v => by simp [nf_h1, c0, mul_comm])
      (continuous_ofAdd.comp (by
        simp only [nf_l, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
        exact continuous_finsetSum _ fun k _ => (continuous_subtype_val.comp ((((WithPiTopology.continuous_coeff o _).comp Φ.ct.1)).mul continuous_const)).mul continuous_const))
      L.S (fun j => congrArg ofAdd (by simpa [T, l1, ProfiniteLayer.z] using congrFun e j)) x
    exact (nf_x o.subtype i y).symm.trans ((Φ.val x).2 i hx ▸ congrArg toAdd this)
  let e := (LinearEquiv.ofInjective T hT).symm
  have hV : 4 ≤ finrank (PadicAlgCl p) T.range := by simpa [e.finrank_eq] using L.four
  have ha := IsFractionRing.injective (MvPowerSeries (Fin L.d) o) (FractionRing (MvPowerSeries (Fin L.d) o))
  let ε := o.subtype.comp (constantCoeff (σ := Fin L.d))
  let M := e.toLinearMap.dualMap.toAddMonoidHom.comp (nfL o.subtype L.d)
  have h1 : ∀ u v y, M (u * v) y = ε u * M v y + ε v * M u y := fun u v y => nf_h1 o.subtype u v (e y)
  have h2 : ∀ u v y, ε u = 0 → ε v = 0 → quadraticPartHom o.subtype L.d (e y) (u * v) = M u y * M v y := fun u v y => nf_h2 o.subtype u v (e y)
  have x0 : ∀ i, ε ((Φ.θ ∘ L.z - 1 :) i) = 0 := fun i => by simp [ε, c0]
  have x1 : ∀ i y, M ((Φ.θ ∘ L.z - 1 :) i) y = y.1 i := fun i y => congrFun (congrArg Subtype.val (e.symm_apply_apply y)) i
  exact ⟨fun c w u a b => Subtype.ext (nf_one ko hV ha h1 h2 x0 x1 a b), fun n c d f a b => Subtype.ext (nf_two ko hV ha h1 h2 x0 x1 a b)⟩
end ProPGrothendieck.MarkedExtensions₂.B
