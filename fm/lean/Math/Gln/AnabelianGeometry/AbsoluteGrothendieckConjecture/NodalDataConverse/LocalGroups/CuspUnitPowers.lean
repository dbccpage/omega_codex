import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.MarkedSystems

namespace AbsoluteGrothendieck.NodalDataConverse.Lc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {π : E →* Γ} {n : ℕ} {x y : Fin n → π.ker} {u : ℤ_[p]ˣ}

theorem lc_conj_cont (e : E) : Continuous (MulAut.conjNormal (H := π.ker) e) :=
  continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)

theorem extension_marking_of_conj_unit_powers (h : ∀ c : Fin n, ∃ w s : π.ker, IsPadicPower₄ p (x c) u w ∧ y c = s * w * s⁻¹) (hx : CrossedProductExtension.IsMarkedExtension p π x) :
    CrossedProductExtension.IsMarkedExtension p π y := by
  refine marked_extension_of_cyclotomic_powers π y fun c e => ?_
  obtain ⟨w, s, hw, hy⟩ := h c
  obtain ⟨U, hU, hU1, hUe⟩ := hx c
  obtain ⟨t, ht⟩ := hUe e
  set χ : ℤ_[p] := ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])
  let φ := (MulAut.conjNormal (H := π.ker) e).toMonoidHom
  have h1 : φ (x c) = t * U (Multiplicative.ofAdd χ) * t⁻¹ := Subtype.ext ht
  have h2 : IsPadicPower₄ p (x c) χ (U (Multiplicative.ofAdd χ)) := ⟨U, hU, hU1, rfl⟩
  obtain ⟨v, v', a1, a2, a3⟩ := exists_padicPower_mul χ (u : ℤ_[p]) hw
  obtain ⟨r, r', b1, b2, b3⟩ := exists_padicPower_mul (u : ℤ_[p]) χ hw
  rw [padicPower_unique a1 h2] at a2
  rw [padicPower_unique b1 hw] at b2
  rw [mul_comm] at b3
  rw [padicPower_unique b3 a3] at b2
  have h3 := padicPower_map φ (lc_conj_cont e) hw
  rw [h1] at h3
  have h4 : φ w = t * v' * t⁻¹ := padicPower_unique h3 (padicPower_conj t a2)
  refine ⟨φ s * t * s⁻¹, s * v' * s⁻¹, hy ▸ padicPower_conj s b2, ?_⟩
  have h5 : φ (y c) = φ s * t * s⁻¹ * (s * v' * s⁻¹) * (φ s * t * s⁻¹)⁻¹ := by
    rw [hy, map_mul, map_mul, map_inv, h4]
    group
  exact congrArg Subtype.val h5

theorem lc_cusp (h : ∀ c : Fin n, ∃ w s : π.ker, IsPadicPower₄ p (x c) u w ∧ y c = s * w * s⁻¹) : Cusp y = Cusp x := by
  ext d
  constructor
  · rintro ⟨c, t, hd⟩
    obtain ⟨w, s, hw, hy⟩ := h c
    refine ⟨c, t * s, ?_⟩
    rw [← cyc_eq_of_padicPower_unit (padicPower_conj (t * s) hw)]
    rw [hy] at hd
    convert hd using 2
    group
  · rintro ⟨c, t, hd⟩
    obtain ⟨w, s, hw, hy⟩ := h c
    refine ⟨c, t * s⁻¹, ?_⟩
    rw [← cyc_eq_of_padicPower_unit (padicPower_conj t hw)] at hd
    rw [hy]
    convert hd using 2
    group
end

end
end AbsoluteGrothendieck.NodalDataConverse.Lc
