import Gln.GaussianModel.Cohomology.Variety.Bertini
import Gln.GaussianModel.Cohomology.Variety.Elliptic
import Gln.GaussianModel.Cohomology.Variety.Sections
import Gln.GaussianModel.Cohomology.Variety.FibreSquare

namespace RamanujanBound.Variety

theorem PureDim.ruled {k : Type} [Field k] {X : Variety k} [X.Projective] {d : ℕ} (p : X.PureDim d) (h : X.G) : (X.ruled h).PureDim (d + 1) := .of_exists fun y => by
  obtain ⟨x, l, rfl⟩ := p.exists_le ((Ruled.proj X h).pt y)
  replace l := (Ruled.proj X h).le_pt.1 l
  have e : MvPolynomial (Fin 2) (X.A ⧸ x.ideal) ≃+* (X.ruled h).A ⧸ x.ideal.map (Ruled.proj X h).ring :=
    (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin 2) x.ideal).toRingEquiv
  have := (Ideal.Quotient.isDomain_iff_prime (x.ideal.map (Ruled.proj X h).ring)).1 e.symm.toMulEquiv.isDomain
  let z : (X.ruled h).Point := ⟨x.ideal.map (Ruled.proj X h).ring, fun i => y.relevant (i.trans l)⟩
  have a := (ringKrullDim_eq_of_ringEquiv e).trans z.ringKrullDim_quot
  have b : Module.finrank ℤ (X.ruled h).G = Module.finrank ℤ X.G + 1 := (Module.finrank_prod (R := ℤ) (M := X.G) (M' := ℤ)).trans (by simp)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, x.ringKrullDim_quot, b] at a
  simp at a
  norm_cast at a
  exact ⟨z, l, by omega⟩

end RamanujanBound.Variety
