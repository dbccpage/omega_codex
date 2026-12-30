import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AdelicLine.KroneckerPole
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AdelicLine.Line
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.FayIdentity.RankTwo
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.HalfAdeles
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open ArtinSoluble.Z.K (Af Pl CMTypeData Witt)
variable {E k : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] [Field k] [CharP k p] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {f : Witt p →+* k}

theorem isLine (q : Kron.IsQuad X χ) : IsLine p E (half X.conn) ∧ IsLine p E (half X.connᶜ) := AdelicHalfLine.isLine q

theorem top_ne (q : Kron.IsQuad X χ) (κ : Kron p 1 X.conn (f.toMonoidHom.comp χ)) : ∃ (a : Unit → E) (U : _), Kron.IsTest .univ U ∧
    (Kron.pt X.conn (0, a) + ·) '' U = U ∧ κ.c Unit [((1, ⊤), 0), ((1, ⊤), 0, a)] U ≠ 0 := AdelicHalfLine.top_ne q κ

theorem exists_kernel [TopologicalSpace k] [DiscreteTopology k] (q : Kron.IsQuad X χ) (κ : Kron p 1 X.conn (f.toMonoidHom.comp χ)) :
    ∃ D : Kernel p E (half X.conn) (half X.connᶜ) k, D.IsOf κ :=
  have h := isLine q
  ⟨⟨FayIdentity.data κ, h.1, h.2, FayIdentity.trα κ, FayIdentity.trβ κ (top_ne q κ), FayIdentity.scal κ, FayIdentity.fay_identity κ h.1 h.2⟩, FayIdentity.isOf κ⟩

end ArtinAllFields.SphereSpectrum.PerfectRings
