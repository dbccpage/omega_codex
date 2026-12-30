import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.ArtinLeadingForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ArtinFormalism.Places
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ArtinFormalism.Jet
namespace ArtinSoluble.L.Crys.Root.Zeta
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p} {Z : R.Zeta D} {Z' : R.Zeta D'} {L : R.Level D} {L' : R.Level D'}

variable (Z Z') in
structure IsBC : Prop where
  V_eq : HEq Z'.V Z.V
  laws : Z.V.Laws
  bc : ∃ j : Z'.Λ →+* Z.Λ, Z.f.comp j = Z'.f ∧
    Fam.Dense fun x => x ∈ Z.X.pts ∧ x.comp j ∈ Z'.X.pts ∧ ∀ᶠ m in NatHyperfilter, (Z.X.π x m).IsBC (Z'.X.π (x.comp j) m)
  mu : ∀ c : ℂ_[p], c ^ p = 1 → ∃ r, R.ι (Z.f r) = algebraMap ℂ_[p] A c ∧ ∀ x ∈ Z.X.pts, x r = algebraMap ℂ_[p] _ c

open ArtinFormalism₂

variable (Z L) in
theorem IsBC.base_eq (v i) : Multivectors.base D.basic 1 Z.η v i = L.site.δ (v, Z.σ v i) := ContinuousMonoidHom.ext (Z.η_eq v i)

variable (Z) in
theorem IsBC.lies {χ} (gen : χ ∈ L.site.gen) (x : ∀ l : L.site.Slot, Blk.H (hi l.1 (χ.comp (L.site.π _)))) :
    Z.Lies L χ (fun a => x ⟨(a.1, Z.σ a.1 a.2.1), a.2.2⟩) fun l => down (Z.frames L) l.1 _ (x l) :=
  ⟨fun l => down_mem (Z.frames L) (x l), fun v i j => PowAgreesWithGeneralTwist.shift_eq (Z.frames L) (b := (v, Z.σ v i)) (μ := χ.comp (L.site.π v)) ⟨χ, gen, fun _ => rfl⟩ _⟩

end ArtinSoluble.L.Crys.Root.Zeta
