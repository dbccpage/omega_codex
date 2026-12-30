import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.PoincareSeries
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace
namespace ArtinSoluble.X.Fr.LargeSieve₂
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

structure IsTor (T : Finset (RamanujanSelberg.Pl k)) (l : RamanujanSelberg.Pl k → Fin r → ℤ) (t : RamanujanSelberg.G k r) : Prop where
  off : ∀ v ∉ T, l v = 0
  diag : t.val.IsDiag
  arch : ∀ i, (t.val i i).1 = 1
  val : ∀ v i, Valued.v ((cpt v t).val i i) = WithZero.exp (-l v i)

structure IsTest (Sg : Finset (RamanujanSelberg.Pl k)) (h : RamanujanSelberg.G k r → ℂ) : Prop where
  cont : Continuous h
  supp : HasCompactSupport h
  unit : ∀ v ∉ Sg, (∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) ∧ ∀ g, h g ≠ 0 → cpt v g ∈ RamanujanSelberg.KO v r

def xi (Z : Fix k (r + 1)) (f : RamanujanSelberg.G k (r + 1) → ℂ) (g : RamanujanSelberg.G k (r + 1)) : ℂ :=
  ∫ u in Z.DU, (∑' a : {a : RationalGeneralLinear k (r + 1) // a.1.val (Fin.last r) = Pi.single (Fin.last r) 1}, f (u.1⁻¹ * a.1.1 * g)) * Z.χ u.1 ∂Z.μU

end ArtinSoluble.X.Fr.LargeSieve₂
