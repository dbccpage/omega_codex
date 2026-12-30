import Gln.ArtinConjecture.AllFields.Lifts.WordAlgebra.AlgebraDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.FlatEigensystems
open WordAlgebraLifts
variable {B C α β : Type} [CommRing B] [CommRing C] (M : WordAlgebraLifts.Mod B α β) (g : B →+* C) (θ : β → C)

def all : FreeAlgebra B (α ⊕ β) →ₐ[B] M.E := FreeAlgebra.lift B (Sum.elim M.Z M.T)

def sub : FreeAlgebra B (α ⊕ β) →+* FreeAlgebra C α :=
  letI := g.toAlgebra; (FreeAlgebra.lift B (Sum.elim (FreeAlgebra.ι C (X := α)) fun t => algebraMap C _ (θ t))).toRingHom

def Eigen (v : FreeMonoid α → C) : Prop := ∀ G, all M G = 0 → form (.id C) v (sub g θ G) = 0

structure Bound (b : B) (ε : M.E) (I : Ideal B) (θ : β → B) (v : FreeMonoid α → B) : Prop where
  ann : ∀ i ∈ I, b • i • ε = 0
  hecke : ∀ t, b • (M.T t * ε - θ t • ε) = 0
  val : ∀ w, b • (ε * M.act (mon B w) * ε - v w • ε) = 0

end ArtinAllFields.GaloisLifts.FlatEigensystems
