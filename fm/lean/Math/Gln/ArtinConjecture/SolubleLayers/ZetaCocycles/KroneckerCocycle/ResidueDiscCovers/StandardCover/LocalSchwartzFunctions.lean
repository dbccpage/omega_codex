import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.AdeleSplitting
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]

theorem exists_fld (X : CMTypeData k p) {σ w} (h : Induces X.ι σ w) : ∃ F : Fld k X.ι, F.w = w := AdeleSplitting.exists_fld X h

theorem exists_roots (X : CMTypeData k p) : ∃ z, IsRoots k X.ι z := AdeleSplitting.exists_roots X

theorem Fld.unr {X : CMTypeData k p} (F : Fld k X.ι) : (∃ U : C.Rec.Unif p F.K, U.π = p) ∧ C.Rec.rootDisc p F.K = 1 ∧ C.Rec.CompletedUnramifiedIntegers p F.K = Witt p := AdeleSplitting.unr F

theorem Lists.exists_homeo {F : J → Fld k ι} {Q} (h : Lists F Q) (n : Type) [Fintype n] :
    ∃ s : zeroAt (n := n) Qᶜ ≃ₜ ∀ a : n × J, (F a.2).K, ∀ x a, s x a = (F a.2).j (x.1 a.1) := AdeleSplitting.exists_homeo h

theorem Lists.schwartz_add {F : J → Fld k ι} {Q} (h : Lists F Q) {z} (hz : IsRoots k ι z) (P : Set (Pl k)) (x : n → Af k) {m : ℕ} (hm : m ≠ 0)
    {y t : n → Af k} (hy : y ∈ zeroAt Q) (ht : t ∈ zeroAt Qᶜ) : ι (schwartz P x m (y + t)) =
      ι (schwartz (P \ Q) (idem Qᶜ • x) m y) * ∏ a : n × J, (F a.2).localSchwartzFactor z ((F a.2).w ∈ P) (x a.1) m ((F a.2).j (t a.1)) := AdeleSplitting.schwartz_add h hz hm hy ht

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
