import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.SignedPermutation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Defs
noncomputable section
namespace ArtinSoluble.R
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

section
variable {X : Slice D} {S₀ : Set (Place p)} {𝔬 : Type} [CommRing 𝔬] {e : Iwasawa X.Λ (D.T S₀) →+* 𝔬} (M : Matrices X S₀ e)

def Matrices.delta (i : D.Probe ⊕ D.Probe) (b : Bool) : ℤˣ := i.elim (M.gauge b) fun q => M.sign b * M.gauge b q

def Matrices.relabel : Relabel D :=
  ⟨M.lam, fun i => M.delta i false, fun i => if M.delta i true = M.delta i false then 1 else D.σK⟩

@[simp] theorem Matrices.relabel_lam : M.relabel.lam = M.lam := rfl
end

abbrev Setting.Layer.selmerBundle (L : D.Layer) (X : SliceRing p D.d) (Q : Finset D.Probe) (R : Type) [CommRing R]
    [Algebra (Iwasawa X.Λbar D.Γ) R] (Z : Set (Place p)) : Submodule R (L.Places Q ⊕ L.Places Q → R) :=
  (((D.VΓ X).base R).res (L := L.U.toSubgroup) L.le_K).lineSpace (Iwasawa X.Λbar D.Γ) (pPlaces p) Z
    (fun w : L.Places Q => L.marked w.1 w.2) fun w => (D.VΓ X).base R (L.lift w.2)⁻¹ 0

end ArtinSoluble.R
