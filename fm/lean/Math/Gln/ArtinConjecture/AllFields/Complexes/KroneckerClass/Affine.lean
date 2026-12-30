import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Existence
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic
noncomputable section
namespace ArtinAllFields.Kron
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt)
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {μ : Set (Af E) → Witt p}

theorem IsSczechRelation.exists_small (q : IsQuad X χ) (h : IsSczechRelation X.conn χ μ) (r : HasResidue X.conn μ p) (n : ℕ) (n0 : n ≠ 0) :
    ∃ (a b : E) (B : _), IsTest (punct X.conn) B ∧ IsUnit (μ B) ∧
      ∀ y ∈ B, y • pt X.conn (fun _ : Unit => a, fun _ => b) ∈ box .univ 1 (n : E) := h.exists_unit_set q r n n0

theorem IsSczechRelation.exists_kron (q : IsQuad X χ) (h : IsSczechRelation X.conn χ μ) (r : HasResidue X.conn μ p) :
    ∃ κ : Kron p 1 X.conn χ, ∀ (J : Type) [Fintype J] [DecidableEq J], HasSymbol X.conn μ fun s => κ.c J (s.map (·, 0)) := by
  obtain ⟨Z, Λ, one⟩ := AffineCocycles.exists_aux (h.exists_small q r)
  obtain ⟨c, k, n, m, s⟩ := AffineCocycles.exists_family h Z Λ one
  exact exists_kron_of q r c k n m s

end ArtinAllFields.Kron
