import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.KuriharaFormsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.NormRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.HeckeAlgebra
noncomputable section
namespace ArtinSoluble.L.Rep
open Polynomial
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ Λ' : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]
  [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']

variable (D Λ) in
structure Whole where
  Θ : ∀ S : Lev D.K, (Fam.edge D.B D.K S.S).𝔸 Λ
  H : Place p → Λ[X]
  b : Bool
  H_smul : ∀ w ∉ D.pR, ∀ g ∈ D.K, H (g • w) = H w
  coeff_zero : ∀ w ∉ D.pR, (H w).coeff 0 = 1
  norm : ∀ (S T : Lev D.K) (h : S.S ⊆ T.S), D.pR ⊆ S.S → ∀ w ∉ S.S, T.S = S.S ∪ w.prime D.K → ∀ φ : D.GK, w.IsFrob D.K φ →
    Fam.down D.B le_rfl h (.id Λ) (Θ T) =
      ((H w).comp (C (D.branch Λ b φ).1 * X)).aeval ((Fam.edge D.B D.K S.S).univ Λ (toCl _ _ φ)).1 * Θ S

namespace Whole
variable (θ : Whole D Λ) (f : Λ →+* Λ') [IsLocalHom f]

@[simps] def map : Whole D Λ' where
  Θ S := Edge.spec _ f (θ.Θ S)
  H w := (θ.H w).map f
  b := θ.b
  H_smul w n g h := by rw [θ.H_smul w n g h]
  coeff_zero w n := by rw [coeff_map, θ.coeff_zero w n, map_one]
  norm S T h k w n e φ hφ := by
    rw [← Edge.spec_map, θ.norm S T h k w n e φ hφ, map_mul, Shear.map_aeval, Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, D.map_branch]; rfl

@[simps] def sys : Sys D Λ where
  Θ S := Edge.map (Fix.isHom_ofCl D.B S) (.id Λ) (θ.Θ S)
  H := θ.H
  b := θ.b
  H_smul := θ.H_smul
  normRel := ⟨fun w n _ d => θ.coeff_zero w fun h => h.elim d.1.not_mem_pPlaces n, fun S T h hS _ w n e φ hφ =>
    (Fix.push_ofCl ..).trans (by rw [θ.norm S T h (Fix.pR_subset_of_isGoodModulus₂ hS) w n e φ hφ, map_mul, Shear.map_aeval, Polynomial.map_id]; rfl)⟩

theorem map_sys (S : Lev D.K) : (θ.map f).sys.Θ S = Fix.push D.B S S le_rfl subset_rfl f (θ.sys.Θ S) := by
  rw [Fix.push_self]; exact (Edge.spec_map ..).symm

end Whole

theorem point_branch (x : Λ →+* Ultra ℂ_[p]) (b φ) : x (D.branch Λ b φ) = algebraMap ℂ_[p] _ (Fam.br D b φ) := by
  cases b <;> simp [Fam.branchCharacter_true]

end ArtinSoluble.L.Rep

namespace ArtinSoluble.L.Model
open Fam
end ArtinSoluble.L.Model
