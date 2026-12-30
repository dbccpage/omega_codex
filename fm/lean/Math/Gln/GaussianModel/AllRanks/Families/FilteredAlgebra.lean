import Gln.GaussianModel.AllRanks.Families.SectionDimensions
import Gln.GaussianModel.AllRanks.Variety.Statement

noncomputable section

namespace Grand

open GaussianFoundations.Laurent QuaternionForms

variable {K E E' : Type} [OpField K] [AddCommGroup E] [AddCommGroup E'] {d d' : ℕ}

theorem Numbers.num_chernCharacter (Y : Numbers E d) (D : Val E → ℝ) : Y.num (Chow.ch D) = Y.num (Chow.of D ^ d) / d.factorial := by
  obtain ⟨n, z⟩ := Chow.isNilpotent D
  rw [Chow.chernCharacter_eq_sum (pow_eq_zero_of_le (n.le_add_right (d + 1)) z), map_sum, Finset.sum_eq_single_of_mem d (by simp; omega) fun k _ h => by
    rw [map_smul, ← Fin.prod_const, Y.graded _ h, smul_zero], map_smul, smul_eq_mul, div_eq_inv_mul]

namespace Variety

variable [Module ℚ E] [Module ℚ E'] (X : Variety K E d)

theorem exact_Γ : ExactFrom X.Γ 0 := .of_segments .zero (fun _ _ l => X.Γ_mono l) fun _ p => X.Γ_exact (by simpa using p)

theorem counts_Γ : CountsFrom Rk X.Γ ⊥ 0 X.numbers.num := fun P p =>
  ⟨by simp [X.Rk_Γ], by rw [zero_add, Numbers.num_chernCharacter, ← X.vol_eq p]; rfl⟩

variable [Algebra ℚ K]

def sec (D : Val E → ℝ) : Submodule ℚ X.Lim :=
  ⟨(X.𝒜 D).toAddSubmonoid, fun q _ m => by simpa [Algebra.smul_def] using X.mul_mem (X.algebraMap_mem q) m⟩

theorem exact_alg : ExactFrom X.sec 0 := .of_segments .zero (fun _ _ l => X.𝒜_mono l) fun D p φ => (X.𝒜_exact (D := D) (by simpa using p) φ).imp
  (Submodule.toAddSubgroup_injective ·) fun h => Submodule.toAddSubgroup_injective ((Submodule.sup_toAddSubgroup ..).trans h)

abbrev alg : ToricAlg E where
  A := X.Lim
  unit := X.unit
  central := X.commute_unit
  sec := X.sec
  unit_mem _ := X.unit_mem fun _ => le_rfl
  mul_mem _ _ := X.mul_mem
  exact := ⟨0, X.exact_alg⟩

theorem mem_alg {D s} : s ∈ X.alg.sec D ↔ s ∈ X.𝒜 D := .rfl

variable {X} in
def Pads.Hom.alg {Y : Variety K E' d'} {f : E →+ E'} (h : X.Hom Y.toPads f) : X.alg.Hom Y.alg f where
  ring := (UltraPower.map late h.hom).toRingHom
  map_unit φ := by change UltraPower.map late h.hom (UltraPower.diag late (X.x φ)) = UltraPower.diag late (Y.x (f φ)); simp [h.x]
  map_mem _ := h.mem

end Variety

end Grand
