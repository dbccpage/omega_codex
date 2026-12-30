import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.ZpModules
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.TowerImageFiniteness
open ArtinSoluble ArtinSoluble.Z ArtinGalois.Z
open scoped TensorProduct

section lim
variable {p : ℕ} [Fact p.Prime] {B : ArtinSoluble.Z.Base p} {star : Bool} {Mx : Set QPlace} {G : ArtinGalois.Z.Geo B star Mx}
  (𝒯 : ArtinGalois.ZZ.Tower G) {W' W : Type} [CommGroup W'] [TopologicalSpace W'] [IsFiniteZpModule p W']
  [CommGroup W] [TopologicalSpace W]

def powO (j : ℕ) : OpenSubgroup W' :=
  { toSubgroup := (powMonoidHom (p ^ j) : W' →* W').range, isOpen' := IsFiniteZpModule.isOpen_range_pow W' j }

theorem mem_powerSubgroup {j : ℕ} {g : W'} : g ∈ powO (p := p) (W' := W') j ↔ ∃ k : W', k ^ p ^ j = g := Iff.rfl

theorem Wr_le_OW : WittSubring p ≤ WittExtendedSubring G.O := le_sup_right

def wo (G : ArtinGalois.Z.Geo B star Mx) : WittSubring p →+* WittExtendedSubring G.O := Subring.inclusion Wr_le_OW

variable {𝒯} (e : ∀ j, Iwasawa G.O W' →+* (𝒯.D j).R)
  (hker : ∀ j, RingHom.ker (e j) = Iwasawa.augIdeal G.O {g : W' | ∃ h : W', g = h ^ p ^ j})

include hker in
theorem e_of_eq (j : ℕ) {g h : W'} (hgh : (g : W' ⧸ (powO (p := p) (W' := W') j).toSubgroup) = h) :
    e j (Iwasawa.of G.O g) = e j (Iwasawa.of G.O h) := by
  obtain ⟨k, hk⟩ := QuotientGroup.eq.1 hgh
  have hm : Iwasawa.of G.O (g⁻¹ * h) - 1 ∈ RingHom.ker (e j) := by
    rw [hker]; exact Iwasawa.of_sub_one_mem_augIdeal ⟨k, hk.symm⟩
  have h1 : e j (Iwasawa.of G.O (g⁻¹ * h)) = 1 := by
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hm; exact hm
  have : h = g * (g⁻¹ * h) := by group
  rw [this, map_mul, map_mul, h1, mul_one]

def lvl (j : ℕ) : Iwasawa.Level (WittSubring p) (powO (p := p) (W' := W') j) →+ WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R where
  toFun x := x.coeff.sum fun c w => wo G w ⊗ₜ e j (Iwasawa.of G.O c.out)
  map_zero' := by simp
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by simp [TensorProduct.add_tmul]

theorem lvl_apply (j : ℕ) (x : Iwasawa.Level (WittSubring p) (powO (p := p) (W' := W') j)) :
    lvl e j x = x.coeff.sum fun c w => wo G w ⊗ₜ e j (Iwasawa.of G.O c.out) := rfl

include hker in
theorem lvl_single (j : ℕ) (g : W') (w : WittSubring p) :
    lvl e j (MonoidAlgebra.single (g : W' ⧸ (powO (p := p) (W' := W') j).toSubgroup) w) =
      wo G w ⊗ₜ e j (Iwasawa.of G.O g) := by
  rw [lvl_apply, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  congr 1; exact e_of_eq e hker j (by simp)

end lim
end ArtinGaloisProofs.TowerImageFiniteness
