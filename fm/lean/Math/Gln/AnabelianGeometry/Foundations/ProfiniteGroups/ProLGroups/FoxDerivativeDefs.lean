import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.GroupAlgebraDifferences

noncomputable section

namespace PadicSections
namespace G
namespace FoxDerivativeDenseFamily

open MonoidAlgebra GroupAlgebraDifferences

theorem sub_top {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    {x : Fin d → G} (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G))
    (S K : Subgroup G) (hK : IsOpen (K : Set G)) (hKS : K ≤ S) (hx : ∀ i, x i ∈ S) :
    ∀ y, y ∈ S := by
  have hSo : IsOpen (S : Set G) := Subgroup.isOpen_mono hKS hK
  have hSc : IsClosed (S : Set G) := S.isClosed_of_isOpen hSo
  have hcl : Subgroup.closure (Set.range x) ≤ S :=
    (Subgroup.closure_le S).2 (by rintro _ ⟨i, rfl⟩; exact hx i)
  have h1 : Dense (S : Set G) := hd.mono (SetLike.coe_subset_coe.2 hcl)
  have h2 : (S : Set G) = Set.univ := by rw [← hSc.closure_eq]; exact h1.closure_eq
  intro y
  have : y ∈ (S : Set G) := h2 ▸ Set.mem_univ y
  exact this

theorem hom_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : Type}
    [Group M] {d : ℕ} {x : Fin d → G}
    (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G)) (f g : G →* M)
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (hf : K ≤ f.ker) (hg : K ≤ g.ker)
    (h : ∀ i, f (x i) = g (x i)) : ∀ y, f y = g y := fun y =>
  sub_top hd (f.eqLocus g) K hK (fun z hz => by
    show f z = g z
    rw [MonoidHom.mem_ker.1 (hf hz), MonoidHom.mem_ker.1 (hg hz)]) h y

variable {l : ℕ} {Q : Type} [Group Q] {d : ℕ}

abbrev Vec (l : ℕ) (Q : Type) [Group Q] (d : ℕ) :=
  Multiplicative (Fin d → MonoidAlgebra (ZMod l) Q)

theorem of_inv_mul (q : Q) (a : MonoidAlgebra (ZMod l) Q) :
    of (ZMod l) Q q⁻¹ * (of (ZMod l) Q q * a) = a := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem of_mul_inv (q : Q) (a : MonoidAlgebra (ZMod l) Q) :
    of (ZMod l) Q q * (of (ZMod l) Q q⁻¹ * a) = a := by
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

def leftMulVec (q : Q) : Vec l Q d ≃* Vec l Q d where
  toFun v := Multiplicative.ofAdd (fun k => of (ZMod l) Q q * Multiplicative.toAdd v k)
  invFun v := Multiplicative.ofAdd (fun k => of (ZMod l) Q q⁻¹ * Multiplicative.toAdd v k)
  left_inv v := by
    apply Multiplicative.toAdd.injective; funext k
    simp only [toAdd_ofAdd, of_inv_mul]
  right_inv v := by
    apply Multiplicative.toAdd.injective; funext k
    simp only [toAdd_ofAdd, of_mul_inv]
  map_mul' v w := by
    apply Multiplicative.toAdd.injective; funext k
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, mul_add]

def act : Q →* MulAut (Vec l Q d) where
  toFun := leftMulVec
  map_one' := by
    apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective; funext k
    change of (ZMod l) Q 1 * Multiplicative.toAdd v k = Multiplicative.toAdd v k
    rw [map_one, one_mul]
  map_mul' p q := by
    apply MulEquiv.ext; intro v; apply Multiplicative.toAdd.injective; funext k
    change of (ZMod l) Q (p * q) * Multiplicative.toAdd v k =
      of (ZMod l) Q p * (of (ZMod l) Q q * Multiplicative.toAdd v k)
    rw [map_mul, mul_assoc]

theorem act_apply (q : Q) (v : Vec l Q d) (k : Fin d) :
    Multiplicative.toAdd (act q v) k = of (ZMod l) Q q * Multiplicative.toAdd v k := rfl

end FoxDerivativeDenseFamily
end G
end PadicSections
