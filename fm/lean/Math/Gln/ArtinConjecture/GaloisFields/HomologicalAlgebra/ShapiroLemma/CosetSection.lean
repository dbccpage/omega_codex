import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.HomogeneousCochains
set_option autoImplicit false
noncomputable section
open CategoryTheory groupCohomology
namespace ArtinGaloisProofs.ShapiroLemma

section core
variable {k G M : Type} [CommRing k] [Group G] (S : Subgroup G) [AddCommGroup M] [Module k M]
  (A : Representation k S M)

open Classical in
def tr (x : G) : G := if x ∈ S then 1 else (Quotient.mk (QuotientGroup.rightRel S) x).out

lemma mul_tr_inv_mem (x : G) : x * (tr S x)⁻¹ ∈ S := by
  unfold tr
  split_ifs with h
  · simpa using h
  · exact QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := QuotientGroup.rightRel S) x)

lemma tr_mul (w : S) (x : G) : tr S ((w : G) * x) = tr S x := by
  unfold tr
  have hm : (w : G) * x ∈ S ↔ x ∈ S := Subgroup.mul_mem_cancel_left S w.2
  have hq : Quotient.mk (QuotientGroup.rightRel S) ((w : G) * x) = Quotient.mk _ x :=
    Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa [mul_inv_rev] using S.inv_mem w.2))
  rw [hq]
  by_cases hx : x ∈ S
  · rw [if_pos (hm.mpr hx), if_pos hx]
  · rw [if_neg (fun h => hx (hm.mp h)), if_neg hx]

def sec (x : G) : S := ⟨x * (tr S x)⁻¹, mul_tr_inv_mem S x⟩

lemma sec_mul (w : S) (x : G) : sec S ((w : G) * x) = w * sec S x :=
  Subtype.ext (by simp [sec, tr_mul, mul_assoc])

lemma sec_coe (w : S) : sec S (w : G) = w :=
  Subtype.ext (by simp [sec, tr, w.2])

def CosetSectionComposite (x : G) : G := (sec S x : G)

lemma cosetRetraction_mul₂ (w : S) (x : G) : CosetSectionComposite S ((w : G) * x) = w * CosetSectionComposite S x := by
  simp [CosetSectionComposite, sec_mul]

abbrev CoinducedModule := Representation.coindV S.subtype A

def ev1 : CoinducedModule S A →ₗ[k] M := LinearMap.proj (1 : G) ∘ₗ (CoinducedModule S A).subtype

def coindHomogeneousCochain {n : ℕ} (c : (Fin n → G) → CoinducedModule S A) (z : Fin (n + 1) → G) : M := (c (diff z) : G → M) (z 0)

lemma coindHomogeneousCochain_mul_partialProd {n : ℕ} (c : (Fin n → G) → CoinducedModule S A) (t : G) (g : Fin n → G) :
    coindHomogeneousCochain S A c (fun k => t * Fin.partialProd g k) = (c g : G → M) t := by
  simp [coindHomogeneousCochain, diff_mul_partialProd, Fin.partialProd_zero]

lemma eq_of_coindHomogeneousCochain_eq {n : ℕ} {c c' : (Fin n → G) → CoinducedModule S A} (h : ∀ z, coindHomogeneousCochain S A c z = coindHomogeneousCochain S A c' z) : c = c' := by
  funext g
  apply Subtype.ext
  funext t
  have := h (fun k => t * Fin.partialProd g k)
  rwa [coindHomogeneousCochain_mul_partialProd, coindHomogeneousCochain_mul_partialProd] at this

lemma coindHomogeneousCochain_eq_toHomogeneous {n : ℕ} (c : (Fin n → G) → CoinducedModule S A) (z : Fin (n + 1) → G) :
    coindHomogeneousCochain S A c z = ev1 S A (toH (Representation.coind S.subtype A) c z) := by
  show ((c (diff z)) : G → M) (z 0) = ((c (diff z)) : G → M) (1 * z 0)
  rw [one_mul]

lemma coindHomogeneousCochain_d_apply {n : ℕ} (c : (Fin n → G) → CoinducedModule S A) (z : Fin (n + 2) → G) :
    coindHomogeneousCochain S A ((inhomogeneousCochains.d (Rep.coind S.subtype (Rep.of A)) n).hom c) z = dH (coindHomogeneousCochain S A c) z := by
  rw [coindHomogeneousCochain_eq_toHomogeneous]
  erw [toHomogeneous_d (Representation.coind S.subtype A) c z]
  simp only [dH, map_sum, map_zsmul, coindHomogeneousCochain_eq_toHomogeneous]

lemma coindHomogeneousCochain_mul {n : ℕ} (c : (Fin n → G) → CoinducedModule S A) (w : S) (z : Fin (n + 1) → G) :
    coindHomogeneousCochain S A c (fun k => (w : G) * z k) = A w (coindHomogeneousCochain S A c z) := by
  simp only [coindHomogeneousCochain, diff_mul]
  exact (c (diff z)).2 w (z 0)

lemma coindHomogeneousCochain_add {n : ℕ} (c c' : (Fin n → G) → CoinducedModule S A) (z : Fin (n + 1) → G) :
    coindHomogeneousCochain S A (c + c') z = coindHomogeneousCochain S A c z + coindHomogeneousCochain S A c' z := rfl

lemma coindHomogeneousCochain_sub {n : ℕ} (c c' : (Fin n → G) → CoinducedModule S A) (z : Fin (n + 1) → G) :
    coindHomogeneousCochain S A (c - c') z = coindHomogeneousCochain S A c z - coindHomogeneousCochain S A c' z := rfl

lemma coindHomogeneousCochain_smul {n : ℕ} (r : k) (c : (Fin n → G) → CoinducedModule S A) (z : Fin (n + 1) → G) :
    coindHomogeneousCochain S A (r • c) z = r • coindHomogeneousCochain S A c z := rfl

def bL (n : ℕ) : ((Fin n → G) → CoinducedModule S A) →ₗ[k] ((Fin n → S) → M) where
  toFun c σ := (c (fun i => (σ i : G)) : G → M) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toHomogeneous_shapiroRestriction {n : ℕ} (c : (Fin n → G) → CoinducedModule S A) (w : Fin (n + 1) → S) :
    toH A (bL S A n c) w = coindHomogeneousCochain S A c (fun k => (w k : G)) := by
  have h := (c (fun i => ((diff w i : S) : G))).2 (w 0) 1
  simp only [Subgroup.coe_subtype, mul_one] at h
  simp only [toH, bL, LinearMap.coe_mk, AddHom.coe_mk, coindHomogeneousCochain]
  rw [← h]
  congr 3

def aL (n : ℕ) : ((Fin n → S) → M) →ₗ[k] ((Fin n → G) → CoinducedModule S A) where
  toFun x h := ⟨fun t => toH A x (fun k => sec S (t * Fin.partialProd h k)), by
    rw [Representation.mem_coindV]
    intro w t
    simp only [Subgroup.coe_subtype, mul_assoc, sec_mul]
    exact toHomogeneous_mul A x w _⟩
  map_add' x y := by
    funext h; apply Subtype.ext; funext t; simp [toHomogeneous_add]
  map_smul' r x := by
    funext h; apply Subtype.ext; funext t; simp [toHomogeneous_smul]

lemma coindHomogeneousCochain_shapiroSection {n : ℕ} (x : (Fin n → S) → M) (z : Fin (n + 1) → G) :
    coindHomogeneousCochain S A (aL S A n x) z = toH A x (fun k => sec S (z k)) := by
  simp only [coindHomogeneousCochain, aL, LinearMap.coe_mk, AddHom.coe_mk]
  congr 2
  funext k
  rw [← congrFun (eq_mul_partialProd_diff z).symm k]

end core
end ArtinGaloisProofs.ShapiroLemma
