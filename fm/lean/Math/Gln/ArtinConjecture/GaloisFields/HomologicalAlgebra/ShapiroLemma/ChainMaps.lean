import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.CosetSection
set_option autoImplicit false
noncomputable section
open CategoryTheory groupCohomology
namespace ArtinGaloisProofs.ShapiroLemma

lemma hP_add {X V : Type} [AddCommGroup V] (S : X → X) {m : ℕ} (f g : (Fin (m + 2) → X) → V)
    (x : Fin (m + 1) → X) : hP S (fun z => f z + g z) x = hP S f x + hP S g x := by
  simp only [hP, smul_add, Finset.sum_add_distrib]

lemma hP_smul {k X V : Type} [CommRing k] [AddCommGroup V] [Module k V] (S : X → X) {m : ℕ} (r : k)
    (f : (Fin (m + 2) → X) → V) (x : Fin (m + 1) → X) : hP S (fun z => r • f z) x = r • hP S f x := by
  simp only [hP, Finset.smul_sum, smul_comm r]

section core
variable {k G M : Type} [CommRing k] [Group G] (S : Subgroup G) [AddCommGroup M] [Module k M]
  (A : Representation k S M)

lemma prism_cosetRetraction_mul {n : ℕ} (w : S) (z : Fin (n + 1) → G) (j : Fin (n + 1)) :
    pr (CosetSectionComposite S) (fun k => (w : G) * z k) j = fun k => (w : G) * pr (CosetSectionComposite S) z j k := by
  funext k
  unfold pr
  split_ifs <;> simp [cosetRetraction_mul₂]

lemma hP_mul {n : ℕ} (c : (Fin (n + 1) → G) → CoinducedModule S A) (w : S) (z : Fin (n + 1) → G) :
    hP (CosetSectionComposite S) (coindHomogeneousCochain S A c) (fun k => (w : G) * z k) = A w (hP (CosetSectionComposite S) (coindHomogeneousCochain S A c) z) := by
  unfold hP
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, prism_cosetRetraction_mul, coindHomogeneousCochain_mul]

def PrismHomotopyLinearMap (n : ℕ) : ((Fin (n + 1) → G) → CoinducedModule S A) →ₗ[k] ((Fin n → G) → CoinducedModule S A) where
  toFun c h := ⟨fun t => hP (CosetSectionComposite S) (coindHomogeneousCochain S A c) (fun k => t * Fin.partialProd h k), by
    rw [Representation.mem_coindV]
    intro w t
    simp only [Subgroup.coe_subtype, mul_assoc]
    exact hP_mul S A c w _⟩
  map_add' c c' := by
    funext h; apply Subtype.ext; funext t
    exact hP_add (CosetSectionComposite S) (coindHomogeneousCochain S A c) (coindHomogeneousCochain S A c') _
  map_smul' r c := by
    funext h; apply Subtype.ext; funext t
    exact hP_smul (CosetSectionComposite S) r (coindHomogeneousCochain S A c) _

lemma coindHomogeneousCochain_prismHomotopy_apply {n : ℕ} (c : (Fin (n + 1) → G) → CoinducedModule S A) (z : Fin (n + 1) → G) :
    coindHomogeneousCochain S A (PrismHomotopyLinearMap S A n c) z = hP (CosetSectionComposite S) (coindHomogeneousCochain S A c) z := by
  simp only [coindHomogeneousCochain, PrismHomotopyLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  funext k
  rw [← congrFun (eq_mul_partialProd_diff z).symm k]

lemma cs_inj {n : ℕ} {x x' : (Fin n → S) → M} (h : ∀ w, toH A x w = toH A x' w) : x = x' := by
  funext g
  have := h (Fin.partialProd g)
  rwa [toHomogeneous_partialProd, toHomogeneous_partialProd] at this

lemma bL_aL_eq_self {n : ℕ} (x : (Fin n → S) → M) : bL S A n (aL S A n x) = x := by
  apply cs_inj S A
  intro w
  rw [toHomogeneous_shapiroRestriction, coindHomogeneousCochain_shapiroSection]
  simp only [sec_coe]

def aC : inhomogeneousCochains (Rep.of A) ⟶ inhomogeneousCochains (Rep.coind S.subtype (Rep.of A)) where
  f i := ModuleCat.ofHom (aL S A i)
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    apply eq_of_coindHomogeneousCochain_eq
    intro z
    rw [coindHomogeneousCochain_d_apply, coindHomogeneousCochain_shapiroSection]
    erw [toHomogeneous_d]
    simp only [dH, coindHomogeneousCochain_shapiroSection]
    rfl

def bC : inhomogeneousCochains (Rep.coind S.subtype (Rep.of A)) ⟶ inhomogeneousCochains (Rep.of A) where
  f i := ModuleCat.ofHom (bL S A i)
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    apply cs_inj S A
    intro w
    erw [toHomogeneous_d]
    rw [toHomogeneous_shapiroRestriction, coindHomogeneousCochain_d_apply]
    simp only [dH, toHomogeneous_shapiroRestriction]
    rfl

lemma shapiroSection_comp_shapiroRestriction : aC S A ≫ bC S A = 𝟙 _ := by
  ext i : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact bL_aL_eq_self S A x

end core
end ArtinGaloisProofs.ShapiroLemma
