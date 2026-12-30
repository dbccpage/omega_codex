import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CupProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CochainPullback

set_option autoImplicit false

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace

namespace Scheme.OrderedAffineCover

variable {V : Scheme.{u}} (K : V.OrderedAffineCover)

abbrev OrderedCochainIndex (n : ℕ) : Type u := Fin (n + 1) → K.ι

def orderedInter {n : ℕ} (t : K.OrderedCochainIndex n) : V.Opens := ⨅ j, K.U (t j)

theorem inter_eq_orderedInter {n : ℕ} (s : K.Idx n) : K.inter s = K.orderedInter s.1 := rfl

theorem orderedInter_le {n : ℕ} (t : K.OrderedCochainIndex n) (j : Fin (n + 1)) : K.orderedInter t ≤ K.U (t j) := iInf_le _ j

def orderedFace {n : ℕ} (t : K.OrderedCochainIndex (n + 1)) (j : Fin (n + 2)) : K.OrderedCochainIndex n := t ∘ Fin.succAbove j

theorem orderedFace_apply {n : ℕ} (t : K.OrderedCochainIndex (n + 1)) (j : Fin (n + 2)) (k : Fin (n + 1)) :
    K.orderedFace t j k = t (j.succAbove k) := rfl

theorem orderedInter_le_orderedInter_orderedFace {n : ℕ} (t : K.OrderedCochainIndex (n + 1)) (j : Fin (n + 2)) :
    K.orderedInter t ≤ K.orderedInter (K.orderedFace t j) :=
  le_iInf fun k => iInf_le _ (j.succAbove k)

def orderedFrontFace (a b n : ℕ) (h : a + b = n) (t : K.OrderedCochainIndex n) : K.OrderedCochainIndex a := fun j => t ⟨j.1, by omega⟩

def orderedBackFace (a b n : ℕ) (h : a + b = n) (t : K.OrderedCochainIndex n) : K.OrderedCochainIndex b := fun j => t ⟨a + j.1, by omega⟩

theorem orderedFrontFace_apply (a b n : ℕ) (h : a + b = n) (t : K.OrderedCochainIndex n) (j : Fin (a + 1)) :
    K.orderedFrontFace a b n h t j = t ⟨j.1, by omega⟩ := rfl

theorem orderedBackFace_apply (a b n : ℕ) (h : a + b = n) (t : K.OrderedCochainIndex n) (j : Fin (b + 1)) :
    K.orderedBackFace a b n h t j = t ⟨a + j.1, by omega⟩ := rfl

theorem frontFace_val (a b n : ℕ) (h : a + b = n) (s : K.Idx n) :
    (K.frontFace a b n h s).1 = K.orderedFrontFace a b n h s.1 := rfl

theorem backFace_val (a b n : ℕ) (h : a + b = n) (s : K.Idx n) :
    (K.backFace a b n h s).1 = K.orderedBackFace a b n h s.1 := rfl

theorem orderedInter_le_orderedInter_orderedFrontFace (a b n : ℕ) (h : a + b = n) (t : K.OrderedCochainIndex n) :
    K.orderedInter t ≤ K.orderedInter (K.orderedFrontFace a b n h t) :=
  le_iInf fun _ => iInf_le _ _

theorem orderedInter_le_orderedInter_orderedBackFace (a b n : ℕ) (h : a + b = n) (t : K.OrderedCochainIndex n) :
    K.orderedInter t ≤ K.orderedInter (K.orderedBackFace a b n h t) :=
  le_iInf fun _ => iInf_le _ _

def orderedSort {n : ℕ} (t : K.OrderedCochainIndex n) (hinj : Function.Injective t) : K.Idx n :=
  ⟨t ∘ Tuple.sort t, (Tuple.monotone_sort t).strictMono_of_injective (hinj.comp (Tuple.sort t).injective)⟩

theorem orderedSort_val {n : ℕ} (t : K.OrderedCochainIndex n) (hinj : Function.Injective t) :
    (K.orderedSort t hinj).1 = t ∘ Tuple.sort t := rfl

theorem orderedInter_le_inter_orderedSort {n : ℕ} (t : K.OrderedCochainIndex n) (hinj : Function.Injective t) :
    K.orderedInter t ≤ K.inter (K.orderedSort t hinj) :=
  le_iInf fun j => iInf_le _ (Tuple.sort t j)

theorem inter_orderedSort_le_orderedInter {n : ℕ} (t : K.OrderedCochainIndex n) (hinj : Function.Injective t) :
    K.inter (K.orderedSort t hinj) ≤ K.orderedInter t :=
  le_iInf fun j => (iInf_le _ ((Tuple.sort t).symm j)).trans (by
    change K.U (t (Tuple.sort t ((Tuple.sort t).symm j))) ≤ K.U (t j)
    rw [Equiv.apply_symm_apply])

theorem orderedInter_le_preimage_orderedInter_comp {X Y : Scheme.{u}} (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover)
    (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w))
    {n : ℕ} (t : 𝒲.OrderedCochainIndex n) : 𝒲.orderedInter t ≤ h ⁻¹ᵁ 𝒦.orderedInter (lam ∘ t) := by
  change 𝒲.orderedInter t ≤ h ⁻¹ᵁ (⨅ j, 𝒦.U (lam (t j)))
  rw [Scheme.OrderedAffineCover.preimage_iInf_fin]
  exact le_iInf fun j => (iInf_le (fun i => 𝒲.U (t i)) j).trans (hlam _)

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

abbrev orderedCochain (n : ℕ) : Type u := ∀ t : K.OrderedCochainIndex n, F.obj (K.orderedInter t)

def od (n : ℕ) : F.orderedCochain K n →ₗ[R] F.orderedCochain K (n + 1) :=
  LinearMap.pi fun t => ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((F.res (K.orderedInter_le_orderedInter_orderedFace t j)).comp (LinearMap.proj (K.orderedFace t j)))

theorem orderedCochainDiff_apply (n : ℕ) (c : F.orderedCochain K n) (t : K.OrderedCochainIndex (n + 1)) :
    F.od K n c t = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • F.res (K.orderedInter_le_orderedInter_orderedFace t j) (c (K.orderedFace t j)) := by
  simp only [od, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

def orderedCup (a b n : ℕ) (h : a + b = n) (α : (unit π).orderedCochain K a) (β : F.orderedCochain K b) : F.orderedCochain K n :=
  fun t => (V.presheaf.map (homOfLE (K.orderedInter_le_orderedInter_orderedFrontFace a b n h t)).op).hom (α (K.orderedFrontFace a b n h t))
    • F.res (K.orderedInter_le_orderedInter_orderedBackFace a b n h t) (β (K.orderedBackFace a b n h t))

theorem orderedCup_apply (a b n : ℕ) (h : a + b = n) (α : (unit π).orderedCochain K a) (β : F.orderedCochain K b) (t : K.OrderedCochainIndex n) :
    F.orderedCup K a b n h α β t =
      (V.presheaf.map (homOfLE (K.orderedInter_le_orderedInter_orderedFrontFace a b n h t)).op).hom (α (K.orderedFrontFace a b n h t))
        • F.res (K.orderedInter_le_orderedInter_orderedBackFace a b n h t) (β (K.orderedBackFace a b n h t)) :=
  rfl

def orderedCochainRestriction (n : ℕ) : F.orderedCochain K n →ₗ[R] F.cochain K n :=
  LinearMap.pi fun s => LinearMap.proj (R := R) (φ := fun t : K.OrderedCochainIndex n => F.obj (K.orderedInter t)) s.1

theorem orderedCochainRestrict_apply (n : ℕ) (c : F.orderedCochain K n) (s : K.Idx n) : F.orderedCochainRestriction K n c s = c s.1 := rfl

def orderedCochainExtension (n : ℕ) : F.cochain K n →ₗ[R] F.orderedCochain K n :=
  LinearMap.pi fun t => by
    classical
    exact if hinj : Function.Injective t then
      ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) •
        ((F.res (K.orderedInter_le_inter_orderedSort t hinj)).comp (LinearMap.proj (K.orderedSort t hinj)))
    else 0

theorem orderedCochainExtend_apply_of_injective (n : ℕ) (z : F.cochain K n) (t : K.OrderedCochainIndex n) (hinj : Function.Injective t) :
    F.orderedCochainExtension K n z t = ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) •
      F.res (K.orderedInter_le_inter_orderedSort t hinj) (z (K.orderedSort t hinj)) := by
  classical
  simp only [orderedCochainExtension, LinearMap.pi_apply, dif_pos hinj, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem orderedCochainExtend_apply_of_not_injective (n : ℕ) (z : F.cochain K n) (t : K.OrderedCochainIndex n) (hinj : ¬ Function.Injective t) :
    F.orderedCochainExtension K n z t = 0 := by
  classical
  simp only [orderedCochainExtension, LinearMap.pi_apply, dif_neg hinj, LinearMap.zero_apply]

variable {R' : Type u} [CommRing R'] {X Y : Scheme.{u}} {πX : X ⟶ Spec (.of R')} {πY : Y ⟶ Spec (.of R)}

def orderedUnitPullback (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (c : (unit πY).orderedCochain 𝒦 n) : (unit πX).orderedCochain 𝒲 n :=
  fun t => (X.presheaf.map (homOfLE (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam t)).op).hom
    ((h.app (𝒦.orderedInter (lam ∘ t))).hom (c (lam ∘ t)))

theorem orderedUnitPullback_apply (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover)
    (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ)
    (c : (unit πY).orderedCochain 𝒦 n) (t : 𝒲.OrderedCochainIndex n) :
    orderedUnitPullback (πX := πX) h 𝒲 𝒦 lam hlam n c t =
      (X.presheaf.map (homOfLE (𝒲.orderedInter_le_preimage_orderedInter_comp h 𝒦 lam hlam t)).op).hom
        ((h.app (𝒦.orderedInter (lam ∘ t))).hom (c (lam ∘ t))) :=
  rfl

end OModulePresheaf

end AlgebraicGeometry

end
