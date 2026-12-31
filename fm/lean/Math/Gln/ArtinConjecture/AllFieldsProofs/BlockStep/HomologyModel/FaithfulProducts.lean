import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange.FaithfulProd

section pi
variable {I : Type} [DecidableEq I] {Rr : I → Type} [∀ q, CommRing (Rr q)]
  {Mm Nn Pp : I → Type} [∀ q, AddCommGroup (Mm q)] [∀ q, Module (Rr q) (Mm q)] [∀ q, AddCommGroup (Nn q)] [∀ q, Module (Rr q) (Nn q)]
  [∀ q, AddCommGroup (Pp q)] [∀ q, Module (Rr q) (Pp q)]

def comp (q : I) (u : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) : Mm q →ₗ[Rr q] Nn q where
  toFun x := u (Pi.single q x) q
  map_add' x y := by rw [Pi.single_add, map_add]; rfl
  map_smul' r x := by
    have h : (Pi.single q (r • x) : ∀ q, Mm q) = (Pi.single q r : ∀ q, Rr q) • Pi.single q x := by
      ext q'
      by_cases h : q' = q
      · subst h; simp
      · simp [h]
    rw [h, map_smul]
    simp

theorem comp_apply (q : I) (u : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) (x : Mm q) : comp q u x = u (Pi.single q x) q := rfl

theorem apply_eq (u : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) (m : ∀ q, Mm q) (q : I) : u m q = comp q u (m q) := by
  have h1 : (Pi.single q (1 : Rr q) : ∀ q, Rr q) • m = Pi.single q (m q) := by
    ext q'
    by_cases h : q' = q
    · subst h; simp
    · simp [h]
  calc u m q = ((Pi.single q (1 : Rr q) : ∀ q, Rr q) • u m) q := by simp
    _ = u (Pi.single q (m q)) q := by rw [← map_smul, h1]

theorem comp_comp (q : I) (u : (∀ q, Nn q) →ₗ[∀ q, Rr q] (∀ q, Pp q)) (v : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) :
    comp q (u ∘ₗ v) = comp q u ∘ₗ comp q v := by
  ext x
  simp only [comp_apply, LinearMap.comp_apply]
  exact apply_eq u _ q

theorem comp_id (q : I) : comp q (LinearMap.id : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Mm q)) = LinearMap.id := by
  ext x
  simp [comp_apply]

theorem comp_smul (q : I) (a : ∀ q, Rr q) (u : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) : comp q (a • u) = a q • comp q u := by
  ext x
  simp [comp_apply]

theorem comp_add (q : I) (u v : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) : comp q (u + v) = comp q u + comp q v := by
  ext x
  simp [comp_apply]

def piL (g : ∀ q, Mm q →ₗ[Rr q] Nn q) : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q) where
  toFun m q := g q (m q)
  map_add' _ _ := funext fun q => map_add (g q) _ _
  map_smul' _ _ := funext fun q => map_smul (g q) _ _

theorem piLinear_apply (g : ∀ q, Mm q →ₗ[Rr q] Nn q) (m : ∀ q, Mm q) (q : I) : piL g m q = g q (m q) := rfl

theorem comp_piLinear (q : I) (g : ∀ q, Mm q →ₗ[Rr q] Nn q) : comp q (piL g) = g q := by
  ext x
  simp [comp_apply, piLinear_apply]

theorem piLinear_comp (g : ∀ q, Nn q →ₗ[Rr q] Pp q) (g' : ∀ q, Mm q →ₗ[Rr q] Nn q) :
    piL g ∘ₗ piL g' = piL fun q => g q ∘ₗ g' q := rfl

theorem piLinear_id : piL (fun q => (LinearMap.id : Mm q →ₗ[Rr q] Mm q)) = LinearMap.id := rfl

theorem piLinear_congr {g g' : ∀ q, Mm q →ₗ[Rr q] Nn q} (h : ∀ q, g q = g' q) : piL g = piL g' := by
  rw [funext h]

variable (ι : I → Type)

def tl (u : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) : (∀ q, ι q →₀ Mm q) →ₗ[∀ q, Rr q] (∀ q, ι q →₀ Nn q) :=
  piL fun q => Finsupp.mapRange.linearMap (comp q u)

theorem tl_map_comp (u : (∀ q, Nn q) →ₗ[∀ q, Rr q] (∀ q, Pp q)) (v : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) :
    tl ι (u ∘ₗ v) = tl ι u ∘ₗ tl ι v := by
  simp only [tl, piLinear_comp]
  refine piLinear_congr fun q => ?_
  rw [comp_comp, Finsupp.mapRange.linearMap_comp]

theorem copiesMap_id : tl ι (LinearMap.id : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Mm q)) = LinearMap.id := by
  simp only [tl, comp_id, Finsupp.mapRange.linearMap_id]
  rfl

theorem tl_piL_eq_piL_mapRange (g : ∀ q, Mm q →ₗ[Rr q] Nn q) : tl ι (piL g) = piL fun q => Finsupp.mapRange.linearMap (g q) := by
  simp only [tl, comp_piLinear]

def tlL : ((∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) →ₗ[∀ q, Rr q] ((∀ q, ι q →₀ Mm q) →ₗ[∀ q, Rr q] (∀ q, ι q →₀ Nn q)) where
  toFun := tl ι
  map_add' u v := by
    ext F q κ
    simp [tl, piLinear_apply, comp_add]
  map_smul' a u := by
    ext F q κ
    simp [tl, piLinear_apply, comp_smul]

theorem copiesMap_mem_smul_top (𝔞 : Ideal (∀ q, Rr q)) {u : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)}
    (hu : u ∈ 𝔞 • (⊤ : Submodule (∀ q, Rr q) _)) : tl ι u ∈ 𝔞 • (⊤ : Submodule (∀ q, Rr q) _) := by
  have h : tlL ι u ∈ (𝔞 • (⊤ : Submodule (∀ q, Rr q) ((∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)))).map (tlL ι) :=
    Submodule.mem_map_of_mem hu
  rw [Submodule.map_smul''] at h
  exact (Submodule.smul_le.2 fun r hr n _ => Submodule.smul_mem_smul hr Submodule.mem_top) h

theorem copiesMap_sub (u v : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) : tl ι (u - v) = tl ι u - tl ι v := map_sub (tlL ι) u v
theorem copiesMap_smul (a : ∀ q, Rr q) (u : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) : tl ι (a • u) = a • tl ι u := map_smul (tlL ι) a u
theorem copiesMap_add (u v : (∀ q, Mm q) →ₗ[∀ q, Rr q] (∀ q, Nn q)) : tl ι (u + v) = tl ι u + tl ι v := map_add (tlL ι) u v

end pi

section toSt
variable {I : Type} {Rr : I → Type} [∀ q, CommRing (Rr q)] (h : ℕ)

def toSt : (Fin h → ∀ q, Rr q) ≃ₗ[∀ q, Rr q] (∀ q, Fin h → Rr q) where
  toFun v q u := v u q
  invFun w u q := w q u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end toSt

section bc
open TensorProduct
variable {Sr A : Type} [CommRing Sr] [CommRing A] [Algebra Sr A] {M N P : Type} [AddCommGroup M] [Module Sr M]
  [AddCommGroup N] [Module Sr N] [AddCommGroup P] [Module Sr P]

theorem baseChange_mem_ideal_smul_top (𝔞 : Ideal Sr) (𝔟 : Ideal A) (le : ∀ a ∈ 𝔞, algebraMap Sr A a ∈ 𝔟) {u : M →ₗ[Sr] N}
    (hu : u ∈ 𝔞 • (⊤ : Submodule Sr (M →ₗ[Sr] N))) : u.baseChange A ∈ 𝔟 • (⊤ : Submodule A (A ⊗[Sr] M →ₗ[A] A ⊗[Sr] N)) := by
  refine Submodule.smul_induction_on hu (fun a ha n _ => ?_) (fun x y hx hy => ?_)
  · rw [LinearMap.baseChange_smul, ← algebraMap_smul A a]
    exact Submodule.smul_mem_smul (le a ha) Submodule.mem_top
  · rw [LinearMap.baseChange_add]; exact add_mem hx hy

theorem linearMap_baseChange_comp (u : N →ₗ[Sr] P) (v : M →ₗ[Sr] N) : (u ∘ₗ v).baseChange A = u.baseChange A ∘ₗ v.baseChange A :=
  LinearMap.baseChange_comp v u

theorem linearMap_baseChange_sub (u v : M →ₗ[Sr] N) : (u - v).baseChange A = u.baseChange A - v.baseChange A := LinearMap.baseChange_sub u v

theorem linearMap_baseChange_smul (a : Sr) (u : M →ₗ[Sr] N) : (a • u).baseChange A = algebraMap Sr A a • u.baseChange A := by
  rw [LinearMap.baseChange_smul, algebraMap_smul]

theorem linearMap_baseChange_id : (LinearMap.id : M →ₗ[Sr] M).baseChange A = LinearMap.id := LinearMap.baseChange_id

end bc

end ArtinAllFieldsProofs.StageRingChange.FaithfulProd
