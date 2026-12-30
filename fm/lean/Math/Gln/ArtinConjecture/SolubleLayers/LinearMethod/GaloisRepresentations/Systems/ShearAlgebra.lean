import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Shear
noncomputable section
namespace ArtinSoluble.L.Rep.Shear
open Iwasawa IsLocalRing R.Divides
variable {p : ℕ} [Fact p.Prime] {G H Γ Λ Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] [IsAdicComplete (maximalIdeal Λ') Λ']
  {E : Edge p G} {E' : Edge p H} {E₀ : Edge p Γ} {γ : G →ₜ* Γ} {φ : G →ₜ* H} (h : E.IsHom E₀ γ)
set_option linter.unusedSectionVars false

variable (E Λ) in
theorem p_mem : (p : E.𝔸 Λ) ∈ E.𝕀 Λ := map_natCast (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) p ▸ Ideal.mem_map_of_mem _ (E.natCast_mem_I Λ)

local instance pComplete : PComplete p (E.𝔸 Λ) := .of_mem _ (p_mem Λ E)
local instance complete : IsAdicComplete (adicIdeal G (E₀.𝕀 Λ)) (Iwasawa (E₀.𝔸 Λ) G) := Iwasawa.isAdicComplete G _ (p_mem Λ E₀)

include h in
theorem mem_of_mem {a} (m : a ∈ E.I Λ) : mapCoeff G (algebraMap _ (E₀.𝔸 Λ)) (shear Λ γ a) ∈ adicIdeal G (E₀.𝕀 Λ) := by
  rw [mem_adicIdeal (p := p), aug_mapCoeff, aug_shear]
  exact Ideal.mem_map_of_mem _ (by simpa using h.I_le (.id Λ) m)

variable (Λ) in
def hom : E.𝔸 Λ →+* Iwasawa (E₀.𝔸 Λ) G :=
  Bdry.lift (adicIdeal G (E₀.𝕀 Λ)) ((mapCoeff G (algebraMap _ (E₀.𝔸 Λ))).comp (shear Λ γ).toRingHom)
    (Ideal.map_le_iff_le_comap.2 fun _ => mem_of_mem h)
    ((Iwasawa.isUnit_iff (p := p) _).2 (by simpa [aug_shear] using (Bdry.isUnit_T (E.I Λ) (E.T Λ)).map (Edge.map h (.id Λ))))

theorem hom_meas (a : Iwasawa Λ G) : hom Λ h (algebraMap _ _ a) = mapCoeff G (algebraMap _ (E₀.𝔸 Λ)) (shear Λ γ a) :=
  Bdry.lift_algebraMap ..

theorem hom_algebraMap (a : Λ) : hom Λ h (algebraMap _ _ a) = algebraMap _ _ (algebraMap Λ (E₀.𝔸 Λ) a) := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), hom_meas, AlgHom.commutes, Iwasawa.algebraMap_apply, mapCoeff_algebraMap,
    ← IsScalarTower.algebraMap_apply Λ (Iwasawa Λ Γ)]

theorem hom_univ (g : G) : hom Λ h (E.univ Λ g) = algebraMap _ _ (E₀.univ Λ (γ g)).1 * of _ g := by
  rw [Edge.coe_univ, hom_meas, shear_of, map_mul, mapCoeff_algebraMap, mapCoeff_of]; rfl

theorem aug_hom (x) : aug _ G (hom Λ h x) = Edge.map h (.id Λ) x :=
  (RingHom.congr_fun (Bdry.hom_ext (E₀.𝕀 Λ) (F := Edge.map h (.id Λ)) (F' := (aug _ G).toRingHom.comp (hom Λ h))
    (fun a m => by rw [Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (h.I_le (.id Λ) m))
    fun a => by simp [hom_meas, aug_shear]) x).symm

theorem meas_ext {A : Type} [CommRing A] [IsLocalRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
    (F F' : Iwasawa Λ G →+* Iwasawa A H) (m : ∀ g, aug A H (F (of Λ g)) - 1 ∈ maximalIdeal A)
    (c : ∀ a, F (algebraMap Λ _ a) = F' (algebraMap Λ _ a)) (o : ∀ g, F (of Λ g) = F' (of Λ g)) (a) : F a = F' a :=
  RingHom.congr_fun (ringHom_ext' (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (fun g u => m g (by simpa using u.map (aug A H))) c o) a

variable (k : E.IsHom E' φ) (f : Λ →+* Λ') [IsLocalHom f]

theorem hom_map {γ'} (h' : E'.IsHom E₀ γ') (e : ∀ g, γ' (φ g) = γ g) (x) :
    hom Λ' h' (Edge.map k f x) = push _ φ (mapCoeff G (E₀.spec f) (hom Λ h x)) := by
  refine RingHom.congr_fun (Bdry.hom_ext (adicIdeal H (E₀.𝕀 Λ')) (F := (hom Λ' h').comp (Edge.map k f))
    (F' := (push _ φ).toRingHom.comp ((mapCoeff G (E₀.spec f)).comp (hom Λ h))) (fun a m => ?_) fun a => ?_) x
  · rw [RingHom.comp_apply, Edge.map_algebraMap, hom_meas]
    exact mem_of_mem h' (k.I_le f m)
  have := meas_ext ((shear Λ' γ').toRingHom.comp ((push Λ' φ).toRingHom.comp (mapCoeff G f)))
    ((mapCoeff H (mapCoeff Γ f)).comp ((push _ φ).toRingHom.comp (shear Λ γ).toRingHom))
    (fun g u => by simpa using u.map (aug Λ' Γ))
    (fun a => by simp [Iwasawa.algebraMap_apply (R := Λ) (A := Iwasawa Λ Γ), Iwasawa.algebraMap_apply (R := Λ') (A := Iwasawa Λ' Γ)])
    (fun g => by simp [e]) a
  simp only [RingHom.comp_apply, Edge.map_algebraMap, hom_meas, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
  rw [this, mapCoeff_mapCoeff, mapCoeff_mapCoeff, push_mapCoeff]
  exact congrArg (fun j => mapCoeff H j _) (RingHom.ext fun a => by simp)

theorem hom_push {γ'} (h' : E'.IsHom E₀ γ') (e : ∀ g, γ' (φ g) = γ g) (x) : hom Λ h' (Edge.map k (.id Λ) x) = push _ φ (hom Λ h x) := by
  rw [hom_map h k _ h' e, show E₀.spec (.id Λ) = .id _ from RingHom.ext E₀.spec_id, mapCoeff_id]

theorem map_const (a : Λ) : Edge.map k f (algebraMap Λ _ a) = algebraMap Λ' _ (f a) := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), Edge.map_algebraMap, mapCoeff_algebraMap, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

theorem map_univ (g) : Edge.map k f (E.univ Λ g) = E'.univ Λ' (φ g) := by simp

theorem map_aeval (g) (P : Polynomial Λ) : Edge.map k f (P.aeval (E.univ Λ g).1) = (P.map f).aeval (E'.univ Λ' (φ g)).1 := by
  rw [Polynomial.map_aeval_eq_aeval_map (φ := f) (RingHom.ext fun a => (map_const k f a).symm), map_univ]

variable {η : G →* Λˣ} (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ)

theorem twist_const (a : Λ) : E.twist η hη (algebraMap Λ _ a) = algebraMap Λ _ a := by
  rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), Edge.twist_algebraMap, AlgEquiv.commutes]

theorem twist_univ (g) : E.twist η hη (E.univ Λ g) = algebraMap Λ _ (η g) * (E.univ Λ g).1 := by
  rw [Edge.coe_univ, Edge.twist_algebraMap, twist_of, map_mul, ← IsScalarTower.algebraMap_apply]

theorem twist_aeval (g) (P : Polynomial Λ) : E.twist η hη (P.aeval (E.univ Λ g).1) = (P.comp (.C (η g).1 * .X)).aeval (E.univ Λ g).1 := by
  rw [Polynomial.map_aeval_eq_aeval_map (φ := .id Λ) (RingHom.ext fun a => (twist_const hη a).symm), twist_univ]
  simp [Polynomial.aeval_comp]

theorem twist_mem {x} (m : x ∈ E.𝕀 Λ) : E.twist η hη x ∈ E.𝕀 Λ := by simpa using add_mem (E.twist_sub_mem η hη x) m

theorem twist_map {η' : H →* Λ'ˣ} (hη') (e : ∀ g, η' (φ g) = f (η g)) (x) : E'.twist η' hη' (Edge.map k f x) = Edge.map k f (E.twist η hη x) := by
  refine RingHom.congr_fun (Bdry.hom_ext (E'.𝕀 Λ') (F := (E'.twist η' hη').comp (Edge.map k f))
    (F' := (Edge.map k f).comp (E.twist η hη)) (fun a m => twist_mem _ ?_) fun a => ?_) x
  · rw [Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (k.I_le f m)
  simp only [RingHom.comp_apply, Edge.map_algebraMap, Edge.twist_algebraMap]
  exact congrArg _ (meas_ext ((Edge.twist₀ η' hη').comp ((push Λ' φ).toRingHom.comp (mapCoeff G f)))
    ((push Λ' φ).toRingHom.comp ((mapCoeff G f).comp (Edge.twist₀ η hη))) (fun g => by simpa using hη' (φ g)) (by simp) (by simp [e]) a)

theorem twist_twist {η' η'' : G →* Λˣ} (hη' hη'') (e : ∀ g, (η'' g).1 = η g * η' g) (x) : E.twist η' hη' (E.twist η hη x) = E.twist η'' hη'' x := by
  refine (RingHom.congr_fun (Bdry.hom_ext (E.𝕀 Λ) (F := E.twist η'' hη'')
    (F' := (E.twist η' hη').comp (E.twist η hη)) (fun a m => twist_mem _ (Ideal.mem_map_of_mem _ m)) fun a => ?_) x).symm
  simp only [RingHom.comp_apply, Edge.twist_algebraMap]
  exact congrArg _ (meas_ext (Edge.twist₀ η'' hη'') ((Edge.twist₀ η' hη').comp (Edge.twist₀ η hη))
    (fun g => by simpa using hη'' g) (by simp) (by simp [e, mul_assoc]) a)

theorem twist_one (e : ∀ g, η g = 1) (x) : E.twist η hη x = x := by
  refine RingHom.congr_fun (Bdry.hom_ext (E.𝕀 Λ) (F := E.twist η hη) (F' := .id _) (fun a m => twist_mem _ (Ideal.mem_map_of_mem _ m)) fun a => ?_) x
  rw [Edge.twist_algebraMap]
  exact congrArg _ (meas_ext (Edge.twist₀ η hη) (.id _) (fun g => by simpa using hη g) (by simp) (by simp [e]) a)

theorem twist_cancel {η' : G →* Λˣ} (hη') (e : ∀ g, (η g).1 * η' g = 1) (x) : E.twist η' hη' (E.twist η hη x) = x :=
  (twist_twist hη (η'' := 1) hη' (by simp) (fun g => (e g).symm) x).trans (twist_one _ (fun _ => rfl) x)

end ArtinSoluble.L.Rep.Shear
