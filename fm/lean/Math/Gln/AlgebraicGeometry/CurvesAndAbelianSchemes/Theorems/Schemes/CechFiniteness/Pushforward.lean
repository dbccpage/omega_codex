import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Mathlib.RingTheory.Finiteness.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_iff_of_cochain_equiv

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_iff_of_cochain_equiv.AlgebraicGeometry TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme OModulePresheaf OModulePresheaf.cechFinite_iff"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "cochain d HSucc CechFinite cechFinite_iff"
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

section CochainEquiv

variable {R : Type u} [CommRing R] {V V' : Scheme.{u}} {π : V ⟶ Spec (.of R)} {π' : V' ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (G : OModulePresheaf π') (K : V.OrderedAffineCover) (K' : V'.OrderedAffineCover)
variable (e : ∀ q, F.cochain K q ≃ₗ[R] G.cochain K' q)
variable (he : ∀ q x, e (q + 1) (F.d K q x) = G.d K' q (e q x))

include he in
theorem d_comp_equiv (q : ℕ) :
    G.d K' q ∘ₗ (e q : F.cochain K q →ₗ[R] G.cochain K' q) = (e (q + 1) : _ →ₗ[R] _) ∘ₗ F.d K q :=
  LinearMap.ext fun x => (he q x).symm

include he in
theorem map_ker_d (q : ℕ) :
    Submodule.map (e q : F.cochain K q →ₗ[R] G.cochain K' q) (LinearMap.ker (F.d K q)) = LinearMap.ker (G.d K' q) := by
  rw [Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp, ← LinearEquiv.ker_comp (e (q + 1))]
  congr 1
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [he, LinearEquiv.apply_symm_apply]

def kerEquiv (q : ℕ) : LinearMap.ker (F.d K q) ≃ₗ[R] LinearMap.ker (G.d K' q) :=
  LinearEquiv.ofSubmodules (e q) _ _ (map_ker_d F G K K' e he q)

theorem kerEquiv_apply_coe (q : ℕ) (x : LinearMap.ker (F.d K q)) :
    (kerEquiv F G K K' e he q x).1 = e q x.1 := rfl

include he in
theorem map_comap_range (q : ℕ) :
    Submodule.map (kerEquiv F G K K' e he (q + 1) : _ →ₗ[R] _)
        ((LinearMap.range (F.d K q)).comap (LinearMap.ker (F.d K (q + 1))).subtype)
      = (LinearMap.range (G.d K' q)).comap (LinearMap.ker (G.d K' (q + 1))).subtype := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨x, ⟨z, hz⟩, rfl⟩
    exact ⟨e q z, by show G.d K' q (e q z) = e (q + 1) x.1; rw [← he, hz]⟩
  · rintro ⟨z, hz⟩
    refine ⟨(kerEquiv F G K K' e he (q + 1)).symm y, ⟨(e q).symm z, ?_⟩, LinearEquiv.apply_symm_apply _ _⟩
    apply (e (q + 1)).injective
    rw [he, LinearEquiv.apply_symm_apply, hz]
    exact (congrArg Subtype.val ((kerEquiv F G K K' e he (q + 1)).apply_symm_apply y)).symm

def hSuccEquiv (q : ℕ) : F.HSucc K q ≃ₗ[R] G.HSucc K' q :=
  Submodule.Quotient.equiv _ _ (kerEquiv F G K K' e he (q + 1)) (map_comap_range F G K K' e he q)

include he in

theorem cechFinite_iff_of_cochainEquiv : F.CechFinite K ↔ G.CechFinite K' := by
  rw [OModulePresheaf.cechFinite_iff, OModulePresheaf.cechFinite_iff]
  refine ⟨fun ⟨h0, h⟩ => ⟨?_, fun q => ?_⟩, fun ⟨h0, h⟩ => ⟨?_, fun q => ?_⟩⟩
  · haveI := h0; exact Module.Finite.equiv (kerEquiv F G K K' e he 0)
  · haveI := h q; exact Module.Finite.equiv (hSuccEquiv F G K K' e he q)
  · haveI := h0; exact Module.Finite.equiv (kerEquiv F G K K' e he 0).symm
  · haveI := h q; exact Module.Finite.equiv (hSuccEquiv F G K K' e he q).symm

end CochainEquiv

end AlgebraicGeometry.OModulePresheaf

end

theorem solution
    {R : Type u} [CommRing R] {V V' : Scheme.{u}} {π : V ⟶ Spec (.of R)} {π' : V' ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (G : OModulePresheaf π') (K : V.OrderedAffineCover) (K' : V'.OrderedAffineCover)
    (e : ∀ q, F.cochain K q ≃ₗ[R] G.cochain K' q) (he : ∀ q x, e (q + 1) (F.d K q x) = G.d K' q (e q x)) :
    F.CechFinite K ↔ G.CechFinite K' :=
  AlgebraicGeometry.OModulePresheaf.cechFinite_iff_of_cochainEquiv F G K K' e he
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_iff_of_cochain_equiv
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_iff_of_cochain_equiv
    {R : Type u} [CommRing R] {V V' : Scheme.{u}} {π : V ⟶ Spec (.of R)} {π' : V' ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (G : OModulePresheaf π') (K : V.OrderedAffineCover) (K' : V'.OrderedAffineCover)
    (e : ∀ q, F.cochain K q ≃ₗ[R] G.cochain K' q) (he : ∀ q x, e (q + 1) (F.d K q x) = G.d K' q (e q x)) :
    F.CechFinite K ↔ G.CechFinite K' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_iff_of_cochain_equiv.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_iff

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_iff.AlgebraicGeometry TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme IsClosedImmersion OModulePresheaf.pushforward OModulePresheaf OModulePresheaf.d_apply OModulePresheaf.cechFinite_iff_of_cochain_equiv"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "zero pushforward pushforward_res cochain d d_apply CechFinite res res_refl obj res_comp cechFinite_iff_of_cochain_equiv"
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

section Transport

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {ρ : Z ⟶ Spec (.of R)} (H : OModulePresheaf ρ)

def resEq {U U' : Z.Opens} (h : U = U') : H.obj U ≃ₗ[R] H.obj U' where
  toFun := H.res h.ge
  invFun := H.res h.le
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    show (H.res h.le ∘ₗ H.res h.ge) x = x
    rw [← H.res_comp]; exact LinearMap.congr_fun (H.res_refl U) x
  right_inv x := by
    show (H.res h.ge ∘ₗ H.res h.le) x = x
    rw [← H.res_comp]; exact LinearMap.congr_fun (H.res_refl U') x

theorem resEq_apply {U U' : Z.Opens} (h : U = U') (x : H.obj U) : resEq H h x = H.res h.ge x := rfl

theorem res_res_apply {U₁ U₂ U₃ : Z.Opens} (h₁ : U₂ ≤ U₁) (h₂ : U₃ ≤ U₂) (x : H.obj U₁) :
    H.res h₂ (H.res h₁ x) = H.res (h₂.trans h₁) x := by
  rw [← LinearMap.comp_apply, ← H.res_comp]

end Transport

section Pushforward

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} {π : V ⟶ Spec (.of R)} (i : Z ⟶ V) [IsClosedImmersion i]
variable (H : OModulePresheaf (i ≫ π)) (K : V.OrderedAffineCover)

theorem map_iInf_fin' {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ} (U : Fin (n + 1) → Y.Opens) :
    (Opens.map f.base).obj (⨅ j, U j) = ⨅ j, (Opens.map f.base).obj (U j) := by
  have hsplit : ∀ {α : Type u} [CompleteLattice α] {m : ℕ} (g : Fin (m + 2) → α),
      (⨅ j : Fin (m + 2), g j) = g 0 ⊓ (⨅ j : Fin (m + 1), g j.succ) := fun g =>
    le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
      (le_iInf fun j => Fin.cases inf_le_left (fun k => inf_le_right.trans (iInf_le _ k)) j)
  induction n with
  | zero => simp only [show (⨅ j : Fin 1, U j) = U 0 from
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl),
      show (⨅ j : Fin 1, (Opens.map f.base).obj (U j)) = (Opens.map f.base).obj (U 0) from
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)]
  | succ m ih =>
    rw [hsplit U, show (Opens.map f.base).obj (U 0 ⊓ (⨅ j : Fin (m + 1), U j.succ))
        = (Opens.map f.base).obj (U 0) ⊓ (Opens.map f.base).obj (⨅ j : Fin (m + 1), U j.succ)
      from rfl, ih (fun j => U j.succ), hsplit (fun j => (Opens.map f.base).obj (U j))]

theorem inter_preimage {q : ℕ} (s : (K.preimage i).Idx q) :
    (K.preimage i).inter s = i ⁻¹ᵁ K.inter (show K.Idx q from s) :=
  (map_iInf_fin' i _).symm

def pushforwardCochainEquiv (q : ℕ) : H.cochain (K.preimage i) q ≃ₗ[R] (pushforward π i H).cochain K q :=
  LinearEquiv.piCongrRight fun s => resEq H (inter_preimage i K s)

theorem pushforwardCochainEquiv_d (q : ℕ) (x : H.cochain (K.preimage i) q) :
    pushforwardCochainEquiv i H K (q + 1) (H.d (K.preimage i) q x)
      = (pushforward π i H).d K q (pushforwardCochainEquiv i H K q x) := by
  funext s
  show resEq H (inter_preimage i K s) (H.d (K.preimage i) q x s) = (pushforward π i H).d K q _ s
  rw [resEq_apply, OModulePresheaf.d_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, pushforward_res, res_res_apply]
  congr 1
  show _ = H.res _ (resEq H (inter_preimage i K _) (x _))
  rw [resEq_apply, res_res_apply]
  rfl

end Pushforward

end AlgebraicGeometry.OModulePresheaf

end

theorem solution
    {R : Type u} [CommRing R] {V Z : Scheme.{u}} {π : V ⟶ Spec (.of R)} (i : Z ⟶ V) [IsClosedImmersion i]
    (H : OModulePresheaf (i ≫ π)) (K : V.OrderedAffineCover) :
    (OModulePresheaf.pushforward π i H).CechFinite K ↔ H.CechFinite (K.preimage i) :=
  (AlgebraicGeometry.OModulePresheaf.cechFinite_iff_of_cochain_equiv H (OModulePresheaf.pushforward π i H)
    (K.preimage i) K (AlgebraicGeometry.OModulePresheaf.pushforwardCochainEquiv i H K)
    (AlgebraicGeometry.OModulePresheaf.pushforwardCochainEquiv_d i H K)).symm
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_iff
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_pushforward_iff
    {R : Type u} [CommRing R] {V Z : Scheme.{u}} {π : V ⟶ Spec (.of R)} (i : Z ⟶ V) [IsClosedImmersion i]
    (H : OModulePresheaf (i ≫ π)) (K : V.OrderedAffineCover) :
    (OModulePresheaf.pushforward π i H).CechFinite K ↔ H.CechFinite (K.preimage i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_iff.solution
end
