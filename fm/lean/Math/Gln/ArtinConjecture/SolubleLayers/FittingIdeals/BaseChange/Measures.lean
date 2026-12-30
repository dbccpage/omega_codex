import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness

noncomputable section
namespace ArtinSoluble.R.Slice
open Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

structure Ext (X X' : Slice D) where
  f : X.Λ →+* X'.Λ
  [isLocalHom : IsLocalHom f]
  bar : X.Λbar →+* X'.Λbar
  bar_injective : Function.Injective bar
  comm : (Ideal.Quotient.mk X'.𝔓).comp f = bar.comp (Ideal.Quotient.mk X.𝔓)
  V : X'.V = X.V.map bar
  H : ∀ w, X'.H w = (X.H w).map f
  Hplus : ∀ q, X'.Hplus q = (X.Hplus q).map f
  Hminus : ∀ q, X'.Hminus q = (X.Hminus q).map f
  δ : ∀ q, X'.δ q = f (X.δ q)
  n : X'.n = X.n
  Θ : ∀ t b S, X'.Θ t b S = mapCoeff _ f (X.Θ t b S)
  HL : ∀ L w, X'.HL L w = (X.HL L w).map f
  ΘL : ∀ t L S, X'.ΘL t L S = mapCoeff _ f (X.ΘL t L S)

namespace Ext

attribute [instance] isLocalHom

def refl (X : Slice D) : Ext X X :=
  { f := .id _, bar := .id _, bar_injective := fun _ _ h => h, comm := rfl, V := rfl, H := by simp, Hplus := by simp,
    Hminus := by simp, δ := by simp, n := rfl, Θ := by simp, HL := by simp, ΘL := by simp }

variable {X X' : Slice D} (E : Ext X X')

instance isAdicComplete_Λbar {d : ℕ} (Y : SliceRing p d) : IsAdicComplete (maximalIdeal Y.Λbar) Y.Λbar :=
  (CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk Y.𝔓) Ideal.Quotient.mk_surjective).isAdicComplete

instance : IsLocalHom E.bar := ⟨fun a ha => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk X'.𝔓) Ideal.Quotient.mk_surjective
  rw [← RingHom.comp_apply, ← E.comm] at ha
  exact (ha.of_map _ _).map _⟩

theorem eulerPoly (b φ) (H : Polynomial X.Λ) : D.eulerPoly b φ (H.map E.f) = (D.eulerPoly b φ H).map E.f :=
  (D.eulerPoly_map ⟨E.f, RingHom.congr_fun
    (padicHom_unique X'.p_mem_maximalIdeal (E.f.comp (algebraMap ℤ_[p] X.Λ)) (algebraMap _ _))⟩ b φ H).symm

theorem sys (t b) : X'.sys t b = (X.sys t b).map E.f :=
  congrArg₂ System.mk (funext (E.Θ t b)) (funext fun w => by rw [E.H, E.eulerPoly]; rfl)

theorem layerMeasureSystem_baseChange (t L) : X'.layerMeasureSystem t L = (X.layerMeasureSystem t L).map E.f :=
  congrArg₂ System.mk (funext (E.ΘL t L)) (funext fun w => by rw [E.HL, E.eulerPoly]; rfl)

theorem poly_bar (H : Polynomial X.Λ) :
    (H.map E.f).map (Ideal.Quotient.mk X'.𝔓) = (H.map (Ideal.Quotient.mk X.𝔓)).map E.bar := by
  rw [Polynomial.map_map, Polynomial.map_map, E.comm]

theorem meas_bar {G : Type} [CommGroup G] [TopologicalSpace G] (a : Iwasawa X.Λ G) :
    mapCoeff G (Ideal.Quotient.mk X'.𝔓) (mapCoeff G E.f a) = mapCoeff G E.bar (mapCoeff G (Ideal.Quotient.mk X.𝔓) a) := by
  rw [mapCoeff_mapCoeff, mapCoeff_mapCoeff, E.comm]

theorem poly_residue (H : Polynomial X.Λ) :
    (H.map E.f).map (residue X'.Λ) = (H.map (residue X.Λ)).map (ResidueField.map E.f) := by
  rw [Polynomial.map_map, Polynomial.map_map]; rfl

variable (X) in
theorem isRep_V {S : Set (Place p)} (hS : pPlaces p ⊆ S) : X.V.IsRep X.Λbar S := by
  have : IsLocalHom (aug X.Λbar D.Γ).toRingHom := ⟨fun a h => (isUnit_iff a).2 h⟩
  have h := (Setting.VΓ_isRep (X := X.toSliceRing) hS).localHom (aug X.Λbar D.Γ).toRingHom
  convert h using 1
  refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
  by_cases h : i = D.act g j <;> simp [Setting.VΓ, Setting.Vtw, Setting.V_apply, Setting.θtw, h]

include E in
theorem laws (h : X.Laws) : X'.Laws where
  H_smul w hw g hg := by rw [E.H, E.H, h.H_smul w hw g hg]
  H_coeff_zero w hw := by rw [E.H, Polynomial.coeff_map, h.H_coeff_zero w hw, map_one]
  H_natDegree w hw := by rw [E.H]; exact Polynomial.natDegree_map_le.trans (h.H_natDegree w hw)
  H_c w hw := by rw [E.H, E.H, Polynomial.reflect_map, h.H_c w hw]; simp
  Hplus_spec q h1 h2 := by
    obtain ⟨a, b, c⟩ := h.Hplus_spec q h1 h2
    rw [E.Hplus, E.poly_residue, c]
    exact ⟨by simp [a], Polynomial.natDegree_map_le.trans b, by simp⟩
  Hminus_spec q h1 h2 := by
    obtain ⟨a, b, c⟩ := h.Hminus_spec q h1 h2
    rw [E.Hminus, E.poly_residue, c]
    exact ⟨by simp [a], Polynomial.natDegree_map_le.trans b, by simp⟩
  H_axis w hw φ hφ := by
    rw [E.H, E.poly_bar, h.H_axis w hw φ hφ, E.V, ← LawsAux.charpolyRev_map]; rfl
  δ_axis q h1 h2 := by
    have := RingHom.congr_fun E.comm (X.δ q - 1)
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (h.δ_axis q h1 h2), map_zero,
      Ideal.Quotient.eq_zero_iff_mem] at this
    simpa [E.δ] using this
  δ_pow q h1 h2 := by rw [E.δ, E.n, ← map_pow, h.δ_pow q h1 h2, map_one]
  truth t b S hS := by
    rw [E.Θ, E.meas_bar, E.V]
    exact ((h.truth t b S hS).map (mapCoeff _ E.bar)).trans
      (Main.selDet_univ_map D (isRep_V X hS.pPlaces_subset) (.xi (Main.side_le D t) hS.toIsLevel) E.bar b).symm
  Z1 t b := by rw [E.sys]; exact (h.Z1 t b).map _
  Z1_layer t L hL := by rw [E.layerMeasureSystem_baseChange]; exact (h.Z1_layer t L hL).map _
  Z1_clean t L hL hc := by rw [E.layerMeasureSystem_baseChange]; exact (h.Z1_clean t L hL (E.n ▸ hc)).map _
  LayerPolynomial_split L hL w hw hs := by rw [E.HL, E.H, h.LayerPolynomial_split L hL w hw hs]
  HL_axis L hL w hw hc φ hφ := by
    rw [E.HL, E.poly_bar, h.HL_axis L hL w hw (E.n ▸ hc) φ hφ, E.V, ← LawsAux.charpolyRev_map]; rfl
  Z2 t S hS := by
    rw [E.ΘL, E.Θ, E.Θ, push_mapCoeff, ← map_mul]
    exact (h.Z2 t S hS).map _
  Z3 t L B hle hL S hS hR hu := by
    rw [E.ΘL, E.ΘL, push_mapCoeff, ← map_pow, ← map_sub, ← map_natCast (mapCoeff _ E.f)]
    exact map_dvd _ (h.Z3 t L B hle hL S hS hR hu)
  Z4 t b S hS q hq hR hf := by
    obtain ⟨h1, h2⟩ := h.Z4 t b S hS q hq hR hf
    have k (g : Cl D.K.toSubgroup S) (H : Polynomial X.Λ) :
        mapCoeff _ E.f (Polynomial.aeval (of X.Λ g) H) = Polynomial.aeval (of X'.Λ g) (H.map E.f) := by
      rw [Polynomial.map_aeval_eq_aeval_map (φ := E.f) (RingHom.ext fun a => by simp), mapCoeff_of]
    replace h1 := Ideal.mem_map_of_mem (mapCoeff _ E.f) h1
    replace h2 := Ideal.mem_map_of_mem (mapCoeff _ E.f) h2
    simp only [Ideal.map_span, Set.image_pair, k, map_sub, map_mul, map_one, mapCoeff_of, mapCoeff_algebraMap] at h1 h2
    rw [E.Θ, E.Hplus, E.Hminus, E.δ, E.eulerPoly, E.eulerPoly]
    exact ⟨h1, h2⟩
  Z5 t S hS hc := by
    rw [E.Θ, push_mapCoeff]
    exact (h.Z5 t S hS hc).map _

end Ext
end ArtinSoluble.R.Slice
