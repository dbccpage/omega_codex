import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceTransport.BaseFieldPlaces

noncomputable section

namespace PadicSections
namespace G
namespace BaseFieldIsoGenus

open B BaseFieldIsoTransport

variable {k k' L : Type} [Field k] [Field k'] [Field L] [Algebra k L] [Algebra k' L]
  (φ : k ≃+* k') (hc : ∀ x, algebraMap k L x = algebraMap k' L (φ x))

def sEqv (P : Submodule k L) (Q : Submodule k' L) (h : (P : Set L) = Q) : P ≃+ Q where
  toFun x := ⟨x.1, by rw [← SetLike.mem_coe, ← h]; exact x.2⟩
  invFun x := ⟨x.1, by rw [← SetLike.mem_coe, h]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

include hc in
theorem sEqv_smul (P : Submodule k L) (Q : Submodule k' L) (h : (P : Set L) = Q) (c : k) (x : P) :
    sEqv P Q h (c • x) = φ c • sEqv P Q h x := by
  apply Subtype.ext
  change ((c • x : P) : L) = ((φ c • (sEqv P Q h x)) : Q)
  rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, hc]
  rfl

def baseChangeRingMap (V : HPlace k' L) : (hpTo φ hc V).ring →ₛₗ[φ.toRingHom] V.ring where
  toFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' c x := by
    apply Subtype.ext
    change ((c • x : (hpTo φ hc V).ring) : L) = _
    rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, hc]
    rfl

def baseChangeRingMapInv (V : HPlace k' L) : V.ring →ₛₗ[φ.symm.toRingHom] (hpTo φ hc V).ring where
  toFun x := ⟨x.1, x.2⟩
  map_add' _ _ := rfl
  map_smul' c x := by
    apply Subtype.ext
    change ((c • x : V.ring) : L) = _
    rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, hc' φ hc]
    rfl

theorem max_comap_le_comap_baseChangeRingMap (V : HPlace k' L) :
    ((hpTo φ hc V).max).comap (hpTo φ hc V).ring.subtype ≤
      ((V.max).comap V.ring.subtype).comap (baseChangeRingMap φ hc V) := fun _ hx => hx

theorem max_comap_le_comap_baseChangeRingMapInv (V : HPlace k' L) :
    ((V.max).comap V.ring.subtype) ≤
      (((hpTo φ hc V).max).comap (hpTo φ hc V).ring.subtype).comap (baseChangeRingMapInv φ hc V) := fun _ hx => hx

def baseChangeResidueMap (V : HPlace k' L) :
    ((hpTo φ hc V).ring ⧸ ((hpTo φ hc V).max).comap (hpTo φ hc V).ring.subtype) →ₛₗ[φ.toRingHom]
      (V.ring ⧸ (V.max).comap V.ring.subtype) :=
  Submodule.mapQ _ _ (baseChangeRingMap φ hc V) (max_comap_le_comap_baseChangeRingMap φ hc V)

def baseChangeResidueMapInv (V : HPlace k' L) :
    (V.ring ⧸ (V.max).comap V.ring.subtype) →ₛₗ[φ.symm.toRingHom]
      ((hpTo φ hc V).ring ⧸ ((hpTo φ hc V).max).comap (hpTo φ hc V).ring.subtype) :=
  Submodule.mapQ _ _ (baseChangeRingMapInv φ hc V) (max_comap_le_comap_baseChangeRingMapInv φ hc V)

def resEqv (V : HPlace k' L) :
    ((hpTo φ hc V).ring ⧸ ((hpTo φ hc V).max).comap (hpTo φ hc V).ring.subtype) ≃+
      (V.ring ⧸ (V.max).comap V.ring.subtype) where
  toFun := baseChangeResidueMap φ hc V
  invFun := baseChangeResidueMapInv φ hc V
  left_inv y := by
    induction y using Submodule.Quotient.induction_on with
    | H x => unfold baseChangeResidueMap baseChangeResidueMapInv; rw [Submodule.mapQ_apply, Submodule.mapQ_apply]; rfl
  right_inv y := by
    induction y using Submodule.Quotient.induction_on with
    | H x => unfold baseChangeResidueMap baseChangeResidueMapInv; rw [Submodule.mapQ_apply, Submodule.mapQ_apply]; rfl
  map_add' a b := map_add _ a b

theorem deg_eq (V : HPlace k' L) : (hpEquiv φ hc V).deg = V.deg := by
  change (hpTo φ hc V).deg = V.deg
  unfold HPlace.deg
  exact finrank_tr φ (resEqv φ hc V) (fun c m => (baseChangeResidueMap φ hc V).map_smulₛₗ c m)

def dEqv : HDiv k' L ≃ HDiv k L := Finsupp.equivCongrLeft (hpEquiv φ hc)

theorem dEqv_apply (D : HDiv k' L) (V : HPlace k' L) : dEqv φ hc D (hpEquiv φ hc V) = D V := by
  simp [dEqv, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]

theorem deg_dEqv (D : HDiv k' L) : (dEqv φ hc D).deg = D.deg := by
  unfold HDiv.deg
  rw [dEqv, Finsupp.equivCongrLeft_apply, Finsupp.sum_equivMapDomain]
  refine Finsupp.sum_congr fun V _ => ?_
  rw [deg_eq φ hc V]

theorem inL_dEqv_iff (D : HDiv k' L) (f : L) : InL (dEqv φ hc D) f ↔ InL D f := by
  constructor
  · intro h V t ht
    have := h (hpEquiv φ hc V) t ht
    rwa [dEqv_apply] at this
  · intro h V t ht
    have := h (hpOf φ hc V) t ht
    have e : V = hpEquiv φ hc (hpOf φ hc V) := rfl
    rw [e, dEqv_apply]
    exact this

theorem coe_lSp_dEqv (D : HDiv k' L) : (LSp (dEqv φ hc D) : Set L) = LSp D := by
  unfold LSp
  rw [span_eq φ hc]
  congr 2
  ext f
  exact inL_dEqv_iff φ hc D f

theorem fd_dEqv (D : HDiv k' L) :
    FiniteDimensional k (LSp (dEqv φ hc D)) ↔ FiniteDimensional k' (LSp D) :=
  fd_tr φ (sEqv _ _ (coe_lSp_dEqv φ hc D)) (sEqv_smul φ hc _ _ _)

theorem fr_dEqv (D : HDiv k' L) :
    Module.finrank k (LSp (dEqv φ hc D)) = Module.finrank k' (LSp D) :=
  finrank_tr φ (sEqv _ _ (coe_lSp_dEqv φ hc D)) (sEqv_smul φ hc _ _ _)

include hc in
theorem isGenus_iff (g : ℤ) : IsGenus k L g ↔ IsGenus k' L g := by
  unfold IsGenus
  constructor
  · rintro ⟨h1, D, hD⟩
    refine ⟨fun D' => ?_, (dEqv φ hc).symm D, ?_⟩
    · have := h1 (dEqv φ hc D')
      rwa [fd_dEqv, fr_dEqv, deg_dEqv] at this
    · rw [← (dEqv φ hc).apply_symm_apply D, deg_dEqv, fr_dEqv] at hD
      exact hD
  · rintro ⟨h1, D', hD'⟩
    refine ⟨fun D => ?_, dEqv φ hc D', ?_⟩
    · rw [← (dEqv φ hc).apply_symm_apply D, fd_dEqv, fr_dEqv, deg_dEqv]
      exact h1 _
    · rw [deg_dEqv, fr_dEqv]
      exact hD'

end BaseFieldIsoGenus
end G
end PadicSections
