import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ReducedAutomorphismAction

variable {T T' : Type} [Field T] [Field T'] (W : ValuationSubring T)

def ghW (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) : W ≃+* W where
  toFun a := ⟨gh a, by
    have h : (a : T) ∈ W.comap gh.toRingHom := by rw [hW]; exact a.2
    exact h⟩
  invFun a := ⟨gh.symm a, by
    have h : gh.symm (a : T) ∈ W.comap gh.toRingHom ↔ gh.symm (a : T) ∈ W := by rw [hW]
    apply h.mp
    show gh (gh.symm (a : T)) ∈ W
    rw [RingEquiv.apply_symm_apply]; exact a.2⟩
  left_inv a := Subtype.ext (gh.symm_apply_apply _)
  right_inv a := Subtype.ext (gh.apply_symm_apply _)
  map_mul' a b := Subtype.ext (map_mul gh _ _)
  map_add' a b := Subtype.ext (map_add gh _ _)

@[simp] theorem ghW_val (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) (a : W) :
    ((ghW W gh hW a : W) : T) = gh a := rfl

@[simp] theorem ghW_symm_val (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) (a : W) :
    (((ghW W gh hW).symm a : W) : T) = gh.symm a := rfl

variable {W} (r : W →+* T') (hr : Function.Surjective r)

def lf (ψ : W →+* W) (hψ : ∀ a, r a = 0 → r (ψ a) = 0) : T' →+* T' :=
  (Ideal.Quotient.lift (RingHom.ker r) (r.comp ψ) (fun a ha => hψ a ha)).comp
    (RingHom.quotientKerEquivOfSurjective hr).symm.toRingHom

theorem residueLift_apply (ψ : W →+* W) (hψ : ∀ a, r a = 0 → r (ψ a) = 0) (a : W) :
    lf r hr ψ hψ (r a) = r (ψ a) := by
  have h : (RingHom.quotientKerEquivOfSurjective hr).symm (r a) = Ideal.Quotient.mk _ a := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [lf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h]
  rfl

theorem ker_keep (hk : ∀ a : W, r a = 0 ↔ W.valuation (a : T) < 1) (ψ : W ≃+* W) : ∀ a : W, r a = 0 → r ((ψ : W →+* W) a) = 0 := by
  intro a ha
  show r (ψ a) = 0
  rw [hk] at ha ⊢
  rw [← ValuationSubring.valuation_lt_one_iff] at ha ⊢
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  exact ha ((isUnit_map_iff ψ a).mp hu)

def phb (hk : ∀ a : W, r a = 0 ↔ W.valuation (a : T) < 1) (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) : T' ≃+* T' :=
  RingEquiv.ofRingHom (lf r hr (ghW W gh hW : W →+* W) (ker_keep r hk _))
    (lf r hr ((ghW W gh hW).symm : W →+* W) (ker_keep r hk _))
    (by
      ext z
      obtain ⟨a, rfl⟩ := hr z
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [residueLift_apply r hr _ (ker_keep r hk _), residueLift_apply r hr _ (ker_keep r hk _)]
      simp)
    (by
      ext z
      obtain ⟨a, rfl⟩ := hr z
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [residueLift_apply r hr _ (ker_keep r hk _), residueLift_apply r hr _ (ker_keep r hk _)]
      simp)

theorem phb_apply (hk : ∀ a : W, r a = 0 ↔ W.valuation (a : T) < 1) (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) (a : W) :
    phb r hr hk gh hW (r a) = r (ghW W gh hW a) :=
  residueLift_apply r hr _ (ker_keep r hk _) a

theorem phb_symm_apply (hk : ∀ a : W, r a = 0 ↔ W.valuation (a : T) < 1) (gh : T ≃+* T) (hW : W.comap gh.toRingHom = W) (a : W) :
    (phb r hr hk gh hW).symm (r a) = r ((ghW W gh hW).symm a) :=
  residueLift_apply r hr _ (ker_keep r hk _) a

end ReducedAutomorphismAction
end G
end PadicSections
