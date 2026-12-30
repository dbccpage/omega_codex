import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Frames.Signs

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace FramePullback₂

open PadicSections.B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem isStrictTotalOrder_frame_lt_comap (Φ : C.Frm) (P : C.CurvePlace₂ → C.CurvePlace₂) (hP : Function.Injective P) :
    IsStrictTotalOrder C.CurvePlace₂ (fun W V => Φ.lt (P W) (P V)) := by
  have := Φ.strictTotalOrder
  have : Std.Trichotomous (fun W V => Φ.lt (P W) (P V)) :=
    trichotomous_def.2 fun a b h1 h2 =>
      hP ((trichotomous_def.1 (inferInstance : Std.Trichotomous Φ.lt)) h1 h2)
  have : IsStrictOrder C.CurvePlace₂ (fun W V => Φ.lt (P W) (P V)) :=
    { irrefl := fun a => irrefl (P a), trans := fun a b c h1 h2 => _root_.trans h1 h2 }
  exact {}

def pull (Φ : C.Frm) (P : C.CurvePlace₂ → C.CurvePlace₂) (hP : Function.Injective P) : C.Frm :=
  { t := Φ.t, ht := Φ.ht, lt := fun W V => Φ.lt (P W) (P V), strictTotalOrder := isStrictTotalOrder_frame_lt_comap Φ P hP,
    D₀ := Φ.D₀, hdeg := Φ.hdeg, hℓ := Φ.hℓ }

theorem sg_mapDomain_eq_sg_pull (Φ : C.Frm) (P : C.CurvePlace₂ → C.CurvePlace₂) (hP : Function.Injective P) (Z : C.Dv) (V : C.CurvePlace₂) :
    Cv.sg Φ (Finsupp.mapDomain P Z) (P V) = Cv.sg (pull Φ P hP) Z V := by
  rw [FrameChangeBilinear.frameSign_eq_prod, FrameChangeBilinear.frameSign_eq_prod]
  have e := Finsupp.prod_mapDomain_index_inj (f := P) (s := Z)
    (h := fun W n => FrameChangeBilinear.es Φ (P V) W ^ n) hP
  unfold Finsupp.prod at e
  rw [e]
  rfl

theorem isQuadraticUnitsFunction_comp_monoidHom {M : Type} [AddCommGroup M] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (f : Ωˣ →* Ωˣ) :
    IsQuadraticUnitsFunction (fun x => f (Q x)) := by
  intro x a b c
  simp only [← map_mul]
  rw [hQ x a b c]

theorem map_frameSign (Φ : C.Frm) (Z : C.Dv) (V : C.CurvePlace₂) (σ : Ω ≃+* Ω) : σ (Cv.sg Φ Z V) = Cv.sg Φ Z V := by
  unfold Cv.sg
  rw [map_zpow₀, map_neg, map_one]

end FramePullback₂

end PadicSections.G.ThetaVarieties
