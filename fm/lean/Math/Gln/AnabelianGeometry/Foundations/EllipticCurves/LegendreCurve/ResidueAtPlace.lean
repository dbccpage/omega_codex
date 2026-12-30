import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Specialization
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreFunctionField
open PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
open PadicSections.B

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def res [IsAlgClosed K] (hF : IsFunField K L) (Q : HPlace K L) : Q.1 →+* K where
  toFun z := Classical.choose (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q z.2)
  map_one' := PadicSections.G.LocalCurveModels.APEv.val_unique (Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q (1 : Q.1).2))
    (by have := PadicSections.G.LocalCurveModels.APEv.val_const Q 1; rwa [map_one] at this)
  map_mul' z w := PadicSections.G.LocalCurveModels.APEv.val_unique (Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q (z * w).2))
    (PadicSections.G.LocalCurveModels.APEv.val_mul (Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q z.2))
      (Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q w.2)))
  map_zero' := PadicSections.G.LocalCurveModels.APEv.val_unique (Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q (0 : Q.1).2))
    (by have := PadicSections.G.LocalCurveModels.APEv.val_const Q 0; rwa [map_zero] at this)
  map_add' z w := PadicSections.G.LocalCurveModels.APEv.val_unique (Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q (z + w).2))
    (PadicSections.G.LocalCurveModels.APEv.val_add (Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q z.2))
      (Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q w.2)))

theorem res_spec [IsAlgClosed K] (hF : IsFunField K L) (Q : HPlace K L) (z : Q.1) : ArtinSchreierPicard.Val Q z (res hF Q z) :=
  Classical.choose_spec (PadicSections.G.LocalCurveModels.ZeroSetFiniteness.val_ex hF Q z.2)

theorem val_iff [IsAlgClosed K] (hF : IsFunField K L) (Q : HPlace K L) (z : L) (c : K) :
    ArtinSchreierPicard.Val Q z c ↔ ∃ h : z ∈ Q.1, res hF Q ⟨z, h⟩ = c := by
  constructor
  · intro hv
    exact ⟨PadicSections.G.LocalCurveModels.APEv.mem_of_val hv, PadicSections.G.LocalCurveModels.APEv.val_unique (res_spec hF Q _) hv⟩
  · rintro ⟨h, rfl⟩; exact res_spec hF Q ⟨z, h⟩

instance res_local [IsAlgClosed K] (hF : IsFunField K L) (Q : HPlace K L) : IsLocalHom (res hF Q) := by
  constructor
  intro z hz
  have hz0 : res hF Q z ≠ 0 := hz.ne_zero
  have hzz : (z : L) ≠ 0 := by
    intro h; apply hz0
    have : z = 0 := Subtype.ext h
    rw [this, map_zero]
  have hinv : (z : L)⁻¹ ∈ Q.1 := by
    by_contra hn
    have hv : ArtinSchreierPicard.Val Q (z : L) 0 := by
      show Q.1.valuation _ < 1
      rw [map_zero, sub_zero, PadicSections.G.LegendreSpecialization.lt_one_iff]; exact Or.inr hn
    exact hz0 (PadicSections.G.LocalCurveModels.APEv.val_unique (res_spec hF Q z) hv)
  refine isUnit_iff_exists_inv.mpr ⟨⟨(z : L)⁻¹, hinv⟩, Subtype.ext ?_⟩
  show (z : L) * (z : L)⁻¹ = 1
  exact mul_inv_cancel₀ hzz

theorem exists_legendre_reduction_addMonoidHom {F F' : Type} [Field F] [Field F'] {V : ValuationSubring F} (R : V →+* F') [IsLocalHom R] (b : V) (b' : F')
    (hb : R b = b') (ok : IsLegendreParameter b') :
    ∃ φ : Pt (b : F) →+ Pt b', ∀ P, φ P = im b' (fun x x' => ∃ h : x ∈ V, R ⟨x, h⟩ = x') P := by
  subst hb
  exact PadicSections.G.LocalCurveModels.E1_holds F F' V R b inferInstance ok

theorem valueAtPlace_add [IsAlgClosed K] (hF : IsFunField K L) {a : K} (ha : IsLegendreParameter a) (Q : HPlace K L) (u v : PtL a L) :
    PadicSections.G.LocalCurveModels.vp a (u + v) Q = PadicSections.G.LocalCurveModels.vp a u Q + PadicSections.G.LocalCurveModels.vp a v Q := by
  have hb : res hF Q ⟨algebraMap K L a, Q.2.1 a⟩ = a :=
    PadicSections.G.LocalCurveModels.APEv.val_unique (res_spec hF Q _) (PadicSections.G.LocalCurveModels.APEv.val_const Q a)
  obtain ⟨φ, hφ⟩ := exists_legendre_reduction_addMonoidHom (res hF Q) ⟨algebraMap K L a, Q.2.1 a⟩ a hb ha
  have hs : (fun x x' => ∃ h : x ∈ Q.1, res hF Q ⟨x, h⟩ = x') = ArtinSchreierPicard.Val Q := by
    funext x x'; exact propext (val_iff hF Q x x').symm
  have hm : ∀ w, PadicSections.G.LocalCurveModels.vp a w Q = φ w := by
    intro w; rw [hφ w, hs]; rfl
  rw [hm, hm, hm, map_add]

theorem exists_ct_some {a : K} (ha : IsLegendreParameter a) {c d : K} (h : (LegendreAffineCurve a).Nonsingular c d) :
    ∃ h', PadicSections.G.LocalCurveModels.ct (L := L) a (Point.some c d h) = Point.some (algebraMap K L c) (algebraMap K L d) h' := by
  have q := ((PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).mp h).1
  have q' : algebraMap K L d ^ 2 = algebraMap K L c * (algebraMap K L c - 1) * (algebraMap K L c - algebraMap K L a) := by
    have := congrArg (algebraMap K L) q
    simpa only [map_pow, map_mul, map_sub, map_one] using this
  have h' := PadicSections.G.LegendreReduction.legendre_nonsingular_of_equation₄ (PadicSections.G.LegendreSpecialization.legendreParameter_map₂ (algebraMap K L) ha) q'
  exact ⟨h', PadicSections.G.LegendreSpecialization.im_some _ h h' rfl rfl (fun c hc => hc.symm) (fun c hc => hc.symm)⟩

theorem valueAtPlace_const {a : K} (ha : IsLegendreParameter a) (Q : HPlace K L) (P : Pt a) : PadicSections.G.LocalCurveModels.vp a (PadicSections.G.LocalCurveModels.ct (L := L) a P) Q = P := by
  by_cases hP : P = 0
  · subst hP
    unfold PadicSections.G.LocalCurveModels.vp PadicSections.G.LocalCurveModels.ct
    rw [PadicSections.G.LegendreSpecialization.im_of_zero, PadicSections.G.LegendreSpecialization.im_of_zero]
  obtain ⟨c, d, h, rfl⟩ := PadicSections.G.LegendreReduction.ex_some P hP
  obtain ⟨h', e⟩ := exists_ct_some (L := L) ha h
  rw [e]
  unfold PadicSections.G.LocalCurveModels.vp
  exact PadicSections.G.LegendreSpecialization.im_some _ h' h (PadicSections.G.LocalCurveModels.APEv.val_const Q c) (PadicSections.G.LocalCurveModels.APEv.val_const Q d)
    (fun c' hc => PadicSections.G.LocalCurveModels.APEv.val_unique hc (PadicSections.G.LocalCurveModels.APEv.val_const Q c))
    (fun c' hc => PadicSections.G.LocalCurveModels.APEv.val_unique hc (PadicSections.G.LocalCurveModels.APEv.val_const Q d))

theorem vp_some_eq_zero_of_not_mem {a : K} (Q : HPlace K L) {x y : L} (h : (LegendreAffineCurve (algebraMap K L a)).Nonsingular x y) (hx : x ∉ Q.1) :
    PadicSections.G.LocalCurveModels.vp a (Point.some x y h) Q = 0 := by
  unfold PadicSections.G.LocalCurveModels.vp
  exact PadicSections.G.LegendreSpecialization.im_zero _ _ (fun x1 y1 x' y' hc hv _ _ => by
    obtain ⟨_, e⟩ := hc
    obtain ⟨rfl, rfl⟩ := (Point.some.injEq _ _ _ _ _ _).mp e
    exact hx (PadicSections.G.LocalCurveModels.APEv.mem_of_val hv))

end PadicSections.G.LegendreFunctionField
