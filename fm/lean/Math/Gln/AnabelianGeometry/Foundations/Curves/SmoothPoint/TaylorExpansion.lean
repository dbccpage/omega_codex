import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.TaylorEvaluation
open PadicSections.B Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem eval_eval_C_eq_ev (p : P2 k) (t s : k) : (p.eval (C s)).eval t = ev (RingHom.id k) t s p := by
  show Polynomial.eval t (Polynomial.eval₂ (RingHom.id _) (Polynomial.C s) p) = _
  rw [← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  rfl

theorem taylor (Y w : F) (t s : k) (G : P2 k) :
    ∃ G1 ∈ Algebra.adjoin k ({Y, w} : Set F), ∃ D ∈ Algebra.adjoin k ({Y, w} : Set F),
    ∃ E ∈ Algebra.adjoin k ({Y, w} : Set F),
      ev (algebraMap k F) Y w G = algebraMap k F (ev (RingHom.id k) t s G) + (Y - algebraMap k F t) * G1 +
        (w - algebraMap k F s) * (algebraMap k F (ev (RingHom.id k) t s (derivative G)) +
          (Y - algebraMap k F t) * D + (w - algebraMap k F s) * E) := by
  set Bs := Algebra.adjoin k ({Y, w} : Set F) with hBs
  let Yb : Bs := ⟨Y, Algebra.subset_adjoin (by simp)⟩
  let wb : Bs := ⟨w, Algebra.subset_adjoin (by simp)⟩
  let φ : Polynomial k →+* Bs := Polynomial.eval₂RingHom (algebraMap k Bs) Yb
  have hφC : ∀ a, φ (C a) = algebraMap k Bs a := fun a => Polynomial.eval₂_C _ _
  have hφX : φ X = Yb := Polynomial.eval₂_X _ _
  have hcomp : (Bs.val : Bs →+* F).comp φ = Polynomial.eval₂RingHom (algebraMap k F) Y := by
    apply Polynomial.ringHom_ext
    · intro a; simp [hφC]
    · simp [hφX, Yb]
  let Gb := G.map φ
  have hev : ev (algebraMap k F) Y w G = ((Gb.eval wb : Bs) : F) := by
    simp only [Gb, Polynomial.eval_map]
    change _ = (Bs.val : Bs →+* F) (Polynomial.eval₂ φ wb G)
    rw [Polynomial.hom_eval₂, hcomp]; rfl
  have hsb : algebraMap k Bs s = φ (C s) := (hφC s).symm
  obtain ⟨K, hK⟩ := Polynomial.binomExpansion Gb (algebraMap k Bs s) (wb - algebraMap k Bs s)
  rw [add_sub_cancel] at hK
  have h1 : Gb.eval (algebraMap k Bs s) = φ (G.eval (C s)) := by
    simp only [Gb, Polynomial.eval_map, hsb, Polynomial.eval₂_at_apply]
  have h2 : (derivative Gb).eval (algebraMap k Bs s) = φ ((derivative G).eval (C s)) := by
    simp only [Gb, Polynomial.derivative_map, Polynomial.eval_map, hsb, Polynomial.eval₂_at_apply]
  have hq : ∀ q : Polynomial k, ∃ q1, φ q = algebraMap k Bs (q.eval t) + (Yb - algebraMap k Bs t) * φ q1 := by
    intro q
    obtain ⟨q1, hq1⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := t) (p := q)
    refine ⟨q1, ?_⟩
    have := congrArg φ hq1
    rw [map_sub, map_mul, map_sub, hφC, hφC, hφX] at this
    linear_combination this
  obtain ⟨q1, hq1⟩ := hq (G.eval (C s))
  obtain ⟨q2, hq2⟩ := hq ((derivative G).eval (C s))
  rw [eval_eval_C_eq_ev] at hq1 hq2
  rw [h1, hq1, h2, hq2] at hK
  refine ⟨(φ q1 : F), (φ q1).2, (φ q2 : F), (φ q2).2, (K : F), K.2, ?_⟩
  rw [hev, hK]
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
    Subalgebra.coe_pow, Yb, wb]
  ring

end PadicSections.G.ArtinSchreierPicard.TaylorEvaluation
