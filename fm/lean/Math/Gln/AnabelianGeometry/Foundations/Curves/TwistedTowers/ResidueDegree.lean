import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.RiemannRochSpaces

noncomputable section

namespace PadicSections.G.ResidueDegreeTransport

open PadicSections.B PadicSections.G.ValuationComapEquiv PadicSections.G.DivisorTransportEquiv PadicSections.G.RiemannRochSpaceTransport

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))

def rj (V : HPlace k F) : V.ring ≃+ (hq e σ he V).ring where
  toFun x := ⟨e x, by
    change e (x : F) ∈ V.1.comap e.symm.toRingHom
    rw [ValuationSubring.mem_comap]
    change e.symm (e (x : F)) ∈ V.1
    rw [RingEquiv.symm_apply_apply]; exact x.2⟩
  invFun y := ⟨e.symm y, by
    have := y.2
    change (y : F') ∈ V.1.comap e.symm.toRingHom at this
    rw [ValuationSubring.mem_comap] at this; exact this⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem valuationRingMap_mem_maximalIdeal_iff (V : HPlace k F) (x : V.ring) :
    x ∈ (V.max).comap V.ring.subtype ↔ rj e σ he V x ∈ ((hq e σ he V).max).comap (hq e σ he V).ring.subtype := by
  change V.1.valuation (x : F) < 1 ↔ (V.1.comap e.symm.toRingHom).valuation (e x) < 1
  rw [comap_valuation_lt_one_iff₁₄]; simp

def qj (V : HPlace k F) :
    (V.ring ⧸ (V.max).comap V.ring.subtype) ≃+
      ((hq e σ he V).ring ⧸ ((hq e σ he V).max).comap (hq e σ he V).ring.subtype) :=
  ((Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.toAddEquiv.trans
    (Submodule.Quotient.equiv (((V.max).comap V.ring.subtype).restrictScalars ℤ)
      ((((hq e σ he V).max).comap (hq e σ he V).ring.subtype).restrictScalars ℤ)
      (rj e σ he V).toIntLinearEquiv (by
        ext y
        simp only [Submodule.mem_map, Submodule.restrictScalars_mem]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (valuationRingMap_mem_maximalIdeal_iff e σ he V x).1 hx
        · intro hy
          refine ⟨(rj e σ he V).symm y, (valuationRingMap_mem_maximalIdeal_iff e σ he V _).2 (by simpa using hy), by simp⟩)).toAddEquiv).trans
    (Submodule.Quotient.restrictScalarsEquiv ℤ _).toAddEquiv

theorem residueFieldMap_mk (V : HPlace k F) (x : V.ring) :
    qj e σ he V (Submodule.Quotient.mk x) = Submodule.Quotient.mk (rj e σ he V x) := rfl

theorem deg_eq (V : HPlace k F) : (hq e σ he V).deg = V.deg := by
  unfold HPlace.deg
  refine (finrank_eq σ (qj e σ he V) fun c m => ?_).symm
  induction m using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, residueFieldMap_mk, residueFieldMap_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    change e (c • (x : F)) = σ c • e (x : F)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, he]

end PadicSections.G.ResidueDegreeTransport
