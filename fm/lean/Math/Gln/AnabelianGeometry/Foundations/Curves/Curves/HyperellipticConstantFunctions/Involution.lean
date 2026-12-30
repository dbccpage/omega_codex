import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.QuadraticFunctionField

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem y_not_mem (C : KCurve K F f) (hf : Squarefree f) (hd : 0 < f.natDegree) :
    C.y ∉ IntermediateField.adjoin K {C.x} := by
  intro hy
  rw [IntermediateField.mem_adjoin_simple_iff] at hy
  obtain ⟨r, s, hrs⟩ := hy
  have htr := C.tr
  rw [transcendental_iff] at htr
  have hf0 : f ≠ 0 := fun h => by simp [h] at hd
  have hfx : aeval C.x f ≠ 0 := fun h => hf0 (htr f h)
  by_cases hs : aeval C.x s = 0
  · rw [hs, div_zero] at hrs
    apply hfx
    rw [← C.eq, hrs]; ring
  have h1 : aeval C.x (r ^ 2 - f * s ^ 2) = 0 := by
    have : aeval C.x r = C.y * aeval C.x s := by rw [hrs]; field_simp
    simp only [map_sub, map_mul, map_pow, this, ← C.eq]; ring
  have h2 : r ^ 2 = f * s ^ 2 := sub_eq_zero.1 (htr _ h1)
  have hs0 : s ≠ 0 := fun h => hs (by simp [h])
  apply ratFunc_sq_ne_of_squarefree hf hd (algebraMap K[X] (RatFunc K) r / algebraMap K[X] (RatFunc K) s)
  have hs' : algebraMap K[X] (RatFunc K) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hs0
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hs'), ← map_pow, ← map_pow, ← map_mul, h2]

theorem exists_hyperelliptic_involution (C : KCurve K F f) (hf : Squarefree f) (hd : 0 < f.natDegree) :
    ∃ τ : F →ₐ[IntermediateField.adjoin K {C.x}] F, τ C.y = -C.y ∧ τ.comp τ = AlgHom.id _ _ := by
  set E := IntermediateField.adjoin K {C.x} with hE
  have hxE : C.x ∈ E := IntermediateField.mem_adjoin_simple_self K C.x
  set e0 : E := aeval (⟨C.x, hxE⟩ : E) f with he0d
  have he0 : (e0 : F) = aeval C.x f :=
    (Polynomial.aeval_algHom_apply (IntermediateField.val E) (⟨C.x, hxE⟩ : E) f).symm
  set p : E[X] := X ^ 2 - Polynomial.C e0 with hp
  have hpm : p.Monic := monic_X_pow_sub_C _ two_ne_zero
  have hpd : p.natDegree = 2 := natDegree_X_pow_sub_C
  have hpy : aeval C.y p = 0 := by
    simp [hp, C.eq, he0]
  have hint : IsIntegral E C.y := ⟨p, hpm, hpy⟩
  have hmin : minpoly E C.y = p := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hpm
      (minpoly.dvd E C.y hpy) ?_).symm
    rw [hpd]
    apply (minpoly.two_le_natDegree_iff hint).2
    rintro ⟨e, he⟩
    apply y_not_mem C hf hd
    rw [← he]; exact e.2
  have hroot : -C.y ∈ (minpoly E C.y).aroots F := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [hmin]; simp [hp, C.eq, he0]
  set τ0 := (IntermediateField.algHomAdjoinIntegralEquiv E hint).symm ⟨-C.y, hroot⟩
  have hτ0 : τ0 (IntermediateField.AdjoinSimple.gen E C.y) = -C.y :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen E hint _
  have htop : IntermediateField.adjoin E {C.y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective K
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    have := C.gen
    rw [show ({C.x, C.y} : Set F) = insert C.x {C.y} from rfl] at this
    exact this
  set e : F ≃ₐ[E] IntermediateField.adjoin E {C.y} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm)
  have hey : e C.y = IntermediateField.AdjoinSimple.gen E C.y := rfl
  set τ : F →ₐ[E] F := τ0.comp e.toAlgHom
  have hτy : τ C.y = -C.y := by
    change τ0 (e C.y) = -C.y
    rw [hey, hτ0]
  refine ⟨τ, hτy, ?_⟩
  have h1 : (τ.comp τ).comp e.symm.toAlgHom = (AlgHom.id E F).comp e.symm.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hs : ∀ w : IntermediateField.adjoin E {C.y}, (w : F) = C.y → e.symm w = C.y := by
      intro w hw
      have : w = IntermediateField.AdjoinSimple.gen E C.y := Subtype.ext hw
      rw [this, ← hey, AlgEquiv.symm_apply_apply]
    simp only [AlgHom.comp_apply]
    erw [hs _ rfl]
    rw [hτy, map_neg, hτy, neg_neg]
  ext z
  have := congrArg (fun φ => φ (e z)) h1
  simpa using this


theorem exists_hyperellipticInvolution (C : KCurve K F f) (hf : Squarefree f) (hd : 0 < f.natDegree) :
    ∃ s : B.ConstantPreservingAut₃ K F, (∀ c : K, s.σ (algebraMap K F c) = algebraMap K F c) ∧ s.σ C.x = C.x ∧
      s.σ C.y = -C.y ∧ ∀ z : F, s.σ (s.σ z) = z := by
  obtain ⟨τ, hτy, hττ⟩ := exists_hyperelliptic_involution C hf hd
  let E := IntermediateField.adjoin K {C.x}
  have hxE : C.x ∈ E := IntermediateField.mem_adjoin_simple_self K C.x
  have h2 : ∀ z : F, τ (τ z) = z := fun z => by
    have := congrArg (fun φ : F →ₐ[E] F => φ z) hττ
    simpa using this
  let σ : F ≃+* F :=
    { toFun := τ, invFun := τ, left_inv := h2, right_inv := h2,
      map_mul' := map_mul τ, map_add' := map_add τ }
  have hσ : ∀ z, σ z = τ z := fun _ => rfl
  have hσs : ∀ z, σ.symm z = τ z := fun _ => rfl
  have hc : ∀ c : K, τ (algebraMap K F c) = algebraMap K F c := fun c => by
    have := τ.commutes (algebraMap K E c)
    rwa [← IsScalarTower.algebraMap_apply] at this
  have hx : τ C.x = C.x := τ.commutes (⟨C.x, hxE⟩ : E)
  refine ⟨⟨σ, fun c => ⟨c, by rw [hσ, hc]⟩, fun c => ⟨c, by rw [hσs, hc]⟩⟩,
    fun c => hc c, hx, hτy, h2⟩

end K
end PadicSections

end
