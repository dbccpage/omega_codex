import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.FixingFunctionField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace TowerConstantAction

open TowerGroupFixesBase

variable {K k F A : Type} [Field K] [Field k] [Algebra K k] [Field F] [Algebra k F] [Field A]
  [Algebra F A]

def cTh (l : ℕ) : k →+* TT k A F l := (algebraMap F (TT k A F l)).comp (algebraMap k F)

theorem tower_constants_map_eq (l : ℕ) (c : k) : cT (F := F) A l c = cTh l c := rfl

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cst_mem [Algebra.IsAlgebraic K k] {l : ℕ} {F₀ : Subfield F} (hk : IsAlgClosed k)
    (hKf : ZarhinThetaJacobians.Kf (k := k) K F₀) (g : PiG k A l F₀) (c : k) :
    ∃ c' : k, (g : RingAut (TT k A F l)) (cT A l c) = cT A l c' := by
  let _ : Algebra k (TT k A F l) := towerConstAlgebra l
  have _ := hk
  let σ : TT k A F l →+* TT k A F l := (g : RingAut (TT k A F l)).toRingHom
  have hfix : σ.comp ((algebraMap k (TT k A F l)).comp (algebraMap K k)) =
      (algebraMap k (TT k A F l)).comp (algebraMap K k) := by
    refine RingHom.ext fun a => ?_
    exact (mem_fixingGroup_iff _).1 g.2 _ (hKf.1.1 a)
  have hc : IsIntegral K c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have hx : IsIntegral k (σ (algebraMap k (TT k A F l) c)) := by
    refine ⟨(minpoly K c).map (algebraMap K k), (minpoly.monic hc).map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hfix, ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, minpoly.aeval, map_zero, map_zero]
  have hfd := IntermediateField.adjoin.finiteDimensional hx
  have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin k {σ (algebraMap k (TT k A F l) c)})
  have hm := IntermediateField.mem_adjoin_simple_self k (σ (algebraMap k (TT k A F l) c))
  rw [hb] at hm
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.1 hm
  exact ⟨c', hc'.symm⟩

end TowerConstantAction

end PadicSections.G.Mv

namespace PadicSections.G.Mv

open PadicSections.B

namespace TowerConstantAction

open TowerGroupFixesBase

theorem constantActionExists_holds : ConstantActionExists₂ := by
  intro K _ k _ _ _ F _ _ F₀ A _ _ l hk hKf
  choose e he using fun (g : PiG k A l F₀) (c : k) => cst_mem hk hKf g c
  have inj : Function.Injective (cTh (k := k) (F := F) (A := A) l) := cT_injective l
  have key : ∀ (g : PiG k A l F₀) (c : k),
      cTh l (e g c) = (g : RingAut (TT k A F l)) (cTh l c) := fun g c => (he g c).symm
  have hfix : ∀ (g : PiG k A l F₀) (a : K),
      (g : RingAut (TT k A F l)) (cTh l (algebraMap K k a)) = cTh l (algebraMap K k a) :=
    fun g a => (mem_fixingGroup_iff _).1 g.2 _ (hKf.1.1 a)
  let f : PiG k A l F₀ → (k →ₐ[K] k) := fun g =>
    { toFun := e g
      map_one' := inj (by rw [key, map_one, map_one])
      map_mul' := fun a b => inj (by rw [key, map_mul, map_mul, map_mul, key, key])
      map_zero' := inj (by rw [key, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [key, map_add, map_add, map_add, key, key])
      commutes' := fun a => inj (by rw [key, hfix]) }
  let dd : PiG k A l F₀ → (k ≃ₐ[K] k) := fun g =>
    AlgEquiv.ofBijective (f g) (Algebra.IsAlgebraic.algHom_bijective _)
  have hdd : ∀ g c, dd g c = e g c := fun g c => rfl
  refine ⟨{ toFun := dd, map_one' := ?_, map_mul' := ?_ }, fun g c => he g c⟩
  · ext c
    refine inj ?_
    rw [hdd, key]
    rfl
  · intro g h
    ext c
    refine inj ?_
    show cTh l (dd (g * h) c) = cTh l (dd g (dd h c))
    rw [hdd, hdd, hdd, key, key, key]
    rfl

end TowerConstantAction

end PadicSections.G.Mv
