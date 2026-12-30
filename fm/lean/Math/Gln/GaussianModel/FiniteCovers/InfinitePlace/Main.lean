import Gln.GaussianModel.FiniteCovers.InfinitePlace.GaussianPrimes.Main
import Gln.GaussianModel.FiniteCovers.InfinitePlace.FrobeniusClasses
import Gln.GaussianModel.FiniteCovers.InfinitePlace.LocalMap
import Gln.GaussianModel.FiniteCovers.Square.PlaneExistence
import Gln.GaussianModel.QuaternionForms.LocalFactors.MotiveExtensions

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Motives Filter Infinity
open GaussianFoundations.Integers (Cover)
open QuaternionForms (WeilReal)
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {Θ : Integers.Theta L}

theorem Infinity.exists_j : ∃ j : WeilReal, WeilReal.pos j = 0 ∧ (∀ u, j * toWeil u * j⁻¹ = toWeil (star u)) ∧
    ∀ x, ∃ u, x = toWeil u ∨ x = j * toWeil u := by
  let J : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have n : ‖J‖ ^ 2 = 1 := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [J]
  have parts : J.re = 0 ∧ J.imI = 0 ∧ J.imJ = 1 ∧ J.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  clear_value J
  have ext {x y : WeilReal} (e : x.1.1 = y.1.1) : x = y := Subtype.ext (Units.ext e)
  refine ⟨⟨.mk0 J fun z => by simp [z] at n, .inr ⟨parts.1, parts.2.1⟩⟩, by simp [WeilReal.pos, n],
    fun u => mul_inv_eq_of_eq_mul (ext (by ext <;> simp [val_toWeil, parts])), fun x => ?_⟩
  obtain ⟨a, b⟩ | ⟨a, b⟩ := x.2
  · refine ⟨.mk0 ⟨x.1.1.re, x.1.1.imI⟩ fun z => x.1.ne_zero ?_, .inl (ext ?_)⟩ <;> ext <;> simp_all [val_toWeil, Complex.ext_iff]
  · refine ⟨.mk0 ⟨x.1.1.imJ, -x.1.1.imK⟩ fun z => x.1.ne_zero ?_, .inr (ext ?_)⟩ <;> ext <;> simp_all [val_toWeil, Complex.ext_iff]

theorem Infinity.exists_atInfinity {F} (G : SlidingFunctions.Ground Θ F) (N : Cover Θ Z) : ∃ (K : Type) (_ : QuaternionForms.CField K) (α : QuaternionForms.Translations K Flow.line)
    (X : α.Extension Z) (ψ : QuaternionForms.OpsIn X.L L) (I : AtInfinity X), ψ.PresentsCover N X.β ∧ IsInfinite N I.ι := by
  have := G.large
  obtain ⟨K, _, α, φ, h⟩ := QuaternionForms.exists_presentsCover Θ.cover
  have := h.integral
  have H := h.hypothesis G.mainTheorems
  obtain ⟨X, ψ, k⟩ := h.exists_extension N
  obtain ⟨I⟩ := nonempty_atInfinity H X
  exact ⟨K, _, α, X, ψ, I, k, isInfinite_of_isLocalMap k H I.isLocalMap⟩

namespace Stage
variable (S : Stage L Z) {q : Onto Z Z'}

theorem exists_infinite : ∃ ι, IsInfinite S.E.toCover ι := have ⟨_, _, _, _, _, _, _, h⟩ := exists_atInfinity S.ground S.E.toCover; ⟨_, h⟩

variable {S}

theorem Realises.hasInfinity {P : Plane L' Z'} {C} (h : S.Realises q P C) (g : P.IsGlobal) : P.HasInfinity := by
  have := S.ground.large
  obtain ⟨N, R, -, c, -⟩ := h.cover
  obtain ⟨ι, full, e⟩ := g
  obtain ⟨K, _, α, X, ψ, I, k, inf⟩ := exists_atInfinity S.ground N
  have A : QuaternionForms.Cone.Arithmetic X.β P.c.κTotal := Infinity.arithmetic k P.lie R (c ▸ P.c.crosses_total)
  have fin := measure_zero_ne_top P.lie A (unramified k P.lie)
  have frob : ∀ᶠ p in cofinite, LanglandsGroupTheory.IsFrobenius N p (P.cls p) := P.eventually_good.mono fun p good => by
    obtain ⟨v, s, conj⟩ := ((P.stab_eq p good).and (P.isConj p good)).exists
    rw [c] at s
    refine (LanglandsGroupTheory.isFrobenius_of_stab R (v := v) ?_ (s ▸ Subgroup.mem_zpowers _) (P.pos_θ (p, v))).of_isConj conj.symm
    simpa [s] using Flow.hasLength_zpowers ((Crossings.log_pos p).trans_eq (P.pos_θ (p, v)).symm)
  obtain ⟨a, conj⟩ := full.exists_conj (inf.completes frob)
  replace conj (u) : I.ι (toWeil u) = a * P.ι u * a⁻¹ := e ▸ conj u
  refine ⟨?_, fin, fun b => (I.lintegral_le A fin b).imp fun C le f M m x y => le f M m x fun k g u d => by
    simpa [conj, mul_assoc] using y k (g * a) u d⟩
  obtain ⟨j, zero, swap, all⟩ := exists_j
  refine ⟨a⁻¹ * I.ι j * a, by simp [I.pos_ι, zero], fun u => by simpa [conj, mul_assoc] using congrArg (a⁻¹ * I.ι · * a) (swap u), fun v => ?_⟩
  obtain ⟨E, _, x, le⟩ := exists_special k (LanglandsGroupTheory.Group.point N R.ext v)
  have sub {z} (m : z ∈ P.c.stab v) : z ∈ X.β.periods x := le (GaloisCurveConstruction.stab_val R (c ▸ m))
  refine (I.periods A x).imp (fun h z m l => (h z (sub m)).elim id fun ⟨p, m⟩ => eq_zero_of_periods m l) fun ⟨g, h⟩ => ⟨g * a, fun z m => ?_⟩
  obtain ⟨w, rfl⟩ := h z (sub m)
  obtain ⟨u, rfl | rfl⟩ := all w <;> exact ⟨u, by simp [conj, mul_assoc]⟩

end Stage
end FiniteCoverTheory
