import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime]
private theorem tw_lin (f : ℤ_[p] → ℤ_[p]) (hc : Continuous f) (ha : ∀ s t, f (s + t) = f s + f t) (t : ℤ_[p]) : f t = t * f 1 := by
  have h : f = fun t => t * f 1 := PadicInt.denseRange_natCast.equalizer hc (continuous_id.mul continuous_const) (funext fun n => by
    induction n with
    | zero => simpa using ha 0 0
    | succ n ih => simp only [Function.comp] at ih ⊢; push_cast; rw [ha, ih]; ring)
  exact congrFun h t
variable {n : ℕ} {D : Type} [Group D] [TopologicalSpace D] (T : CuspidalExtension.ProPSurfaceGroup p 0 n D) (φ : D → ℤ_[p]) (hc : Continuous φ) (hm : ∀ x y, φ (x * y) = φ x + φ y)
include hc hm
private theorem tw_c (k : Fin n) (t : ℤ_[p]) : φ (T.c k (ofAdd t)) = t * φ (T.c k (ofAdd 1)) :=
  tw_lin (fun t => φ (T.c k (ofAdd t))) (hc.comp ((map_continuous (T.c k)).comp continuous_ofAdd)) (fun s t => by rw [ofAdd_add, map_mul, hm]) t
private theorem tw_sum (u : ℤ_[p]) : ∑ k, φ (T.c k (ofAdd u)) = 0 := by
  have h1 : φ 1 = 0 := by simpa using hm 1 1
  have hl : ∀ L : List D, φ L.prod = (L.map φ).sum := fun L => by
    induction L with
    | nil => simpa using h1
    | cons x L ih => simp [hm, ih]
  have h : φ ((List.ofFn fun i => T.a i * T.b i * (T.a i)⁻¹ * (T.b i)⁻¹).prod * (List.ofFn fun i => T.c i (ofAdd 1)).prod) = φ 1 := congrArg φ T.one
  rw [hm, hl, hl, h1, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at h
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Function.comp] at h
  simp only [tw_c T φ hc hm _ u, ← Finset.mul_sum, h, mul_zero]
private theorem tw_zero [Pf D] (h : ∀ k, φ (T.c k (ofAdd 1)) = 0) (d : D) : φ d = 0 := by
  have h1 : φ 1 = 0 := by simpa using hm 1 1
  refine congrFun (Continuous.ext_on T.dense hc continuous_const fun x hx => ?_) d
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain (⟨i, -⟩ | ⟨i, -⟩) | ⟨i, rfl⟩ := hx
    · exact i.elim0
    · exact i.elim0
    · exact h i
  | one => exact h1
  | mul x y _ _ hx hy => rw [hm, hx, hy, add_zero]
  | inv x _ hx => have := hm x x⁻¹; rw [mul_inv_cancel, h1, hx, zero_add] at this; exact this.symm
end
theorem tw_holds : StepOffLeaf := by
  intro p _ n P _ _ _ S l D _ _ _ Y O hY
  obtain ⟨hL, hO, hg, hi, -⟩ := hY
  obtain ⟨-, k, -, -⟩ := AbsoluteGenusZero.layersGenusZero_holds p n P S O hL
  have hcm : ∀ (e : AbsoluteGenusZero.Cusp₂ S → ℤ_[p]) (ψ : P → ℤ_[p]), AbsoluteGenusZero.IsCuspCharacter O e ψ → Continuous (fun d => ψ (Y.i d)) ∧ ∀ x y, ψ (Y.i (x * y)) = ψ (Y.i x) + ψ (Y.i y) := fun e ψ h =>
    ⟨h.1.comp_continuous (map_continuous Y.i) hO, fun x y => by rw [map_mul]; exact h.2.1 _ (hO x) _ (hO y)⟩
  have key : ∀ (e : AbsoluteGenusZero.Cusp₂ S → ℤ_[p]) (ψ : P → ℤ_[p]), AbsoluteGenusZero.IsCuspCharacter O e ψ → ψ (Y.i (Y.T.c Y.z (ofAdd Y.u.1))) = -∑ j, e (Y.a j) := by
    intro e ψ h
    have := tw_sum Y.T (fun d => ψ (Y.i d)) (hcm e ψ h).1 (hcm e ψ h).2 Y.u.1
    rw [Fin.sum_univ_succAbove _ Y.z] at this
    rw [eq_neg_iff_add_eq_zero, ← this]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [← hg j, h.2.2])
  refine ⟨fun c o hco hc ho => ?_, key⟩
  have hs := AbsoluteGenusZero.coveringSubgroup_le (O := O) (a := c) (b := o) 1
  have hp := k.ps c o
  have ht : ∀ j, AbsoluteGenusZero.ThreeDistinctCuspClasses O c o (Y.a j) := fun j => ⟨hco, mt AbsoluteGenusZero.SameCuspClass.symm (hc j), mt AbsoluteGenusZero.SameCuspClass.symm (ho j)⟩
  have hz : ∀ d, AbsoluteGenusZero.ps O c o (Y.i d) = 0 := by
    refine tw_zero Y.T (fun d => AbsoluteGenusZero.ps O c o (Y.i d)) (hcm _ _ hp).1 (hcm _ _ hp).2 fun i => ?_
    have hu : AbsoluteGenusZero.ps O c o (Y.i (Y.T.c i (ofAdd Y.u.1))) = 0 := by
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove Y.z i
      · rw [key _ _ hp]; simp [(ht _).dv]
      · rw [← hg j, hp.2.2, (ht j).dv]
    have := tw_c Y.T (fun d => AbsoluteGenusZero.ps O c o (Y.i d)) (hcm _ _ hp).1 (hcm _ _ hp).2 i Y.u.1
    simp only [hu] at this
    exact (Units.mul_right_eq_zero Y.u).1 this.symm
  unfold LeafData₃.LeafInLayer
  exact ⟨.step 1 hL hco, fun d => (k.mem c o 1 _).2 ⟨hO d, by rw [hz]; exact dvd_zero _⟩, fun j => by rw [((k.ram c o 1 hco (Y.a j)).1 (ht j)), hg],
    fun j j' h => hi j j' (h.mono hs), c, o, mt (.mono hs) hco, fun j => mt (.mono hs) (hc j), fun j => mt (.mono hs) (ho j)⟩
end ProPGrothendieck.MotivicMarkedExtensions
