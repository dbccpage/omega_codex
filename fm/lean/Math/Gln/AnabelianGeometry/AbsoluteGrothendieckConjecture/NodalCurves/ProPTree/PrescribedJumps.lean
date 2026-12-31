import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.VertexSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.SemidirectProduct

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ SemidirectProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {m k : ℕ} (D : Fin m → Subgroup F) (vo vt : Fin k → Fin m) (t : Fin k → F)

theorem pt_A (N : Subgroup F) [N.Normal] (hNo : IsOpen (N : Set F)) (hq : Fin k → F ⧸ N → ZMod p)
    (ψ : F → pt_P p (F ⧸ N)) (hψm : ∀ x y, ψ (x * y) = ψ x * ψ y) (hψ : IsLocallyConstant ψ)
    (q : Fin m → pt_P p (F ⧸ N)) (hr : ∀ v x, (ψ x * q v).right = (x : F ⧸ N))
    (hd : ∀ (v : Fin m) (d : F), d ∈ D v → ψ d = q v * inr (d : F ⧸ N) * (q v)⁻¹)
    (ht : ∀ e, ψ (t e) = q (vt e) * ⟨Multiplicative.ofAdd (hq e), (t e : F ⧸ N)⟩ * (q (vo e))⁻¹) :
    ∃ f : locallyConstantModP p (pt_V D), ∀ (e : Fin k) (x : F),
      f ⟨vt e, (x : F ⧸ D (vt e))⟩ - f ⟨vo e, ((x * t e : F) : F ⧸ D (vo e))⟩ = hq e (x : F ⧸ N) := by
  have h1 : ψ 1 = 1 := by
    have := hψm 1 1
    rw [mul_one] at this
    exact mul_left_cancel (this.symm.trans (mul_one _).symm)
  have hqr : ∀ v, (q v).right = 1 := by
    intro v
    have := hr v 1
    rw [h1, one_mul] at this
    simpa using this
  have hψr : ∀ (v : Fin m) (x : F), (ψ x).right = (x : F ⧸ N) := by
    intro v x
    have := hr v x
    rwa [SemidirectProduct.mul_right, hqr, mul_one] at this
  let A : Fin m → F → ZMod p := fun v x =>
    -(Multiplicative.toAdd (ψ x).left 1 + Multiplicative.toAdd (q v).left (x : F ⧸ N))
  have hA1 : ∀ v x d, d ∈ D v → A v (x * d) = A v x := by
    intro v x d hdv
    show -(Multiplicative.toAdd (ψ (x * d)).left 1 + Multiplicative.toAdd (q v).left ((x * d : F) : F ⧸ N)) =
      -(Multiplicative.toAdd (ψ x).left 1 + Multiplicative.toAdd (q v).left (x : F ⧸ N))
    rw [hψm, pt_mul_left, hψr v x, hd v d hdv, pt_mul_left, pt_mul_left, pt_inv_left]
    simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr, hqr, pt_inr_left, one_mul,
      inv_one, mul_one, QuotientGroup.mk_mul]
    ring
  have hA2 : ∀ e x, A (vt e) x - A (vo e) (x * t e) = hq e (x : F ⧸ N) := by
    intro e x
    show -(Multiplicative.toAdd (ψ x).left 1 + Multiplicative.toAdd (q (vt e)).left (x : F ⧸ N)) -
      -(Multiplicative.toAdd (ψ (x * t e)).left 1 +
        Multiplicative.toAdd (q (vo e)).left ((x * t e : F) : F ⧸ N)) = hq e (x : F ⧸ N)
    rw [hψm, pt_mul_left, hψr (vt e) x, ht e, pt_mul_left, pt_mul_left, pt_inv_left]
    simp only [SemidirectProduct.mul_right, hqr, one_mul, inv_one, mul_one, QuotientGroup.mk_mul,
      toAdd_ofAdd]
    ring
  let fA : pt_V D → ZMod p := fun z => Quotient.liftOn' z.2 (A z.1) (fun x y hxy => by
    rw [QuotientGroup.leftRel_apply] at hxy
    have := hA1 z.1 x _ hxy
    rw [mul_inv_cancel_left] at this
    exact this.symm)
  have hfA : IsLocallyConstant fA := by
    refine pt_lc_sig D fA fun v => ?_
    show IsLocallyConstant fun x => A v x
    have ha : IsLocallyConstant fun x => Multiplicative.toAdd (ψ x).left 1 :=
      hψ.comp fun g => Multiplicative.toAdd g.left 1
    have hb : IsLocallyConstant fun x : F => Multiplicative.toAdd (q v).left (x : F ⧸ N) :=
      (pt_mk_lc N hNo).comp fun y => Multiplicative.toAdd (q v).left y
    exact (ha.add hb).neg
  exact ⟨⟨fA, hfA⟩, fun e x => hA2 e x⟩
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
