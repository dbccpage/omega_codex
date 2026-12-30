import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Cocycles.LeftTranslation

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable (Q R : Type) [Group Q] [TopologicalSpace Q] [Pf Q] [CommRing R]
def leftTranslationRep₃ : Q →* Module.End R (LocallyConstant Q R) where
  toFun x :=
    { toFun := fun φ => by_L x⁻¹ φ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ t; simp [by_L_apply]
  map_mul' x y := by ext φ t; exact congrArg φ (by rw [mul_inv_rev, mul_assoc] : (x * y)⁻¹ * t = y⁻¹ * (x⁻¹ * t))
variable {Q R}
theorem cosetFunctionCocycle_eq_of_isDualChain {p : ℕ} [Fact p.Prime] {g : ℕ} (S : ProPSurfaceGroup p g 0 Q) (z z' : Q → Q → R) (hz : IsCosetFunctionCocycle 1 z) (hz' : IsCosetFunctionCocycle 1 z')
    (ψ ω : Fin g → LocallyConstant Q R) (h : IsDualChain₂ S.a S.b z ψ ω) (h' : IsDualChain₂ S.a S.b z' ψ ω) : z = z' := by
  have o1 : ∀ z : Q → Q → R, IsCosetFunctionCocycle 1 z → ∀ t, z 1 t = 0 := fun z hz t => by simpa using hz.2.2 1 1 t
  have oi : ∀ z : Q → Q → R, IsCosetFunctionCocycle 1 z → ∀ x t, z x⁻¹ t = - z x (x * t) := fun z hz x t => by
    have := hz.2.2 x⁻¹ x t
    rw [inv_mul_cancel, o1 z hz, inv_inv] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  let H : Subgroup Q :=
    { carrier := {x | ∀ t, z x t = z' x t}
      one_mem' := fun t => by rw [o1 z hz, o1 z' hz']
      mul_mem' := fun hx hy t => by rw [hz.2.2, hz'.2.2, hx, hy]
      inv_mem' := fun hx t => by rw [oi z hz, oi z' hz', hx] }
  funext x
  refine funext (by_ind S.dual H ?_ (fun i t => (h i t).1.trans (h' i t).1.symm) (fun i t => (h i t).2.trans (h' i t).2.symm) x)
  change IsClosed {x | ∀ t, z x t = z' x t}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun t => ?_
  have := ((hz.1.sub hz'.1).comp_continuous (f := fun x : Q => (x, t)) (by fun_prop)).isClosed_fiber 0
  simpa [sub_eq_zero] using this
end
theorem cocycleLemma_of_surfaceGroupCoefficientLemma : SurfaceGroupCoefficientLemma → CyclesFromUniqueCocycles := by
  intro hX p _ g Q _ _ _ S q k ψ ω hψ hω cyc
  obtain ⟨o, ol, oc, oa, ob, -⟩ := hX p g 0 Q S.dual k _ (leftTranslationRep₃ Q (ZMod (p ^ k))) (fun i => - by_L (wa S.a S.b i)⁻¹ (ψ i))
    (fun i => by_L (S.b i * (wa S.a S.b i)⁻¹ * dA S.a S.b i) (ω i)) Fin.elim0
    (fun φ => ((by_lc φ).comp_continuous continuous_inv).isOpen_fiber φ) (by
      intro D _ π o a b c co ha hb _
      ext t
      have ho : ∀ x y t, o (x * y) t = o x t + o y ((π x)⁻¹ * t) := fun x y t => by rw [co]; rfl
      have hi : ∀ x y t, o (x * y⁻¹) t = o x t - o y ((π (x * y⁻¹))⁻¹ * t) := fun x y t => by
        have := ho (x * y⁻¹) y t
        rw [inv_mul_cancel_right] at this
        rw [this]; abel
      have o1 : o 1 t = 0 := by simpa using ho 1 1 t
      have hw : ∀ i, π (wa a b i) = (wa S.a S.b i)⁻¹ := fun i => by
        rw [map_handlePrefix, ← wa_dual_eq_inv, funext fun i => (ha i).1, funext fun i => (hb i).1]; rfl
      have t1 := sum_fin_telescope_ring (n := g) fun i => o (wa a b i) t
      simp only [handlePrefix_zero, o1, sub_zero] at t1
      rw [by_rel, ← t1]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (cyc t)
      have : wa a b (i + 1) = wa a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹ := by rw [wa_succ_eq_mul_commutator]; group
      rw [this, hi, hi, ho, ho]
      simp only [map_mul, map_inv, hw, (ha i).1, (hb i).1, (ha i).2, (hb i).2, ProPSurfaceGroup.dual_a, ProPSurfaceGroup.dual_b, dA, dB, LocallyConstant.neg_apply, by_L_apply,
        mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
      abel)
  have l : IsLocallyConstant fun y : Q × Q => o y.1 y.2 := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [(ol.comp_continuous continuous_fst).eventually_eq y,
      ((o y.1).isLocallyConstant.comp_continuous continuous_snd).eventually_eq y] with y' h1 h2
    exact (congrArg (fun v : LocallyConstant _ _ => v y'.2) h1).trans h2
  have ho : ∀ x y t, o (x * y) t = o x t + o y (x⁻¹ * t) := fun x y t => by rw [oc]; rfl
  have z1 : IsCosetFunctionCocycle 1 fun x t => o x t := ⟨l, by simp, ho⟩
  have du : IsDualChain₂ S.a S.b (fun x t => o x t) ψ ω := fun i t =>
    ⟨congrArg (fun v : LocallyConstant _ _ => v t) (oa i), congrArg (fun v : LocallyConstant _ _ => v t) (ob i)⟩
  have iv := cosetFunctionCocycle_eq_of_isDualChain S (fun x t => o x (t * q)) _
    ⟨l.comp_continuous (f := fun y : Q × Q => (y.1, y.2 * q)) (by fun_prop), by simp, fun x y t => by simp only [ho, mul_assoc]⟩ z1 ψ ω
    (fun i t => ⟨(du i (t * q)).1.trans (by rw [← mul_assoc, hψ]), (du i (t * q)).2.trans (by rw [← mul_assoc, hω])⟩) du
  exact ⟨_, ⟨⟨l, fun x t => congrFun (congrFun iv x) t, ho⟩, du⟩, fun z hz => cosetFunctionCocycle_eq_of_isDualChain S _ _ ⟨hz.1.1, by simp, hz.1.2.2⟩ z1 ψ ω hz.2 du⟩
end ProPGrothendieck.CuspidalExtension
