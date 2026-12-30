import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open TrivSqZeroExt MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
theorem exists_linearMap_graph_mem_submodule {K A B : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (W : Submodule K (A × B)) (h : ∀ a, ∃ b, (a, b) ∈ W) :
    ∃ f : A →ₗ[K] B, ∀ a, (a, f a) ∈ W := by
  obtain ⟨g, e⟩ := ((LinearMap.fst K A B).domRestrict W).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun a => (h a).elim fun b m => ⟨⟨_, m⟩, rfl⟩)
  refine ⟨LinearMap.snd K A B ∘ₗ W.subtype ∘ₗ g, fun a => ?_⟩
  have : (g a).1.1 = a := LinearMap.congr_fun e a
  exact (Prod.ext this rfl : (g a).1 = (a, (g a).1.2)) ▸ (g a).2
theorem exists_mu_eq_of_ne_zero {K : Type} [Field K] {h : ℕ} {a : Fin h ⊕ Fin h → K} {i} (n : a i ≠ 0) (m : K) : ∃ v, mu a v = m := by
  classical
  rcases i with i | i
  · exact ⟨Pi.single (.inr i) (m / a (.inl i)), by simp [mu, Pi.single_apply, mul_div_cancel₀ _ n]⟩
  · exact ⟨Pi.single (.inl i) (-(m / a (.inr i))), by simp [mu, Pi.single_apply, mul_div_cancel₀ _ n]⟩
theorem cupProductPrimitivesExist_of (e0 : E0) : CupProductPrimitivesExist := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 hQ sf hG hH O h x χ cr uv φ cφ n1
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g a b G p2 hQ sf hG hH O h x χ cr uv
  have e0 := e0 p Q g a b G p2 hQ sf hG hH O h x χ cr uv
  have ex : ∀ (l : ContinuousTwistedCocycles (1 : O →* PadicAlgCl p)) (c : ContinuousTwistedCocycles φ), ∃ s : O → PadicAlgCl p, Continuous s ∧ ∀ x y, s (x * y) = s x + φ x * s y + l.1 x * φ x * c.1 y := fun l c => by
    obtain ⟨cl, hl⟩ := continuous_and_cocycle_of_mem_Zc₂ l.2
    let ψ : O →* DualNumber (PadicAlgCl p) :=
      { toFun := fun y => inl (φ y) + inr (φ y * l.1 y)
        map_one' := by simp [twistedCocycle_one hl]
        map_mul' := fun u v => by
          ext
          · simp
          · simp [hl]; ring }
    obtain ⟨ev, ce, he⟩ := e0 ψ ((TrivSqZeroExt.continuous_inl.comp cφ).add (TrivSqZeroExt.continuous_inr.comp (cφ.mul cl)))
    let ev0 : SurfacePowerSeriesRing p h →+* PadicAlgCl p := (fstHom (PadicAlgCl p) _ _).toRingHom.comp ev
    have c0 : Continuous ev0 := TrivSqZeroExt.continuous_fst.comp ce
    have h0 : ev0.toMonoidHom.comp χ = φ := MonoidHom.ext fun y => by
      have : ev (χ y) = ψ y := DFunLike.congr_fun he y
      show (ev (χ y)).fst = _
      rw [this]; simp [ψ]
    have m0 := (f2 _ ev0 c0 _).2 ⟨c.1, h0 ▸ c.2, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, (ev0 ∘ X) i ≠ 0 := by
      by_contra! k
      refine n1 (MonoidHom.ext fun y => ?_)
      obtain ⟨α, -, e⟩ := f1 y
      have := congrArg ev0 e
      simp only [map_sum, map_mul, show ∀ i, ev0 (X i) = 0 from k, mul_zero, Finset.sum_const_zero, map_sub, map_one] at this
      rw [← h0]; exact (sub_eq_zero.1 this.symm)
    obtain ⟨v, hv⟩ := exists_mu_eq_of_ne_zero hi (-mu (fun i => (ev (X i)).snd) (c.1 ∘ x))
    obtain ⟨C, hC, hx⟩ := (f2 _ ev ce fun i => inl (c.1 (x i)) + inr (v i)).1 (by
      ext
      · simpa [mu, fst_sum, ev0] using m0
      · rw [snd_zero.trans (eq_neg_iff_add_eq_zero.1 hv).symm]
        simp only [mu, snd_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp [ev0]; ring)
    obtain ⟨cC, hC'⟩ := continuous_and_cocycle_of_mem_Zc₂ hC
    rw [he] at hC'
    have q : ∀ y, (C y).fst = c.1 y := fun y => by
      obtain ⟨α, hα, -⟩ := f1 y
      rw [hα _ ev ce C hC, hα _ ev0 c0 c.1 (h0 ▸ c.2), fst_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [show C (x j) = _ from congrFun hx j]; simp [ev0]
    exact ⟨fun y => (C y).snd, TrivSqZeroExt.continuous_snd.comp cC, fun u w => by simp [hC', ψ, q]; ring⟩
  let c0 : ContinuousTwistedCocycles φ := ⟨⇑φ - 1, Submodule.subset_span ⟨cφ.sub continuous_const, fun u v => by simp; ring⟩⟩
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (PadicAlgCl p) (ContinuousTwistedCocycles φ), f c0 = 1 := Module.Projective.exists_dual_eq_one _ fun k =>
    n1 (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun (congrArg Subtype.val k) y))
  let W : Submodule (PadicAlgCl p) (ContinuousTwistedCocycles (1 : O →* PadicAlgCl p) × (ContinuousTwistedCocycles φ →ₗ[PadicAlgCl p] O → PadicAlgCl p)) :=
    { carrier := {z | (∀ c, Continuous (z.2 c) ∧ ∀ x y, z.2 c (x * y) = z.2 c x + φ x * z.2 c y + z.1.1 x * φ x * c.1 y) ∧ z.2 c0 = z.1.1 * ⇑φ}
      zero_mem' := ⟨fun c => ⟨continuous_const, fun u v => by simp⟩, by simp⟩
      add_mem' := fun {z w} hz hw => ⟨fun c => ⟨(hz.1 c).1.add (hw.1 c).1, fun u v => by simp [(hz.1 c).2, (hw.1 c).2]; ring⟩, by simp [hz.2, hw.2, add_mul]⟩
      smul_mem' := fun t z hz => ⟨fun c => ⟨(hz.1 c).1.const_smul t, fun u v => by simp [(hz.1 c).2]; ring⟩, by simp [hz.2]⟩ }
  obtain ⟨S, hS⟩ := exists_linearMap_graph_mem_submodule W fun l => by
    obtain ⟨cl, hl⟩ := continuous_and_cocycle_of_mem_Zc₂ l.2
    let U : Submodule (PadicAlgCl p) (ContinuousTwistedCocycles φ × (O → PadicAlgCl p)) :=
      { carrier := {z | Continuous z.2 ∧ ∀ x y, z.2 (x * y) = z.2 x + φ x * z.2 y + l.1 x * φ x * z.1.1 y}
        zero_mem' := ⟨continuous_const, fun u v => by simp⟩
        add_mem' := fun {z w} hz hw => ⟨hz.1.add hw.1, fun u v => by simp [hz.2, hw.2]; ring⟩
        smul_mem' := fun t z hz => ⟨hz.1.const_smul t, fun u v => by simp [hz.2]; ring⟩ }
    obtain ⟨T, hT⟩ := exists_linearMap_graph_mem_submodule U (ex l)
    have k : ∀ c x y, T c (x * y) = T c x + φ x * T c y + l.1 x * φ x * c.1 y := fun c => (hT c).2
    refine ⟨T + f.smulRight (l.1 * ⇑φ - T c0), fun c => ⟨(hT c).1.add (((cl.mul cφ).sub (hT c0).1).const_smul (f c)), fun u v => ?_⟩, by simp [hf]⟩
    simp [k, hl, show ∀ y, c0.1 y = φ y - 1 from fun _ => rfl]; ring
  exact ⟨S, fun l c => ⟨((hS l).1 c).1, ((hS l).1 c).2, fun e => by rw [show c = c0 from Subtype.ext e]; exact (hS l).2⟩⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
