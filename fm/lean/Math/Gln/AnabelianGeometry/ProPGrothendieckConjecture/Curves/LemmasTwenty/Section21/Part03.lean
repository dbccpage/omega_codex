import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part09
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer.OrderInvariance

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ResiduesAndForms.C.Res Finsupp
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem algEquiv_eq_one_of_fix_five_places_genus_one (θ : F ≃ₐ[k] F) (g1 : gen k F = 1) (P : Fin 5 → Place k F) (i : Function.Injective P) (h : ∀ j z, θ z ∈ (P j).1 ↔ z ∈ (P j).1) : θ = 1 := by
  classical
  have : ∀ W : Place k F, ∃ U : Place k F, ∀ z, z ∈ U.1 ↔ θ z ∈ W.1 := fun W => ⟨⟨W.1.comap θ.toRingEquiv.toRingHom, fun c => show θ _ ∈ W.1 by rw [θ.commutes]; exact W.2.1 c,
    fun e => W.2.2 (eq_top_iff.2 fun z _ => θ.apply_symm_apply z ▸ show θ.symm z ∈ W.1.comap θ.toRingEquiv.toRingHom from e.ge trivial)⟩, fun _ => Iff.rfl⟩
  choose φ hφ using this
  have o : ∀ W z, ord W (θ z) = ord (φ W) z := fun W z => ord_iso θ.toRingEquiv (hφ W) z
  have j : Function.Injective φ := fun W U e => Subtype.ext (ValuationSubring.ext _ _ fun z => by rw [← θ.apply_symm_apply z, ← hφ, ← hφ, e])
  have fx : ∀ l, φ (P l) = P l := fun l => Subtype.ext (ValuationSubring.ext _ _ fun z => (hφ _ z).trans (h l z))
  have z : ∀ W f, φ W = W → 0 ≤ ord W f → θ f - f ≠ 0 → 1 ≤ ord W (θ f - f) := fun W f e m n => by
    obtain ⟨c, v⟩ := exists_hasValueAt W ((mem_iff_ord W f).2 m)
    have v' : vanishesToOrder₂ W 1 (θ (f - algebraMap k F c)) := v.imp (fun q => by rw [q, map_zero]) fun q => by rwa [o, e]
    have := vanishesToOrder_sub v' v
    rw [map_sub, θ.commutes, sub_sub_sub_cancel_right] at this
    exact this.resolve_left n
  have al : ∀ Q, φ Q = Q := fun Q => by_contra fun n => by
    have r := riemann_roch₂ (single (φ Q) 2)
    rw [deg_single, g1, dim_eq_finrank_riemannRochSpace] at r
    have := riemannRochSpace_finiteDimensional (0 : Dv k F)
    obtain ⟨f, a, b⟩ := SetLike.not_le_iff_exists.1 fun q : RiemannRochSubspace₄ (single (φ Q) 2) ≤ RiemannRochSubspace₄ 0 => by
      have := (Submodule.finrank_mono q).trans_eq dim_riemannRoch_zero
      omega
    rw [mem_riemannRochSpace_iff₆] at a b
    have a := a.resolve_left fun q => b (.inl q)
    have a' : ∀ W, W ≠ φ Q → 0 ≤ ord W f := fun W q => by simpa [q] using a W
    have n0 : θ f - f ≠ 0 := fun q => b (.inr fun W => by
      by_cases e : W = φ Q
      · rw [e, ← o, sub_eq_zero.1 q]; simpa using a' Q (Ne.symm n)
      · simpa using a' W e)
    refine ((dim_riemannRoch_pos_iff (single Q 2 + single (φ Q) 2 - ∑ l, single (P l) 1)).2 ⟨_, n0, fun W => ?_⟩).ne' (dim_riemannRoch_eq_zero_of_deg_neg (by simp only [Fin.sum_univ_five, deg_sub, deg_add, deg_single]; omega))
    by_cases e : ∃ l, P l = W
    · obtain ⟨l, rfl⟩ := e
      have x : P l ≠ Q := fun q => n (q ▸ fx l)
      have y : P l ≠ φ Q := fun q => x (j ((fx l).trans q))
      simpa [finsetSum_apply, single_apply, i.eq_iff, x.symm, y.symm] using z _ f (fx l) (a' _ y) n0
    · have s : (∑ l, single (P l) (1 : ℤ)) W = 0 := by simp [finsetSum_apply, single_apply, not_exists.1 e]
      have t := a (φ W)
      rw [single_apply_left j, ← o] at t
      have u : 0 ≤ single Q (2 : ℤ) W := single_nonneg.2 two_pos.le W
      have v : 0 ≤ single (φ Q) (2 : ℤ) W := single_nonneg.2 two_pos.le W
      have w := a W
      rw [Finsupp.sub_apply, s, sub_zero, Finsupp.add_apply]
      exact (vanishesToOrder_sub (.inr (by omega)) (.inr (by omega))).resolve_left n0
  refine AlgEquiv.ext fun f => sub_eq_zero.1 (by_contra fun n => ?_)
  have := infinite_places (k := k) (F := F)
  obtain ⟨W, m⟩ := ((ord_finite (k := k) f).union (ord_finite (θ f - f))).exists_notMem
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at m
  have := z W f (al W) m.1.ge n
  omega
theorem foxVectorStatement_holds : FX := fun _ _ _ _ _ θ V ⟨_, _, _, g⟩ i h =>
  algEquiv_eq_one_of_fix_five_places_genus_one θ g (fun l => ⟨V l, fun c => (h l).1.2 _ (isAlgebraic_algebraMap c), (h l).1.1⟩) (fun _ _ e => i (congrArg Subtype.val e)) fun l => (h l).2
end ProPGrothendieck.CurveTowers.T.U
