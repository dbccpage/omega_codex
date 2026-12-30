import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Unipotence
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace PadicInt
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p}

theorem continuous_action_map_atEveryPrime (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)

theorem zmod_hom_action_eq_atEveryPrime {ψ : X.Q → ZMod p} (c : IsLocallyConstant ψ) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (e : X.E) (q) : ψ (X.κ e q) = ψ q := by
  choose s hs using ZMod.ringHom_surjective (toZMod (p := p))
  obtain ⟨l, lc, la, lb⟩ := FinitelyGeneratedFields.et_ex X.sf (fun i => s (ψ (X.a i))) fun i => s (ψ (X.b i))
  have lk : IsLocallyConstant fun y => ψ y - toZMod (l y).toAdd := c.sub (isLocallyConstant_toZMod₃.comp_continuous (continuous_toAdd.comp lc))
  let t : X.Q →* Multiplicative (ZMod p) := .mk' (fun y => .ofAdd (ψ y - toZMod (l y).toAdd)) fun a b => by
    rw [← ofAdd_add, h, map_mul, toAdd_mul, map_add]; congr 1; ring
  have k (y) : ψ y - toZMod (l y).toAdd = 0 := mem_of_isClosed_of_generators_mem₄_atEveryPrime t.ker (lk.isClosed_fiber 0) (by
    rintro (i | i)
    · exact sub_eq_zero.2 ((hs _).symm.trans (congrArg _ (la i).symm))
    · exact sub_eq_zero.2 ((hs _).symm.trans (congrArg _ (lb i).symm))) y
  have := k (X.κ e q / q)
  rw [toZMod_eq_zero_iff_norm_lt_one.2 ((norm_lt_one_iff_dvd _).2 (X.sm e l lc q)), sub_zero] at this
  rw [← div_mul_cancel (X.κ e q) q, h, this, zero_add]

theorem isLocallyConstant_iteratedDifference_append_atEveryPrime {h : X.Q → ZMod p} (c : IsLocallyConstant h) (l : List X.Q) (y) : IsLocallyConstant fun q => IteratedDifference₂ (l ++ [q]) h y := by
  induction l generalizing y with
  | nil => exact (c.comp_continuous (continuous_id.mul continuous_const)).sub (.const _)
  | cons x l ih => exact (ih _).sub (ih _)

theorem iteratedDifference_comp_action_sub_eq_zero_atEveryPrime (e : X.E) (k : ℕ) : ∀ h : X.Q → ZMod p, IsLocallyConstant h → (∀ l : List X.Q, l.length = k + 1 → IteratedDifference₂ l h = 0) →
    ∀ l : List X.Q, l.length = k → IteratedDifference₂ l (h ∘ X.κ e - h) = 0 := by
  induction k with
  | zero =>
    intro h _ K l n
    obtain rfl := List.length_eq_zero_iff.1 n
    funext y
    simpa [IteratedDifference₂] using congrFun (K [X.κ e y * y⁻¹] rfl) y
  | succ k ih =>
    intro h c K l n
    obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at n)
    have n' : l.length = k := by simpa using n
    have E : IteratedDifference₂ [x] (h ∘ X.κ e - h) = (IteratedDifference₂ [X.κ e x] h ∘ X.κ e - IteratedDifference₂ [X.κ e x] h) + (IteratedDifference₂ [X.κ e x] h - IteratedDifference₂ [x] h) := funext fun y => by
      simp only [IteratedDifference₂, Pi.sub_apply, Pi.add_apply, Function.comp, map_mul]; ring
    rw [B.dl_append, E, B.iteratedDifference_add₄, ih (IteratedDifference₂ [X.κ e x] h) ((c.comp_continuous (continuous_const.mul continuous_id)).sub c) (fun m a => by rw [← B.dl_append]; exact K _ (by simp [a])) l n',
      zero_add, B.iteratedDifference_sub₅, ← B.dl_append, ← B.dl_append, sub_eq_zero]
    refine funext fun y => zmod_hom_action_eq_atEveryPrime (isLocallyConstant_iteratedDifference_append_atEveryPrime c l y) (fun a b => ?_) e x
    have : IteratedDifference₂ [a * b] h = IteratedDifference₂ [b, a] h + (IteratedDifference₂ [a] h + IteratedDifference₂ [b] h) := funext fun y => by simp only [IteratedDifference₂, Pi.add_apply, mul_assoc]; ring
    rw [B.dl_append, this, B.iteratedDifference_add₄, B.iteratedDifference_add₄, ← B.dl_append, ← B.dl_append, ← B.dl_append, K _ (by simp [n']), zero_add, Pi.add_apply]

end ProPGrothendieck.SurfaceGroupOuterActions.C
