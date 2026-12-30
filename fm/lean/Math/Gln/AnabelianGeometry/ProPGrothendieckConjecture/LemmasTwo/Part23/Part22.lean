import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime]
theorem o1_lin {l : ℤ_[p] → ℂ_[p]} (c : Continuous l) (a : ∀ x y, l (x + y) = l x + l y) (t : ℤ_[p]) : l t = zC p t * l 1 :=
  PadicInt.denseRange_natCast.induction_on (p := fun t => l t = zC p t * l 1) t (isClosed_eq c ((AddMonoidHomClass.isometry_of_norm (zC p) norm_zC₂).continuous.mul continuous_const)) fun n => by
    induction n with
    | zero => simpa using a 0 0
    | succ n ih => rw [Nat.cast_succ, a, ih, map_add, map_one, add_mul, one_mul]
variable {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {κ : E →* MulAut P} {r : E →* padicAbsGaloisGroup p} {V : Subgroup P}
def o1_k (hV : ∀ e q, κ e q ∈ V ↔ q ∈ V) : E →* MulAut V where
  toFun e :=
    { toFun := fun v => ⟨κ e v, (hV e v).2 v.2⟩
      invFun := fun v => ⟨κ e⁻¹ v, (hV e⁻¹ v).2 v.2⟩
      left_inv := fun v => Subtype.ext (show κ e⁻¹ (κ e v) = v by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
      right_inv := fun v => Subtype.ext (show κ e (κ e⁻¹ v) = v by rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
      map_mul' := fun a b => Subtype.ext (map_mul (κ e) a.1 b.1) }
  map_one' := MulEquiv.ext fun v => Subtype.ext (by simp)
  map_mul' a b := MulEquiv.ext fun v => Subtype.ext (by simp [MulAut.mul_apply])
theorem restricted_action_coe_apply (hV : ∀ e q, κ e q ∈ V ↔ q ∈ V) (e : E) (v : V) : (o1_k hV e v : P) = κ e v := rfl
theorem continuous_uncurry_of_isFiniteIndexLocalAction (ax : IsFiniteIndexLocalAction j κ r) : Continuous fun z : E × P => κ z.1 z.2 :=
  (ax.2.2.1.isClosedEmbedding ax.2.2.2.1).isInducing.continuous_iff.2 (((continuous_fst.mul (ax.2.2.1.comp continuous_snd)).mul continuous_fst.inv).congr fun z => (ax.2.2.2.2.2.2.2.1 z.1 z.2).symm)
theorem normal_of_action_stable (ax : IsFiniteIndexLocalAction j κ r) (hV : ∀ e q, κ e q ∈ V ↔ q ∈ V) : V.Normal := ⟨fun q m x => by
  have := (hV (j x) q).2 m
  rwa [show κ (j x) q = x * q * x⁻¹ from ax.2.2.2.1 (by rw [ax.2.2.2.2.2.2.2.1]; simp)] at this⟩
theorem o1_ax (ax : IsFiniteIndexLocalAction j κ r) (oV : IsOpen (V : Set P)) (hV : ∀ e q, κ e q ∈ V ↔ q ∈ V) (pV : ProP p V) : IsFiniteIndexLocalAction (j.comp V.subtype) (o1_k hV) r := by
  have nV := normal_of_action_stable ax hV
  obtain ⟨p2, pp, cj, ij, cr, ro, rj, kj, ne, pw⟩ := ax
  refine ⟨p2, pV, cj.comp continuous_subtype_val, ij.comp Subtype.val_injective, cr, ro, by rw [← MonoidHom.comp_assoc, rj]; rfl, fun e q => kj e q, ?_, fun e h => ?_⟩
  · obtain ⟨W, oW, hW⟩ := (cj.isClosedEmbedding ij).isInducing.isOpen_iff.1 oV
    filter_upwards [ne, oW.mem_nhds (show (1 : E) ∈ W from map_one j ▸ hW.ge V.one_mem)] with e h1 h2 h3
    obtain ⟨q, rfl⟩ := h1 h3
    exact ⟨⟨q, hW.le h2⟩, rfl⟩
  · obtain ⟨k, q, hq⟩ := pw e h
    obtain ⟨m, hm⟩ := pp V oV nV
    exact ⟨k + m, ⟨q ^ p ^ m, hm ▸ V.pow_index_mem q⟩, by rw [pow_add, pow_mul, ← hq]; simp⟩
theorem o1_up (oV : IsOpen (V : Set P)) (hV : ∀ e q, κ e q ∈ V ↔ q ∈ V) (h : HasWeightsZeroOneKilling (o1_k hV) r ⊤ ∅) : HasWeightsZeroOneKilling κ r V ∅ := by
  classical
  intro F hF _
  let X : (V → ℂ_[p]) →ₗ[ℂ_[p]] (P → ℂ_[p]) :=
    { toFun := fun ψ q => if h : q ∈ V then ψ ⟨q, h⟩ else 0
      map_add' := fun a b => funext fun q => by by_cases h : q ∈ V <;> simp [h]
      map_smul' := fun a b => funext fun q => by by_cases h : q ∈ V <;> simp [h] }
  have x1 : ∀ ψ q (h : q ∈ V), X ψ q = ψ ⟨q, h⟩ := fun ψ q h => dif_pos h
  have x0 : ∀ ψ q, q ∉ V → X ψ q = 0 := fun ψ q h => dif_neg h
  have e : X (F ∘ Subtype.val) = F := funext fun q => by
    by_cases h : q ∈ V
    · exact x1 _ q h
    · exact (x0 _ q h).trans (hF.2.1 q h).symm
  rw [← e]
  refine (Submodule.span_le (p := (Submodule.span ℂ_[p] _).comap X)).2 ?_ (h (F ∘ Subtype.val) ⟨hF.1.comp continuous_subtype_val, fun x n => (n trivial).elim, fun x _ y _ => hF.2.2 x x.2 y y.2⟩ fun _ o => o.elim)
  rintro ψ ⟨-, m, hm, ⟨c, -, a⟩, w⟩
  refine Submodule.subset_span ⟨fun _ o => o.elim, m, hm, ⟨continuous_iff_continuousAt.2 fun q => ?_, x0 ψ, fun x hx y hy => ?_⟩, w.mono fun e he y => ?_⟩
  · by_cases h : q ∈ V
    · exact (oV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨q, h⟩)).1 ((c.congr fun v => (x1 ψ v v.2).symm).continuousAt)
    · exact continuousAt_const.congr (eventually_of_mem ((V.isClosed_of_isOpen oV).isOpen_compl.mem_nhds h) fun x hx => (x0 ψ x hx).symm)
  · rw [x1 ψ _ hx, x1 ψ _ hy, x1 ψ _ (mul_mem hx hy)]
    exact a ⟨x, hx⟩ trivial ⟨y, hy⟩ trivial
  · by_cases hy : y ∈ V
    · rw [x1 ψ _ hy, x1 ψ _ ((hV e y).2 hy)]
      exact he ⟨y, hy⟩
    · rw [x0 ψ _ hy, x0 ψ _ ((hV e y).not.2 hy), show r e • (0 : ℂ_[p]) = 0 from map_zero (MulSemiringAction.toRingHom _ ℂ_[p] (r e)), mul_zero]
end ProPGrothendieck.MotivicMarkedExtensions.W
