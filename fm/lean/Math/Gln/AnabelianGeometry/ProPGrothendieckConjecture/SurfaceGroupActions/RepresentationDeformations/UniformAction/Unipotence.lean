import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.Stability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ProductDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace PadicInt
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem toZMod_eq_zero_iff_norm_lt_one {x : ℤ_[p]} : toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
theorem isLocallyConstant_toZMod₃ : IsLocallyConstant (toZMod : ℤ_[p] → ZMod p) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  Filter.mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y h => show toZMod y = toZMod x by
    rw [← sub_eq_zero, ← map_sub, toZMod_eq_zero_iff_norm_lt_one]; rwa [Metric.mem_ball, dist_eq_norm] at h
theorem continuous_action_map (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)
theorem zmod_hom_action_eq {ψ : X.Q → ZMod p} (c : IsLocallyConstant ψ) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (e : X.E) (q) : ψ (X.κ e q) = ψ q := by
  choose s hs using ZMod.ringHom_surjective (toZMod (p := p))
  obtain ⟨l, lc, la, lb⟩ := FinitelyGeneratedFields.et_ex X.sf (fun i => s (ψ (X.a i))) fun i => s (ψ (X.b i))
  have lk : IsLocallyConstant fun y => ψ y - toZMod (l y).toAdd := c.sub (isLocallyConstant_toZMod₃.comp_continuous (continuous_toAdd.comp lc))
  let t : X.Q →* Multiplicative (ZMod p) := .mk' (fun y => .ofAdd (ψ y - toZMod (l y).toAdd)) fun a b => by
    rw [← ofAdd_add, h, map_mul, toAdd_mul, map_add]; congr 1; ring
  have k (y) : ψ y - toZMod (l y).toAdd = 0 := mem_of_isClosed_of_generators_mem₄ t.ker (lk.isClosed_fiber 0) (by
    rintro (i | i)
    · exact sub_eq_zero.2 ((hs _).symm.trans (congrArg _ (la i).symm))
    · exact sub_eq_zero.2 ((hs _).symm.trans (congrArg _ (lb i).symm))) y
  have := k (X.κ e q / q)
  rw [toZMod_eq_zero_iff_norm_lt_one.2 ((norm_lt_one_iff_dvd _).2 (X.sm e l lc q)), sub_zero] at this
  rw [← div_mul_cancel (X.κ e q) q, h, this, zero_add]
theorem isLocallyConstant_iteratedDifference_append {h : X.Q → ZMod p} (c : IsLocallyConstant h) (l : List X.Q) (y) : IsLocallyConstant fun q => IteratedDifference₂ (l ++ [q]) h y := by
  induction l generalizing y with
  | nil => exact (c.comp_continuous (continuous_id.mul continuous_const)).sub (.const _)
  | cons x l ih => exact (ih _).sub (ih _)
theorem iteratedDifference_comp_action_sub_eq_zero (e : X.E) (k : ℕ) : ∀ h : X.Q → ZMod p, IsLocallyConstant h → (∀ l : List X.Q, l.length = k + 1 → IteratedDifference₂ l h = 0) →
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
    refine funext fun y => zmod_hom_action_eq (isLocallyConstant_iteratedDifference_append c l y) (fun a b => ?_) e x
    have : IteratedDifference₂ [a * b] h = IteratedDifference₂ [b, a] h + (IteratedDifference₂ [a] h + IteratedDifference₂ [b] h) := funext fun y => by simp only [IteratedDifference₂, Pi.add_apply, mul_assoc]; ring
    rw [B.dl_append, this, B.iteratedDifference_add₄, B.iteratedDifference_add₄, ← B.dl_append, ← B.dl_append, ← B.dl_append, K _ (by simp [n']), zero_add, Pi.add_apply]
theorem unipotent_of_dual_basis_norm_le_one {N : Subgroup X.Q} [N.Normal] {L : ℕ} (ly : IsDifferenceNilpotentLayer N L) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {x : ι → X.Q}
    (tf : TransformsBy ρ φ) (law : ∀ i, ∀ n ∈ N, ∀ y, φ i (n * y) = φ i n + φ i y) (hx : ∀ i j, φ i (x j) = if i = j then 1 else 0) (b : ∀ i q, ‖φ i q‖ ≤ 1) : Up ρ (L + 1) := by
  refine ⟨fun s i j => by simpa [hx] using (congrArg norm ((tf.2 j).2 s (x i))).ge.trans (b j _), fun l n i j => ?_⟩
  have key (l : List X.E) : ∀ k, l.length + k = L + 1 → ∃ f : X.Q → ℤ_[p], Continuous f ∧ (∀ q, (f q : ℚ_[p]) = ∑ i, (l.map fun s => ρ s - 1).prod i j * φ i q) ∧
      ∀ m : List X.Q, m.length = k → IteratedDifference₂ m (toZMod ∘ f) = 0 := by
    induction l with
    | nil =>
      intro k n
      let f : X.Q → ℤ_[p] := fun q => ⟨φ j q, b j q⟩
      have w (n) (a : n ∈ N) (y) : f (n * y) = f n + f y := Subtype.ext (law j n a y)
      refine ⟨f, (tf.2 j).1.subtype_mk _, fun q => by simp [f, one_apply], fun m a => ?_⟩
      obtain _ | ⟨u, m⟩ := m
      · simp at a n; omega
      funext y
      have := ly ((fun v => (toZMod ∘ f) (v * (y⁻¹ * u * y))) - toZMod ∘ f) (fun v q a => by
        simp only [Pi.sub_apply, Function.comp]
        rw [show v * q = v * q * v⁻¹ * v by simp, mul_assoc _ v, w _ (Subgroup.Normal.conj_mem ‹_› q a v), w _ (Subgroup.Normal.conj_mem ‹_› q a v), map_add, map_add]
        ring) m (by simp at a n; omega)
      rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃] at this
      simpa [IteratedDifference₂, mul_assoc] using congrFun this y
    | cons s l ih =>
      intro k n
      obtain ⟨f, c, v, K⟩ := ih (k + 1) (by simp at n; omega)
      refine ⟨f ∘ X.κ s⁻¹ - f, (c.comp (continuous_action_map _)).sub c, fun q => ?_, fun m a => ?_⟩
      · rw [List.map_cons, List.prod_cons, sub_mul, one_mul]
        simp only [Pi.sub_apply, Function.comp, PadicInt.coe_sub, v, (tf.2 _).2, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, mul_left_comm]
      · rw [← iteratedDifference_comp_action_sub_eq_zero s⁻¹ k _ (isLocallyConstant_toZMod₃.comp_continuous c) K m a]
        congr 1
        exact funext fun y => map_sub _ _ _
  obtain ⟨f, -, v, K⟩ := key l 0 n
  have := toZMod_eq_zero_iff_norm_lt_one.1 (congrFun (K [] rfl) (x i))
  rw [PadicInt.norm_def, v] at this
  simpa [hx] using this
end ProPGrothendieck.SurfaceGroupOuterActions.C
