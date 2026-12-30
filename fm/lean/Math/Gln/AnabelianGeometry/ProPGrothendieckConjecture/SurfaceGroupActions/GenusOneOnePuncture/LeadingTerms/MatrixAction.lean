import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.LoopLeadingTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.Weights.CupProduct

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (coe_form_eq_neg_dotProduct_J_mulVec tv IsSymplecticSupportedOnHandles)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {g : ℕ}
theorem additive_ext_on_generators {Y : Type} [AddGroup Y] [TopologicalSpace Y] [T2Space Y] {f f' : X.Q → Y} (c : Continuous f) (c' : Continuous f') (m : ∀ x y, f (x * y) = f x + f y)
    (m' : ∀ x y, f' (x * y) = f' x + f' y) (e : ∀ i, f (X.z i) = f' (X.z i)) (q) : f q = f' q :=
  have o : ∀ {F : X.Q → Y}, (∀ x y, F (x * y) = F x + F y) → F 1 = 0 := fun m => by simpa using m 1 1
  mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{y | f y = f' y}, fun {x y} (s : _ = _) (t : _ = _) => show _ = _ by rw [m, m', s, t]⟩, (o m).trans (o m').symm⟩ (isClosed_eq c c') e q
theorem exists_coordinates_on_generators (ε : Fin g ⊕ Fin g ≃ X.I) : ∃ l : Fin g ⊕ Fin g → X.Q →* Multiplicative ℤ_[p], (∀ i, Continuous (l i) ∧ ∀ k, (l i (X.z (ε k))).toAdd = if i = k then 1 else 0) ∧
    (∀ x : _ → ℤ_[p], ∃ q, ∀ i, (l i q).toAdd = x i) ∧ (∀ f : X.Q →* Multiplicative ℤ_[p], Continuous f → ∀ q, (f q).toAdd = ∑ i, (l i q).toAdd * (f (X.z (ε i))).toAdd) ∧
    ∀ f : X.F, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → ∀ q, f q = ∑ i, ((l i q).toAdd : ℚ_[p]) • f (X.z (ε i)) := by
  choose l lc a using fun i => exists_continuous_hom_padicInt_eq X.pro X.fr fun k => if i = ε.symm k then 1 else 0
  have lz : ∀ i k, (l i (X.z (ε k))).toAdd = if i = k then 1 else 0 := fun i k => by rw [a, ε.symm_apply_apply]
  refine ⟨l, fun i => ⟨lc i, lz i⟩, A.exists_coordinates_eq (a := X.z ∘ ε ∘ .inl) (b := X.z ∘ ε ∘ .inr) l lc (by rintro i (k | k) <;> exact lz _ _), fun f c => ?_, fun f h o => ?_⟩
  · refine additive_ext_on_generators (f := fun q => (f q).toAdd) (continuous_toAdd.comp c) (continuous_finsetSum _ fun i _ => (continuous_toAdd.comp (lc i)).mul continuous_const) (fun x y => by simp)
      (fun x y => by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type]) (ε.surjective.forall.2 fun k => ?_)
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [lz, if_neg hi, zero_mul]) (by simp), lz, if_pos rfl, one_mul]
  · refine additive_ext_on_generators h.1 (continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp (continuous_toAdd.comp (lc i))).smul continuous_const)
      (fun x y => by simpa [o] using apply_mul_add_of_second_difference_zero h.2 x y) (fun x y => by simp [add_smul, Finset.sum_add_distrib, -Fintype.sum_sum_type]) (ε.surjective.forall.2 fun k => ?_)
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [lz, if_neg hi, PadicInt.coe_zero, zero_smul]) (by simp), lz, if_pos rfl, PadicInt.coe_one, one_smul]
def actsByMatrix (ε : Fin g ⊕ Fin g ≃ X.I) (T : X.F → X.F) (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p]) : Prop :=
  ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → ∀ i, T f (X.z (ε i)) = ∑ k, S i k • f (X.z (ε k))
def multiplierAndOpenImage (ε : Fin g ⊕ Fin g ≃ X.I) : Prop := (∀ e, ∃ S, actsByMatrix ε (· ∘ X.κ e) S ∧ Sᵀ * J (Fin g) ℚ_[p] * S = ((X.χ e : ℤ_[p]) : ℚ_[p]) • J (Fin g) ℚ_[p]) ∧
  ∃ η > 0, ∀ S ∈ symplecticGroup (Fin g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∃ e ∈ X.G, actsByMatrix ε (· ∘ X.κ e) S
theorem multiplierAndOpenImage_holds (M : OnePunctureMarking X) : multiplierAndOpenImage M.e := by
  obtain ⟨l, l1, l2, l3, l4⟩ := exists_coordinates_on_generators M.e
  have ak : ∀ e (S : Matrix _ _ _), (∀ i k, ((l k (X.κ e (X.z (M.e i)))).toAdd : ℚ_[p]) = S i k) → actsByMatrix M.e (· ∘ X.κ e) S := fun e S h f a b i => by
    simpa only [h, Function.comp] using l4 f a b (X.κ e (X.z (M.e i)))
  have zz : ∀ i, (fun k => ((l i (X.z (M.e k))).toAdd : ℚ_[p])) = Pi.single i 1 := fun i => funext fun k => by
    rw [(l1 i).2, Pi.single_apply]
    simp only [eq_comm (a := k)]
    split_ifs <;> simp
  have F : SurfaceActionLimitTower.F2 p (X.z ∘ M.e ∘ .inl) (X.z ∘ M.e ∘ .inr) := fun P _ _ i α β => by
    obtain ⟨t, ⟨a, b⟩, c⟩ := X.fr P i (Sum.elim α β ∘ M.e.symm)
    refine ⟨t, ⟨a, funext fun k => by simpa using congrFun b (M.e (.inl k)), funext fun k => by simpa using congrFun b (M.e (.inr k))⟩, fun s h => c s ⟨h.1, funext (M.e.surjective.forall.2 ?_)⟩⟩
    rintro (k | k)
    · simpa using congrFun h.2.1 k
    · simpa using congrFun h.2.2 k
  refine ⟨fun e => ⟨of fun i k => ((l k (X.κ e (X.z (M.e i)))).toAdd : ℚ_[p]), ak e _ fun _ _ => rfl, Matrix.ext fun i k => ?_⟩, ?_⟩
  · have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) (om_eq_mul_om F M.con.1 M.lop.1 (q := 1) (c := X.χ e) (v := (X.κ e).toMonoidHom ∘ _) (w := (X.κ e).toMonoidHom ∘ _)
      (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, ← M.lop.1]; simpa using M.lop.2 e 1) (l i) (l k) (l1 i).1 (l1 k).1)
    rw [PadicInt.coe_mul] at this
    erw [coe_form_eq_neg_dotProduct_J_mulVec (X.κ e ∘ X.z ∘ M.e), coe_form_eq_neg_dotProduct_J_mulVec (X.z ∘ M.e), zz, zz] at this
    rw [mul_neg, neg_inj, single_one_dotProduct, mulVec_single_one] at this
    rw [Matrix.mul_assoc]
    exact this
  obtain ⟨N, hN⟩ := M.op
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨(p : ℝ) ^ (-N : ℤ), by positivity, fun S hS h => ?_⟩
  let D : _ → _ → ℤ_[p] := fun i k => ⟨(S - 1) i k, (h i k).trans (zpow_le_one_of_nonpos₀ p1.le (by omega))⟩
  choose w hw using fun i => l2 fun k => D i k + if i = k then 1 else 0
  have hw' : ∀ i k, ((l k (w i)).toAdd : ℚ_[p]) = S i k := fun i k => by
    rw [hw, PadicInt.coe_add]
    change (S - 1) i k + _ = _
    rw [Matrix.sub_apply, one_apply]
    split_ifs <;> simp
  have v : ∀ f : X.Q →* Multiplicative ℤ_[p], Continuous f → (fun i => ((f (w i)).toAdd : ℚ_[p])) = S *ᵥ fun i => ((f ((X.z ∘ M.e) i)).toAdd : ℚ_[p]) := fun f c => funext fun i => by
    rw [l3 f c]
    simp [mulVec, dotProduct, ← hw']
  have d : ∀ f : X.Q →* Multiplicative ℤ_[p], Continuous f → ∀ i, (p : ℤ_[p]) ^ N ∣ (f (w i / X.z (M.e i))).toAdd := fun f c i => by
    rw [map_div, toAdd_div, l3 f c (w i)]
    simp only [hw, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    erw [add_sub_cancel_right]
    exact Finset.dvd_sum fun k _ => (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow (D i k) N).1 (h i k))).mul_right _
  obtain ⟨_, ⟨e, a, rfl⟩, b⟩ := hN (w ∘ .inl) (w ∘ .inr) (fun f m c c' => Subtype.ext (by
    refine (coe_form_eq_neg_dotProduct_J_mulVec w f m).trans (.trans ?_ (coe_form_eq_neg_dotProduct_J_mulVec (X.z ∘ M.e) f m).symm)
    rw [v f c, v m c', mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, SymplecticGroup.mem_iff'.1 hS]))
    fun f c i => ⟨d f c (.inl i), d f c (.inr i)⟩
  refine ⟨e, a, ak e S ?_⟩
  rintro (i | i) k
  · rw [← hw']; exact congrArg (fun x => ((Multiplicative.toAdd x : ℤ_[p]) : ℚ_[p])) (b _ (l1 k).1 i).1
  · rw [← hw']; exact congrArg (fun x => ((Multiplicative.toAdd x : ℤ_[p]) : ℚ_[p])) (b _ (l1 k).1 i).2
def actionPullbackEnd (e : X.E) : Module.End ℂ_[p] X.F := LinearMap.funLeft ℂ_[p] ℂ_[p] (X.κ e)
@[simp] theorem actionPullbackEnd_apply (e : X.E) (y : X.Q) (f : X.F) : actionPullbackEnd e f y = f (X.κ e y) := rfl
theorem actionPullbackEnd_mem_levelLoweringOperators_zero (e : X.E) : actionPullbackEnd e ∈ levelLoweringOperators X 0 := fun c f h => by
  induction c generalizing f with
  | zero => rw [Pl_top_zero_iff_eq_zero.1 h, map_zero]; exact Pl_top_zero_iff_eq_zero.2 rfl
  | succ c i =>
    refine Pl_succ_of_leftTranslation_sub_one (h.1.comp (X.con.2.2.comp (.prodMk continuous_const continuous_id))) fun x => ?_
    rw [show (leftTranslationEnd₂ x - 1 : Module.End ℂ_[p] X.F) (actionPullbackEnd e f) = actionPullbackEnd e ((leftTranslationEnd₂ (X.κ e x) - 1 : Module.End ℂ_[p] X.F) f) from funext fun y => by simp]
    exact i _ (Pl_leftTranslation_sub_one h (X.κ e x))
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
