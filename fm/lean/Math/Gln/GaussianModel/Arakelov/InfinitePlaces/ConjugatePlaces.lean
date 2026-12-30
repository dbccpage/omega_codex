import Gln.GaussianModel.Arakelov.Hodge.WeilGroupAction
import Gln.GaussianModel.Arakelov.Places.WeilGroup
import Gln.GaussianModel.Varieties.Tate.MeanClassCycle

noncomputable section
namespace Arakelov.Arch
open GaussianVarieties.Statement (vanishing)
open GaussianVarieties GaussianVarieties.Weil Setting Ground Arakelov.Statement Complex ComplexConjugate
variable [Ground] {v v' : L.Place} {h : ℂˣ →ₜ* Z} {j g : Z}

def Compares (h : ℂˣ → Z) (j : Z) : Prop := letI T := acts.theorem1; ∃ c : Comparison T, ∀ X n p q (α : DiffForm X n), IsPure p q α →
  (∀ z : ℂˣ, T.act (h z) (c.cls α) = (z ^ p * conj (z : ℂ) ^ q) • c.cls α) ∧ ∀ β : DiffForm X n,
    ((∀ x v, β x v = α (star x) (star v)) → T.act j (c.cls α) = I ^ n • c.cls β) ∧ ((∀ x v, β x v = conj (α x v)) → Even n → T.conj (c.cls α) = I ^ (p - q : ℤ) • c.cls β)

theorem exists_point (one : modulus g = 1) {X : Factor} (x : X.points Qbar) : ∃ (y : X.points Qbar) (t : Qbarˣ), t • (gal g ∘ x.1.rep) = y.1.rep ∧
    acts.theorem1.cl (α := Unit) {(vanishing {y} 1, 1)} = acts.theorem1.act g (acts.theorem1.cl (α := Unit) {(vanishing {x} 1, 1)}) := by
  have ne : gal g ∘ x.1.rep ≠ 0 := by simpa [funext_iff] using x.1.rep_nonzero
  obtain ⟨t, e⟩ := Projectivization.exists_smul_eq_mk_rep Qbar _ ne
  have scale {f : MvPolynomial X.Var Qbar} {n} (k : f.IsHomogeneous n) (y) : f.eval (t • y) = 0 ↔ f.eval y = 0 := by simp [Units.smul_def, Product.eval_smul_form k]
  obtain ⟨m, val, -⟩ := Hodge.exists_point (γ := germs) x
  refine ⟨⟨.mk _ _ ne, fun f i => ?_⟩, t, e, .trans (congrArg _ ?_) (acts.theorem1.act_cl g ⟨_, Set.countable_singleton _, ?_⟩).2⟩
  · rw [← e, MvPolynomial.aeval_def, ← MvPolynomial.eval_map, scale ((X.homogeneous i).choose_spec.map _), MvPolynomial.eval_map]
    exact (MvPolynomial.comp_aeval_apply _ (gal g).toRingHom.toIntAlgHom f).symm.trans (by simp [x.2 f i])
  · simp only [Problem.move, Set.image_singleton, Prod.map, one, Tate.move_vanishing]; congr 2
    exacts [funext fun _ => congrArg (fun s => [(s, 1)]) (Set.ext fun f => and_congr_right fun ⟨_, k⟩ => by simp [← e, scale k]), by ext; simp]
  obtain ⟨w, -⟩ := exists_pt (P := X) (x := x.1.rep) (Function.ne_iff.1 x.1.rep_nonzero) x.2
  have : Nonempty (CategoryTheory.MonoidalCategory.tensorUnit Obj).Pt := ⟨w.map (CategoryTheory.CartesianMonoidalCategory.toUnit (obj X)).map⟩
  exact (show Set.range (image m) = {x} from Set.range_eq_singleton fun w => image_eq ⟨1, fun j => (congrArg w.eval (val j)).trans (by simp)⟩) ▸ (cl_vanishing germs m 1).1

set_option maxHeartbeats 400000 in
theorem Compares.conj {h} (one : modulus g = 1) : Compares (g⁻¹ * h · * g) (g⁻¹ * j * g) → Compares h j := by
  unfold Compares; have point := @exists_point _ g⁻¹ (by simp [one]); generalize acts.theorem1 = T at point; intro ⟨c, k⟩
  have back {X} (x : T.H X) : T.act g (T.act g⁻¹ x) = x := by rw [← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have mul {X} (z) (x : T.H X) : T.act z (T.act g x) = T.act g (T.act (g⁻¹ * z * g) x) := by simp only [← AlgHom.mul_apply, ← map_mul]; group
  refine ⟨{ emb := c.emb.comp (gal g⁻¹), cls := (T.act g).toLinearMap ∘ₗ c.cls, span X n := ?_, restrict a b := by simp [c.restrict a b], exact a := by simp [c.exact a]
            wedge a b d e := by simp [c.wedge a b d e], pull f _ _ a b e := by simp [c.pull f a b e, T.act_pull], hyperplane a b := by simp [c.hyperplane a b, T.act_ω, one], point {X} x α a := ?_ },
    fun X n p q α a => (k X n p q α a).imp (fun k z => (mul ..).trans (by rw [k]; simp)) fun k β => (k β).imp (fun k e => (mul ..).trans (by rw [k e]; simp)) fun k e m => by simp [← T.act_conj, k e m]⟩
  · refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ ⟨α, p, q, k, e⟩ => e ▸ T.act_mem _ _ _ _ ((c.span ..).ge (Submodule.subset_span ⟨α, p, q, k, rfl⟩)))
    rw [← back x]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (T.act g).toLinearMap ((c.span X n).le (T.act_mem _ _ g⁻¹ x m)))
    rintro _ ⟨_, ⟨a, p, q, k, rfl⟩, rfl⟩; exact ⟨a, p, q, k, rfl⟩
  obtain ⟨y, t, e, cl⟩ := point x
  refine .trans ?_ ((c.point y a).trans (.trans ?_ (a.2.1.2 _ (by simpa [funext_iff] using x.1.rep_nonzero) (c.emb t) (by simp) 0 ![])))
  · have := T.integral_act g ((1 - T.act g⁻¹ (T.cl (α := Unit) {(vanishing {x} 1, 1)})) * c.cls α)
    rw [one, ofReal_one, one_pow, one_mul, map_mul, map_sub, map_one, back] at this; rw [cl, ← this]; rfl
  · rw [← e, show c.emb ∘ (t • (gal g⁻¹ ∘ x.1.rep)) = c.emb t • (c.emb.comp (gal g⁻¹) ∘ x.1.rep) from funext fun _ => map_mul ..]; exact congrArg _ (Subsingleton.elim ..)

theorem compares_of (i : IsInfinite v) (i' : IsInfinite v') (k : ∀ h j, IsWeil v h j → Compares h j) (w : IsWeil v' h j) : Compares h j := by
  obtain ⟨z, iff⟩ := Places.exists_conjugate i i'
  obtain ⟨y, e, fix⟩ := i _ (acts.symm z).pos
  obtain ⟨g, one, iff⟩ : ∃ g : Z, modulus g = 1 ∧ ∀ x, Fixes (g * x * g⁻¹) v' ↔ Fixes x v := ⟨z * y⁻¹, by simp [e, (acts.symm z).pos.ne'], fun x =>
    .trans (by group) ((iff (y⁻¹ * x * y)).trans ⟨fun k => by simpa [← mul_assoc] using (fix.mul k).mul (Places.fixes_inv fix), fun k => ((Places.fixes_inv fix).mul k).mul fix⟩)⟩
  refine .conj one (k ⟨.mk' (g⁻¹ * h · * g) (by simp [mul_assoc]), (h.continuous.const_mul _).mul_const _⟩ _ ⟨fun _ _ e => w.injective (by simpa using! show g⁻¹ * _ * g = g⁻¹ * _ * g from e),
    fun z => show modulus (g⁻¹ * _ * g) = _ by simp [one, w.modulus_eq], show _ = g⁻¹ * _ * g by rw [← w.sq]; group, fun z => show _ * (g⁻¹ * _ * g) = g⁻¹ * _ * g * _ by
      rw [eq_mul_inv_of_mul_eq (w.comm z).symm]; group, fun x => (iff x).symm.trans ((w.fixes _).trans (exists_congr fun z => show _ ↔ x = g⁻¹ * _ * g ∨ x = _ * (g⁻¹ * _ * g) by
        simp [mul_inv_eq_iff_eq_mul]; simp [mul_assoc, eq_inv_mul_iff_mul_eq]))⟩)

end Arakelov.Arch
