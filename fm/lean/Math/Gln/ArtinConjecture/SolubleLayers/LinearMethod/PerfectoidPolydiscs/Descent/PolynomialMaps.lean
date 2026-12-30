import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.PoincareLemma
noncomputable section
open Filter Topology MvPolynomial
namespace ArtinSoluble.L.BerkovichSpaces.Desc
open AnalyticGerms₂ (val germs forms IsClosedGerm IsExactGerm Thick)
open Form (fn ofExt dX dFn d deg)
variable {p : ℕ} [Fact p.Prime] {I J K : Type} {ω η : Form ℂ_[p] I} {k : ℤ} {l : Filter (I → ℂ_[p])} {l' : Filter (J → ℂ_[p])}
  {A : Subalgebra ℂ_[p] ((I → ℂ_[p]) → ℂ_[p])}

theorem fn_mem {F : CylinderFunction ℂ_[p] I} (h : ⇑F ∈ A) : fn F ∈ forms A := Algebra.subset_adjoin (.inl ⟨F, h, rfl⟩)
theorem dX_mem_forms (i) : dX i ∈ forms A := Algebra.subset_adjoin (.inr ⟨_, rfl⟩)

theorem deg_le (M : Submodule ℂ_[p] (Form ℂ_[p] I)) (dg : ω ∈ deg k) (an : ω ∈ forms A)
    (h : ∀ F : CylinderFunction ℂ_[p] I, ⇑F ∈ A → ∀ s : List I, s.length = k → fn F * (s.map dX).prod ∈ M) : ω ∈ M := by
  let B : Submodule ℂ_[p] (CylinderFunction ℂ_[p] I) := A.toSubmodule.comap (⟨⟨(⇑), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : CylinderFunction ℂ_[p] I →ₗ[ℂ_[p]] _)
  obtain ⟨T, e⟩ := B.subtype.exists_leftInverse_of_injective B.ker_subtype
  obtain ⟨H, hH⟩ : ∃ H : Form ℂ_[p] I →ₗ[ℂ_[p]] Form ℂ_[p] I, ∀ F e, H (fn F * ofExt e) = fn (T F).1 * ofExt e :=
    ⟨Form.tensor.symm.toLinearMap ∘ₗ TensorProduct.map (B.subtype ∘ₗ T) .id ∘ₗ Form.tensor.toLinearMap, by simp [AnalyticGerms₂.gen_eq]⟩
  have : H ω = ω := AnalyticGerms₂.form_ind (⇑· ∈ A) ω (AnalyticGerms₂.mem_forms.1 an) (fun F _ m => by rw [hH, show T F = ⟨F, m⟩ from LinearMap.congr_fun e ⟨F, m⟩])
    fun _ _ a b => by rw [map_add, a, b]
  rw [← this]
  refine (Submodule.span_le (p := M.comap H)).2 ?_ dg
  rintro _ ⟨F, s, n, rfl⟩
  obtain ⟨x, e : ofExt x = _⟩ : (s.map dX).prod ∈ (ofExt (𝕜 := ℂ_[p])).range := list_prod_mem (List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩)
  rw [SetLike.mem_coe, Submodule.mem_comap, ← e, hH, e]
  exact h _ (T F).2 s n

theorem ex_of_null (h : ∀ᶠ u in l, val u ω = 0) : IsExactGerm l k ω := ⟨0, zero_mem _, zero_mem _, by simpa using h⟩
variable (l k) in
def exs : Submodule ℂ_[p] (Form ℂ_[p] I) where
  carrier := {ω | IsExactGerm l k ω}
  zero_mem' := ex_of_null (by simp)
  add_mem' := AnalyticGerms₂.IsExactGerm.add
  smul_mem' := fun c _ ⟨η, a, b, e⟩ => ⟨c • η, Submodule.smul_mem _ _ a, Subalgebra.smul_mem _ b _, e.mono fun _ e => by simp [e]⟩

def pc : MvPolynomial I ℂ_[p] →ₐ[ℂ_[p]] CylinderFunction ℂ_[p] I := aeval CylinderFunction.X
@[simp] theorem polyCylinder_X (i : I) : pc (p := p) (X i) = .X i := aeval_X ..
@[simp] theorem polyCylinder_apply (P : MvPolynomial I ℂ_[p]) (u) : pc P u = eval u P := comp_aeval_apply _ (CylinderFunction.ev u) P
theorem polyCylinder_mem (b : ∀ i, (· i) ∈ A) (P) : ⇑(pc P) ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [algHom_C]; exact A.algebraMap_mem c
  | add _ _ a b => rw [map_add]; exact A.add_mem a b
  | mul_X _ i a => rw [map_mul, polyCylinder_X]; exact A.mul_mem a (b i)

variable (q : I → MvPolynomial J ℂ_[p])
def pm (w : J → ℂ_[p]) (i : I) : ℂ_[p] := eval w (q i)
def ps : Form ℂ_[p] I →ₐ[ℂ_[p]] Form ℂ_[p] J := AnalyticGerms₂.subst fun i => pc (q i)
theorem polyCylinder_eq_polyMap (w) : (fun i => pc (q i) w) = pm q w := funext fun _ => polyCylinder_apply ..
theorem eval_polyMap (w P) : eval (pm q w) P = eval w (aeval q P) := (comp_aeval_apply q (aeval w) P).symm
theorem d_ps : d (ps q ω) = ps q (d ω) := AnalyticGerms₂.d_subst _
theorem polySubst_dX (i) : ps q (dX i) = dFn (pc (q i)) := AnalyticGerms₂.subst_dX ..
theorem val_ps_fn (w F) : val w (ps q (fn F)) = algebraMap _ _ (F (pm q w)) := by rw [ps, AnalyticGerms₂.subst_fn, AnalyticGerms₂.val_fn, AnalyticGerms₂.cylSubstitution_apply, polyCylinder_eq_polyMap]
theorem val_ps (w ω) : val w (ps q ω) = val w (ps q (ofExt (val (pm q w) ω))) := by rw [ps, AnalyticGerms₂.val_subst, AnalyticGerms₂.subst_ofExt, polyCylinder_eq_polyMap]
theorem ps_congr {w} (h : val (pm q w) ω = val (pm q w) η) : val w (ps q ω) = val w (ps q η) := by rw [val_ps, h, ← val_ps]
theorem ps_ps (r : J → MvPolynomial K ℂ_[p]) : ps r (ps q ω) = ps (fun i => aeval r (q i)) ω :=
  (AnalyticGerms₂.subst_subst ..).trans (congrArg (AnalyticGerms₂.subst · ω) (by ext; rw [AnalyticGerms₂.cylSubstitution_apply, polyCylinder_eq_polyMap, polyCylinder_apply, polyCylinder_apply, eval_polyMap]))
theorem rename_ps (f : I → J) (ω : Form ℂ_[p] I) : Form.rename f ω = ps (fun i => X (f i)) ω := by simp only [ps, polyCylinder_X, AnalyticGerms₂.rename_eq]

variable {q}
section
variable (T : Thick l) (b : ∀ j, (· j) ∈ germs l') (t : Tendsto (pm q) l' l)
include T b t
theorem ps_mem (dg : ω ∈ deg k) (an : ω ∈ forms (germs l)) : ps q ω ∈ forms (germs l') := by
  refine deg_le ((forms (germs l')).comap (ps q)).toSubmodule dg an fun F m s _ => ?_
  rw [Subalgebra.mem_toSubmodule]
  refine mul_mem ?_ (list_prod_mem (List.forall_mem_map.2 fun i _ => ?_)) <;> rw [Subalgebra.mem_comap]
  · rw [ps, AnalyticGerms₂.subst_fn]
    exact fn_mem (T.comp m (t.congr fun w => (polyCylinder_eq_polyMap q w).symm) fun i => polyCylinder_mem b _)
  rw [polySubst_dX]
  induction q i using MvPolynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one]
  | add _ _ a b => simpa only [map_add] using add_mem a b
  | mul_X _ i a =>
    rw [map_mul, Form.dFn_mul, polyCylinder_X, Form.dFn_X]
    exact add_mem (mul_mem a (fn_mem (b i))) (mul_mem (fn_mem (polyCylinder_mem b _)) (dX_mem_forms i))
theorem cl_ps (h : IsClosedGerm l k ω) : IsClosedGerm l' k (ps q ω) :=
  ⟨AnalyticGerms₂.subst_deg _ h.1, ps_mem T b t h.1 h.2, (t.eventually h.3).mono fun _ e => by rw [d_ps, val_ps, e]; simp⟩
theorem ex_ps : IsExactGerm l k ω → IsExactGerm l' k (ps q ω) := fun ⟨η, dg, an, e⟩ =>
  ⟨ps q η, AnalyticGerms₂.subst_deg _ dg, ps_mem T b t dg an, (t.eventually e).mono fun _ e => by rw [d_ps, ps_congr q e]⟩
end

variable {E L : Type} [NormedField E] [Algebra ℂ_[p] E] [NormedField L] [Algebra ℂ_[p] L] {v : I → E} {w : J → L}
def nr (p : ℕ) [Fact p.Prime] [Algebra ℂ_[p] E] (v : I → E) : Filter (I → ℂ_[p]) := AnalyticGerms₂.nearTo fun P => ‖aeval v P‖
theorem thick : Thick (nr p v) := AnalyticGerms₂.thick_nearTo _
theorem tendsto_nr (v : I → E) (P) : Tendsto (‖eval · P‖) (nr p v) (𝓝 ‖aeval v P‖) := AnalyticGerms₂.tendsto_nearTo.1 (tendsto_id (x := nr p v)) P
theorem tendsto_polyMap (τ : E →ₐ[ℂ_[p]] L) (n : ∀ a, ‖τ a‖ = ‖a‖) (h : ∀ i, aeval w (q i) = τ (v i)) : Tendsto (pm q) (nr p w) (nr p v) :=
  AnalyticGerms₂.tendsto_nearTo.2 fun P => by simpa only [eval_polyMap, ← n, comp_aeval_apply, h] using tendsto_nr w (aeval q P)

theorem homotopy (T : Thick l) (h : IsClosedGerm l k ω) (t : Tendsto (pm q) (nr p w) l) (r : I → MvPolynomial J ℂ_[p])
    (e : ∀ i, aeval w (r i) = aeval w (q i)) : IsExactGerm (nr p w) k (ps r ω - ps q ω) := by
  obtain ⟨N, m, ⟨an, cl⟩, s, δ, S⟩ := T.exists ((AnalyticGerms₂.forms_germs.1 h.2).and (eventually_smallSets_forall.2 h.3))
  refine S.homotopy an h.1 cl thick (fun _ => polyCylinder_mem thick.coord _) (fun _ => polyCylinder_mem thick.coord _) ?_
  filter_upwards [t m, s.eventually_all.2 fun i _ => (tendsto_nr w (r i - q i)).eventually_lt_const (u := δ / 2) (by simp [e, S.pos])] with u m a t b
  refine S.mem _ m _ fun i m => ?_
  simpa [pm, mul_div_cancel₀] using mul_lt_mul'' b (a i m) (norm_nonneg _) (norm_nonneg _)
end ArtinSoluble.L.BerkovichSpaces.Desc
