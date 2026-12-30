import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FormCalculus
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces.AnalyticGerms₂
open Form (fn ofExt dX dFn d coeff deg)
open CylinderFunction (pd)
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I J K : Type} {ω η : Form 𝕜 I} (σ : I → CylinderFunction 𝕜 J) (F : CylinderFunction 𝕜 I) (e : Ext 𝕜 I)

theorem gen_eq : fn F * ofExt e = Form.tensor.symm (F ⊗ₜ e) := 
  (Algebra.TensorProduct.tmul_mul_tmul (R := 𝕜) F 1 1 e).trans (by rw [mul_one, one_mul]; rfl)
@[simp] theorem coeff_gen (l) : coeff l (fn F * ofExt e) = l e • F := by rw [gen_eq]; rfl

@[elab_as_elim] theorem form_ind {Q : Form 𝕜 I → Prop} (P : CylinderFunction 𝕜 I → Prop) (ω) (h : ∀ l, P (coeff l ω))
    (gen : ∀ F e, P F → Q (fn F * ofExt e)) (add : ∀ a b, Q a → Q b → Q (a + b)) : Q ω := by
  classical
  obtain ⟨ι, b⟩ := Module.Free.exists_basis 𝕜 (Ext 𝕜 I)
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right b (Form.tensor ω)
  obtain rfl : ∑ i ∈ c.support, fn (c i) * ofExt (b i) = ω := by simp only [gen_eq]; exact hc
  exact Finset.sum_induction _ Q add (by simpa using gen _ 0 (h 0)) fun i m => gen _ _ (by
    simpa [Finsupp.single_apply, m, -Finsupp.mem_support_iff] using h (b.coord i))

@[elab_as_elim] theorem form_ind' {Q : Form 𝕜 I → Prop} (ω) (gen : ∀ F e, Q (fn F * ofExt e)) (add : ∀ a b, Q a → Q b → Q (a + b)) : Q ω :=
  form_ind (fun _ => True) ω (fun _ => trivial) (fun F e _ => gen F e) add

def val (u : I → 𝕜) : Form 𝕜 I →ₐ[𝕜] Ext 𝕜 I :=
  (Algebra.TensorProduct.lift ((Algebra.ofId 𝕜 _).comp (CylinderFunction.ev u)) (.id 𝕜 _) fun _ _ => Algebra.commutes _ _).comp Form.tensor.toAlgHom
@[simp] theorem val_fn (u) : val u (fn F) = algebraMap _ _ (F u) := mul_one (algebraMap 𝕜 (Ext 𝕜 I) (F u))
@[simp] theorem val_ofExt (u) : val u (ofExt e) = e := show algebraMap 𝕜 (Ext 𝕜 I) 1 * e = e by simp
theorem coeff_apply (l u) : coeff l ω u = l (val u ω) := by induction ω using form_ind' <;> simp [*, ← Algebra.smul_def, mul_comm]
theorem val_eq_zero {u} : val u ω = 0 ↔ ∀ l, coeff l ω u = 0 := by simp only [coeff_apply, Module.forall_dual_apply_eq_zero_iff]

theorem form_ext (h : ∀ u, val u ω = val u η) : ω = η := sub_eq_zero.1 <|
  form_ind (· = 0) (ω - η) (fun l => by ext; simp [coeff_apply, h]) (by simp +contextual) (by simp +contextual)

theorem hom_ext {f g : Form 𝕜 I →ₐ[𝕜] Form 𝕜 J} (h : ∀ F, f (fn F) = g (fn F)) (k : ∀ i, f (dX i) = g (dX i)) (ω) : f ω = g ω := by
  have k : ∀ e, f (ofExt e) = g (ofExt e) := AlgHom.congr_fun (show f.comp ofExt = g.comp ofExt by ext i; exact k i)
  induction ω using form_ind' <;> simp only [map_mul, map_add, *]

def cylSubstitution : CylinderFunction 𝕜 I →ₐ[𝕜] CylinderFunction 𝕜 J where
  toFun F := .mk (fun u => F (σ · u)) (by
    classical
    obtain ⟨s, G, a, e⟩ := F.isCyl
    choose t ht using fun i => (σ i).isCyl
    choose g b e' using fun i : s => (ht i).rename (t := s.biUnion t) id fun j m => Finset.mem_biUnion.2 ⟨i, i.2, m⟩
    exact ⟨_, fun v => G (g · v), fun v => (a _).comp (.pi (b · v)), fun u => (e _).trans (congrArg G (funext (e' · u)))⟩)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
@[simp] theorem cylSubstitution_apply (u) : cylSubstitution σ F u = F (σ · u) := rfl

variable [CompleteSpace 𝕜]

variable {F} in
theorem chain {s} (h : IsCylinderAnalytic s F) (j) : pd j (cylSubstitution σ F) = ∑ i ∈ s, cylSubstitution σ (pd i F) * pd j (σ i) := by
  classical
  obtain ⟨G, a, e⟩ := h
  have key {γ : 𝕜 → I → 𝕜} {v : I → 𝕜} {t} (h : ∀ i, HasDerivAt (γ · i) (v i) t) :
      HasDerivAt (fun t => F (γ t)) (fderiv 𝕜 G (fun i => γ t i) fun i => v i) t := by
    simp only [e]; exact (a _).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun i : s => h i)
  have one (i u) := (CylinderFunction.hasDerivAt_partialDeriv i F u).unique (key (v := fun k => if i = k then 1 else 0) fun k => by
    obtain rfl | n := eq_or_ne i k
    · simpa using hasDerivAt_id' _
    · simpa [n, n.symm] using hasDerivAt_const _ _)
  ext u
  rw [(CylinderFunction.hasDerivAt_partialDeriv j (cylSubstitution σ F) u).unique (key fun i => CylinderFunction.hasDerivAt_partialDeriv j (σ i) u), ← CylinderFunction.ev_apply (∑ _ ∈ _, _), map_sum, ← s.sum_coe_sort]
  exact (LinearMap.pi_apply_eq_sum_univ (fderiv 𝕜 G _).toLinearMap _).trans (Finset.sum_congr rfl fun i _ => by simp [one, mul_comm])

variable {F} in
theorem dFn_eq {s t} (h : IsCylinderAnalytic s F) (le : s ⊆ t) : dFn F = ∑ i ∈ t, fn (pd i F) * dX i :=
  finsum_eq_sum_of_support_subset _ fun i m => le (by_contra fun n => m (by simp [CylinderFunction.partialDeriv_eq_zero_of_not_mem h n]))

theorem dFn_ev : ∀ᶠ t in Filter.atTop, dFn F = ∑ i ∈ t, fn (pd i F) * dX i := Filter.eventually_atTop.2 (F.isCyl.imp fun _ h _ => dFn_eq h)
theorem d_gen : d (fn F * ofExt e) = dFn F * ofExt e := by rw [gen_eq]; rfl
theorem d_fn : d (fn F) = dFn F := by simpa only [map_one, mul_one] using d_gen F 1

def differentialSubstitution : Ext 𝕜 I →ₐ[𝕜] Form 𝕜 J := ExteriorAlgebra.lift 𝕜 ⟨dFn ∘ₗ Finsupp.linearCombination 𝕜 σ, fun m => form_ext fun u => by
  obtain ⟨t, e⟩ := (dFn_ev (Finsupp.linearCombination 𝕜 σ m)).exists
  simp only [LinearMap.comp_apply, e, map_mul, map_sum, val_fn, dX, val_ofExt, ← Algebra.smul_def, map_zero]
  simp only [← map_smul, ← map_sum, ExteriorAlgebra.ι_sq_zero]⟩

def subst : Form 𝕜 I →ₐ[𝕜] Form 𝕜 J :=
  (Algebra.TensorProduct.lift (fn.comp (cylSubstitution σ)) (differentialSubstitution σ) fun _ _ => form_ext fun _ => by simp [Algebra.commutes]).comp Form.tensor.toAlgHom
@[simp] theorem subst_fn : subst σ (fn F) = fn (cylSubstitution σ F) := by simp [subst, fn]
theorem subst_ofExt : subst σ (ofExt e) = differentialSubstitution σ e := show fn (cylSubstitution σ 1) * differentialSubstitution σ e = _ by simp
@[simp] theorem subst_dX (i) : subst σ (dX i) = dFn (σ i) := by rw [dX, subst_ofExt]; simp [differentialSubstitution]

theorem val_subst (u) : val u (subst σ ω) = val u (differentialSubstitution σ (val (σ · u) ω)) := by induction ω using form_ind' <;> simp [*, subst_ofExt]

theorem subst_dFn : subst σ (dFn F) = dFn (cylSubstitution σ F) := by
  obtain ⟨s, h⟩ := F.isCyl
  obtain ⟨t, a, b⟩ := ((dFn_ev (cylSubstitution σ F)).and (s.eventually_all.2 fun i _ => dFn_ev (σ i))).exists
  simp +contextual only [a, b, dFn_eq h le_rfl, chain σ h, map_sum, map_mul, subst_fn, subst_dX, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem subst_subst (τ : J → CylinderFunction 𝕜 K) : subst τ (subst σ ω) = subst (fun i => cylSubstitution τ (σ i)) ω :=
  hom_ext (f := (subst τ).comp (subst σ)) (fun F => by simp only [AlgHom.comp_apply, subst_fn]; rfl) (by simp [subst_dFn]) ω

theorem d_subst : d (subst σ ω) = subst σ (d ω) := by
  have z (e) : d (differentialSubstitution σ e) = 0 := by
    induction e using ExteriorAlgebra.induction with
    | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, Form.d_one]
    | ι m => rw [differentialSubstitution, ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply, ← d_fn, Form.d_d]
    | add _ _ a b => simp [a, b]
    | mul _ _ a b => simp [Form.d_mul, a, b]
  induction ω using form_ind' with
  | add _ _ a b => simp only [map_add, a, b]
  | gen F e => rw [d_gen]; simp [Form.d_mul, subst_ofExt, z, subst_dFn, d_fn]

theorem fn_deg : fn F ∈ deg 0 := Submodule.subset_span ⟨F, [], by simp⟩
theorem fn_mul_dX_mem_deg_one (i) : fn F * dX i ∈ deg 1 := Submodule.subset_span ⟨F, [i], by simp⟩

theorem subst_deg {k} (h : ω ∈ deg k) : subst σ ω ∈ deg k := by
  refine (Submodule.span_le (p := (deg k).comap (subst σ).toLinearMap)).2 ?_ h
  clear h
  rintro _ ⟨F, l, rfl, rfl⟩
  induction l using List.reverseRecOn with
  | nil => simpa using fn_deg _
  | append_singleton l i ih =>
    obtain ⟨t, e⟩ := (dFn_ev (σ i)).exists
    simpa [mul_assoc] using Form.deg_mul (show subst σ (fn F * (l.map dX).prod) ∈ _ from ih)
      (show dFn (σ i) ∈ deg 1 from e ▸ sum_mem fun _ _ => fn_mul_dX_mem_deg_one _ _)

theorem rename_eq (f : I → J) (ω : Form 𝕜 I) : Form.rename f ω = subst (fun i => .X (f i)) ω :=
  hom_ext (fun F => by rw [subst_fn, Form.rename_fn]; rfl) (by simp [Form.rename_dX, Form.dFn_X]) ω

theorem subst_X (ω : Form 𝕜 I) : subst .X ω = ω := hom_ext (g := .id _ _) (fun F => subst_fn ..) (by simp [Form.dFn_X]) ω

end ArtinSoluble.L.BerkovichSpaces.AnalyticGerms₂
