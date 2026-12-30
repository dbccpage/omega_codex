import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DifferentialForms
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped TensorProduct
namespace ArtinSoluble.L.BerkovichSpaces
variable {𝕜 I J K : Type} [NontriviallyNormedField 𝕜]

namespace CylinderFunction
variable [CompleteSpace 𝕜] {s : Finset I} {F : CylinderFunction 𝕜 I}
open Classical

theorem partialDeriv_mul₃ (i : I) (F G : CylinderFunction 𝕜 I) : pd i (F * G) = pd i F * G + F * pd i G := ext fun u => by
  have := (hasDerivAt_partialDeriv i F u).mul (hasDerivAt_partialDeriv i G u)
  simpa using (hasDerivAt_partialDeriv i (F * G) u).unique this

theorem deriv_update (u : I → 𝕜) (i j : I) (t : 𝕜) : HasDerivAt (Function.update u i · j) (if j = i then 1 else 0) t := by
  by_cases h : j = i <;> simp [h, hasDerivAt_id', hasDerivAt_const]

theorem partialDeriv_X (i j : I) : pd i (X j : CylinderFunction 𝕜 I) = if j = i then 1 else 0 := ext fun u =>
  ((hasDerivAt_partialDeriv i (X j) u).unique (deriv_update u i j _)).trans (by split_ifs <;> rfl)

theorem partialDeriv_eq_fderiv {G : (s → 𝕜) → 𝕜} (h : ∀ v, AnalyticAt 𝕜 G v) (e : ∀ u, F u = G fun i => u i) (i u) :
    pd i F u = fderiv 𝕜 G (fun j => u j) fun j => if j.1 = i then 1 else 0 := by
  refine (hasDerivAt_partialDeriv i F u).unique ?_
  simpa [e, Function.comp_def] using (h _).differentiableAt.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_pi.2 fun j : s => deriv_update u i j (u i))

theorem hasDerivAt_comp (h : IsCylinderAnalytic s F) {γ : 𝕜 → I → 𝕜} {v : I → 𝕜} {t} (hγ : ∀ i, HasDerivAt (γ · i) (v i) t) :
    HasDerivAt (fun t => F (γ t)) (∑ i ∈ s, v i * pd i F (γ t)) t := by
  obtain ⟨G, h, e⟩ := h
  simp only [e, partialDeriv_eq_fderiv h e]
  refine ((h _).differentiableAt.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_pi.2 fun j : s => hγ j)).congr_deriv ?_
  rw [← s.sum_coe_sort, ← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
  simp [eq_comm]

theorem partialDeriv_comm₃ (i j : I) (F : CylinderFunction 𝕜 I) : pd i (pd j F) = pd j (pd i F) := by
  obtain ⟨s, G, h, e⟩ := F.isCyl
  have an (w v) : AnalyticAt 𝕜 (fderiv 𝕜 G · w) v := ((ContinuousLinearMap.apply 𝕜 𝕜 w).analyticAt _).comp (h v).fderiv
  ext u
  rw [partialDeriv_eq_fderiv (an _) (partialDeriv_eq_fderiv h e j), partialDeriv_eq_fderiv (an _) (partialDeriv_eq_fderiv h e i)]
  simpa [fderiv_clm_apply (h _).fderiv.differentiableAt] using (h _).contDiffAt.isSymmSndFDerivAt_of_omega _ _

theorem partialDeriv_rename (h : IsCylinderAnalytic s F) (f : I → J) (j : J) : pd j (rename f F) = ∑ i ∈ s with f i = j, rename f (pd i F) := ext fun u => by
  rw [(hasDerivAt_partialDeriv j (rename f F) u).unique (hasDerivAt_comp h fun i => deriv_update u j (f i) _), ← ev_apply, map_sum]
  simp [Finset.sum_filter, Function.comp_def]

end CylinderFunction

namespace Form
variable (F G : CylinderFunction 𝕜 I) (e : Ext 𝕜 I) (i j : I) (ω η : Form 𝕜 I) (f : I → J)

theorem tensor_fn : tensor (fn F) = F ⊗ₜ 1 := rfl
theorem tensor_ofExt : tensor (ofExt e) = 1 ⊗ₜ e := rfl
theorem tensor_symm : tensor.symm (F ⊗ₜ e) = fn F * ofExt e := tensor.injective (by simp [tensor_fn, tensor_ofExt])

@[elab_as_elim] theorem ind_ext {P : Form 𝕜 I → Prop} (ω) (mk : ∀ F e, P (fn F * ofExt e)) (add : ∀ a b, P a → P b → P (a + b)) : P ω := by
  obtain ⟨t, rfl⟩ := tensor.symm.surjective ω
  induction t with
  | zero => simpa using mk 0 0
  | tmul F e => rw [tensor_symm]; apply mk
  | add a b h k => rw [map_add]; exact add _ _ h k

theorem fn_comm : Commute (fn F) ω := ind_ext ω (fun G e => tensor.injective (by simp [tensor_fn, tensor_ofExt, mul_comm])) fun _ _ => .add_right

theorem mk_mul_mk (e' : Ext 𝕜 I) : fn F * ofExt e * (fn G * ofExt e') = fn (F * G) * ofExt (e * e') := by
  rw [map_mul, map_mul, (fn_comm G _).mul_mul_mul_comm]

@[elab_as_elim] theorem ind {P : Form 𝕜 I → Prop} (ω) (fn : ∀ F, P (fn F)) (dX : ∀ i a, P a → P (dX i * a))
    (add : ∀ a b, P a → P b → P (a + b)) : P ω := by
  refine ind_ext ω (fun F e => ?_) add
  induction e using CliffordAlgebra.left_induction generalizing F with
  | algebraMap c => simpa using fn (F * algebraMap _ _ c)
  | add a b h k => simpa [mul_add] using add _ _ (h F) (k F)
  | ι_mul a v h =>
    induction v using Finsupp.induction_linear with
    | zero => simpa using fn 0
    | add a b h k => simpa [mul_add, add_mul] using add _ _ h k
    | single i c =>
      rw [← Finsupp.smul_single_one, map_smul, map_mul, (fn_comm F _).left_comm]
      simpa [Form.dX] using dX i _ (h (c • F))

@[simp] theorem sign_fn : sign (fn F) = fn F := by simp [sign, tensor_fn, tensor_symm]
theorem sign_ofExt : sign (ofExt e) = ofExt (CliffordAlgebra.involute e) := by simp [sign, tensor_ofExt, tensor_symm]
@[simp] theorem sign_dX : sign (dX i : Form 𝕜 I) = -dX i := by simp [dX, sign_ofExt]
@[simp] theorem rename_fn : rename f (fn F) = fn (CylinderFunction.rename f F) := by simp [rename, tensor_fn, tensor_symm]
theorem rename_ofExt : rename f (ofExt e) = ofExt (ExteriorAlgebra.map (Finsupp.lmapDomain 𝕜 𝕜 f) e) := by simp [rename, tensor_ofExt, tensor_symm]
@[simp] theorem rename_dX : rename f (dX i : Form 𝕜 I) = dX (f i) := by simp [dX, rename_ofExt]
@[simp] theorem body_fn : body (fn F) = F := by simp [body, tensor_fn]
theorem body_ofExt : body (ofExt e) = algebraMap 𝕜 _ (ExteriorAlgebra.algebraMapInv e) := by simp [body, tensor_ofExt]
@[simp] theorem body_dX_eq_zero : body (dX i : Form 𝕜 I) = 0 := by simp [dX, body_ofExt, ExteriorAlgebra.algebraMapInv]
@[simp] theorem coeff_mk (l) : coeff l (fn F * ofExt e) = l e • F := by simp [coeff, tensor_fn, tensor_ofExt]
@[simp] theorem coeff_fn (l) : coeff l (fn F) = l 1 • F := by simp [coeff, tensor_fn]
theorem body_eq_coeff : body ω = coeff ExteriorAlgebra.algebraMapInv.toLinearMap ω := by
  induction ω using ind_ext <;> simp [*, body_ofExt, Algebra.smul_def, mul_comm]
@[simp] theorem sign_sign : sign (sign ω) = ω := by induction ω using ind <;> simp [*]
@[simp] theorem body_sign : body (sign ω) = body ω := by induction ω using ind <;> simp [*]
@[simp] theorem body_rename : body (rename f ω) = CylinderFunction.rename f (body ω) := by induction ω using ind <;> simp [*]
@[simp] theorem rename_id : rename id ω = ω := by induction ω using ind <;> simp [*]; rfl
theorem rename_rename (g : J → K) : rename g (rename f ω) = rename (g ∘ f) ω := by induction ω using ind <;> simp [*]; rfl
@[simp] theorem dX_mul_self : (dX i * dX i : Form 𝕜 I) = 0 := by simp [dX, ← map_mul]
theorem dX_mul_anticomm : (dX i * dX j : Form 𝕜 I) = -(dX j * dX i) := by
  rw [eq_neg_iff_add_eq_zero, dX, dX, ← map_mul ofExt, ← map_mul ofExt, ← map_add, ExteriorAlgebra.ι_add_mul_swap, map_zero]
theorem mul_dX_eq_dX_mul_sign : ω * dX i = dX i * sign ω := by
  induction ω using ind with
  | fn F => rw [sign_fn, fn_comm]
  | dX j a h => rw [mul_assoc, h, ← mul_assoc, dX_mul_anticomm]; simp [mul_assoc]
  | add => simp [*, mul_add, add_mul]

section
variable {ω η} {k l : ℤ}

theorem fn_deg : fn F ∈ deg 0 := Submodule.subset_span ⟨F, [], by simp⟩
theorem dX_mem_deg_one : (dX i : Form 𝕜 I) ∈ deg 1 := Submodule.subset_span ⟨1, [i], by simp⟩
theorem deg_mul (h : ω ∈ deg k) (h' : η ∈ deg l) : ω * η ∈ deg (k + l) := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨_, ⟨F, a, rfl, rfl⟩, _, ⟨G, b, rfl, rfl⟩, rfl⟩
  exact ⟨F * G, a ++ b, by simp [(fn_comm G _).mul_mul_mul_comm]⟩

@[elab_as_elim] theorem deg_ind {P : ∀ k, ∀ ω ∈ deg (𝕜 := 𝕜) (I := I) k, Prop} (fn : ∀ F, P 0 _ (fn_deg F))
    (dX : ∀ i k a h, P k a h → P _ _ (deg_mul (dX_mem_deg_one i) h)) (zero : ∀ k, P k 0 (zero_mem _))
    (add : ∀ k a b h h', P k a h → P k b h' → P k _ (add_mem h h')) (smul : ∀ k (c : 𝕜) a h, P k a h → P k _ (Submodule.smul_mem _ c h))
    {k ω} (h) : P k ω h := by
  refine Submodule.span_induction ?_ (zero k) (add k) (smul k) h
  clear h
  rintro _ ⟨F, l, rfl, rfl⟩
  induction l with
  | nil => simpa using fn F
  | cons i l ih => simpa [add_comm, (fn_comm F _).left_comm] using dX i _ _ _ ih

theorem deg_neg (h : k < 0) : deg (𝕜 := 𝕜) (I := I) k = ⊥ := Submodule.span_eq_bot.2 fun _ ⟨_, _, _, _⟩ => by omega
theorem sign_of_deg (h : ω ∈ deg k) : sign ω = (-1 : 𝕜) ^ k • ω := by
  induction h using deg_ind <;> simp [*, zpow_add₀, smul_smul, mul_comm]
theorem deg_sign (h : ω ∈ deg k) : sign ω ∈ deg k := sign_of_deg h ▸ Submodule.smul_mem _ _ h
theorem deg_rename (h : ω ∈ deg k) : rename f ω ∈ deg k := by
  induction h using deg_ind <;> simp [*, fn_deg, deg_mul, dX_mem_deg_one, add_mem, Submodule.smul_mem]
theorem body_of_deg (h : ω ∈ deg k) (ne : k ≠ 0) : body ω = 0 := by induction h using deg_ind <;> simp_all
theorem fn_body (h : ω ∈ deg 0) : fn (body ω) = ω := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨F, l, h, rfl⟩ := h; simp_all
  | _ => simp [*]
theorem deg_comm (h : ω ∈ deg k) (h' : η ∈ deg l) : η * ω = (-1 : 𝕜) ^ (k * l) • (ω * η) := by
  induction h using deg_ind with
  | fn F => simp [(fn_comm F _).eq]
  | dX i k a _ ih => rw [← mul_assoc, mul_dX_eq_dX_mul_sign, sign_of_deg h']; simp [mul_assoc, ih, add_mul, zpow_add₀, smul_smul]
  | _ => simp [*, mul_add, add_mul, smul_smul, mul_comm]
end

def coeffIn (N : Submodule 𝕜 (CylinderFunction 𝕜 I)) : Submodule 𝕜 (Form 𝕜 I) where
  carrier := {ω | ∀ l, coeff l ω ∈ N}
  zero_mem' := by simp
  add_mem' a b l := by simpa using add_mem (a l) (b l)
  smul_mem' c _ a l := by simpa using N.smul_mem c (a l)

theorem exists_repr : ∃ (B : Type) (s : Finset B) (l : B → _) (e : B → _), ω = ∑ b ∈ s, fn (coeff (l b) ω) * ofExt (e b) := by
  classical
  have b := Module.Free.chooseBasis 𝕜 (Ext 𝕜 I)
  obtain ⟨t, rfl⟩ := tensor.symm.surjective ω
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b t
  refine ⟨_, c.support, b.coord, b, ?_⟩
  simp only [Finsupp.sum, map_sum tensor.symm, tensor_symm]
  exact Finset.sum_congr rfl fun i hi => congrArg (fn · * _) (by simp [Finsupp.single_apply, hi])

section
variable {F ω η} {N N' N'' : Submodule 𝕜 (CylinderFunction 𝕜 I)}
theorem mk_over (h : F ∈ N) : fn F * ofExt e ∈ coeffIn N := fun l => by rw [coeff_mk]; exact N.smul_mem _ h
theorem body_over (h : ω ∈ coeffIn N) : body ω ∈ N := body_eq_coeff ω ▸ h _
theorem fn_over : fn F ∈ coeffIn N ↔ F ∈ N := ⟨fun h => by simpa using body_over h, fun h => by simpa using mk_over 1 h⟩

theorem over_le {P : Submodule 𝕜 (Form 𝕜 I)} (h : ∀ F ∈ N, ∀ e, fn F * ofExt e ∈ P) : coeffIn N ≤ P := fun ω k => by
  obtain ⟨_, _, _, _, e⟩ := exists_repr ω
  rw [e]; exact sum_mem fun _ _ => h _ (k _) _

theorem over_mul (H : ∀ F ∈ N, ∀ G ∈ N', F * G ∈ N'') (h : ω ∈ coeffIn N) (h' : η ∈ coeffIn N') : ω * η ∈ coeffIn N'' := by
  obtain ⟨_, _, _, _, e⟩ := exists_repr ω
  obtain ⟨_, _, _, _, e'⟩ := exists_repr η
  rw [e, e', Finset.sum_mul_sum]
  exact sum_mem fun _ _ => sum_mem fun _ _ => by rw [mk_mul_mk]; exact mk_over _ (H _ (h _) _ (h' _))

theorem over_sign (h : ω ∈ coeffIn N) : sign ω ∈ coeffIn N :=
  over_le (P := (coeffIn N).comap sign.toLinearMap) (by simp +contextual [sign_ofExt, mk_over]) h

theorem over_rename {N' : Submodule 𝕜 (CylinderFunction 𝕜 J)} (H : ∀ F ∈ N, CylinderFunction.rename f F ∈ N') (h : ω ∈ coeffIn N) : rename f ω ∈ coeffIn N' :=
  over_le (P := (coeffIn N').comap (rename f).toLinearMap) (by simp +contextual [rename_ofExt, mk_over, H]) h

theorem eventually_over {X : Type} {l : Filter X} {N : X → Submodule 𝕜 (CylinderFunction 𝕜 I)} (h : ∀ c, ∀ᶠ x in l, coeff c ω ∈ N x) :
    ∀ᶠ x in l, ω ∈ coeffIn (N x) := by
  obtain ⟨_, s, c, _, e⟩ := exists_repr ω
  filter_upwards [s.eventually_all.2 fun i _ => h (c i)] with x h
  rw [e]; exact sum_mem fun i hi => mk_over _ (h i hi)
end

variable [CompleteSpace 𝕜]

variable {F} in
theorem dFn_eq {s} (h : IsCylinderAnalytic s F) : dFn F = ∑ i ∈ s, fn (CylinderFunction.pd i F) * dX i :=
  finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun i hi => by simp [CylinderFunction.partialDeriv_eq_zero_of_not_mem h hi])
@[simp] theorem dFn_X : dFn (CylinderFunction.X i : CylinderFunction 𝕜 I) = dX i :=
  (finsum_eq_single _ i fun j h => by simp [CylinderFunction.partialDeriv_X, h.symm]).trans (by simp [CylinderFunction.partialDeriv_X])
theorem dFn_deg : dFn F ∈ deg 1 := by
  obtain ⟨s, h⟩ := F.isCyl
  rw [dFn_eq h, ← zero_add (1 : ℤ)]; exact sum_mem fun _ _ => deg_mul (fn_deg _) (dX_mem_deg_one _)
@[simp] theorem sign_dFn : sign (dFn F) = -dFn F := by simp [sign_of_deg (dFn_deg F)]
@[simp] theorem body_dFn : body (dFn F) = 0 := body_of_deg (dFn_deg F) one_ne_zero
theorem dFn_mul : dFn (F * G) = dFn F * fn G + fn F * dFn G := by
  have h (F : CylinderFunction 𝕜 I) : ∀ᶠ s in .atTop, IsCylinderAnalytic s F := (Filter.eventually_ge_atTop _).mono fun _ h => F.isCyl.choose_spec.rename id h
  obtain ⟨s, a, b, c⟩ := ((h F).and ((h G).and (h (F * G)))).exists
  rw [← fn_comm, dFn_eq c]; simp only [CylinderFunction.partialDeriv_mul₃]
  simp [dFn_eq a, dFn_eq b, CylinderFunction.partialDeriv_mul₃, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_comm _ G]

theorem d_mk : d (fn F * ofExt e) = dFn F * ofExt e := by simp [d, tensor_fn, tensor_ofExt]
@[simp] theorem d_fn : d (fn F) = dFn F := by simpa using d_mk F 1
@[simp] theorem dFn_one : dFn (1 : CylinderFunction 𝕜 I) = 0 := by simpa using dFn_mul (1 : CylinderFunction 𝕜 I) 1
@[simp] theorem d_ofExt : d (ofExt e) = 0 := by simpa using d_mk 1 e
@[simp] theorem d_one : d (1 : Form 𝕜 I) = 0 := by rw [← map_one ofExt, d_ofExt]
@[simp] theorem d_algebraMap (c : 𝕜) : d (algebraMap 𝕜 (Form 𝕜 I) c) = 0 := by rw [← ofExt.commutes, d_ofExt]
@[simp] theorem d_dX_eq_zero : d (dX i : Form 𝕜 I) = 0 := d_ofExt _

theorem dFn_comm : dFn F * ω = sign ω * dFn F := by
  obtain ⟨s, h⟩ := F.isCyl
  rw [dFn_eq h, s.sum_mul, s.mul_sum]
  exact s.sum_congr rfl fun i _ => by rw [← (fn_comm _ _).left_comm, mul_dX_eq_dX_mul_sign i (sign ω), sign_sign, mul_assoc]

theorem d_mul : d (ω * η) = d ω * η + sign ω * d η := by
  induction ω using ind_ext with
  | add a b h k => simp only [add_mul, map_add, h, k]; abel
  | mk F e => induction η using ind_ext with
    | add a b h k => simp only [mul_add, map_add, h, k]; abel
    | mk G e' =>
      rw [mk_mul_mk, d_mk, d_mk, d_mk, dFn_mul, add_mul, map_mul, (fn_comm G _).mul_mul_mul_comm, mul_assoc (fn F), ← mul_assoc (dFn G), dFn_comm G]
      simp [mul_assoc]

theorem d_sign : d (sign ω) = -sign (d ω) := by induction ω using ind <;> simp [*, d_mul, add_comm]
@[simp] theorem body_d : body (d ω) = 0 := by induction ω using ind <;> simp [*, d_mul]

@[simp] theorem d_d : d (d ω) = 0 := by
  induction ω using ind with
  | fn F =>
    obtain ⟨s, h⟩ := F.isCyl
    have e (j) : dFn (CylinderFunction.pd j F) = ∑ i ∈ s, fn (CylinderFunction.pd i (CylinderFunction.pd j F)) * dX i :=
      finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun i hi => by simp [CylinderFunction.partialDeriv_comm₃ i j, CylinderFunction.partialDeriv_eq_zero_of_not_mem h hi])
    simp only [d_fn, dFn_eq h, map_sum, d_mul, d_dX_eq_zero, mul_zero, add_zero, e, s.sum_mul, mul_assoc]
    rw [← Finset.sum_product']
    exact Finset.sum_involution (fun a _ => a.swap) (fun a _ => by rw [dX_mul_anticomm, CylinderFunction.partialDeriv_comm₃]; simp)
      (fun a _ => mt fun e => by simp [show a.2 = a.1 from congrArg Prod.fst e]) (by simp +contextual) (by simp)
  | _ => simp [*, d_mul]

theorem d_rename : d (rename f ω) = rename f (d ω) := by
  classical
  induction ω using ind with
  | fn F =>
    obtain ⟨s, h⟩ := F.isCyl
    rw [rename_fn, d_fn, d_fn, dFn_eq h, dFn_eq (F := CylinderFunction.rename f F) (h.rename f fun _ => Finset.mem_image_of_mem f), map_sum]
    refine Finset.sum_image' _ fun i _ => ?_
    rw [CylinderFunction.partialDeriv_rename h, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (by simp +contextual)
  | _ => simp [*, d_mul]

variable {ω}
theorem deg_d {k} (h : ω ∈ deg k) : d ω ∈ deg (k + 1) := by
  induction h using deg_ind <;> simp [*, dFn_deg, d_mul, add_assoc, deg_mul, dX_mem_deg_one, add_mem, Submodule.smul_mem]

theorem over_d {N : Submodule 𝕜 (CylinderFunction 𝕜 I)} (H : ∀ F ∈ N, ∀ i, CylinderFunction.pd i F ∈ N) (h : ω ∈ coeffIn N) : d ω ∈ coeffIn N := by
  obtain ⟨_, _, l, _, e⟩ := exists_repr ω
  rw [e, map_sum]
  refine sum_mem fun b _ => ?_
  obtain ⟨s, hs⟩ := (coeff (l b) ω).isCyl
  rw [d_mk, dFn_eq hs, Finset.sum_mul]
  exact sum_mem fun i _ => by rw [mul_assoc, dX, ← map_mul]; exact mk_over _ (H _ (h _) i)

end Form
end ArtinSoluble.L.BerkovichSpaces
