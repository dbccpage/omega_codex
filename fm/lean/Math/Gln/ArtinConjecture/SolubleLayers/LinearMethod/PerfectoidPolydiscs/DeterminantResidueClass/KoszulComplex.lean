import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.LaurentSum
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FormCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "𝔸" => MvPolynomial ι ℂ_[p]

def pc : 𝔸 →ₐ[ℂ_[p]] CylinderFunction ℂ_[p] 𝔸 := MvPolynomial.aeval fun i => CylinderFunction.X (.X i)

theorem polyEval_apply₂ (P : 𝔸) (u) : pc P u = P.eval (u ∘ .X) := by induction P using MvPolynomial.induction_on <;> simp_all [pc]

theorem partialDeriv_pc_eq_pc_pderiv (P : 𝔸) (i u) : CylinderFunction.pd (.X i) (pc P) u = pc (MvPolynomial.pderiv i P) u := by
  refine (CylinderFunction.hasDerivAt_partialDeriv _ _ u).unique ?_
  simp only [polyEval_apply₂]
  induction P using MvPolynomial.induction_on with
  | C t => simpa using hasDerivAt_const _ t
  | add _ _ a b => simpa only [map_add] using a.fun_add b
  | mul_X P j a =>
    by_cases e : j = i
    · exact ((a.fun_mul (hasDerivAt_id _)).congr_of_eventuallyEq (.of_forall (by simp [e]))).congr_deriv (by simp [e]; ring)
    · exact ((a.mul_const (u (.X j))).congr_of_eventuallyEq (.of_forall (by simp [e]))).congr_deriv (by simp [e]; ring)

theorem tendsto_norm_polyEval (y : Pt p 𝔸) (P : 𝔸) : Tendsto (‖pc P ·‖) y.near (𝓝 (y P)) := by
  simpa [polyEval_apply₂, MvPolynomial.eval_rename, MvPolynomial.aeval_rename] using y.tendsto_eval (MvPolynomial.rename .X P)

theorem isAnalytic_pc (y : Pt p 𝔸) (P : 𝔸) : y.IsAnalyticNear (pc P) := by
  induction P using MvPolynomial.induction_on with
  | C t => rw [MvPolynomial.algHom_C]; exact y.isAnalytic_const t
  | add _ _ a b => rw [map_add]; exact a.add b
  | mul_X P j a => rw [map_mul, show pc (.X j : 𝔸) = _ from MvPolynomial.aeval_X ..]; exact a.mul (y.isAnalytic_coord _)

variable (Δ : MvPolynomial ι ℂ_[p])

def evalAtDelta : TorusLaurentSeries p (Option ι) →ₗ[ℂ_[p]] CylinderFunction ℂ_[p] 𝔸 := sumAt fun j => pc (j.elim Δ .X)

def OnFace (y : Pt p 𝔸) (c : TorusLaurentSeries p (Option ι)) : Prop := ∀ i, y (.X i) ≤ 1 ∧ (y (.X i) < 1 → c ∈ sup p (some i) (.Ici 0))

section
variable {Δ} {y : Pt p (MvPolynomial ι ℂ_[p])} {c : TorusLaurentSeries p (Option ι)}

theorem mem_sup_fit_and_succ {j} {r : ℝ} (h : r ≤ 1 ∧ (r < 1 → c ∈ sup p j (.Ici 0))) : c ∈ sup p j {n | n ∈ retainedExponents r ∧ n + 1 ∈ retainedExponents r} := fun a k => by
  have := h.1
  have : r < 1 ∧ ¬ 0 ≤ a j := by clear h; simp only [Set.mem_setOf_eq, mem_retainedExponents] at k; grind
  exact h.2 this.1 a this.2

theorem OnFace.isAnalytic_evalSeries_of_onFace (h : OnFace y c) (k : c ∈ sup p none (retainedExponents (y Δ))) : y.IsAnalyticNear (evalAtDelta Δ c) :=
  Pt.isAnalytic_iff_mem_germs.2 <| sumAt_mem _ (fun _ => Pt.isAnalytic_iff_mem_germs.1 (isAnalytic_pc y _)) (fun _ => tendsto_norm_polyEval y _)
    (Option.forall.2 ⟨k, fun i => sup_mono (mem_sup_fit_and_succ (h i)) fun _ => And.left⟩)

variable (Δ) in
theorem eventually_evalSeries_shift (j : Option ι) {k : ℤ} (hk : y (j.elim Δ .X) ≠ 0 ∨ 0 ≤ k)
    (h : c ∈ sup p j {n | n ∈ retainedExponents (y (j.elim Δ .X)) ∧ n + k ∈ retainedExponents (y (j.elim Δ .X))}) :
    ∀ᶠ u in y.near, evalAtDelta Δ (shift (Pi.single j k) c) u = pc (j.elim Δ .X) u ^ k * evalAtDelta Δ c u := by
  have t := tendsto_norm_polyEval y (j.elim Δ .X)
  filter_upwards [t.eventually (eventually_retainedExponents_subset _), eventually_or_distrib_right.2 (hk.imp_left t.eventually_ne)] with u a b
  exact total_shift (b.imp_left norm_ne_zero_iff.1) (sup_mono h fun _ h => ⟨a h.1, a h.2⟩)

variable (Δ) in
theorem OnFace.eventually_evalSeries_act (h : OnFace y c) (P : 𝔸) : ∀ᶠ u in y.near, evalAtDelta Δ (act P c) u = pc P u * evalAtDelta Δ c u := by
  induction P using poly_ind with
  | C t => simp
  | add _ _ a b => filter_upwards [a, b] with u a b; simp [a, b, add_mul]
  | X P i a =>
    filter_upwards [a, eventually_evalSeries_shift Δ (y := y) (some i) (.inr zero_le_one) (mem_sup_fit_and_succ ⟨(h i).1, fun l => sup_act P ((h i).2 l)⟩)] with u a b
    simp [a, b, mul_assoc]

theorem OnFace.eventually_evalSeries_nabla (h : OnFace y c) (hy : y Δ ≤ 1) (k : c ∈ sup p none (.Ici 0)) :
    ∀ᶠ u in y.near, evalAtDelta Δ (nab Δ none c) u = 0 ∧ ∀ i, CylinderFunction.pd (.X i) (evalAtDelta Δ c) u = evalAtDelta Δ (nab Δ (some i) c) u := by
  have h' : OnFace y (der none c) := fun i => ⟨(h i).1, fun l => sup_der ((h i).2 l) _⟩
  have le : ∀ j : Option ι, y (j.elim Δ .X) ≤ 1 := Option.forall.2 ⟨hy, fun i => (h i).1⟩
  filter_upwards [h.eventually_evalSeries_act Δ Δ, eventually_evalSeries_shift Δ (y := y) none (.inr zero_le_one) (mem_sup_fit_and_succ ⟨hy, fun _ => k⟩),
    eventually_all.2 fun i => h'.eventually_evalSeries_act Δ (MvPolynomial.pderiv i Δ),
    eventually_all.2 fun j => (tendsto_norm_polyEval y _).eventually_lt_const ((le j).trans_lt one_lt_two)] with u a b d l
  refine ⟨by simp [nab, a, b], fun i => (partialDeriv_sumAt _ c _ l).trans ?_⟩
  rw [← evalAtDelta, Fintype.sum_option, Fintype.sum_eq_single i fun j e => by simp [partialDeriv_pc_eq_pc_pderiv, e]]
  simp [partialDeriv_pc_eq_pc_pderiv, nab, d, add_comm]
end

theorem differential_evalSeries (c) : Form.dFn (evalAtDelta Δ c) = ∑ i, Form.fn (CylinderFunction.pd (.X i) (evalAtDelta Δ c)) * Form.dX (.X i) := by
  refine (finsum_eq_sum_of_support_subset _ (s := Finset.univ.map ⟨MvPolynomial.X, MvPolynomial.X_injective⟩)
    (support_subset_iff'.2 fun a h => ?_)).trans (Finset.sum_map ..)
  replace h : ∀ i, .X i ≠ a := by simpa using h
  rw [show CylinderFunction.pd a (evalAtDelta Δ c) = 0 from CylinderFunction.ext fun u => (CylinderFunction.hasDerivAt_partialDeriv _ _ u).unique ?_, map_zero, zero_mul]
  simpa [evalAtDelta, sumAt_apply, polyEval_apply₂, comp_def, h] using hasDerivAt_const _ _

section
variable {𝕜 J S V : Type} [Field 𝕜] [CharZero 𝕜] [Fintype J] [AddCommGroup S] [Module 𝕜 S] [AddCommGroup V] [Module 𝕜 V]
theorem koszul_sq (A : J → S →ₗ[𝕜] S) (E : J → V →ₗ[𝕜] V) (hA : ∀ c i j, A i (A j c) = A j (A i c)) (hE : ∀ v i j, E i (E j v) + E j (E i v) = 0)
    (x) : (∑ j, TensorProduct.map (A j) (E j)) ((∑ j, TensorProduct.map (A j) (E j)) x) = 0 := by
  induction x with
  | zero => simp
  | add _ _ a b => rw [map_add, map_add, a, b, add_zero]
  | tmul c v =>
    simp only [LinearMap.sum_apply, map_sum, TensorProduct.map_tmul]
    refine (smul_eq_zero_iff_right (two_ne_zero (α := 𝕜))).1 ?_
    rw [two_smul]; nth_rw 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hA, ← TensorProduct.tmul_add, hE, TensorProduct.tmul_zero]
end

theorem exists_consts : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ_[p] V) (E : Option ι → V →ₗ[ℂ_[p]] V) (θ : V →ₗ[ℂ_[p]] Ext ℂ_[p] 𝔸)
    (β : V →ₗ[ℂ_[p]] ℂ_[p]) (G : ℕ → Set V), (∀ v i j, E i (E j v) + E j (E i v) = 0) ∧
    (∀ i v, θ (E (some i) v) = ExteriorAlgebra.ι ℂ_[p] (Finsupp.single (.X i) 1) * θ v) ∧ (∀ j v, β (E j v) = 0) ∧
    (∀ v, ExteriorAlgebra.algebraMapInv (θ (E none v)) = β v) ∧ (∃ v ∈ G 0, θ v = 0 ∧ β v = 1) ∧
    ∀ n, ∀ v ∈ G n, (∀ j, E j v ∈ G (n + 1)) ∧ ∀ F, Form.fn F * Form.ofExt (θ v) ∈ Form.deg (n - 1) := by
  let ξ (i : ι) : Ext ℂ_[p] 𝔸 := ExteriorAlgebra.ι ℂ_[p] (Finsupp.single (.X i) 1)
  let H (k : ℤ) (a : Ext ℂ_[p] 𝔸) := a = 0 ∨ ∃ (t : ℂ_[p]) (l : List 𝔸), l.length = k ∧ Form.ofExt a = t • (l.map Form.dX).prod
  have up {k a} (h : H k a) (i) (s : ℂ_[p]) : H (k + 1) (s • (ξ i * a)) := h.imp (by rintro rfl; simp) fun ⟨t, l, h, e⟩ =>
    ⟨s * t, .X i :: l, by simpa, by rw [map_smul, map_mul, e, mul_smul_comm, smul_smul]; rfl⟩
  have anti (i j a) : ξ i * (ξ j * a) + ξ j * (ξ i * a) = 0 := by rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]
  refine ⟨Ext ℂ_[p] 𝔸 × Ext ℂ_[p] 𝔸, inferInstance, inferInstance,
    fun j => j.elim (.inr _ _ _ ∘ₗ .fst _ _ _) fun i => (-LinearMap.mulLeft ℂ_[p] (ξ i)).prodMap (.mulLeft ℂ_[p] (ξ i)), .snd _ _ _,
    ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ .fst _ _ _, fun n => {v | H n v.1 ∧ H (n - 1) v.2}, ?_, fun _ _ => rfl, ?_, fun _ => rfl,
    ⟨(1, 0), ⟨.inr ⟨1, [], by simp⟩, .inl rfl⟩, by simp⟩, fun n v h => ⟨?_, fun F => ?_⟩⟩
  · rintro v (_ | i) (_ | j) <;> simp [anti]
  · rintro (_ | i) v <;> simp [ξ, ExteriorAlgebra.algebraMapInv]
  · rintro (_ | i)
    exacts [⟨.inl rfl, by simpa using h.1⟩, ⟨by simpa using up h.1 i (-1), by simpa using up h.2 i 1⟩]
  · obtain e | ⟨t, l, h, e⟩ := h.2
    · simp [e]
    rw [LinearMap.snd_apply, e, mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, l, h, rfl⟩)

theorem fn_ofExt {I : Type} (F : CylinderFunction ℂ_[p] I) (a : Ext ℂ_[p] I) : (∀ l, Form.coeff l (Form.fn F * Form.ofExt a) = l a • F) ∧
    Form.body (Form.fn F * Form.ofExt a) = ExteriorAlgebra.algebraMapInv a • F ∧ Form.d (Form.fn F * Form.ofExt a) = Form.dFn F * Form.ofExt a := by
  exact ⟨fun _ => Form.coeff_mk .., by rw [Form.body_eq_coeff, Form.coeff_mk]; rfl, Form.d_mk ..⟩

structure Koszul (R : TorusLaurentSeries p (Option ι)) (M : Type) [AddCommGroup M] [Module ℂ_[p] M] where
  d : M →ₗ[ℂ_[p]] M
  π : ι → M →ₗ[ℂ_[p]] M
  e : M →ₗ[ℂ_[p]] Form ℂ_[p] 𝔸
  (lo hi : M →ₗ[ℂ_[p]] TorusLaurentSeries p (Option ι))
  P : List ι → Set M
  x : M
  dd : ∀ x, d (d x) = 0
  πd : ∀ i x, π i (d (π i x)) = d (π i x)
  ππ : ∀ j i x, π j (π i x) = π i (π j x)
  lo_d : ∀ x, lo (d x) = 0 ∧ hi (d x) = nab Δ none (lo x)
  lo_π : ∀ i x, lo (π i x) = pr (some i) (lo x) ∧ hi (π i x) = pr (some i) (hi x)
  body : ∀ x, Form.body (e x) = evalAtDelta Δ (hi x)
  mem : x ∈ P []
  lo_x : lo x = R ∧ hi x = 0
  kill : ∀ L : M →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p 𝔸, (∀ i x, π i x = x → L x = 0) → L (d x) = 0
  step : ∀ T i, ∀ x ∈ P T, x - π i x ∈ P T ∧ π i (d x) ∈ P (i :: T)
  deg : ∀ T, ∀ x ∈ P T, e x ∈ Form.deg (T.length - 1)
  hi_mem : ∀ T, ∀ x ∈ P T, ∀ i ∈ T, hi x ∈ sup p (some i) (.Ici 0)
  loc : ∀ y : Pt p 𝔸, y Δ ≤ 1 → (∀ i, y (.X i) ≤ 1) → ∀ T, (∀ i, y (.X i) < 1 → i ∈ T) → ∀ x ∈ P T,
    e x ∈ y.analyticForms ∧ Form.d (e x) - e (d x) ∈ y.nullForms

set_option maxHeartbeats 1000000 in
theorem exists_koszul {R : TorusLaurentSeries p (Option ι)} (hR : R ∈ sup p none (.Ici 0)) (h : ∀ j m f, rd m f (nab Δ j R) = 0) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ_[p] M), Nonempty (Koszul Δ R M) := by
  obtain ⟨V, _, _, E, θ, β, G, anti, θE, βE, θ0, ⟨v, v0, v1, v2⟩, hG⟩ := exists_consts (p := p) (ι := ι)
  obtain ⟨d, dd, hd⟩ : ∃ d : Module.End ℂ_[p] (TorusLaurentSeries p (Option ι) ⊗[ℂ_[p]] V), (∀ x, d (d x) = 0) ∧ ∀ c v, d (c ⊗ₜ v) = ∑ j, nab Δ j c ⊗ₜ E j v :=
    ⟨_, koszul_sq (nab Δ) E (nabla_comm Δ) anti, fun _ _ => LinearMap.sum_apply ..⟩
  obtain ⟨e, he⟩ : ∃ e : TorusLaurentSeries p (Option ι) ⊗[ℂ_[p]] V →ₗ[ℂ_[p]] Form ℂ_[p] 𝔸, ∀ c v, e (c ⊗ₜ v) = Form.fn (evalAtDelta Δ c) * Form.ofExt (θ v) :=
    ⟨TensorProduct.lift ((LinearMap.mul ℂ_[p] (Form ℂ_[p] 𝔸)).compl₁₂ (Form.fn.toLinearMap ∘ₗ evalAtDelta Δ) (Form.ofExt.toLinearMap ∘ₗ θ)), fun _ _ => rfl⟩
  have (β : V →ₗ[ℂ_[p]] ℂ_[p]) : ∃ f : TorusLaurentSeries p (Option ι) ⊗[ℂ_[p]] V →ₗ[ℂ_[p]] TorusLaurentSeries p (Option ι), ∀ c v, f (c ⊗ₜ v) = β v • c :=
    ⟨(TensorProduct.rid _ _).toLinearMap ∘ₗ β.lTensor _, fun _ _ => rfl⟩
  choose f hf using this
  have θ1 (i v) : ExteriorAlgebra.algebraMapInv (θ (E (some i) v)) = 0 := by simp [θE, ExteriorAlgebra.algebraMapInv]
  let Q (T : List ι) (c v) := c ∈ sup p none (.Ici 0) ∧ (∀ i ∈ T, c ∈ sup p (some i) (.Ici 0)) ∧ v ∈ G T.length
  let P (T) := AddSubgroup.closure {x : TorusLaurentSeries p (Option ι) ⊗[ℂ_[p]] V | ∃ c v, Q T c v ∧ c ⊗ₜ v = x}
  have mk {T c v} (h : Q T c v) : c ⊗ₜ v ∈ P T := AddSubgroup.subset_closure ⟨c, v, h, rfl⟩
  have ind {B : Type} [AddCommGroup B] [Module ℂ_[p] B] (L : _ →ₗ[ℂ_[p]] B) (N : AddSubgroup B) {T x} (hx : x ∈ P T)
      (h : ∀ c v, Q T c v → L (c ⊗ₜ[ℂ_[p]] v) ∈ N) : L x ∈ N :=
    (AddSubgroup.closure_le (N.comap L.toAddMonoidHom)).2 (by rintro _ ⟨c, v, k, rfl⟩; exact h c v k) hx
  refine ⟨_, _, _, ⟨⟨d, fun i => LinearMap.rTensor V (pr (some i)), e, f β, f (ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ θ), (P ·), R ⊗ₜ v, dd,
    fun i x => ?_, fun j i x => ?_, fun x => ?_, fun i x => ?_, fun x => ?_, mk ⟨hR, by simp, v0⟩, by simp [hf, v1, v2], fun L hL => ?_,
    fun T i x hx => ⟨sub_mem (H := P T) hx (ind _ _ hx fun c v h => mk ⟨nonnegPart_mem_supported h.1 _, fun j l => nonnegPart_mem_supported (h.2.1 j l) _, h.2.2⟩), ?_⟩,
    fun T x hx => ind e (Form.deg _).toAddSubgroup hx fun c v h => he c v ▸ (hG _ v h.2.2).2 _,
    fun T x hx i l => ind _ (sup p _ _).toAddSubgroup hx fun c v h => by rw [hf]; exact Submodule.smul_mem _ _ (h.2.1 i l),
    fun y hy le T hT x hx => ?_⟩⟩⟩
  · induction x with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | tmul c v => simp only [LinearMap.rTensor_tmul, hd, map_sum, proj_eq_self_of_mem_support (nabla_mem_supported_Ici Δ (proj_mem₂ _ c) _)]
  · induction x with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | tmul c v => exact congrArg (· ⊗ₜ[ℂ_[p]] v) (nonnegPart_comm ..)
  · induction x with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | tmul c v => simp [hd, hf, βE, θ0, θ1]
  · induction x with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | tmul c v => simp [hf]
  · induction x with
    | zero => simp
    | add _ _ a b => simp only [map_add, a, b]
    | tmul c v => rw [he, (fn_ofExt _ _).2.1, hf, map_smul]; rfl
  · rw [hd, map_sum]
    exact Finset.sum_eq_zero fun j _ => eq_zero_of_residue_eq_zero (L ∘ₗ (TensorProduct.mk _ _ _).flip (E j v)) (fun i c => hL i _ (by simp)) (h j)
  · refine ind (LinearMap.rTensor V (pr (some i)) ∘ₗ d) (P _) hx fun c v h => ?_
    rw [LinearMap.comp_apply, hd, map_sum]
    exact sum_mem fun j _ => mk ⟨nonnegPart_mem_supported (nabla_mem_supported_Ici Δ h.1 _) _, List.forall_mem_cons.2 ⟨proj_mem₂ _ _, fun k l => nonnegPart_mem_supported (nabla_mem_supported_Ici Δ (h.2.1 k l) _) _⟩,
      (hG _ v h.2.2).1 j⟩
  have face {c v} (h : Q T c v) : OnFace y c := fun i => ⟨le i, fun l => h.2.1 i (hT i l)⟩
  refine ⟨ind e _ hx fun c v h l => ?_, ind (Form.d ∘ₗ e - e ∘ₗ d) _ hx fun c v h l => ?_⟩
  · rw [he, (fn_ofExt _ _).1]
    exact (y.isAnalytic_const _).mul ((face h).isAnalytic_evalSeries_of_onFace (sup_mono (mem_sup_fit_and_succ ⟨hy, fun _ => h.1⟩) fun _ => And.left))
  · filter_upwards [(face h).eventually_evalSeries_nabla hy h.1] with u hu
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, he, (fn_ofExt _ _).2.2, differential_evalSeries, hd, ← CylinderFunction.ev_apply]
    simp only [Finset.sum_mul, mul_assoc, Form.dX, ← map_mul Form.ofExt, map_sum, map_sub, he, (fn_ofExt _ _).1]
    simp [hu.1, hu.2, θE]

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
