import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ReadingTangentSpaces

open MvPolynomial GaussianVarieties Arakelov.Hodge Arakelov.Statement ComplexConjugate Filter Topology
open Arakelov.Hodge.Ext (ι pair)
open scoped ContDiff ComplexOrder

noncomputable section
namespace GeneralLinearForms.KahlerHodge.ConeTangentSpaces
variable {P : Factor} {n : ℕ} {z : P.Var → ℂ}

theorem herm_up (v w : P.Var → ℂ) : herm () (up v) (up w) = star v ⬝ᵥ w := rfl

theorem scale_two_kahlerForm : Ext.scale 2 (om n) = (2 : ℂ) ^ 2 • om n := by
  have (w : Cov n) : Ext.scale 2 (ι w) = (2 : ℂ) • ι w := by simpa using Ext.scale_ι w 2
  simp [om, this, Finset.smul_sum, smul_smul, pow_two]

theorem pair_kahlerForm (v : Fin 2 → E n) : pair (.ofFn v) (om n) = Complex.I / 2 * (star (v 1) ⬝ᵥ v 0 - star (v 0) ⬝ᵥ v 1) := by
  rw [om, map_sum, dotProduct, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := pair_prod ![co (k, false), co (k, true)] v
  simp only [List.ofFn_succ (f := fun i => ι _), List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Matrix.det_fin_two] at this
  refine this.trans ?_
  simp [co, Complex.ext_iff]
  constructor <;> ring

theorem fubini_eq (H : ExteriorInnerProductProperties n) (m : z ∈ cone P) (one : star z ⬝ᵥ z = 1) (u : E n →L[ℂ] P.Var → ℂ) (iso : ∀ v w, star (u v) ⬝ᵥ u w = star v ⬝ᵥ w)
    (k : ∀ v, star z ⬝ᵥ u v = 0 ∧ Tan P z (u v)) {α} (e : res α = fubini (S := P.blocks) ()) : Ext.map (amb (u.restrictScalars ℝ)) (α (up z)) = (Real.pi : ℂ)⁻¹ • om n := by
  obtain ⟨d, s⟩ := fubini_spec (S := P.blocks) ()
  refine ext' H fun r v => ?_
  obtain rfl | ne := eq_or_ne r 2
  · have t : Tangents (up z) fun i => up (u (v i)) := ⟨up_locus.2 m, fun i => (up_tan m).2 (k _).2⟩
    have := s _ _ t
    rw [← e, t.value_res] at this
    rw [Ext.pair_map, List.map_ofFn, map_smul, pair_kahlerForm]
    refine this.trans ?_
    simp only [metric, herm_up, one, iso, (k _).1]
    simp; ring
  · rw [pair_eq_zero (r := 2) _ (by simpa), pair_eq_zero (r := 2) _ (by simpa)]
    · rw [map_smul, scale_two_kahlerForm, smul_comm]
    · rw [← e, mem_ofDegree, Form.scale_res, ← map_smul] at d
      rw [← map_amb_scale_comm, ← map_smul]
      exact map_res H d m fun v => (k v).2

theorem fderiv_entry (one : star z ⬝ᵥ z = 1) {v} (k : star z ⬝ᵥ v = 0) (a b) :
    fderiv ℝ (entry (S := P.blocks) () a b) (up z) (up v) = v a * conj (z b) + z a * conj (v b) := by
  have p (a : P.Var) : HasFDerivAt (fun x : AmbientAffineSpace P.blocks => x ⟨(), a⟩) _ (up z) := hasFDerivAt_apply (𝕜 := ℝ) _ _
  have q (a b : P.Var) := (p a).mul (Complex.conjCLE.hasFDerivAt.comp _ (p b))
  have sq : square (up z) () = 1 := by rw [← herm_self, herm_up, one]
  have s : HasFDerivAt (fun x : AmbientAffineSpace P.blocks => square x ()) _ (up z) := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => q j j
  have := (q a b).mul ((hasDerivAt_inv (sq.trans_ne one_ne_zero)).comp_hasFDerivAt (f := fun x : AmbientAffineSpace P.blocks => square x ()) _ s)
  refine (DFunLike.congr_fun this.fderiv _).trans ?_
  have k' : ∑ j, z j * conj (v j) = 0 := by simpa [dotProduct] using congr(conj $k)
  have k'' : ∑ j, conj (z j) * v j = 0 := k
  have u (x : P.Var → ℂ) (a) : up x ⟨(), a⟩ = x a := rfl
  simp [sq, u, Finset.sum_add_distrib, k', k'']
  ring

theorem re_dotProduct_realBasis (i j : RealCoordinateIndex n) : 2⁻¹ * (star (bs i) ⬝ᵥ bs j + star (bs j) ⬝ᵥ bs i) = if i = j then 1 else 0 := by
  obtain ⟨i, a⟩ := i; obtain ⟨j, b⟩ := j
  by_cases e : i = j
  · subst e; cases a <;> cases b <;> simp [bs] <;> norm_num
  · simp [bs, e, Ne.symm e]

theorem tight (one : star z ⬝ᵥ z = 1) (u : E n →L[ℂ] P.Var → ℂ) (iso : ∀ v w, star (u v) ⬝ᵥ u w = star v ⬝ᵥ w) (k : ∀ v, star z ⬝ᵥ u v = 0) :
    Tight fun t : P.Var × P.Var => ((√2⁻¹ : ℝ) : ℂ) • (fderiv ℝ (entry (S := P.blocks) () t.1 t.2) (up z)).comp (amb (u.restrictScalars ℝ)) := fun i j => by
  have e (t : P.Var × P.Var) (v) : (((√2⁻¹ : ℝ) : ℂ) • (fderiv ℝ (entry (S := P.blocks) () t.1 t.2) (up z)).comp (amb (u.restrictScalars ℝ))) v = (√2⁻¹ : ℝ) * (u v t.1 * conj (z t.2) + z t.1 * conj (u v t.2)) :=
    congrArg (_ * ·) (fderiv_entry one (k v) t.1 t.2)
  have r : ((√2⁻¹ : ℝ) : ℂ) * (√2⁻¹ : ℝ) = 2⁻¹ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have k' (v) : star (u v) ⬝ᵥ z = 0 := by rw [Matrix.star_dotProduct, k, star_zero]
  rw [← re_dotProduct_realBasis, ← iso, ← iso (bs j), ← r]
  calc _ = ((√2⁻¹ : ℝ) : ℂ) * (√2⁻¹ : ℝ) * (star (u (bs i)) ⬝ᵥ u (bs j) * star z ⬝ᵥ z + star (u (bs i)) ⬝ᵥ z * star (u (bs j)) ⬝ᵥ z +
      star z ⬝ᵥ u (bs j) * star z ⬝ᵥ u (bs i) + star z ⬝ᵥ z * star (u (bs j)) ⬝ᵥ u (bs i)) := by
        simp only [e, dotProduct, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_conj, Pi.star_apply, RCLike.star_def]; ring
    _ = _ := by simp [one, k, k']

theorem isCompact_units : IsCompact {z | z ∈ cone P ∧ star z ⬝ᵥ z = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun z m => ?_)
  · have : {z | z ∈ cone P ∧ star z ⬝ᵥ z = 1} = (⋂ f ∈ P.eqs, {z | aeval z f = 0}) ∩ {z | star z ⬝ᵥ z = 1} := by
      ext z; simp only [cone, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr_left fun h => and_iff_right (by rintro rfl; simp at h)
    rw [this]
    exact (isClosed_biInter fun f _ => isClosed_eq (continuous_iff_continuousAt.2 fun x => (fderiv_eval f x).continuousAt) continuous_const).inter
      (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : ∑ j, ‖z j‖ ^ 2 = 1 := Complex.ofReal_injective ((square_eq (x := up z) ()).symm.trans ((herm_self (x := up z) ()).symm.trans ((herm_up z z).trans m.2)))
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (this ▸ Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i))

theorem exists_unit (m : z ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ star (c • z) ⬝ᵥ (c • z) = 1 := by
  have p := Matrix.dotProduct_star_self_pos_iff.2 m
  obtain ⟨r, h, e⟩ : ∃ r : ℝ, 0 < r ∧ star z ⬝ᵥ z = r := ⟨_, (Complex.pos_iff.1 p).1, Complex.ext rfl (Complex.pos_iff.1 p).2.symm⟩
  refine ⟨((√r)⁻¹ : ℝ), by simp [h.le, h.ne'], ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, e, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  norm_cast
  rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem exists_points (P : Factor) : ∃ (X : Type) (_ : TopologicalSpace X) (rep : X → P.Var → ℂ), CompactSpace X ∧ (∀ x, rep x ∈ cone P ∧ star (rep x) ⬝ᵥ rep x = 1) ∧
    (∀ z ∈ cone P, ∃ (x : X) (c : ℂ), z = c • rep x) ∧ IsEmbedding fun x a b => rep x a * star (rep x b) := by
  let m (z : P.Var → ℂ) (a b) := z a * star (z b)
  let X := m '' {z | z ∈ cone P ∧ star z ⬝ᵥ z = 1}
  choose rep unit val using fun x : X => x.2
  refine ⟨X, inferInstance, rep, isCompact_iff_compactSpace.1 (isCompact_units.image (by fun_prop)), unit, fun z h => ?_, ?_⟩
  · obtain ⟨c, nz, one⟩ := exists_unit h.1
    let x : X := ⟨_, c • z, ⟨cone_smul h nz, one⟩, rfl⟩
    exact ⟨x, c⁻¹ * _, by rw [mul_smul, ← eq_smul one fun a b => congr($(val x) a b).symm, inv_smul_smul₀ nz]⟩
  · change IsEmbedding fun x => m (rep x)
    rw [funext val]; exact IsEmbedding.subtypeVal

theorem exists_lift {S : Blocks} {A : Type} [Ring A] [Algebra ℂ A] (f : Ambient S →ₐ[ℂ] A) (z : ∀ α ∈ null S, f α = 0) : ∃ g : Form S →ₐ[ℂ] A, ∀ α, g (res α) = f α :=
  haveI : (null S).IsTwoSided := ⟨fun _ a x m => (Ext.mul_null _ (a x m)).1⟩
  ⟨Ideal.Quotient.liftₐ (null S) f z, fun _ => rfl⟩

theorem exists_ev (H : ExteriorInnerProductProperties n) {X : Type} (rep : X → P.Var → ℂ) (u : X → E n →L[ℝ] P.Var → ℂ) (m : ∀ x, rep x ∈ cone P) (k : ∀ x v, Tan P (rep x) (u x v)) :
    ∃ ev : Form P.blocks →ₐ[ℂ] X → Ext (E n), ∀ α x, ev (res α) x = Ext.map (amb (u x)) (α (up (rep x))) := by
  obtain ⟨f, e⟩ : ∃ f : Ambient P.blocks →ₐ[ℂ] X → Ext (E n), ∀ α x, f α x = Ext.map (amb (u x)) (α (up (rep x))) :=
    ⟨AlgHom.pi fun x => (Ext.map (amb (u x))).comp (Pi.evalAlgHom ℂ (fun _ => Ext (AmbientAffineSpace P.blocks)) (up (rep x))), fun _ _ => rfl⟩
  have z (α : Ambient P.blocks) (h : α ∈ null P.blocks) : f α = 0 := by
    have : res α = res 0 := res_eq.2 fun x m l t => by rw [Ext.mem_null.1 (h x m) l t, Pi.zero_apply, map_zero]
    ext x; rw [e, map_res H this (m x) (k x), Pi.zero_apply, map_zero, Pi.zero_apply]
  exact (exists_lift f z).imp fun g s α x => by rw [s, e]

theorem exists_list (m : z ∈ cone P) (one : star z ⬝ᵥ z = 1) (u : E n →L[ℝ] P.Var → ℂ) (range : ∀ v, star z ⬝ᵥ v = 0 → Tan P z v → ∃ w, u w = v) {c : ℂ} (nz : c ≠ 0)
    {l : List (AmbientAffineSpace P.blocks)} (t : ∀ v ∈ l, v ∈ tangent _ (up (c • z))) : ∃ l', ∀ α, Basic α → pair l (α (up (c • z))) = pair l' (Ext.map (amb u) (α (up z))) := by
  obtain ⟨r, v, e⟩ : ∃ (r : ℕ) (v : Fin r → P.Var → ℂ), l = .ofFn fun i => up (v i) := ⟨_, fun i => up.symm (l.get i), by simp⟩
  have t' (i) : Tan P z (v i) := by simpa [nz] using ((up_tan (cone_smul m nz) (v := v i)).1 (t _ (by rw [e]; simp))).base c⁻¹
  choose w s using fun i => range (c⁻¹ • v i + (-(star z ⬝ᵥ c⁻¹ • v i)) • z) (by simp [one]) (.add (.smul (t' i) _) ((Tan.self m).smul _))
  refine ⟨.ofFn w, fun α a => ?_⟩
  rw [Ext.pair_map, List.map_ofFn, e]
  exact pair_basic a nz (v := fun i => u (w i)) fun i => ⟨star z ⬝ᵥ c⁻¹ • v i, by rw [s]; simp [nz]⟩

end GeneralLinearForms.KahlerHodge.ConeTangentSpaces
