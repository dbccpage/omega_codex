import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Assembly.Part03
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module Polynomial ProPGrothendieck.SO.C ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3200000 in
theorem exists_layer_logarithms {p : ℕ} [hp : Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (O : Subgroup Y.Q) (c : IsOpenCharacteristicSubgroup O) : ∃ (V : Submodule ℂ_[p] (Y.Q → ℂ_[p])) (ω : LinearMap.BilinForm ℂ_[p] V), (∀ l, l ∈ V ↔ IsZeroExtendedHom O l) ∧ FiniteDimensional ℂ_[p] V ∧ ω.Nondegenerate ∧
    ∀ (k : MulAut Y.Q) q, HasMultiplier₂ k q → ∃ L : Module.End ℂ_[p] V, (∀ n ≠ 0, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (k ^ (n : ℕ)) → ∀ l, lg (k ^ n) l.1 = n • (L l).1) ∧ (∀ n ≠ 0, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (k⁻¹ ^ (n : ℕ)) → ∀ l, lg (k⁻¹ ^ n) l.1 = -(n • (L l).1)) ∧
      (∀ u v, ω (L u) v + ω u (L v) = ChosenLogarithm (zC p q) * ω u v) ∧ (ChosenLogarithm (zC p q) = 0 ↔ IsOfFinOrder q) := by
  have hl : VirtuallySolubleAction.LogarithmsOnPolynomialFunctions := nodalCurveReduction_holds₇
  have cg : CompactAutomorphismGroups := cg_holds
  have pa : C.IntersectionNumbers := C.intersection_numbers_exist
  classical
  obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y c.1
  obtain ⟨I, hI⟩ := pa p Y
  obtain ⟨i1, -, i3, -, i5⟩ := hI O c.1
  obtain ⟨ε, i5⟩ := i5 h _ _ sf
  let V := Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l}
  let v : _ → V := fun i => ⟨_, Submodule.subset_span (isForm_padicComplex_comp (B.1 i).1)⟩
  have dg : ∀ i j, l i (x j) = _ := fun i => (B.1 i).2.2
  let e : V ≃ₗ[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p]) := .ofLinear ((LinearMap.funLeft _ _ (Subtype.val ∘ x)).domRestrict V) (Fintype.linearCombination _ v) (LinearMap.ext fun w => _root_.funext fun j => by simp [Fintype.linearCombination_apply, v, dg, apply_ite, -Fintype.sum_sum_type])
    (LinearMap.ext fun m => Subtype.ext (_root_.funext fun y => by simp [Fintype.linearCombination_apply, v, B.2 _ (Ho_of_mem_span m.2) y, mul_comm]))
  have ev : ∀ i, e (v i) = Pi.single i 1 := fun i => e.eq_symm_apply.1 (by simp [e])
  have := e.symm.finiteDimensional
  let ω : LinearMap.BilinForm ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p]) := ∑ i, ((LinearMap.mul _ _).compl₁₂ (.proj (.inl i)) (.proj (.inr i)) - (LinearMap.mul _ _).compl₁₂ (.proj (.inr i)) (.proj (.inl i)))
  have w : ∀ a b, ω a b = ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i)) := fun l m => by simp [ω, LinearMap.sum_apply]
  have nd : ∀ a, (∀ b, ω a b = 0) → a = 0 := fun a o => _root_.funext (Sum.rec (fun i => by simpa [w, Pi.single_apply] using o (Pi.single (.inr i) 1)) fun i => by simpa [w, Pi.single_apply] using o (Pi.single (.inl i) 1))
  have sk : ∀ a b, -ω a b = ω b a := fun a b => by rw [w, w, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  clear_value ω
  let τ : End ℂ_[p] V ≃ₐ[ℂ_[p]] _ := (e.conjAlgEquiv ℂ_[p]).trans (End.toContinuousLinearMap _)
  have te : ∀ A m, τ A (e m) = e (A m) := fun A m => congrArg (fun z => e (A z)) (e.symm_apply_apply m)
  have op : ∀ k : MulAut Y.Q, Continuous k → ∃ K L : End ℂ_[p] V, (∀ (n : ℕ) m, ((K ^ n) m).1 = m.1 ∘ ⇑(k ^ n)) ∧ IsLogarithmOfPower p (τ K) (τ L) ∧ ∀ n ≠ 0, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (k ^ (n : ℕ)) → ∀ m, lg (k ^ n) m.1 = n • (L m).1 := fun k ck => by
    let K : End ℂ_[p] V := (pb k).restrict fun m o => Submodule.subset_span (isForm_comp_of_isOpenInvariant (Ho_of_mem_span o) ck (Ke_of_Cr c ck))
    have a : ∀ (n : ℕ) m, ((K ^ n) m).1 = m.1 ∘ ⇑(k ^ n) := fun n => n.rec (fun _ => rfl) fun n q m => by rw [pow_succ, pow_succ' k]; exact q _
    have b : ∀ n : ℕ, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (k ^ n) → ∃ L, IsLogarithmLimit p (τ K ^ n) (τ L) ∧ ∀ m, lg (k ^ n) m.1 = (L m).1 := fun n s => by
      obtain ⟨G, g1, -, g2, g3, -⟩ := (((cg p Y).2.2 _ (cg p Y).1).2.1 (by rintro _ ⟨y, rfl⟩; exact Subgroup.subset_closure (((cg p Y).2.1 _).1 (by simpa using Pp_conj_mul y (k := 1) ⟨continuous_id, fun _ _ => rfl⟩)))).2 _
        (fun g => ⟨by rintro ⟨y, rfl⟩; exact ⟨(k ^ n) y, MulEquiv.ext fun z => by simp⟩, fun ⟨y, o⟩ => ⟨(k ^ n)⁻¹ y, MulEquiv.ext fun z => (k ^ n).injective (by simpa using DFunLike.congr_fun o ((k ^ n) z))⟩⟩) s
      have t := fun (m : V) => ad_tend ((((cg p Y).2.2 G g1).2.1 (g3.trans inf_le_left)).1 _ (ad_k hl)) g2 (φ := m.1) ⟨(Ho_of_mem_span m.2).1, O, 2, c, (matrixLog_ho (Ho_of_mem_span m.2)).2⟩
      let ρ := (Pi.basisFun ℂ_[p] (Fin h ⊕ Fin h)).constr (M' := Fin h ⊕ Fin h → ℂ_[p]) ℂ_[p] ≪≫ₗ LinearMap.toContinuousLinearMap
      obtain ⟨L, hL⟩ := τ.surjective (ρ fun i j => lg (k ^ n) (v i).1 (x j))
      have u : IsLogarithmLimit p (τ K ^ n) (τ L) := hL ▸ ((ρ.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => t (v i) (x j))).congr fun r => ρ.eq_symm_apply.1 (_root_.funext fun i => _root_.funext fun j => by
        change _ = _ * (((τ K ^ n) ^ p ^ r) (Pi.basisFun _ _ i) j - Pi.basisFun ℂ_[p] _ i j)
        rw [Pi.basisFun_apply, ← ev, ← pow_mul, ← pow_mul, ← map_pow, te, ← Function.comp_apply (f := (v i).1), ← a]; rfl)
      let φ := fun (m : V) y => (LinearMap.proj y ∘ₗ V.subtype ∘ₗ LinearMap.applyₗ m ∘ₗ τ.symm.toLinearMap : _ →ₗ[ℂ_[p]] ℂ_[p])
      exact ⟨L, u, fun m => _root_.funext fun y => (tendsto_nhds_unique (t m y) ((((φ m y).continuous_of_finiteDimensional.tendsto _).comp u).congr fun r => by simp [φ, ← pow_mul, a])).trans (by simp [φ])⟩
    obtain ⟨n, n0, s⟩ := ((cg p Y).2.1 k).2 ck
    obtain ⟨L, u, -⟩ := b n s
    have o : IsLogarithmOfPower p (τ K) (τ ((n : ℂ_[p])⁻¹ • L)) := ⟨n, n0, by rwa [← Nat.cast_smul_eq_nsmul ℂ_[p], map_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n0)]⟩
    exact ⟨K, _, a, o, fun n n0 s m => (b n s).elim fun L u => by rw [u.2, τ.injective ((o.ll n0 u.1).trans (map_nsmul τ _ _).symm)]; rfl⟩
  refine ⟨V, ω.compl₁₂ e e, fun m => ⟨Ho_of_mem_span, fun o => Submodule.subset_span o⟩, ‹_›, ⟨fun m o => e.map_eq_zero_iff.1 (nd _ (e.surjective.forall.2 o)), fun m o => e.map_eq_zero_iff.1 (nd _ (e.surjective.forall.2 fun z =>
    neg_eq_zero.1 (Eq.trans (sk _ _) (o z))))⟩, fun k q hk => ?_⟩
  obtain ⟨K, L, a, b, d⟩ := op k hk.1
  obtain ⟨K', L', a', b', d'⟩ := op _ (continuous_inv_mulAut_of_t2 hk.1)
  have kk : ∀ m : ℕ, τ K' ^ m * τ K ^ m = 1 := fun m => by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_one τ]
    exact congrArg τ (LinearMap.ext fun z => Subtype.ext ((a' m _).trans (_root_.funext fun y => by simp [a])))
  have l1 := isLogarithmOfPower_eigenvalue_bilinear (γ := 1) (.mul _ _) b' b (by simpa using kk)
  have iv := fun y z : V => isLogarithmOfPower_eigenvalue_bilinear (γ := zC p q) (ω.toContinuousBilinearMap.bilinearComp (.apply ℂ_[p] _ (e y)) (.apply ℂ_[p] _ (e z))) b b fun m => by
    refine LinearMap.congr_fun₂ (LinearMap.ext_basis (Pi.basisFun _ _) (Pi.basisFun _ _) (B := ω.compl₁₂ (τ K ^ m).toLinearMap (τ K ^ m).toLinearMap) (B' := zC p q ^ m • ω) fun i j => ?_) (e y) (e z)
    obtain ⟨r, -, hr⟩ := (i1 _).1 (B.1 i).1
    obtain ⟨s, -, hs⟩ := (i1 _).1 (B.1 j).1
    obtain ⟨r, rfl⟩ := (k ^ m).surjective r
    obtain ⟨s, rfl⟩ := (k ^ m).surjective s
    replace i3 := i3 _ _ (hasMultiplier_pow hk m) (Ke_of_Cr c (continuous_coe_pow hk.1 m))
    have g := congrArg (zC p) (ε.mul_right_inj.1 ((i5 _ _).symm.trans ((i3 r s).trans ((congrArg _ (i5 r s)).trans (mul_left_comm _ _ _)))))
    have tp : ∀ z, (τ K ^ m) (e z) = e ((K ^ m) z) := fun z => by rw [← map_pow, te]
    have f : ∀ z i, e z i = z.1 (x i) := fun _ _ => rfl
    simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, Pi.basisFun_apply, ← ev, ContinuousLinearMap.coe_coe, tp, w, f, a, v, Function.comp, ← hr, ← hs, i3, smul_eq_mul, map_mul, map_sum, map_sub, Units.val_pow_eq_pow_val, map_pow (zC p)] at g ⊢
    rw [g, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have lq := (iv (v (.inl ⟨0, zero_lt_two.trans_le sf.1⟩)) (v (.inr ⟨0, zero_lt_two.trans_le sf.1⟩))).1 (by simp [ev, w, Pi.single_apply])
  have z : τ L' + τ L = 0 := by
    rcases eq_or_ne (1 : (Fin h ⊕ Fin h → ℂ_[p]) →L[ℂ_[p]] (Fin h ⊕ Fin h → ℂ_[p])) 0 with o | o
    · rw [← mul_one (τ L' + τ L), o, mul_zero]
    · have := l1.2
      rw [IsLogarithmOfPower.one.uq (l1.1 fun e => o ((mul_one 1).symm.trans e)), zero_smul] at this
      simpa using this
  refine ⟨L, d, fun n n0 s m => ?_, fun y z => by simpa [te] using (iv y z).2, ?_⟩
  · rw [d' n n0 s m, eq_neg_of_add_eq_zero_left (τ.injective (by rw [map_add, z, map_zero]) : L' + L = 0)]; simp
  · refine ((zero_mul _).symm.congr_right.trans (Rat.cast_zero (α := ℂ_[p]) ▸ logarithm_eq_mul_iff_weight lq lq 0)).trans (Iff.trans (exists_congr fun n => and_congr Nat.pos_iff_ne_zero.symm ?_) isOfFinOrder_iff_pow_eq_one.symm)
    simp [← map_pow, map_eq_one_iff _ zC_injective, Units.ext_iff]
end ProPGrothendieck.SO.A
