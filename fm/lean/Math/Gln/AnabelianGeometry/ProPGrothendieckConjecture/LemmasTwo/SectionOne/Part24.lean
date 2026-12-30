import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.IntegerPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.InertiaAtPlace

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.ResiduesAndForms.C.Res Matrix
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {p : ℕ} [Fact p.Prime]
theorem continuous_and_injective_zC : Continuous (zC p) ∧ Function.Injective (zC p) := ⟨(continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val, (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective⟩
theorem mu_action_eq_cy_mul_mu_single (C : FunctionFieldGaloisData) (t : C.L) (V₀ : Place C.k C.M) (n : algebraMap _ _ t ∉ V₀.1) : ∃ (g : ℕ) (x : Fin g ⊕ Fin g → C.H) (f : Fin g ⊕ Fin g → C.H →ₜ* Multiplicative ℤ_[p]), (∀ i, (fun j => (f i (x j)).toAdd) = Pi.single i 1) ∧
    (∀ i (V : Place C.k C.M) O δ, Ine V O δ → f i δ = 1) ∧ (∀ l : C.H →* Multiplicative ℂ_[p], Continuous l → (∀ δ, FixesMaxProPUnramifiedExtension p (∅ : Finset (Place C.k C.M)) δ → l δ = 1) → ∀ u, (l u).toAdd = ∑ i, (l (x i)).toAdd * zC p (f i u).toAdd) ∧
    ∀ γ (c : C.H ≃* C.H), Continuous c → (∀ δ, geometricGaloisInclusion₃ C (c δ) = γ * geometricGaloisInclusion₃ C δ * γ⁻¹) → ∀ i j, mu (fun k => (f i (c (x k))).toAdd) (fun k => (f j (c (x k))).toAdd) = cy p C.L C.Ω γ * mu (Pi.single i 1) (Pi.single j (1 : ℤ_[p])) := by
  obtain ⟨S, mS⟩ := (AbsoluteGrothendieck.ClassGroupPTorsion.C.finite_setOf_poles₃ (k := C.k) (algebraMap C.L C.M t)).exists_finset
  have st : ∀ γ V V', carriesPlace₅ γ V V' → V ∈ S → V' ∈ S := fun γ V V' h m => (mS _).2 fun k => (mS _).1 m ((h _ _ (by rw [← IsScalarTower.algebraMap_apply]; exact γ.commutes t)).2 k)
  obtain ⟨⟨ε, hε⟩, ⟨P, _, _, _, _, _, _, π, hπ⟩, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S
  have : Pf P := {}
  let b : Fin S.card → Place C.k C.M := fun c => S.equivFin.symm c
  have bi : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have bs : ∀ V, V ∈ S ↔ ∃ c, b c = V := fun V => ⟨fun o => ⟨S.equivFin ⟨V, o⟩, by simp [b]⟩, fun ⟨c, o⟩ => o ▸ (S.equivFin.symm c).2⟩
  choose O hO using fun c => (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε (b c) hε).1
  choose ν hν using fun c => (gx P _ hπ).2 ε hε _ _ (hO c)
  obtain ⟨o, -⟩ := (bs _).1 ((mS _).2 n)
  obtain ⟨g, T, -, cj, -⟩ := exists_system_cusps_isConj_and_eq hε hπ ⟨bi, bs, fun c => ⟨_, ⟨_, hν c⟩, .refl _⟩⟩ o
  obtain ⟨z, zp, zu⟩ := padicPowersInProPGroups_holds p
  choose x hx using fun i => hπ.2.1 (Sum.elim T.a T.b i)
  choose f f1 f2 f3 using fun i : Fin g ⊕ Fin g => (surfaceUniversalProperty_holds p _ _ P T _ zp (fun j => ofAdd (Pi.single (M := fun _ => ℤ_[p]) i 1 (.inl j))) (fun j => ofAdd (Pi.single (M := fun _ => ℤ_[p]) i 1 (.inr j))) (fun _ => 1) (by simp [CuspidalExtension.rel])).exists
  have f4 : ∀ i k u, f i (T.c k u) = 1 := fun i k => DFunLike.congr_fun ((zu _ zp 1).unique (y₁ := (f i).comp (T.c k)) (y₂ := 1) (f3 i k) rfl)
  have f0 : ∀ i j, (f i (π (x j))).toAdd = Pi.single (M := fun _ => ℤ_[p]) i 1 j := fun i j => by rw [hx]; cases j; exacts [congrArg toAdd (f1 ..), congrArg toAdd (f2 ..)]
  refine ⟨g, x, fun i => (f i).comp ⟨π, hπ.1⟩, fun i => funext (f0 i), fun i V W δ h => show f i (π δ) = 1 from ?_, fun l c h u => ?_, fun γ c cc hc i j => ?_⟩
  · by_cases m : V ∈ S
    swap; · rw [(hπ.2.2 δ).2 fun N _ _ _ k => k V W δ m h, map_one]
    obtain ⟨k, rfl⟩ := (bs V).1 m
    obtain ⟨y, hy⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε _ hε).2.1 W _ h.1 (hν k).1.1
    obtain ⟨q, hq⟩ := isConj_iff.1 (cj k).symm
    obtain ⟨u, e⟩ := (AbsoluteGenusZero.image_inertia_eq_range_oneParameter T.pro hπ.1 hε (hν k) ((MulAut.conj q).toMonoidHom.comp (T.c k).toMonoidHom) (show Continuous fun u => q * T.c k u * q⁻¹ by fun_prop) hq).le ⟨y * δ * y⁻¹, inertia_conj_of_carriesPlace (γ := geometricGaloisInclusion₃ C y) _ hy h
      (fun z z' e => by rw [(algebraMap C.M C.Ω).injective (e.symm.trans (y.commutes z))]) rfl, rfl⟩
    simpa [f4] using congrArg (f i) e.symm
  · obtain ⟨q, q1, q2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π l hπ.1 hπ.2.1 c fun δ o => h δ fun N a b d e => (hπ.2.2 δ).1 o N a b d fun V W y _ => e V W y (by simp)
    rw [← q2]
    refine congrFun (Continuous.ext_on T.dense (f := fun y => (q y).toAdd) (g := fun y => ∑ i, (l (x i)).toAdd * zC p (f i y).toAdd) q1 (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_and_injective_zC.1.comp (f i).continuous)) fun y m => ?_) _
    have w : ∀ j, (q (π (x j))).toAdd = ∑ i, (l (x i)).toAdd * zC p (f i (π (x j))).toAdd := fun j => by simp [f0, q2, Pi.single_apply, apply_ite]
    refine Subgroup.closure_induction (p := fun y _ => (q y).toAdd = ∑ i, (l (x i)).toAdd * zC p (f i y).toAdd) ?_ (by simp) (fun a b _ _ s t => by simp [s, t, mul_add, Finset.sum_add_distrib]) (fun a _ s => by simp [s]) m
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [(hx (.inl i) ▸ w (.inl i) :), (hx (.inr i) ▸ w (.inr i) :), by simp [f4, ← isConj_iff_eq.1 (q.map_isConj (cj i)), q2, h (ν i) fun N _ _ _ e => e _ _ _ (by simp) (hν i).1]]
  obtain ⟨τ, t1, t2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π (π.comp c.toMonoidHom) hπ.1 hπ.2.1 (hπ.1.comp cc) fun δ hδ => (hπ.2.2 _).2 fun N hN hNo hi hU => (hπ.2.2 _).1 hδ (N.comap c.toMonoidHom) (hN.comap _) (hNo.preimage cc)
    (by rwa [Subgroup.index_comap_of_surjective _ c.surjective]) fun V O δ hV hδ => (exists_carriesPlace₂ γ V).elim fun W hW => (exists_inertia_conj_of_carriesPlace hδ hW (hc δ)).elim fun O' h => hU W O' _ (fun h => hV (st _ _ _ (carriesPlace_inv hW) h)) h
  replace t2 : ∀ δ, π (c δ) = τ (π δ) := fun δ => (t2 δ).symm
  choose a ha using fun i => show ∃ i', carriesPlace₅ γ (b i') (b i) from (exists_carriesPlace₂ γ⁻¹ (b i)).elim fun W hW => ((bs _).1 (st _ _ _ hW ((bs _).2 ⟨i, rfl⟩))).imp fun _ e => by subst e; exact carriesPlace_inv hW
  have ai : Function.Injective a := fun i i' e => bi (puncturedCurve_Tr_unique (ha i) (e ▸ ha i'))
  have as := Finite.surjective_of_injective ai
  have k := fun i => (isConj_cyclotomic_map_conj_inertia_generator T.pro hπ.1 hε ⟨_, hν (a i)⟩ ⟨_, hν i⟩ (ha i) (hc _) _ (cj i)).trans (t2 _ ▸ τ.map_isConj (cj (a i)))
  obtain ⟨u, hu⟩ := surfaceGroups_EO_holds p g _ _ P P T T ⟨τ, t1⟩
  obtain ⟨h1, -, h2⟩ := hu (as.forall.2 fun i => mem_closure_normalClosure_of_isConj_cusp T (k i))
  rw [← h2 _ ⟨a, ai⟩ o.pos (i.elim Fin.pos Fin.pos) k fun i hi => absurd (as i) hi]
  refine .trans ?_ ((h1 (f i) (f j) (f4 i) (f4 j)).trans (by simp [CuspidalExtension.ProPSurfaceGroup.om, mu, f1, f2]))
  show mu (fun k => (f i (π (c (x k)))).toAdd) (fun k => (f j (π (c (x k)))).toAdd) = _
  simp only [t2, hx]; rfl
theorem exists_vecMul_fixed_of_similitude {F : Type} [Field F] {g : ℕ} (l : (Fin g ⊕ Fin g → F) →ₗ[F] F) : ∃ m : Fin g ⊕ Fin g → F, (m = 0 → l = 0) ∧ ∀ (J : Matrix _ _ F) (u : F), u ≠ 0 → (∀ i j, mu (J i) (J j) = u * mu (Pi.single i 1) (Pi.single j 1)) →
    (∀ i, u * l (Pi.single i 1) = l (J i)) → m ᵥ* J = m := by
  let B : (Fin g ⊕ Fin g → F) →ₗ[F] (Fin g ⊕ Fin g → F) →ₗ[F] F := .mk₂ F mu (fun _ _ _ => by simp [mu, ← Finset.sum_add_distrib, -Finset.sum_sub_distrib]; congr! 1; ring) (fun _ _ _ => by simp [mu, Finset.mul_sum, mul_sub, mul_assoc])
    (fun _ _ _ => by simp [mu, ← Finset.sum_add_distrib, -Finset.sum_sub_distrib]; congr! 1; ring) fun _ _ _ => by simp [mu, Finset.mul_sum, mul_sub, mul_left_comm]
  have bi : ∀ m, B m = 0 → m = 0 := fun m h => funext fun i => by cases i with
    | inl i => simpa [B, mu, Pi.single_apply] using DFunLike.congr_fun h (Pi.single (.inr i) 1)
    | inr i => simpa [B, mu, Pi.single_apply] using DFunLike.congr_fun h (Pi.single (.inl i) 1)
  obtain ⟨m, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero B).2 bi) l
  refine ⟨m, fun h => by simp [h], fun J u n h k => sub_eq_zero.1 (bi _ ?_)⟩
  have e : B.compl₁₂ J.vecMulLinear J.vecMulLinear = u • B := by ext i j; simpa [B, Matrix.row] using h i j
  have s := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero J.vecMulLinear).2 fun v o => bi v ((smul_eq_zero_iff_right n).1 ((DFunLike.congr_fun e v).symm.trans (by ext; simp [o, -vecMulLinear_apply]))))
  refine (LinearMap.cancel_right s).1 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
  simpa [sub_eq_zero, k, Matrix.row] using LinearMap.congr_fun₂ e m (Pi.single i 1)
theorem eq_one_of_bw [Pf (Multiplicative ℤ_[p])] {Γ : Subgroup (Multiplicative ℤ_[p])} {a} (h : IR.SingleIrreducibleLayer.IsWeightedBase p Γ a) : ∀ x ∈ Γ, x = 1 := by
  obtain ⟨B, _, _, _, W, t, ax, z, rfl, -⟩ := h
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨v, e⟩ := (ax.2.2.2.2.2.2.2.2.2 ⊤ (PadicAlgCl p) 1 ⟨isOpen_univ, inferInstance, fun v => ⟨fun l => continuous_const (y := l (v - v)), .of_forall fun _ _ => sub_self _⟩⟩).2.2 0 (by simp) (fun x q α _ o => ⟨0, rfl, by
    obtain ⟨v, e⟩ := o.exists_hasEigenvector
    simp [(mul_eq_right₀ e.2).1 e.apply_eq_smul.symm]⟩) (fun y => algebraMap ℚ_[p] _ (t y.1).toAdd) ⟨fun l => ((continuous_mul_const (l 1)).congr fun y => by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]).comp ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp (t.continuous.comp continuous_subtype_val))),
      .of_forall fun y o => by simp [show y = 1 from Subtype.ext (z.le o)]⟩ (by simp)
  simpa using e ⟨x, trivial⟩ m
end ProPGrothendieck.MotivicMarkedExtensions
