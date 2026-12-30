import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.KirillovArchimedeanSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.KirillovArchimedeanPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k'] {l n : ℕ}
  (X : Dat k k')

theorem stepA (hc : St_cmp) (hm : St_mat) (h1 : St_co1) (h2 : St_co2) (h : l + 1 ≤ n) (φ : AdelicBoundedContinuous k' n) {ε : ℝ} (e0 : 0 < ε) :
    ∃ (δ : ℝ) (b : (Fin (l + 1) → EE k) → ℂ) (τ : _ → Matrix (Fin n) (Fin n) (EE k')) (K : ℝ), 0 < δ ∧ SmoothVectorOrbitMap.Bump b τ ∧ b 0 = 0 ∧
      (∀ x, b x = 0 ∨ ‖b x‖ ≤ 1 ∧ ∃ a : GL (Fin n) (EE k'), τ x = a ∧ ‖a.inv‖ * ‖a.val‖ ≤ K) ∧
      ∀ w : AdelicBoundedContinuous k' n, IsInvariantRationalUnipotentFromRow n w → Loc X φ δ (fun g y => co X.c 0 w (jE (J X (l.le_succ.trans h) g) * y)) →
        Loc X φ ε fun g y => co X.c 0 (b (lastRow₄ g) • orb w (τ (lastRow₄ g))) (jE (J X h g) * y) := by
  let e : Fin (l + 1) → EE k := lastRow₄ 1
  have e1 : e = Pi.single (.last l) 1 := (lst_eq_apply_last₂ _).trans (by ext1 i; simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  let σ : (Fin (l + 1) → EE k) → Matrix _ _ (EE k) := fun x => 1 + vecMulVec e (x - e)
  have σc : Continuous σ := by fun_prop
  have σe : σ e = 1 := by simp [σ]
  let L : (Fin (l + 1) → EE k) →ₗ[ℝ] Matrix (Fin n) (Fin n) (EE k') :=
    { toFun := fun d => inc (EE k') n (l + 1) * (vecMulVec e d).map X.ιE * (inc (EE k') n (l + 1))ᵀ
      map_add' := fun u u' => by rw [vecMulVec_add, Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r u => by
        rw [vecMulVec_smul, Matrix.map_smul _ _ (map_smul _ r), Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have Js : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = σ x → (J X h s).val = 1 + L (x - e) := fun {x s} a => by
    show 1 + inc (EE k') n (l + 1) * (s.val.map X.ιE - 1) * (inc (EE k') n (l + 1))ᵀ = _
    rw [a, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), add_sub_cancel_left]; rfl
  have iv : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = σ x → Ring.inverse (1 + L (x - e)) = ((J X h s)⁻¹).val := fun a => by
    rw [← Js a, Ring.inverse_unit]
  have Lc : ∀ r : ℕ, ContDiff ℝ r fun x => 1 + L (x - e) := fun r => contDiff_const.add (((lin L).1 r).comp (contDiff_id.sub contDiff_const))
  have := FiniteDimensional.complete ℝ (Matrix (Fin n) (Fin n) (EE k'))
  have τc : ∀ {x} {s : GL (Fin (l + 1)) (EE k)}, s.val = σ x → ∀ r : ℕ, ContDiffAt ℝ r (fun x => Ring.inverse (1 + L (x - e))) x :=
    fun {x s} a r => ContDiffAt.comp (g := Ring.inverse) x (Js a ▸ contDiffAt_ringInverse ℝ (J X h s)) (Lc r).contDiffAt
  obtain ⟨K, hK⟩ := ((Lc 0).continuous.continuousAt.norm.mul (τc (s := 1) σe.symm 0).continuousAt.norm).isBoundedUnder_le
  have c2 : Continuous fun z : Matrix (Fin l) (Fin l) (EE k) × (Fin (l + 1) → EE k) =>
      (1 + inc (EE k) (l + 1) l * (z.1 - 1) * (inc (EE k) (l + 1) l)ᵀ) * σ z.2 - 1 := by fun_prop
  obtain ⟨δ, d0, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (((c2.norm.tendsto (1, e)).eventually
    (ge_mem_nhds (show _ < ε by simpa [σe] using e0))).and ((continuous_snd.tendsto _).eventually (((σc.tendsto e).eventually
      (show ∀ᶠ m in 𝓝 (σ e), IsUnit m by rw [σe]; exact SmoothVectorOrbitMap.nh 1)).and ((eventually_map.1 hK).and (eventually_ne_nhds (show e ≠ 0 by simp [e1]))))))
  let β : ContDiffBump e := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hd' : ∀ (M : Matrix (Fin l) (Fin l) (EE k)) x, ‖M - 1‖ ≤ δ → x ∈ tsupport β → _ := fun M x a b => @hd (M, x) (by
    rw [← closedBall_prod_same]; exact ⟨mem_closedBall_iff_norm.2 a, β.tsupport_eq.le b⟩)
  have un : ∀ x ∈ tsupport β, _ := fun x => hd' 1 x (by simpa using d0.le)
  have sp : ∀ x, (β x : ℂ) ≠ 0 → x ∈ tsupport β := fun x a => subset_tsupport _ (ofReal_ne_zero.1 a)
  refine ⟨δ, fun x => β x, fun x => Ring.inverse (1 + L (x - e)), K, d0, ⟨ofRealCLM.contDiff.comp β.contDiff,
    β.hasCompactSupport.comp_left ofReal_zero, fun x a => ?_⟩, by_contra fun a => (un _ (sp _ a)).2.2.2 rfl,
    fun x => or_iff_not_imp_left.2 fun a => ⟨by simpa [abs_of_nonneg β.nonneg] using β.le_one, ?_⟩, fun w iw ⟨l1, l2⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := (un x (tsupport_comp_subset ofReal_zero _ a)).2.1
    exact ⟨⟨_, (iv hs).symm⟩, τc hs⟩
  · obtain ⟨-, ⟨s, hs⟩, b, -⟩ := un x (sp x a)
    exact ⟨(J X h s)⁻¹, iv hs, (congrArg₂ (‖·‖ * ‖·‖) (Js hs) (iv hs).symm).trans_le b⟩
  obtain ⟨T, -, hT⟩ := (h1 k' n X.c).clm 0
  have val : ∀ g s : GL (Fin (l + 1)) (EE k), s.val = σ (lastRow₄ g) → ∀ y, glInfiniteComponent y = 1 →
      co X.c 0 ⇑((β (lastRow₄ g) : ℂ) • orb w (Ring.inverse (1 + L (lastRow₄ g - e)))) (jE (J X h g) * y) =
        β (lastRow₄ g) * co X.c 0 w (jE (J X h (g * s⁻¹)) * y) := fun g s a y hy => by
    rw [← hT, map_smul, iv a, show orb w _ = _ from SmoothVectorOrbitMap.orb_unit (pE k' n) w _]
    show _ * T _ _ = _
    rw [hT, show co X.c 0 (pE k' n _ w) _ = _ from coefficient_rightTranslate (h1 k' n X.c) 0 _ w _, mul_assoc, comm (hc k' n) hy, map_mul, map_mul, map_inv (J X h), mul_assoc]
  have Ju : ∀ a, J X h (up l.le_succ a) = J X (l.le_succ.trans h) a := fun a =>
    (congrArg (up h) (((hm _ _).map _ _).2.1 l _ a)).trans (((hm _ n).reductionTheoryField1.2 l _ _ h).1 _)
  have M := hm (EE k) (l + 1)
  refine ⟨fun y hy => ?_, fun g => ?_⟩
  · have := l1 y hy
    simp only [map_one] at this
    refine (val 1 1 σe.symm y hy).trans ?_
    simp only [inv_one, mul_one, map_one, this]
    rw [show β (lastRow₄ 1) = 1 from β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), ofReal_one, one_mul]
  by_cases a : (β (lastRow₄ g) : ℂ) = 0
  · exact .inl fun y _ => by simp only [a, ← hT, zero_smul, map_zero]; rfl
  obtain ⟨s, hs⟩ := (un _ (sp _ a)).2.1
  have ls : e ᵥ* s.val = lastRow₄ g := by simp [hs, σ, vecMul_add, vecMul_vecMulVec, e1]
  obtain ⟨z, c, z1, z2⟩ := (M.qz l l.le_succ _).1 (((M.z0 (g * s⁻¹)).2.2.2.2.2.1 l.succ_pos).2 (by
    rw [M.lrow, ← ls, vecMul_vecMul, Units.mul_inv, vecMul_one]))
  have zu : IsUnipotentTrivialColumns₂ 1 (jE (J X h z) : G k' n) := ((hm _ n).z0 _).2.2.1.1
    (unipotent_archimedean_inclusion (((hm _ n).up _ h _).2.2.1 l (((M.map _ _).2.2.2 z).2.2.2 l z1)).1)
  rcases l2 c with b | ⟨u, t, r, b1, b2, rfl, b3, b4⟩
  · refine .inl fun y hy => ?_
    simp only [val g s hs y hy, z2, map_mul, mul_assoc, (h2 k' n X.c w iw 0).2.1 _ _ zu, Ju, b y hy, mul_zero]
  have lt : lastRow₄ (up l.le_succ t * s) = lastRow₄ g := by
    rw [M.lrow, ((M.z0 _).2.2.2.2.2.1 l.succ_pos).1 (((M.up l _ t).2.1 l le_rfl).2 ((hm _ l).z0 t).2.2.2.2.1), ls]
  refine .inr ⟨z * up l.le_succ u, up l.le_succ t * s, β (lastRow₄ g) * r, ((M.zs 0).2.1 _ _ ((M.z0 z).2.1.1 z1.1)
    ((M.up l _ u).2.2.1 0 (((hm _ l).z0 u).2.1.1 b1))).1, by
      rw [Units.val_mul, hs]; exact (hd' t.val _ b2 (sp _ a)).1, by
      rw [← mul_assoc, mul_assoc z, ← map_mul, ← z2, inv_mul_cancel_right], mul_nonneg β.nonneg b3, fun y hy => ?_⟩
  refine (val _ s (lt ▸ hs) y hy).trans ?_
  simp only [mul_inv_cancel, mul_one, Ju, b4 y hy, lt, ofReal_mul, mul_assoc]

theorem main : St_bas → St_cmp → St_psi → ArchimedeanFourierTransform → St_mat → St_co1 → St_co2 → AllRightTranslationProperties → SmoothVectorFamilyExistence := by
  intro hb hc hp _ hm h1 h2 _ k k' _ _ _ _ _ _ _ m n X h V φ ε m0 e0 cl iv hφ s
  have W : ∀ l (h : l < n) ε, 0 < ε → ∃ w ∈ V, IsSmoothVector₃ w ∧ Loc X φ ε fun g y => co X.c 0 w (jE (J X h.le g) * y) := by
    intro l
    induction l with
    | zero => exact fun h ε e0 => ⟨φ, hφ, s, by simp, fun g => .inr ⟨1, 1, 1, fun a => a.elim0, by simpa using e0.le,
        Subsingleton.elim _ _, zero_le_one, by simp⟩⟩
    | succ l ih =>
      intro h ε e0
      obtain ⟨δ, b, τ, -, d0, B, -, -, a⟩ := stepA X hc hm h1 h2 h.le φ e0
      obtain ⟨w, w1, w2, w3⟩ := ih (by omega) δ d0
      obtain ⟨w', c1, c2, c3⟩ := stepB X hb hc hp hm h1 h2 h V cl iv w1 w2 B
      obtain ⟨a1, a2⟩ := a w (iv w w1).1 w3
      have c3 := c3 0 l.succ_pos
      exact ⟨w', c1, c2, fun y hy => (c3 _ y hy).trans (a1 y hy), fun g => (a2 g).imp (fun d y hy => (c3 _ y hy).trans (d y hy))
        fun ⟨u, t, r, d1, d2, d3, d4, d5⟩ => ⟨u, t, r, d1, d2, d3, d4, fun y hy => (c3 _ y hy).trans (d5 y hy)⟩⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  obtain ⟨δ, b, τ, K, d0, B, b0, b1, a⟩ := stepA X hc hm h1 h2 h φ e0
  obtain ⟨w, w1, w2, w3⟩ := W l h δ d0
  obtain ⟨a1, a2⟩ := a w (iv w w1).1 w3
  obtain ⟨v, hv⟩ := SmoothVectorOrbitMap.fam B (smooth_iff_orbit_smooth.1 w2)
  have sm := fun (c : ℂ) w => (rtA k' n).sm (c • 1) w fun y => by simp
  refine ⟨fun x => b x • orb w (τ x), funext hv ▸ v.smooth', B.2.1.smul_right, by simp [b0], fun x => ?_,
    fun N => ⟨pN N w * |K| ^ N, fun x => pN_le_of_norm_translate_difference_le (mul_nonneg (pN_nonneg₂ _ _) (by positivity)) fun y => ?_⟩,
    fun y hy => by simpa using a1 y hy, by simpa only [jJ X hc hm] using a2, fun h' => by
      simpa only [jJ X hc hm] using stepB X hb hc hp hm h1 h2 h' V cl iv w1 w2 B⟩
  · rcases b1 x with c | ⟨-, c, c1, -⟩
    · rw [c, zero_smul, ← zero_smul ℂ w]; exact ⟨V.smul_mem _ w1, (sm 0 w w2).1⟩
    · rw [c1, show orb w _ = _ from SmoothVectorOrbitMap.orb_unit (pE k' n) w _]
      exact ⟨V.smul_mem _ ((iv w w1).2 c), (sm _ _ (smooth_iff_orbit_smooth.2 ((smooth_iff_orbit_smooth.1 w2).tr c))).1⟩
  · have := pN_nonneg₂ N w
    rcases b1 x with c | ⟨c0, c, c1, c2⟩
    · rw [c, zero_smul, map_zero, norm_zero]; positivity
    · rw [c1, show orb w _ = _ from SmoothVectorOrbitMap.orb_unit (pE k' n) w _, map_smul, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) c0).trans ((norm_difference_pow_translate_le_of_smooth w2 N c y).trans ?_)
      gcongr
      exact c2.trans (le_abs_self K)

end GeneralLinearForms.Proofs₂.KirillovArchimedeanPlaces
