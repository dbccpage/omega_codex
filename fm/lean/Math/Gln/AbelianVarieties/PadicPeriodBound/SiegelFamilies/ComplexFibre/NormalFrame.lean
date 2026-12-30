import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.ParityAndCone

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {κ : Type} [Fintype κ]

section
variable (f : Option (Fin g) → (Fin g → ℂ) → ℂ)
def normalFrameMatrix : Mat ℂ g := (f none 0)⁻¹ • nN f
def nB : Mat ℂ g := (f none 0 * (nN f).det⁻¹) • (nN f).adjugate
def nS : Mat ℂ g := (-(2 * f none 0)⁻¹) • ((nB f)ᵀ * HessianAtOrigin (f none) * nB f)
def NormalFrameCondition : Prop := Par f ∧ f none 0 ≠ 0 ∧ (nN f).det ≠ 0
variable {f}
theorem NormalFrameCondition.inv (h : NormalFrameCondition f) : nB f * normalFrameMatrix f = 1 := by
  have a := h.2.1
  have b := h.2.2
  rw [nB, normalFrameMatrix, Matrix.smul_mul, Matrix.mul_smul, adjugate_mul, smul_smul, smul_smul]
  convert one_smul ℂ (1 : Mat ℂ g); field_simp
theorem normalFrameMatrix_isSymm (h : AnalyticEverywhere (f none)) : (nS f).IsSymm := by
  rw [IsSymm, nS, transpose_smul, transpose_mul, transpose_mul, transpose_transpose, (hs_symm h).eq, Matrix.mul_assoc]
theorem NormalFrameCondition.nm (h : NormalFrameCondition f) (a : ∀ j, AnalyticEverywhere (f j)) : Nm fun j => rf (nB f) (nS f) (f j) := by
  have s := normalFrameMatrix_isSymm (a none)
  have p := h.2.1
  have q := h.2.2
  refine ⟨fun z => ⟨?_, fun j => ?_⟩, (reframe_apply_zero _ _).trans_ne p, ?_, ?_⟩
  · simp only [rf, mulVec_neg, neg_dotProduct_neg, (h.1 _).1]
  · simp only [rf, mulVec_neg, neg_dotProduct_neg, (h.1 _).2, mul_neg]
  · have : (nN fun j => rf (nB f) (nS f) (f j)) = nN f * nB f := Matrix.ext fun j k => congrFun (gradient_reframe (a _) _ s) k
    beta_reduce
    rw [this, reframe_apply_zero, nB, Matrix.mul_smul, mul_adjugate, smul_smul]
    congr 1; field_simp
  · beta_reduce
    rw [hessian_reframe (a _) _ s, nS, smul_smul, mul_neg, mul_inv_cancel₀ (mul_ne_zero two_ne_zero p), neg_one_smul, neg_add_cancel]
theorem Nm.dm (h : Nm f) (a : ∀ j, AnalyticEverywhere (f j)) : AH.ThetaFrameMatrixD f = 1 ∧ AH.ThetaFrameMatrixQ (f none) = 0 := by
  have e : ∀ k, pd k (f none) 0 = 0 := congrFun (gr_even (a _) fun z => (h.1 z).1)
  have p := h.2.1
  constructor <;> ext j k
  · have : pd k (f (some j)) 0 = f none 0 * (1 : Mat ℂ g) j k := congrFun (congrFun h.2.2.1 j) k
    simp only [AH.ThetaFrameMatrixD, of_apply, e, this]; field_simp; ring
  · have : pd j (pd k (f none)) 0 = 0 := congrFun (congrFun h.2.2.2 j) k
    simp [AH.ThetaFrameMatrixQ, e, this]
end
theorem rowCombination_reframe (r) (θ : κ → (Fin g → ℂ) → ℂ) (B S) : fj r (fun i => rf B S (θ i)) = fun j => rf B S (fj r θ j) := by
  funext j z
  simp only [fj, rf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem rowCombination_reindex {κ' : Type} [Fintype κ'] (β : κ' ≃ κ) (r) (θ : κ → (Fin g → ℂ) → ℂ) :
    fj (fun j b => r j (β b)) (fun b => θ (β b)) = fj r θ := funext fun j => funext fun z => β.sum_comp fun i => r j i * θ i z
theorem eval_mul {Q : MP κ ℂ} {e} (h : Q.IsHomogeneous e) (a : ℂ) (x : κ → ℂ) :
    MvPolynomial.eval (fun i => a * x i) Q = a ^ e * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = e := by
    rw [← h (MvPolynomial.mem_support_iff.mp hd), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; rfl
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

variable {Φ : Raw K₀ n g} {Z : Lin n g} {β : Φ.ι ≃ CharacteristicVector₂ (g + g)} {τ τ' : Fin n → ℂ} {r : Option (Fin g) → Φ.ι → ℂ}
theorem Fib.on (h : Fib Φ Z β τ) (B S) : TakesValuesInCone (It (Z τ)) fun b => rf B S (Φ.θ (β.symm b) τ) := by
  refine ⟨fun b => analyticEverywhere_reframe (h.an _) _ _, fun F hF => ⟨hF.1, fun z => ?_⟩⟩
  obtain ⟨x, a, e⟩ := h.val (B *ᵥ z)
  obtain ⟨d, hd⟩ := hF.1
  simp only [rf, fun i => (e i).1, Equiv.apply_symm_apply, ← mul_assoc]
  rw [eval_mul hd]
  exact mul_eq_zero_of_right _ (hF.2 x)
theorem Fib.smt (T : TorusRow) (h : Fib Φ Z β τ) (B S) : Smt (It (Z τ)) g fun b => rf B S (Φ.θ (β.symm b) τ) 0 := by
  refine ((T g _ h.sieg).2.1 _ ⟨fun e => ?_, fun F hF => ((h.on B S).2 F hF).2 0⟩).1
  obtain ⟨i, hi⟩ := h.zero.1
  exact hi (by simpa [reframe_apply_zero] using congrFun e (β i))
theorem Fib.it (T : TorusRow) (h : Fib Φ Z β τ) (h' : Fib Φ Z β τ') (σ : ℂ ≃+* ℂ) (z : σ (ee (1 / 8)) = ee (1 / 8))
    (e : ∀ i, σ (Φ.θ i τ 0) = Φ.θ i τ' 0) : MvPolynomial.map σ.toRingHom '' It (Z τ) = It (Z τ') := by
  obtain ⟨ν, a, b⟩ := h.zero.2
  obtain ⟨ν', -, b'⟩ := h'.zero.2
  refine (T g _ h.sieg).2.2 σ _ (ν' / σ ν) h'.sieg z (funext fun c => ?_)
  have p := e (β.symm c)
  have q : σ ν ≠ 0 := by simpa using a
  rw [b, b', map_mul, Equiv.apply_symm_apply] at p
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination p
def nθ (r : Option (Fin g) → κ → ℂ) (θ : κ → (Fin g → ℂ) → ℂ) (i : κ) := rf (nB (fj r θ)) (nS (fj r θ)) (θ i)
theorem isNormal_jet_normalizedTheta {r} {θ : κ → (Fin g → ℂ) → ℂ} (a : ∀ i, AnalyticEverywhere (θ i)) (s : NormalFrameCondition (fj r θ)) : Nm (fj r (nθ r θ)) :=
  (rowCombination_reframe r θ _ _).symm ▸ s.nm fun _ => analyticEverywhere_sum_mul a _
theorem Fib.eqv (T : TorusRow) (h : Fib Φ Z β τ) (h' : Fib Φ Z β τ') (σ : ℂ ≃+* ℂ) (z : σ (ee (1 / 8)) = ee (1 / 8))
    (e : ∀ i, σ (Φ.θ i τ 0) = Φ.θ i τ' 0) (hr : ∀ j i, σ (r j i) = r j i) (s : NormalFrameCondition (fj r (Φ.θ · τ))) (s' : NormalFrameCondition (fj r (Φ.θ · τ'))) (i k l) :
    σ (gr (nθ r (Φ.θ · τ) i) k) = gr (nθ r (Φ.θ · τ') i) k ∧ σ (HessianAtOrigin (nθ r (Φ.θ · τ) i) k l) = HessianAtOrigin (nθ r (Φ.θ · τ') i) k l := by
  have := uni (r := fun j b => r j (β.symm b)) σ.toRingHom (h.it T h' σ z e).ge (h.on _ _) (h'.on _ _) (h'.smt T _ _)
    ((rowCombination_reindex β.symm r (nθ r (Φ.θ · τ))).symm ▸ isNormal_jet_normalizedTheta h.an s) ((rowCombination_reindex β.symm r (nθ r (Φ.θ · τ'))).symm ▸ isNormal_jet_normalizedTheta h'.an s')
    (fun j b => hr j _) (fun b => by rw [reframe_apply_zero, reframe_apply_zero]; exact e _) k l
  obtain ⟨b, rfl⟩ := β.symm.surjective i
  exact ⟨this.1 b, this.2 b⟩
theorem Fib.sv (T : TorusRow) (h : Fib Φ Z β τ) (h' : Fib Φ Z β τ') (e : ∀ i, Φ.θ i τ 0 = Φ.θ i τ' 0) (s : NormalFrameCondition (fj r (Φ.θ · τ)))
    (p : Par (fj r (Φ.θ · τ'))) : NormalFrameCondition (fj r (Φ.θ · τ')) := by
  have o : ∀ f : (Fin g → ℂ) → ℂ, rf 1 0 f = f := fun f => funext fun z => by simp [rf]
  have i : It (Z τ) = It (Z τ') := ((Set.image_congr fun F _ => MvPolynomial.map_id F).trans (Set.image_id' _)).symm.trans (h.it T h' (.refl ℂ) rfl e)
  have a := h.on 1 0
  have a' := h'.on 1 0
  rw [← i] at a'
  have b := h.smt T 1 0
  simp only [o] at a a' b
  refine ⟨p, by simpa only [fj, e] using s.2.1, ?_⟩
  have := TakesValuesInCone.det (r := fun j b => r j (β.symm b)) a a' b
  rw [rowCombination_reindex β.symm r (Φ.θ · τ), rowCombination_reindex β.symm r (Φ.θ · τ')] at this
  exact this s.1 p s.2.1 s.2.2 (fun b => (e _).symm) fun v hv => h'.imm v fun i => by simpa using hv (β i)

open MvPolynomial in
theorem generic {J : Type} [Finite J] (c : J → κ → ℂ) (U : J → κ → Fin g → ℂ) (hc : ∀ t, ∃ i, c t i ≠ 0)
    (hU : ∀ t v, (∀ i, U t i ⬝ᵥ v = 0) → v = 0) : ∃ s : Option (Fin g) → κ → K₀, ∀ t, ∑ i, s none i * c t i ≠ 0 ∧
      (of fun j k => ∑ i, s (some j) i * U t i k).det ≠ 0 := by
  classical
  cases nonempty_fintype J
  let p : J → MP (Option (Fin g) × κ) ℂ := fun t => (∑ i, X (none, i) * C (c t i)) * (of fun j k => ∑ i, X (some j, i) * C (U t i k)).det
  have e : ∀ t x, eval x (p t) = (∑ i, x (none, i) * c t i) * (of fun j k => ∑ i, x (some j, i) * U t i k).det := fun t x => by
    simp only [p, map_mul, RingHom.map_det]
    congr 1
    · simp
    · congr 1; ext; simp
  have h : ∏ t, p t ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ h => by
    obtain ⟨i, hi⟩ := hc t
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (toLin' (of (U t))) (LinearMap.ker_eq_bot'.2 fun v hv => hU t v (congrFun hv))
    have m : LinearMap.toMatrix' L * of (U t) = 1 := by
      rw [← LinearMap.toMatrix'_id, ← hL, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
    have := e t fun x => x.1.elim (Pi.single (M := fun _ => ℂ) i 1 x.2) fun j => LinearMap.toMatrix' L j x.2
    rw [h, map_zero] at this
    change _ = _ * (LinearMap.toMatrix' L * of (U t)).det at this
    simp [m, Pi.single_apply, hi.symm] at this
  by_contra! H
  refine h (funext_set (fun _ => (K₀ : Set ℂ)) (fun _ => Set.infinite_of_injective_forall_mem Nat.cast_injective (natCast_mem K₀)) fun x hx => ?_)
  obtain ⟨t, ht⟩ := H fun j i => ⟨x (j, i), hx _ trivial⟩
  rw [map_prod, map_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  rw [e, mul_eq_zero, or_iff_not_imp_left]
  exact ht

end MumfordTateTateForms.LG.LevelRing.J
