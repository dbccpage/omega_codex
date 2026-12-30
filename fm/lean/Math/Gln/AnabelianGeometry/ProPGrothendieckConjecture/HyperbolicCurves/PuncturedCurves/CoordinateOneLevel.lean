import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.TreeNontrivial
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.Norm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.NodalCurveReduction
theorem u1_st {A : Type} [Field A] (W : ValuationSubring A) (τ : A →+* A) (z : A) (h : ∀ w, w = z ∨ w = z⁻¹ → w ∈ W → W.valuation (τ w - w) < 1) : τ z ∈ W ↔ z ∈ W := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => by simpa using add_mem ((W.valuation_le_one_iff _).1 (h z (.inl rfl) m).le) m⟩
  have a : W.valuation z⁻¹ < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr (by rwa [inv_inv]))
  have b := W.valuation.map_add_lt (h _ (.inr rfl) ((W.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at b
  exact b.elim (fun e => n (e ▸ zero_mem _)) (· m)
theorem u1_cm {A B : Type} [Field A] [Field B] (W : ValuationSubring B) (j : A →+* B) (z : A) : (W.comap j).valuation z < 1 ↔ W.valuation (j z) < 1 := by
  simp [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
theorem u1_et {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (M : CoordinatisedFunctionField k) [IsGalois (RatFunc k) M.F] (P : M.FunctionFieldPlace)
    (h : ∀ γ : M.F ≃ₐ[RatFunc k] M.F, (∀ z, γ z ∈ P.1 ↔ z ∈ P.1) → γ = 1) : CoordinatisedFunctionField.e P = 1 := by
  classical
  obtain ⟨n1, n2⟩ := functionAndNormValues k M
  obtain ⟨f, e, -⟩ := n2 (CoordinatisedFunctionField.xp P)
  have c : ∀ (γ : M.F ≃ₐ[RatFunc k] M.F) a, γ (M.κ a) = M.κ a := fun γ => (γ.restrictScalars k).commutes
  have x : ∀ γ : M.F ≃ₐ[RatFunc k] M.F, γ M.x = M.x := fun γ => γ.commutes _
  let φ : (M.F ≃ₐ[RatFunc k] M.F) → M.FunctionFieldPlace := fun γ => ⟨P.1.comap (γ : M.F →+* M.F), fun a => show γ (M.κ a) ∈ P.1 from (c γ a).symm ▸ P.2.1 a, fun e => P.2.2 (top_unique fun z _ => by
    have : γ (γ.symm z) ∈ P.1 := e.ge (ValuationSubring.mem_top (γ.symm z))
    rwa [γ.apply_symm_apply] at this)⟩
  have i : Function.Injective φ := fun γ γ' e => eq_of_mul_inv_eq_one (h _ fun z => by
    have : γ (γ'.symm z) ∈ P.1 ↔ γ' (γ'.symm z) ∈ P.1 := SetLike.ext_iff.1 (congrArg Subtype.val e) (γ'.symm z)
    rwa [γ'.apply_symm_apply] at this)
  have m : ∀ γ, φ γ ∈ f.toFinset := fun γ => f.mem_toFinset.2 (by
    have a : M.x ∈ (φ γ).1 ↔ M.x ∈ P.1 := show γ M.x ∈ P.1 ↔ _ by rw [x]
    have b : ∀ a, (φ γ).1.valuation (M.x - M.κ a) < 1 ↔ P.1.valuation (M.x - M.κ a) < 1 := fun a => (u1_cm _ _ _).trans (by
      rw [show (γ : M.F →+* M.F) (M.x - M.κ a) = γ (M.x - M.κ a) from rfl, map_sub, x, c])
    simp only [Set.mem_ofPred_eq, CoordinatisedFunctionField.xp, CoordinatisedFunctionField.ev, a, b])
  have l := Finset.card_le_card_of_injOn (s := Finset.univ) φ (fun γ _ => m γ) i.injOn
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at l
  have e : ∑ Q ∈ f.toFinset, CoordinatisedFunctionField.e Q = M.deg := (finsum_mem_eq_finite_toFinset_sum _ f).symm.trans e
  refine (((Finset.sum_eq_sum_iff_of_le (f := fun _ => (1 : ℤ)) fun Q _ => (n1 Q).2.1).1 (le_antisymm (Finset.sum_le_sum fun Q _ => (n1 Q).2.1) ?_)) P (f.mem_toFinset.2 rfl)).symm
  rw [e]
  simpa [CoordinatisedFunctionField.deg] using l
section
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω']
def unramifiedOverPuncturedLine (y : Ω') (B : Finset Ω) (z : Ω') : Prop := ∀ W : ValuationSubring Ω', (∀ a, algebraMap Ω Ω' a ∈ W) → ∀ c ∉ B, W.valuation (y - algebraMap Ω Ω' c) < 1 →
  ∀ δ : Ω' ≃+* Ω', (∀ a, δ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a) → δ y = y → (∀ w, δ w ∈ W ↔ w ∈ W) → δ z = z
variable [Algebra (RatFunc Ω) Ω'] [IsScalarTower Ω (RatFunc Ω) Ω'] {y : Ω'} (hy : algebraMap (RatFunc Ω) Ω' RatFunc.X = y)
include hy
theorem algebraMap_ratFunc_mem_subfield₂ (E : Subfield Ω') (a : ∀ a, algebraMap Ω Ω' a ∈ E) (b : y ∈ E) (u : RatFunc Ω) : algebraMap _ Ω' u ∈ E := by
  have : ∀ q : Polynomial Ω, algebraMap (RatFunc Ω) Ω' (algebraMap _ _ q) ∈ E := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, hy, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact mul_mem (a c) (pow_mem b n)
  rw [← u.num_div_denom, map_div₀]
  exact div_mem (this _) (this _)
theorem u1_lin (δ : Ω' ≃+* Ω') (a : ∀ a, δ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a) (b : δ y = y) : ∃ γ : Ω' ≃ₐ[RatFunc Ω] Ω', ∀ z, γ z = δ z :=
  ⟨.ofRingEquiv (f := δ) (algebraMap_ratFunc_mem_subfield₂ hy (RingHom.eqLocusField δ.toRingHom (.id _)) a b), fun _ => rfl⟩
theorem u1_lev [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed Ω'] [Algebra.IsAlgebraic (RatFunc Ω) Ω'] (r1 : R1') (V : ValuationSubring Ω) (q : ∀ n : ℕ, (n : Ω)⁻¹ ∈ V) (B : Finset Ω)
    (hB : ∀ b ∈ B, b ∈ V ∧ ∀ b' ∈ B, V.valuation (b - b') < 1 → b = b') (s : Ω ≃+* Ω) (hs : ∀ a ∈ V, V.valuation (s a - a) < 1) (τ : Ω' ≃+* Ω') (t1 : ∀ a, τ (algebraMap Ω Ω' a) = algebraMap Ω Ω' (s a))
    (t2 : τ y = y) {S : Set Ω'} (fS : S.Finite) (ur : ∀ z ∈ S, unramifiedOverPuncturedLine y B z) (s1 : ∀ z ∈ S, τ z ∈ S ∧ τ.symm z ∈ S) (s2 : ∀ γ : Ω' ≃ₐ[RatFunc Ω] Ω', ∀ z ∈ S, γ z ∈ S) :
    ∃ (g : Ω' ≃ₐ[RatFunc Ω] Ω') (R : ValuationSubring Ω'), (∀ a ∈ V, algebraMap Ω Ω' a ∈ R ∧ ¬ R.valuation (y - algebraMap Ω Ω' a) < 1) ∧ y ∈ R ∧ ∀ z ∈ S,
      (z ∈ R → R.valuation (g (τ z) - z) < 1) ∧ ∀ δ : Ω' ≃ₐ[RatFunc Ω] Ω', g (τ (δ (τ.symm (g.symm (δ.symm z))))) = z := by
  obtain ⟨k, _, π, h⟩ : ∃ (k : Type) (_ : Field k) (π : Ω → k), NodalCurveReduction.IsResidueMap₂ V π := ⟨_, _, _, isResidueMap_residue V⟩
  have := isAlgClosed_of_isResidueMap h
  have := charZero_of_isResidueMap h q
  have := fS.to_subtype
  have := (isGalois_and_compactSpace_of_isAlgClosed (RatFunc Ω) Ω').1
  have gl : ∀ (γ : Ω' ≃ₐ[RatFunc Ω] Ω'), (∀ a, γ (algebraMap Ω Ω' a) = algebraMap Ω Ω' a) ∧ γ y = y := fun γ => ⟨(γ.restrictScalars Ω).commutes, hy ▸ γ.commutes _⟩
  obtain ⟨N, fd, sN, ind⟩ : ∃ N : IntermediateField (RatFunc Ω) Ω', FiniteDimensional (RatFunc Ω) N ∧ S ⊆ N ∧ ∀ E : Subfield Ω', (∀ a, algebraMap Ω Ω' a ∈ E) → y ∈ E → S ⊆ E → ∀ z ∈ N, z ∈ E :=
    ⟨adjoin _ S, finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z, subset_adjoin _ _, fun E a b c => (adjoin_le_iff.2 c : _ ≤ E.toIntermediateField (algebraMap_ratFunc_mem_subfield₂ hy E a b))⟩
  have cN : ∀ a, algebraMap Ω Ω' a ∈ N := fun a => (algebraMap Ω N a).2
  have yN : y ∈ N := hy ▸ N.algebraMap_mem _
  have kp : ∀ σ : Ω' →+* Ω', (∀ a, ∃ b, σ (algebraMap Ω Ω' a) = algebraMap Ω Ω' b) → σ y = y → (∀ z ∈ S, σ z ∈ S) → ∀ z ∈ N, σ z ∈ N := fun σ a b c =>
    ind (N.toSubfield.comap σ) (fun x => let ⟨b, e⟩ := a x; show σ _ ∈ N from e ▸ cN b) (show σ y ∈ N from b.symm ▸ yN) fun z m => sN (c z m)
  have k1 : ∀ z ∈ N, τ z ∈ N := kp τ (fun a => ⟨_, t1 a⟩) t2 fun z m => (s1 z m).1
  have k2 : ∀ z ∈ N, τ.symm z ∈ N := kp τ.symm (fun a => ⟨s.symm a, τ.symm_apply_eq.2 (by rw [t1, s.apply_symm_apply])⟩) (τ.symm_apply_eq.2 t2.symm) fun z m => (s1 z m).2
  have k3 : ∀ γ : Ω' ≃ₐ[RatFunc Ω] Ω', ∀ z ∈ N, γ z ∈ N := fun γ => kp γ (fun a => ⟨_, (gl γ).1 a⟩) (gl γ).2 (s2 γ)
  have : Normal (RatFunc Ω) N := normal_iff_forall_map_le'.2 fun γ => by rintro _ ⟨z, m, rfl⟩; exact k3 γ z m
  have ga : IsGalois (RatFunc Ω) N := {}
  let M : CoordinatisedFunctionField Ω := ⟨N⟩
  have mx : (M.x : N).1 = y := hy
  have : IsGalois (RatFunc Ω) M.F := ga
  have : CharZero N := algebraRat.charZero _
  have := (isGalois_and_compactSpace_of_isAlgClosed N Ω').1
  obtain ⟨R₀, g1, g2⟩ := r1 Ω k V π h M B (fun P o => u1_et M P fun γ e => by
    obtain ⟨W, w⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension (algebraMap N Ω') P.1
    obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := N) W (W.comap (γ.liftNormal Ω' : Ω' →+* Ω')) (SetLike.ext fun z => by
      rw [← w] at e
      exact (e z).symm.trans (iff_of_eq (congrArg (· ∈ W) (γ.liftNormal_commutes Ω' z).symm)))
    obtain ⟨n1, -, n2⟩ := (functionAndNormValues Ω M).1 P
    have l : P.1.valuation (M.x - M.κ (CoordinatisedFunctionField.ev P M.x)) < 1 := by
      rw [← n1.ker _ (sub_mem o.1 (P.2.1 _)), sub_eq_add_neg, ← map_neg, n1.add _ o.1 _ (P.2.1 _), n2, add_neg_cancel]
    rw [← w, u1_cm, map_sub] at l
    let δ := g.restrictScalars (RatFunc Ω) |>.trans (γ.liftNormal Ω')
    refine AlgEquiv.ext fun z => Subtype.ext ((γ.liftNormal_commutes Ω' z).symm.trans ((congrArg _ (g.commutes z).symm).trans
      (ind (RingHom.eqLocusField δ.toRingEquiv.toRingHom (.id _)) (gl δ).1 (gl δ).2 (fun x m => ur x m W (fun a => w.ge (P.2.1 a)) _ o.2 (mx ▸ l) δ.toRingEquiv (gl δ).1 (gl δ).2 hg) z.1 z.2)))) hB
  obtain ⟨R, rfl⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension (algebraMap N Ω') R₀
  obtain ⟨a1, a2⟩ := (g1 _).2 rfl
  simp only [map_zero, map_one, sub_zero, div_one] at a2
  have un : ∀ (W : ValuationSubring N) (z : N), W.valuation z = 1 ↔ z ∈ W ∧ ¬ W.valuation z < 1 := fun W z => by rw [← W.valuation_le_one_iff, not_lt, le_antisymm_iff]
  have st : ∀ γ : Ω' ≃ₐ[RatFunc Ω] Ω', ∀ z ∈ N, γ z ∈ R ↔ z ∈ R := fun γ z m => SetLike.ext_iff.1 ((g1 ((R.comap (γ : Ω' →+* Ω')).comap (algebraMap N Ω'))).1
    ⟨fun a => (iff_of_eq (congrArg (· ∈ R) ((gl γ).1 a))).trans (a1 a), fun a m => by
      have e : (γ : Ω' →+* Ω') (algebraMap N Ω' (M.x - M.κ a)) = algebraMap N Ω' (M.x - M.κ a) := by
        rw [map_sub, map_sub]; exact congrArg₂ _ (γ.commutes _) ((gl γ).1 a)
      have := a2 a m
      simp only [map_zero, map_one, sub_zero, div_one]
      erw [un, u1_cm, ValuationSubring.mem_comap] at this ⊢
      rwa [u1_cm, ValuationSubring.mem_comap, e]⟩) ⟨z, m⟩
  have sm : ∀ γ : Ω' ≃ₐ[RatFunc Ω] Ω', ∀ z ∈ N, R.valuation z < 1 → R.valuation (γ z) < 1 := fun γ z m => by
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, st γ _ (inv_mem m), map_eq_zero]; exact id
  let θ : N ≃+* N :=
    { toFun := fun z => ⟨_, k1 z z.2⟩
      invFun := fun z => ⟨_, k2 z z.2⟩
      left_inv := fun z => Subtype.ext (τ.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (τ.apply_symm_apply z.1)
      map_mul' := fun y z => Subtype.ext (map_mul τ y.1 z.1)
      map_add' := fun y z => Subtype.ext (map_add τ y.1 z.1) }
  obtain ⟨γ, hγ, -⟩ := g2 θ (Subtype.ext ((congrArg τ mx).trans (t2.trans mx.symm))) (fun a => ⟨s a, Subtype.ext (t1 a), (u1_st V s a fun w _ => hs w).symm, hs a⟩) ga
  obtain ⟨g, ig⟩ : ∃ g : Ω' ≃ₐ[RatFunc Ω] Ω', ∀ z ∈ N, z ∈ R → R.valuation (g (τ z) - z) < 1 := ⟨(γ.liftNormal Ω').symm, fun z m r => by
    have := sm (γ.liftNormal Ω').symm _ (sub_mem (k1 z m) (γ ⟨z, m⟩).2) ((u1_cm _ _ _).1 (hγ ⟨z, m⟩ r))
    rwa [map_sub, show (γ.liftNormal Ω').symm (γ ⟨z, m⟩).1 = z from (γ.liftNormal Ω').symm_apply_eq.2 (γ.liftNormal_commutes Ω' ⟨z, m⟩).symm] at this⟩
  have b : ∀ a ∈ V, (y - algebraMap Ω Ω' a) ∈ R ∧ ¬ R.valuation (y - algebraMap Ω Ω' a) < 1 := fun a m => by
    have := (un _ _).1 (a2 a m)
    rw [u1_cm] at this
    exact mx ▸ this
  refine ⟨g, R, fun a m => ⟨(a1 a).2 m, (b a m).2⟩, by simpa using (b 0 (zero_mem _)).1, fun z m => ⟨ig z (sN m), fun δ => ?_⟩⟩
  obtain ⟨c, hc⟩ := u1_lin hy (g.toRingEquiv * τ * δ.toRingEquiv * τ.symm * g.symm.toRingEquiv * δ.symm.toRingEquiv) (fun a => show g (τ (δ (τ.symm (g.symm (δ.symm _))))) = _ by
    rw [(gl _).1, (gl _).1, ← s.apply_symm_apply a, ← t1, τ.symm_apply_apply, (gl _).1, t1, (gl _).1]) (show g (τ (δ (τ.symm (g.symm (δ.symm _))))) = _ by
    rw [(gl _).2, (gl _).2, τ.symm_apply_eq.2 t2.symm, (gl _).2, t2, (gl _).2])
  replace hc : ∀ z, c z = g (τ (δ (τ.symm (g.symm (δ.symm z))))) := hc
  have e := (g2 (.refl _) rfl (fun a => ⟨a, rfl, .rfl, by simp⟩) ga).unique (y₁ := c.restrictNormal N) (y₂ := 1) (fun f r => by
    obtain ⟨w, hw⟩ : ∃ w, τ.symm (g.symm (δ.symm f.1)) = w := ⟨_, rfl⟩
    have wN : w ∈ N := hw ▸ k2 _ (k3 _ _ (k3 _ _ f.2))
    have ew : f.1 = δ (g (τ w)) := by simp [← hw]
    have wR : w ∈ R := (u1_st R ((g : Ω' →+* Ω').comp τ) w fun v o => ig v (o.elim (· ▸ wN) (· ▸ inv_mem wN))).1 ((st δ _ (k3 _ _ (k1 _ wN))).1 (ew ▸ r))
    have := R.valuation.map_sub_lt (sm δ _ (sub_mem (k3 _ _ (k1 _ wN)) wN) (ig w wN wR)) (ig _ (k3 δ _ wN) ((st δ _ wN).2 wR))
    rw [map_sub δ, sub_sub_sub_cancel_right, ← ew, ← hw, ← hc] at this
    rw [u1_cm, map_sub]
    exact (c.restrictNormal_commutes N f).symm ▸ this) (by simp)
  rw [← hc]
  exact (c.restrictNormal_commutes N ⟨z, sN m⟩).symm.trans (by rw [e]; rfl)
end
end ProPGrothendieck.HyperbolicCurves
