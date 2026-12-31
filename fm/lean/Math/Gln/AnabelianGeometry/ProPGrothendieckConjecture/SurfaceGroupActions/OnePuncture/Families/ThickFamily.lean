import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LeadingTermStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix MvPowerSeries
open scoped Classical
theorem thickFamily_Gt_smul_of_ne_zero {C n : Type} [Field C] [Fintype n] [DecidableEq n] {g m : ℕ} {Y : Fin g ⊕ Fin g → Matrix n n C} {c : C} (c0 : c ≠ 0) (h : IsGoodMatrixTuple m Y) : IsGoodMatrixTuple m (c • Y) := by
  obtain ⟨a, b, ⟨k, d⟩, e⟩ := h
  refine ⟨?_, fun Z u => b Z fun k => smul_right_injective _ c0 (by simpa using u k), ⟨k, by simp [c0, d]⟩, fun l ξ u => ?_⟩
  · rw [← smul_zero (c * c), ← a]
    simp only [mu, Finset.smul_sum, Pi.smul_apply, smul_mul_smul_comm, smul_sub]
  have r : ∀ x : Fin g ⊕ Fin g → C, ∑ k, (c⁻¹ • x) k • du (c • Y) ξ k = ∑ k, x k • du Y (c⁻¹ • ξ) k := fun x => Finset.sum_congr rfl fun k _ => by
    ext i j
    · show c⁻¹ * x k * (c * Y k i j) = x k * Y k i j; field_simp
    · show c⁻¹ * x k * ξ k i j = x k * (c⁻¹ * ξ k i j); ring
  obtain ⟨Z, s, v⟩ := e l (c⁻¹ • ξ) fun x y w => by
    rw [← r, ← r]
    refine u _ _ ?_
    rw [← smul_zero (c⁻¹ * c⁻¹), ← w]
    simp only [mu, Finset.smul_sum, Pi.smul_apply, smul_mul_smul_comm, smul_sub]
  refine ⟨Z, c • s, fun k => ?_⟩
  rw [← smul_inv_smul₀ c0 (ξ k), show c⁻¹ • ξ k = _ from v k]
  simp [smul_sub, smul_add, ← diagonal_smul]
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ τ n : Type} [Fintype n] [DecidableEq n]
theorem continuous_seriesRep_ext_generators {φ ψ : X.Q →* Matrix n n (PS p σ)} (a : ∀ k l I, Continuous fun q => φ q k l I) (b : ∀ k l I, Continuous fun q => ψ q k l I) (h : ∀ i, φ (X.z i) = ψ (X.z i)) : φ = ψ := by
  refine MonoidHom.ext (mem_closed_submonoid_of_generators₂ X.pro X.fr (φ.eqLocusM ψ) ?_ h)
  rw [show (φ.eqLocusM ψ : Set X.Q) = ⋂ k, ⋂ l, ⋂ I, {q | φ q k l I = ψ q k l I} from Set.ext fun q => by
    simp only [Set.mem_iInter]; exact ⟨fun u k l I => by rw [Set.mem_ofPred_eq, show φ q = ψ q from u], fun u => Matrix.ext fun k l => funext (u k l)⟩]
  exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun I => isClosed_eq (a k l I) (b k l I)
theorem coeff_eq_embDomain_of_killCompl_generators (e : σ ↪ τ) {φ : X.Q →* Matrix n n (PS p τ)} {ψ : X.Q →* Matrix n n (PS p σ)} (a : IsIntegralFamily₂ φ) (b : ∀ k l I, Continuous fun q => ψ q k l I)
    (h : ∀ i k l, killCompl e (φ (X.z i) k l) = ψ (X.z i) k l) (q k l I) : ψ q k l I = φ q k l (I.embDomain e) := by
  have := continuous_seriesRep_ext_generators (φ := (killCompl e).toRingHom.mapMatrix.toMonoidHom.comp φ) (fun k l I => (a k l (I.embDomain e)).1) b fun i => Matrix.ext (h i)
  rw [← this]; rfl
theorem exists_thickFamily (rp : FamiliesFromGenerators₂) [Finite σ] {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) : ∃ ρ', IsGeneratorMovedFamily ρ ρ' := by
  let α i : Matrix n n (PS p (σ ⊕ X.I × n × n)) := .of fun k l => rename (Function.Embedding.inl) (ρ (X.z i) k l) + MvPowerSeries.X (.inr (i, k, l))
  have z : ∀ i k l, killCompl .inl (α i k l) = ρ (X.z i) k l := fun i k l => by
    simp only [α, of_apply, map_add, killCompl_rename_app]; rw [killCompl_X_eq_zero (by simp), add_zero]
  have o : ∀ i k l I, (∀ J : σ →₀ ℕ, I ≠ J.mapDomain .inl) → α i k l I = if I = .single (.inr (i, k, l)) 1 then 1 else 0 := fun i k l I h => by
    show coeff I (rename _ _ + MvPowerSeries.X _ : PS p _) = _
    rw [map_add, coeff_rename_eq_zero (⇑(Function.Embedding.inl : σ ↪ σ ⊕ X.I × n × n)) _ (x := I) fun ⟨J, u⟩ => h J u.symm, zero_add, coeff_X]
  have w : ∀ i k l (J : σ →₀ ℕ), α i k l (J.mapDomain .inl) = ρ (X.z i) k l J := fun i k l J => by
    rw [← z]; exact congrArg _ (Finsupp.embDomain_eq_mapDomain .inl J).symm
  obtain ⟨ρ', ⟨a, b⟩, -⟩ := rp.1 p X _ n α fun i k l I => ⟨by
    by_cases h : ∀ J : σ →₀ ℕ, I ≠ J.mapDomain .inl
    · rw [o i k l I h]; split_ifs <;> simp
    · obtain ⟨J, rfl⟩ : ∃ J : σ →₀ ℕ, I = J.mapDomain .inl := by simpa using h
      rw [w]; exact ((f k l J).2 _).1, by
    convert ((f k l 0).2 (X.z i)).2 using 2
    show α i k l 0 - _ = ρ _ k l 0 - _
    rw [← w, Finsupp.mapDomain_zero]
    congr 1
    show constantCoeff _ = constantCoeff _
    simp [one_apply, apply_ite]⟩
  have c : ∀ i, ρ' (X.z i) = α i := congrFun b
  exact ⟨ρ', a, fun q k l I => (coeff_eq_embDomain_of_killCompl_generators .inl a (fun k l I => (f k l I).1) (fun i => c i ▸ z i) q k l I).trans (congrArg _ (Finsupp.embDomain_eq_mapDomain .inl I)), fun i => c i ▸ o i⟩
omit [Fintype n] in
theorem one_matrix_constantCoeff_apply (k l : n) : (1 : Matrix n n (PS p σ)) k l 0 = if k = l then 1 else 0 := by
  show constantCoeff _ = _
  simp [one_apply, apply_ite]
omit [Fintype n] [DecidableEq n] in
theorem matrix_emptySeries_ext_constantCoeff {a b : Matrix n n (PS p Empty)} (h : ∀ k l, a k l 0 = b k l 0) : a = b := Matrix.ext fun k l => funext fun I => by rw [Subsingleton.elim I 0, h]
theorem exists_point_mem_thickFamily (rp : FamiliesFromGenerators₂) [Finite σ] [Nonempty n] {ρ : X.Q →* Matrix n n (PS p σ)} {ρ' ρ1} (f : IsIntegralFamily₂ ρ) (h : IsGeneratorMovedFamily ρ ρ') (f1 : IsIntegralFamily₂ ρ1) : ∃ t, IsSpecialisationAt ρ' t ρ1 := by
  let t : σ ⊕ X.I × n × n → ℂ_[p] := Sum.elim 0 fun x => ρ1 (X.z x.1) x.2.1 x.2.2 0 - ρ (X.z x.1) x.2.1 x.2.2 0
  obtain ⟨ρ2, a, b⟩ := (rp.2 p X _ n ρ' h.1).2.2.2.2.2 t fun
    | .inl _ => by simp [t]
    | .inr (i, k, l) => by
      have := IsUltrametricDist.norm_add_le_max ((ρ1 (X.z i) - 1) k l 0) (-(ρ (X.z i) - 1) k l 0)
      rw [norm_neg] at this
      refine (congrArg norm ?_).trans_lt (this.trans_lt (max_lt ((f1 k l 0).2 _).2 ((f k l 0).2 _).2))
      show _ = (ρ1 _ k l 0 - (1 : Matrix n n (PS p Empty)) k l 0) + -(ρ _ k l 0 - (1 : Matrix n n (PS p σ)) k l 0)
      rw [one_matrix_constantCoeff_apply, one_matrix_constantCoeff_apply]; simp [t]
  refine ⟨t, continuous_seriesRep_ext_generators (fun k l I => (b k l I).1) (fun k l I => (f1 k l I).1) (fun i => matrix_emptySeries_ext_constantCoeff fun k l => ?_) ▸ a⟩
  have u : ∀ J : σ →₀ ℕ, Finsupp.single (Sum.inr (i, k, l)) 1 ≠ J.mapDomain .inl := fun J e => by
    simpa [Finsupp.mapDomain_of_notMem_range] using DFunLike.congr_fun e (.inr (i, k, l))
  refine ((a.2 _ k l).unique (hasSum_sum_of_ne_finset_zero (s := {0, .single (.inr (i, k, l)) 1}) fun I m => ?_)).trans ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at m
    by_cases v : ∀ J : σ →₀ ℕ, I ≠ J.mapDomain .inl
    · rw [h.2.2 i k l I v, if_neg m.2, zero_mul]
    obtain ⟨J, rfl⟩ : ∃ J : σ →₀ ℕ, I = J.mapDomain .inl := by simpa using v
    obtain ⟨s, w⟩ := Finsupp.support_nonempty_iff.2 fun e : J = 0 => m.1 (by rw [e, Finsupp.mapDomain_zero])
    rw [Finsupp.prod_mapDomain_index_inj Sum.inl_injective, Finsupp.prod, Finset.prod_eq_zero w (zero_pow (Finsupp.mem_support_iff.1 w)), mul_zero]
  · rw [Finset.sum_pair (by simpa using (u 0).symm), h.2.2 i k l _ u, if_pos rfl, show ρ' (X.z i) k l 0 = ρ (X.z i) k l 0 by rw [h.2.1, Finsupp.mapDomain_zero]]
    simp [t]
theorem thickFamily_GD_of_RP_C4_C5_LD_ID : FamiliesFromGenerators₂ → C4 → C5 → OneParameterFamilyStatement → GoodFamilyIdentityPrinciple → MovedGeneratorFamilyGood := by
  intro rp c4 c5 ld id p _ X σ n _ _ _ _ ρ f
  refine ⟨exists_thickFamily rp f, fun M ρ' i n3 tk => ?_⟩
  obtain ⟨m, m1, m2, c⟩ := c5 p X M
  obtain ⟨Y, y⟩ := c4 p n M.C.g m M.C.sf.1 m1 m2 n3
  obtain ⟨B, b⟩ := (Set.finite_range fun x : _ × n × n => ‖Y x.1 x.2.1 x.2.2‖).bddAbove
  obtain ⟨s, s1⟩ := NormedField.exists_lt_norm ℂ_[p] (max B 0)
  have s0 : 0 < ‖s‖ := (le_max_right _ _).trans_lt s1
  let Z := (s⁻¹ • Y) ∘ M.e.symm
  have z : IsGoodMatrixTuple m (Z ∘ M.e) := by simpa [Z, Function.comp_assoc] using thickFamily_Gt_smul_of_ne_zero (inv_ne_zero (norm_pos_iff.1 s0)) y
  let β j : Matrix n n (PS p Unit) := 1 + .of fun k l => monomial (.single () 1) (Z j k l)
  have e : ∀ j k l I, β j k l I = (if I = 0 then if k = l then 1 else 0 else 0) + if I = .single () 1 then Z j k l else 0 := fun j k l I => by
    show coeff I (_ + monomial _ _ : PS p _) = _
    rw [map_add, coeff_monomial, one_apply]
    congr 1
    split_ifs <;> simp [coeff_one, *]
  have u : Finsupp.single () 1 ≠ 0 := by simp
  obtain ⟨α, ⟨a, d⟩, -⟩ := rp.1 p X _ n β fun j k l I => ⟨by
    rw [e]
    by_cases h : I = 0
    · rw [h, if_pos rfl, if_neg u.symm]; split_ifs <;> simp
    rw [if_neg h, zero_add]
    split_ifs
    · show ‖s⁻¹ * _‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_one₀ s0]
      exact (b ⟨(_, k, l), rfl⟩).trans ((le_max_left _ _).trans s1.le)
    simp, by
    show ‖β j k l 0 - _‖ < 1
    rw [e, one_matrix_constantCoeff_apply, if_pos rfl, if_neg u.symm]; simp⟩
  have d' : ∀ j, α (X.z j) = β j := congrFun d
  have h1 : ∀ q k l, (α q - 1) k l 0 = 0 := fun q k l => by
    have := coeff_eq_embDomain_of_killCompl_generators (X := X) (n := n) (.ofIsEmpty : Empty ↪ Unit) (ψ := 1) a (fun _ _ _ => continuous_const) (fun j k l => funext fun I => by
      rw [Subsingleton.elim I 0, d']
      show β j k l (Finsupp.embDomain _ 0) = (1 : Matrix n n (PS p Empty)) k l 0
      rw [Finsupp.embDomain_zero, e, one_matrix_constantCoeff_apply, if_pos rfl, if_neg u.symm, add_zero]) q k l 0
    show α q k l 0 - _ = 0
    rw [Finsupp.embDomain_zero] at this
    rw [← this, one_matrix_constantCoeff_apply]; exact sub_eq_zero.2 (one_matrix_constantCoeff_apply k l)
  have h2 : M.IsGoodMomentZeroPoint i fun k => of fun l m => α (X.z k) l m (.single () 1) := by
    convert c n i Z z using 2 with j
    ext k l
    rw [of_apply, d', e, if_neg u, if_pos rfl, zero_add]
  obtain ⟨t, ρ1, a1, g1⟩ := (id p X _ n α a M i 0).2 (ld p X M n α i a h1 h2)
  obtain ⟨ρ2, a2, f2⟩ := (rp.2 p X _ n α a).2.2.2.2.2 t a1.1
  obtain rfl : ρ1 = ρ2 := MonoidHom.ext fun q => matrix_emptySeries_ext_constantCoeff fun k l => (a1.2 q k l).unique (a2.2 q k l)
  obtain ⟨t', a'⟩ := exists_point_mem_thickFamily rp f tk f2
  exact (id p X _ n ρ' tk.1 M i t').1 _ a' g1
end ProPGrothendieck.SurfaceGroupOuterActions.K
