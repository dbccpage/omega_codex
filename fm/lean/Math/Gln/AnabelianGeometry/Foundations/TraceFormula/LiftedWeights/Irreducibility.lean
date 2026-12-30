import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Value
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part03
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedSumLemmas
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem invariant_eq_bot_or_top_of_irreducible_charpoly {A : Matrix (Fin k) (Fin k) K} (h : Irreducible A.charpoly) (Y : Submodule K (Fin k → K)) (hY : ∀ v ∈ Y, toLin' A v ∈ Y) : Y = ⊥ ∨ Y = ⊤ := by
  have e : ∀ (p : K[X]) (v : Y), (aeval ((toLin' A).restrict hY) p v : Fin k → K) = aeval A p *ᵥ v := fun p => by
    induction p using Polynomial.induction_on with
    | C a => intro v; simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
    | add a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, add_mulVec, Submodule.coe_add, ha, hb]
    | monomial n a ih => intro v; rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval A), aeval_X, aeval_X, ← mulVec_mulVec, Module.End.mul_apply, ih]; rfl
  rcases h.isCoprime_or_dvd ((toLin' A).restrict hY).charpoly with ⟨a, b, c⟩ | c
  · refine .inl (eq_bot_iff.2 fun v hv => ?_)
    have := e (b * ((toLin' A).restrict hY).charpoly) ⟨v, hv⟩
    rw [map_mul, LinearMap.aeval_self_charpoly, eq_sub_of_add_eq' c] at this
    simpa [aeval_self_charpoly] using this.symm
  · have := natDegree_le_of_dvd c (LinearMap.charpoly_monic _).ne_zero
    rw [LinearMap.charpoly_natDegree, charpoly_natDegree_eq_dim, ← Module.finrank_fintype_fun_eq_card K] at this
    exact .inr (Submodule.eq_top_of_finrank_eq (le_antisymm Y.finrank_le this))

variable {X : Ce ka K}
theorem irreducible_of_map_eq_charpoly_nm (h : E0) (hX : X.IsValidConstantExtension) {δ : G X (k + 1)} (hm : minpoly X.L (TwistedNorm₃ X δ).val = (TwistedNorm₃ X δ).val.charpoly)
    (H : ∀ Y : Submodule X.L (Fin (k + 1) → X.L), (∀ v ∈ Y, δ.val *ᵥ (X.θ ∘ v) ∈ Y) → Y = ⊥ ∨ Y = ⊤) (Q : K[X]) (hQ : Q.map (algebraMap K X.L) = (TwistedNorm₃ X δ).val.charpoly) :
    Irreducible Q := by
  have e0 : δ.val * MatrixTwistHom X (TwistedNorm₃ X δ).val = (TwistedNorm₃ X δ).val * δ.val := by
    have := (mul_map_nm_eq_and_nm_map_comm (τ := tg X) X.n δ).1
    rw [tg_iterate_n_eq_self h hX] at this
    exact congrArg Units.val this
  generalize (TwistedNorm₃ X δ).val = A at *
  have q0 : Q ≠ 0 := by rintro rfl; exact A.charpoly_monic.ne_zero (by simpa using hQ.symm)
  have e1 : ∀ a b : K[X], Q = a * b → aeval A (a.map (algebraMap K X.L)) = 0 → IsUnit b := fun a b e z => by
    have := minpoly.dvd _ _ z
    rw [hm, ← hQ, map_dvd_map', e] at this
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (left_ne_zero_of_mul (e ▸ q0))).1 (by rwa [mul_one]))
  have e2 : ∀ a : K[X], δ.val * MatrixTwistHom X (aeval A (a.map (algebraMap K X.L))) = aeval A (a.map (algebraMap K X.L)) * δ.val := fun a => by
    induction a using Polynomial.induction_on with
    | C a =>
      rw [map_C, aeval_C, Algebra.commutes]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, algebraMap_matrix_apply]
      split_ifs <;> simp
    | add a b ha hb => simp only [map_add, Polynomial.map_add, mul_add, add_mul, ha, hb]
    | monomial n a ih => rw [pow_succ, ← mul_assoc (C a), Polynomial.map_mul, map_X, map_mul, map_mul, aeval_X, ← mul_assoc, ih, mul_assoc, e0, mul_assoc]
  refine ⟨fun u => ?_, fun a b e => ?_⟩
  · have := natDegree_eq_zero_of_isUnit u
    rw [← natDegree_map (algebraMap K X.L), hQ] at this
    simp at this
  rcases H (LinearMap.ker (toLin' (aeval A (a.map (algebraMap K X.L))))) fun v hv => by
    rw [LinearMap.mem_ker, toLin'_apply] at hv ⊢
    rw [mulVec_mulVec, ← e2, ← mulVec_mulVec]
    refine (congrArg _ (funext fun i => ?_)).trans (mulVec_zero _)
    refine (RingHom.map_mulVec (X.θ : X.L →+* X.L) _ v i).symm.trans ?_
    rw [hv]; simp with c | c
  · refine .inl (e1 b a (e.trans (mul_comm _ _)) (toLin'.map_eq_zero_iff.1 (LinearMap.ext fun v => LinearMap.ker_eq_bot'.1 c _ ?_)))
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, ← map_mul, ← Polynomial.map_mul, ← e, hQ, aeval_self_charpoly, zero_mulVec]
  · exact .inr (e1 a b e (toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 c)))

theorem minpoly_conj_gl (g u : GL (Fin k) K) : minpoly K (g⁻¹ * u * g).val = minpoly K u.val :=
  minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv K (Matrix (Fin k) (Fin k) K) (ConjAct.toConjAct g⁻¹)) u.val

theorem minpoly_eq_charpoly_of_irreducible {A : Matrix (Fin (k + 1)) (Fin (k + 1)) K} (h : Irreducible A.charpoly) : minpoly K A = A.charpoly :=
  (minpoly.eq_of_irreducible_of_monic h A.aeval_self_charpoly A.charpoly_monic).symm

theorem isIntegralAtPlace_of_weight_ne_zero {V : P ka K} {j} {c : GL (Fin k) K} (h : (fp V j c : Om) ≠ 0) : IsIntegralMatrixAtPlace V c := fun a b => by
  obtain ⟨M, e, -⟩ := exists_integral_matrix_of_fp_ne_zero h
  rw [← e]; exact (M a b).2

theorem charpoly_irreducible_of_liftedWeights : E0 → TwistedClassNorms → ClosureApproximationDescent → LiftedWeightFirstClaim → LiftedWeightSecondClaim → IC → BaseChangeAuxiliaryStatement → IR := by
  intro h _ hB ia ib ic id ka K Om _ _ _ _ gen K0 om ψ k F pi T un hK X m D r l Φ hX hD hT hl hΦ ty
  suffices ∀ δ, Sup X (kr l Φ) δ → minpoly X.L (TwistedNorm₃ X δ).val = (TwistedNorm₃ X δ).val.charpoly ∧
      ∀ Y : Submodule X.L (Fin (k + 1) → X.L), (∀ v ∈ Y, δ.val *ᵥ (X.θ ∘ v) ∈ Y) → Y = ⊥ ∨ Y = ⊤ from
    ⟨fun δ s => (this δ s).2, fun δ s => irreducible_of_map_eq_charpoly_nm h hX (this δ s).1 (this δ s).2⟩
  intro δ s
  rcases ty with ⟨⟨hm, ⟨g₀, e0, hP⟩, -⟩, rfl, V, W, j, hj, rfl⟩ | ⟨v, ω, ty⟩
  · obtain ⟨Z, g, hZ, hc⟩ := ia ka K Om gen K0 om ψ k F pi T un hK X m D _ Φ δ g₀ hX hD hT hl hΦ hP s
    have u1 := (localExtensionProperties_of_isUnif h hX (un D.z)).up Z hZ
    obtain ⟨b1, b2⟩ := ib _ _ _ m Z _ _ _ u1 (ne_zero_of_isUnif₁₂ u1) hm (by
      ext a b
      show algebraMap K X.L (g₀.val a b) = _
      simp only [e0, Matrix.smul_apply, Matrix.add_apply, one_apply, lw, of_apply]
      split_ifs <;> simp) hc
    have e1 : (g⁻¹ * TwistedNorm₃ X δ * g).val.charpoly = (TwistedNorm₃ X δ).val.charpoly := by simp
    rw [e1] at b1 b2
    refine ⟨?_, fun Y hY => by_contra fun e => ?_⟩
    · rw [← b1, minpoly_conj_gl]
    obtain ⟨W', -, H⟩ := hΦ
    obtain ⟨g, hg, h0⟩ := s
    obtain ⟨a, a1, h0⟩ := exists_fj_ne_zero_of_kr_cons_ne_zero h0
    obtain ⟨b, b1, h0⟩ := exists_fj_ne_zero_of_kr_cons_ne_zero h0
    have k1 : ∀ U, ((Pi.mulSingle W b.out)⁻¹ * ((Pi.mulSingle V a.out)⁻¹ * (g⁻¹ * cst δ * tf X g)) : ExtendedMatrixFamily X (k + 1)) U ∈ Kx (k + 1) U := fun U => by
      obtain ⟨x, hx, -⟩ := ((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 U).1
      have := centralShift_mul_mem_integralGL h hB hX (by omega) hD H (isAdelicFamily_mulSingle_inv_mul (isAdelicFamily_mulSingle_inv_mul (ad_inv_mul_cst_mul_tf h hX (by omega) hg δ) _ _) _ _) h0 hx
      rwa [show CentralShiftAtPlace D 0 x = 1 by simp [CentralShiftAtPlace], inclusion_scalar_one, one_mul] at this
    generalize hu : ((Pi.mulSingle W b.out)⁻¹ * ((Pi.mulSingle V a.out)⁻¹ * (g⁻¹ * cst δ * tf X g)) : ExtendedMatrixFamily X (k + 1)) = u at k1
    rw [inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul] at hu
    rw [fj, if_pos hj.le] at a1
    rw [← fj_biinvariant (inv_mem (k1 W)) (k1 W), fj, if_neg (by omega), neg_neg] at b1
    obtain ⟨Q, q1, q2⟩ := ic ka K X ℚ (k + 1) hX (by omega) g δ _ W Y (isIntegralAtPlace_of_weight_ne_zero b1) (fun t ht => by simpa only [zpow_one] using (exists_integral_matrix_of_fp_ne_zero b1).choose_spec.2 t ht)
      (fun U => by
        have : (Pi.mulSingle W b.out * u * Pi.mulSingle W ((u W)⁻¹ * b.out * u W)⁻¹ : ExtendedMatrixFamily X (k + 1)) U = u U := by
          by_cases e : U = W
          · subst e; simp [mul_assoc]
          · simp [e]
        rw [hu, mul_assoc, Pi.mul_apply, this]
        refine isIntegralAtPlace_mul ?_ (mem_kx_iff_isIntegralAtPlace.1 (k1 U)).1
        by_cases e : U = V
        · subst e; simpa using isIntegralAtPlace_of_weight_ne_zero a1
        · simpa [e] using (mem_kx_iff_isIntegralAtPlace.1 (one_mem (Kx (k + 1) U))).1) hY (fun c => e (.inl c)) fun c => e (.inr c)
    exact q1 (b2 Q q2)
  · have := id ka K Om gen K0 om ψ k F pi T un hK X m D v ω r l Φ δ hX hD hT hl hΦ ty s
    refine ⟨minpoly_eq_charpoly_of_irreducible this, fun Y hY => invariant_eq_bot_or_top_of_irreducible_charpoly this Y fun v hv => ?_⟩
    rw [toLin'_apply, nm_mulVec_eq_iterate h hX]; exact Set.MapsTo.iterate (s := (Y : Set (Fin (k + 1) → X.L))) (fun v hv => hY v hv) _ hv
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
