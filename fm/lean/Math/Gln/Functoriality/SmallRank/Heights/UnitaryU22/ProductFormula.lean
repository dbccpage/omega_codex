import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem prodF : ProductFormulaCM := LatticeHeightProductFormula.prodF

theorem htU_holds : HtU := by
  intro E _ _ _
  refine ⟨fun Q g v hv => ⟨LatticeHeightProductFormula.archHeightUnitary_pos Q hv, LatticeHeightProductFormula.finiteLatticeHeight_pos g.1 hv⟩, fun Q g v c hc => ?_,
    fun g k v hk => LatticeHeightProductFormula.finiteHeight_mul_compact_unitary g k hk v, fun h => ?_, fun v => LatticeHeightProductFormula.archHeightUnitary_cont v,
    fun Q g v v' h1 h2 => LatticeHeightProductFormula.splitHermitianForm_eq_zero_of_height_lt_one Q g v v' h1 h2⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    rw [LatticeHeightProductFormula.archHeightUnitary_smul, LatticeHeightProductFormula.finiteLatticeHeight_smul _ hv hc]
    have e := LatticeHeightProductFormula.fin_of_ne hc
    calc _ = ((∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) c‖) * ∏ w, ‖AutomorphicRepresentationsGL.coE w c‖ ^ 2) * (archHeightUnitary Q v * finiteLatticeHeight g.1 v) := by
          ring
      _ = _ := by rw [e, one_mul]
  · obtain ⟨c, hc, H⟩ := LatticeHeightProductFormula.finiteLatticeHeight_shift h.1
    exact ⟨c, hc, fun g v => H g.1 v⟩

theorem htP_holds : HtP := by
  intro E _ _ _
  refine ⟨fun Q g v hv => ⟨LatticeHeightProductFormula.archHeightPGL_pos Q hv, LatticeHeightProductFormula.finiteLatticeHeight_pos g hv⟩, fun Q g v c hc => ?_,
    fun g z v hv => LatticeHeightProductFormula.scaleP g z hv, fun g k v hk => LatticeHeightProductFormula.finiteHeight_mul_compact_gl g k hk v, fun h => LatticeHeightProductFormula.finiteLatticeHeight_shift h,
    fun v => LatticeHeightProductFormula.archHeightPGL_cont v, fun Q g v v' h1 h2 => LatticeHeightProductFormula.orthP Q g v v' h1 h2⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [LatticeHeightProductFormula.archHeightPGL_smul, LatticeHeightProductFormula.finiteLatticeHeight_smul _ hv hc]
  have e := LatticeHeightProductFormula.fin_of_ne hc
  calc _ = ((∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) c‖) * ∏ w, ‖AutomorphicRepresentationsGL.coE w c‖ ^ 2) * (archHeightPGL Q v * finiteLatticeHeight g v) := by
        ring
    _ = _ := by rw [e, one_mul]

end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightQuadraticForm
variable {κ : Type} [Fintype κ] [DecidableEq κ]

def hermitianQuadraticValue (A : Matrix κ κ ℂ) (z : κ → ℂ) : ℝ := (star z ⬝ᵥ (A *ᵥ z)).re

theorem continuous_hermitianQuadraticValue : Continuous fun p : Matrix κ κ ℂ × (κ → ℂ) => hermitianQuadraticValue p.1 p.2 :=
  Complex.continuous_re.comp (Continuous.dotProduct continuous_snd.star
    (Continuous.matrix_mulVec continuous_fst continuous_snd))

theorem hermitianQuadraticValue_smul (A : Matrix κ κ ℂ) (r : ℝ) (y : κ → ℂ) : hermitianQuadraticValue A ((r : ℂ) • y) = r ^ 2 * hermitianQuadraticValue A y := by
  unfold hermitianQuadraticValue
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
  have : star (r : ℂ) = r := Complex.conj_ofReal r
  rw [this, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem exists_coercive_of_isCompact_posDef (K : Set (Matrix κ κ ℂ)) (hK : IsCompact K) (hpd : ∀ A ∈ K, A.PosDef) :
    ∃ δ > 0, ∀ A ∈ K, ∀ z : κ → ℂ, δ * ‖z‖ ^ 2 ≤ hermitianQuadraticValue A z := by
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : κ → ℂ) 1) := hK.prod (isCompact_sphere 0 1)
  obtain ⟨δ, hδ, hb⟩ : ∃ δ > 0, ∀ A ∈ K, ∀ y ∈ Metric.sphere (0 : κ → ℂ) 1, δ ≤ hermitianQuadraticValue A y := by
    rcases (K ×ˢ Metric.sphere (0 : κ → ℂ) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun A hA y hy => absurd (Set.mk_mem_prod hA hy) (he ▸ Set.notMem_empty _)⟩
    obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne continuous_hermitianQuadraticValue.continuousOn
    have hp0 : p.2 ≠ 0 := by
      intro h; have := hp.2; rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at this; exact zero_ne_one this
    refine ⟨hermitianQuadraticValue p.1 p.2, (Complex.pos_iff.1 ((hpd p.1 hp.1).dotProduct_mulVec_pos hp0)).1,
      fun A hA y hy => hmin (Set.mk_mem_prod hA hy)⟩
  refine ⟨δ, hδ, fun A hA z => ?_⟩
  by_cases hz : z = 0
  · simp [hz, hermitianQuadraticValue]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  set y := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hy : y ∈ Metric.sphere (0 : κ → ℂ) 1 := by
    rw [mem_sphere_iff_norm, sub_zero, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (norm_pos_iff.2 hz)), inv_mul_cancel₀ hn]
  have hzy : z = ((‖z‖ : ℝ) : ℂ) • y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]
  have e : hermitianQuadraticValue A z = ‖z‖ ^ 2 * hermitianQuadraticValue A y := by
    conv_lhs => rw [hzy]
    rw [hermitianQuadraticValue_smul]
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_left (hb A hA y hy) (sq_nonneg _)

theorem exists_coercive_family_of_isCompact_posDef {W : Type} [Fintype W] (K : Set (W → Matrix κ κ ℂ)) (hK : IsCompact K)
    (hpd : ∀ M ∈ K, ∀ w, (M w).PosDef) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ M ∈ K, ∀ w, ∀ z : κ → ℂ, δ * ‖z‖ ^ 2 ≤ hermitianQuadraticValue (M w) z := by
  have h := fun w => exists_coercive_of_isCompact_posDef ((fun M => M w) '' K) (hK.image (continuous_apply w))
    (by rintro _ ⟨M, hM, rfl⟩; exact hpd M hM w)
  choose δ hδ hb using h
  rcases isEmpty_or_nonempty W with hW | hW
  · exact ⟨1, one_pos, le_rfl, fun M _ w => isEmptyElim w⟩
  obtain ⟨w0, hw0⟩ := Finite.exists_min (fun w => min 1 (δ w))
  refine ⟨min 1 (δ w0), lt_min one_pos (hδ w0), min_le_left _ _, fun M hM w z => ?_⟩
  have : min 1 (δ w0) ≤ δ w := (hw0 w).trans (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans (hb w (M w) ⟨M, hM, rfl⟩ z)

end ArithmeticGroupCohomology.HeightQuadraticForm
end
end
section
open NumberField Matrix Function
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightQuadraticForm
variable {E : Type} [Field E] [NumberField E] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem archimedeanHeight_bd (v : κ → E) (i0 : κ) (h0 : v i0 = 1) (M : AutomorphicRepresentationsGL.CP E → Matrix κ κ ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hM : ∀ w z, δ * ‖z‖ ^ 2 ≤ hermitianQuadraticValue (M w) z) :
    δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) ≤ ∏ w, hermitianQuadraticValue (M w) (fun i => AutomorphicRepresentationsGL.coE w (v i)) ∧
    ∀ j w0, δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * ‖AutomorphicRepresentationsGL.coE w0 (v j)‖ ^ 2 ≤ ∏ w, hermitianQuadraticValue (M w) (fun i => AutomorphicRepresentationsGL.coE w (v i)) := by
  classical
  have hz1 : ∀ w, 1 ≤ ‖fun i => AutomorphicRepresentationsGL.coE w (v i)‖ := fun w => by
    simpa [h0] using norm_le_pi_norm (fun i => AutomorphicRepresentationsGL.coE w (v i)) i0
  have ha : ∀ w, δ ≤ hermitianQuadraticValue (M w) (fun i => AutomorphicRepresentationsGL.coE w (v i)) := fun w =>
    (le_mul_of_one_le_right hδ.le (one_le_pow₀ (hz1 w))).trans (hM w _)
  refine ⟨?_, fun j w0 => ?_⟩
  · calc δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) = ∏ _w : AutomorphicRepresentationsGL.CP E, δ := by simp [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hδ.le) (fun w _ => ha w)
  · calc δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * ‖AutomorphicRepresentationsGL.coE w0 (v j)‖ ^ 2
        = ∏ w, (δ * if w = w0 then ‖AutomorphicRepresentationsGL.coE w0 (v j)‖ ^ 2 else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_eq']; simp
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun w _ => by split_ifs <;> positivity) (fun w _ => ?_)
        split_ifs with hw
        · subst hw
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            (norm_le_pi_norm (fun i => AutomorphicRepresentationsGL.coE w (v i)) j) 2) hδ.le).trans (hM w _)
        · simpa using ha w

theorem core (v : κ → E) (i0 : κ) (h0 : v i0 = 1) (M : AutomorphicRepresentationsGL.CP E → Matrix κ κ ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hM : ∀ w z, δ * ‖z‖ ^ 2 ≤ hermitianQuadraticValue (M w) z) (c1 : ℝ)
    (h : (∏ w, hermitianQuadraticValue (M w) (fun i => AutomorphicRepresentationsGL.coE w (v i))) * finiteLatticeHeight (1 : GL κ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v < c1) :
    (∀ j u, (absF u (algebraMap E (Fv E u) (v j)) : ℝ) ≤ 1 + c1 / δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E)) ∧
    ∀ j w, ‖AutomorphicRepresentationsGL.coE w (v j)‖ ≤ 1 + c1 / δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨hA, hAj⟩ := archimedeanHeight_bd v i0 h0 M δ hδ hM
  set D := δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E)
  set A := ∏ w, hermitianQuadraticValue (M w) (fun i => AutomorphicRepresentationsGL.coE w (v i))
  have hD : 0 < D := pow_pos hδ _
  have hF1 := one_le_finiteLatticeHeight v i0 h0
  refine ⟨fun j u => ?_, fun j w => ?_⟩
  · have h1 := absF_le_finiteLatticeHeight v i0 h0 j u
    have : D * finiteLatticeHeight (1 : GL κ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v ≤ c1 :=
      ((mul_le_mul_of_nonneg_right hA (by linarith)).trans h.le)
    have : finiteLatticeHeight (1 : GL κ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v ≤ c1 / D := by rw [le_div_iff₀ hD]; linarith
    have : 0 ≤ c1 / D := le_trans (by linarith) this
    linarith
  · have h2 := hAj j w
    have : D * ‖AutomorphicRepresentationsGL.coE w (v j)‖ ^ 2 ≤ c1 := by nlinarith
    have : ‖AutomorphicRepresentationsGL.coE w (v j)‖ ^ 2 ≤ c1 / D := by rw [le_div_iff₀ hD]; linarith
    nlinarith [norm_nonneg (AutomorphicRepresentationsGL.coE w (v j))]

theorem vec_fin [IsCMField E] (B : ℝ) : {v : κ → E | ∃ i0, v i0 = 1 ∧
    ((∀ j u, (absF u (algebraMap E (Fv E u) (v j)) : ℝ) ≤ B) ∧ ∀ j w, ‖AutomorphicRepresentationsGL.coE w (v j)‖ ≤ B)}.Finite := by
  refine (Set.Finite.pi (t := fun _ : κ => {x : E | (∀ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ B) ∧
    ∀ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ B}) fun _ => finite_setOf_bounded_at_all_places B).subset ?_
  rintro v ⟨-, -, h1, h2⟩ j -
  exact ⟨h1 j, h2 j⟩

open Classical in
def normalizeCoordinate (v : κ → E) : κ → E := if h : ∃ i, v i ≠ 0 then (v h.choose)⁻¹ • v else v

theorem exists_nrmz_eq_one_and_eq_smul (v : κ → E) (hv : v ≠ 0) : ∃ i0, normalizeCoordinate v i0 = 1 ∧ ∃ c : E, c ≠ 0 ∧ normalizeCoordinate v = c • v := by
  classical
  have h : ∃ i, v i ≠ 0 := by by_contra h'; push Not at h'; exact hv (funext h')
  refine ⟨h.choose, ?_, (v h.choose)⁻¹, inv_ne_zero h.choose_spec, by rw [normalizeCoordinate, dif_pos h]⟩
  rw [normalizeCoordinate, dif_pos h, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h.choose_spec]

theorem exists_eq_smul_of_nrmz_eq (v v' : κ → E) (hv : v ≠ 0) (hv' : v' ≠ 0) (h : normalizeCoordinate v = normalizeCoordinate v') : ∃ c : E, c ≠ 0 ∧ v = c • v' := by
  obtain ⟨-, -, c, hc, e⟩ := exists_nrmz_eq_one_and_eq_smul v hv
  obtain ⟨-, -, c', hc', e'⟩ := exists_nrmz_eq_one_and_eq_smul v' hv'
  refine ⟨c⁻¹ * c', mul_ne_zero (inv_ne_zero hc) hc', ?_⟩
  rw [mul_smul, ← e', ← h, e, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem col_ne {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (a : GL ι K) (j : ι) : (fun k => a.val k j) ≠ 0 := by
  intro h
  have h' : ∀ k, a.val k j = 0 := fun k => congrFun h k
  have := congrFun (congrFun a.inv_mul j) j
  simp [mul_apply, h'] at this

theorem finprod_pos' {α : Type} {f : α → ℝ} (h : ∀ a, 0 < f a) : 0 < ∏ᶠ a, f a := by
  by_cases hs : (mulSupport f).Finite
  · rw [finprod_eq_prod f hs]; exact Finset.prod_pos fun a _ => h a
  · rw [finprod_of_infinite_mulSupport hs]; exact one_pos

theorem localAbs_pos_of_ne_zero (u : Pl E) (x : Fv E u) (hx : x ≠ 0) : 0 < absF u x :=
  WithZeroMulInt.toNNReal_pos _ ((Valuation.ne_zero_iff _).2 hx)

end ArithmeticGroupCohomology.HeightQuadraticForm
end
end
section
open NumberField Matrix Function
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightQuadraticForm

theorem unitaryLineVector_ne_zero {E : Type} [Field E] [NumberField E] [IsCMField E] (ℓ : IsotropicLine E) : isotropicLineVector ℓ ≠ 0 :=
  col_ne (Quotient.out ℓ).1 (Sum.inl 0)

theorem projectiveLineVector_ne_zero₂ {E : Type} [Field E] [NumberField E] [IsCMField E] (ℓ : ProjectiveLinePGL E) : projectiveLineVector ℓ ≠ 0 :=
  col_ne (liftToGL (Quotient.out ℓ)) 0

theorem finite_unitary_lines_height_lt_one (hH : HtU) (E : Type) [Field E] [NumberField E] [IsCMField E] (g : UUa E) (C : Set (MajorantSpace E))
    (hC : IsCompact C) : {ℓ : IsotropicLine E | ∃ Q ∈ C, htU ℓ g Q < 1}.Finite := by
  obtain ⟨hpos, hscal, -, hshift, -, -⟩ := hH E
  obtain ⟨c0, hc0, hcb⟩ := hshift g⁻¹
  obtain ⟨δ, hδ, -, hb⟩ := exists_coercive_family_of_isCompact_posDef (Subtype.val '' C) (hC.image continuous_subtype_val)
    (by rintro _ ⟨Q, -, rfl⟩ w; exact (Q.2 w).1)
  refine ((vec_fin (κ := UnitaryLift.EvenUnitaryIndex 2) (1 + c0 / δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E))).preimage
    (f := fun ℓ : IsotropicLine E => normalizeCoordinate (isotropicLineVector ℓ)) fun ℓ _ ℓ' _ h => ?_).subset ?_
  · obtain ⟨c, hc, e⟩ := exists_eq_smul_of_nrmz_eq _ _ (unitaryLineVector_ne_zero ℓ) (unitaryLineVector_ne_zero ℓ') h
    exact isotropicLine_eq_of_vector_eq_smul ℓ ℓ' c hc e
  rintro ℓ ⟨Q, hQ, hlt⟩
  obtain ⟨i0, h0, c, hc, hv⟩ := exists_nrmz_eq_one_and_eq_smul (isotropicLineVector ℓ) (unitaryLineVector_ne_zero ℓ)
  set v := normalizeCoordinate (isotropicLineVector ℓ)
  have hv0 : v ≠ 0 := fun h => by rw [h] at h0; exact zero_ne_one h0
  have e1 : htU ℓ g Q = archHeightUnitary Q v * finiteLatticeHeight g.1 v := by rw [hv, hscal Q g _ c hc]; rfl
  have hF : finiteLatticeHeight (1 : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v ≤ c0 * finiteLatticeHeight g.1 v := by
    have := hcb g v; rw [mul_inv_cancel] at this; exact this
  have hA := (hpos Q g v hv0).1
  have key : archHeightUnitary Q v * finiteLatticeHeight (1 : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v < c0 := by
    calc _ ≤ archHeightUnitary Q v * (c0 * finiteLatticeHeight g.1 v) := mul_le_mul_of_nonneg_left hF hA.le
      _ = c0 * (archHeightUnitary Q v * finiteLatticeHeight g.1 v) := by ring
      _ < c0 * 1 := mul_lt_mul_of_pos_left (e1 ▸ hlt) hc0
      _ = c0 := mul_one _
  exact ⟨i0, h0, core v i0 h0 Q.1 δ hδ (fun w z => hb Q.1 ⟨Q, hQ, rfl⟩ w z) c0 key⟩

theorem finite_projective_lines_height_lt_one (hH : HtP) (E : Type) [Field E] [NumberField E] [IsCMField E] (g : PGa E) (C : Set (HyperbolicThreeSpaces E))
    (hC : IsCompact C) : {ℓ : ProjectiveLinePGL E | ∃ Q ∈ C, htP ℓ g Q < 1}.Finite := by
  obtain ⟨hpos, hscal, -, -, hshift, -, -⟩ := hH E
  set G := liftToGL g
  obtain ⟨c0, hc0, hcb⟩ := hshift G⁻¹
  set s := Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u G.val.det) : ℝ))
  have hdet : IsUnit G.val.det := (Matrix.isUnit_iff_isUnit_det _).1 G.isUnit
  have hs : 0 < s := Real.sqrt_pos.2 (finprod_pos' fun u =>
    NNReal.coe_pos.2 (localAbs_pos_of_ne_zero u _ (hdet.map (AutomorphicRepresentationsGL.ev u)).ne_zero))
  obtain ⟨δ, hδ, -, hb⟩ := exists_coercive_family_of_isCompact_posDef (Subtype.val '' C) (hC.image continuous_subtype_val)
    (by rintro _ ⟨Q, -, rfl⟩ w; exact (Q.2 w).1)
  refine ((vec_fin (κ := Fin 2) (1 + c0 / s / δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E))).preimage
    (f := fun ℓ : ProjectiveLinePGL E => normalizeCoordinate (projectiveLineVector ℓ)) fun ℓ _ ℓ' _ h => ?_).subset ?_
  · obtain ⟨c, hc, e⟩ := exists_eq_smul_of_nrmz_eq _ _ (projectiveLineVector_ne_zero₂ ℓ) (projectiveLineVector_ne_zero₂ ℓ') h
    exact projectiveLine_eq_of_vector_eq_smul ℓ ℓ' c hc e
  rintro ℓ ⟨Q, hQ, hlt⟩
  obtain ⟨i0, h0, c, hc, hv⟩ := exists_nrmz_eq_one_and_eq_smul (projectiveLineVector ℓ) (projectiveLineVector_ne_zero₂ ℓ)
  set v := normalizeCoordinate (projectiveLineVector ℓ)
  have hv0 : v ≠ 0 := fun h => by rw [h] at h0; exact zero_ne_one h0
  have e1 : htP ℓ g Q = archHeightPGL Q v * finiteLatticeHeight G v * s := by rw [hv, hscal Q G _ c hc]; rfl
  have hF : finiteLatticeHeight (1 : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v ≤ c0 * finiteLatticeHeight G v := by
    have := hcb G v; rw [mul_inv_cancel] at this; exact this
  have hA := (hpos Q G v hv0).1
  have h1 : archHeightPGL Q v * finiteLatticeHeight G v < 1 / s := by rw [lt_div_iff₀ hs]; exact e1 ▸ hlt
  have key : archHeightPGL Q v * finiteLatticeHeight (1 : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v < c0 / s := by
    calc _ ≤ archHeightPGL Q v * (c0 * finiteLatticeHeight G v) := mul_le_mul_of_nonneg_left hF hA.le
      _ = c0 * (archHeightPGL Q v * finiteLatticeHeight G v) := by ring
      _ < c0 * (1 / s) := mul_lt_mul_of_pos_left h1 hc0
      _ = c0 / s := by ring
  exact ⟨i0, h0, core v i0 h0 Q.1 δ hδ (fun w z => hb Q.1 ⟨Q, hQ, rfl⟩ w z) (c0 / s) key⟩

end ArithmeticGroupCohomology.HeightQuadraticForm

namespace ArithmeticGroupCohomology

theorem northcottUnitary_of_productFormula (_h : ProductFormulaCM) (h' : HtU) : NorthcottUnitary := fun E _ _ _ g C hC => HeightQuadraticForm.finite_unitary_lines_height_lt_one h' E g C hC

theorem northcottPGL_of_productFormula (_h : ProductFormulaCM) (h' : HtP) : NorthcottPGL := fun E _ _ _ g C hC => HeightQuadraticForm.finite_projective_lines_height_lt_one h' E g C hC

end ArithmeticGroupCohomology

end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def L4 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (k T : Type) [Field k] [Finite k] [CommRing T]
  [Algebra k T] (l : ℕ) [Fact l.Prime] [CharP k l] (K : Subgroup (UUa E)) (a : (Level.triv k K).Act T) (t : T)
  (w : Pl E) (jw : GL (Fin 4) (Fv E w) →* UUa E) (π n : 𝓞 E) (ϖw : (Fv E w)ˣ),
  UnitaryLift.cP w ≠ w → IsUnitaryLocalEmbedding w jw → K ≤ unitaryProductLevel₃ (fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 4)) →
  (∀ g ∈ unitaryProductLevel₃ (fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 4)),
    (∀ u i j, Valued.v ((unitaryComponent u g).val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv E u)) i j) ≤ Valued.v ((n : E) : Fv E u)) →
    g ∈ K) →
  (∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), jw x ∈ K) → (∀ g ∈ K, g * (jw (unitaryComponent w g))⁻¹ ∈ K) →
  star (n : E) = (n : E) → Ideal.span {π} = w.asIdeal → (ϖw : Fv E w) = ((π : E) : Fv E w) → (∃ y : 𝓞 E, π = 1 + (l : 𝓞 E) * n * y) → ((Ideal.absNorm w.asIdeal : ℕ) : k) = 1 →
  a.op t - ∑ i ∈ Finset.range 5, MonoidAlgebra.single 1 ((-1 : k) ^ i * (Ideal.absNorm w.asIdeal : k) ^ (i * (i - 1) / 2)) *
    dbl k jw (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (diagPrefix ϖw i) ∈ (Level.triv k K).ideal →
  ∀ R ∈ ({klingen E, borelU E} : Set (Subgroup (UUq E))), ∀ j, ∃ e : ℕ,
    ∀ (x : groupCohomology (Rep.res R.subtype (coef a k (unitaryRationalToAdelic E))) j), (t ^ e) • x = 0
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def LevInj : Prop := ∀ (S T Γ 𝒢 : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢)
  (L L' : Level S 𝒢) (a : L.Act T) (a' : L'.Act T) (N : Type) [AddCommGroup N] [Module S N] (h : L'.K ≤ L.K),
  (L'.K.subgroupOf L.K).FiniteIndex → IsUnit ((L'.K.subgroupOf L.K).index : S) →
  (∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩) → (∀ t, a.op t = a'.op t) →
  ∀ j, ∃ f : coh a N ι j →ₗ[T] coh a' N ι j, Function.Injective f
def FinSieg : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (k : Type) [Field k] [Finite k]
  (K : Subgroup (UUa E)) (j : ℕ), UnitaryLift.Unr E → IsLevelUnitary K →
  Finite (groupCohomology (Rep.res (siegel E).subtype (coef (Level.triv k K).scalarHeckeAction k (unitaryRationalToAdelic E))) j)
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LevelTraceInjectivity

variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] {T : Type} [CommRing T] [Algebra S T] {Γ : Type} [Group Γ]
  {L L' : Level S 𝒢} (a : L.Act T) (a' : L'.Act T) (N : Type) [AddCommGroup N] [Module S N]

def inclFn (h : L'.K ≤ L.K) (hχ : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩) (f : Fn a N) : Fn a' N :=
  ⟨f.val, fun k g => by
    rw [hχ k]
    exact f.2 ⟨k.1, h k.2⟩ g⟩

def incl (h : L'.K ≤ L.K) (hχ : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩) (hop : ∀ t, a.op t = a'.op t) :
    Fn a N →ₗ[T] Fn a' N where
  toFun := inclFn a a' N h hχ
  map_add' _ _ := rfl
  map_smul' t f := Fn.ext fun g => by
    show (t • f).val g = (t • inclFn a a' N h hχ f).val g
    rw [Fn.smul_val, Fn.smul_val, hop]
    rfl

def inclHom (ι : Γ →* 𝒢) (h : L'.K ≤ L.K) (hχ : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩)
    (hop : ∀ t, a.op t = a'.op t) : coef a N ι ⟶ coef a' N ι :=
  Rep.ofHom ⟨incl a a' N h hχ hop, fun _ => rfl⟩

variable [Fintype (L.K ⧸ L'.K.subgroupOf L.K)]
variable {N} in
theorem levelTraceFun_add (u : Sˣ) (F G : 𝒢 → N) : levelTraceFun L L' u (F + G) = levelTraceFun L L' u F + levelTraceFun L L' u G := by
  funext g
  simp [levelTraceFun, term, smul_add, Finset.sum_add_distrib]

def trHom (h : L'.K ≤ L.K) (hχ : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩) (u : Sˣ) : Fn a' N →+ Fn a N :=
  AddMonoidHom.mk' (fun F => ⟨levelTraceFun L L' u F.val, levelTraceFun_mem_sub h hχ u F.2⟩) fun F G =>
    Fn.ext fun g => congrFun (levelTraceFun_add u F.val G.val) g

theorem trHom_rho (ι : Γ →* 𝒢) (h : L'.K ≤ L.K) (hχ : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, h k.2⟩) (u : Sˣ)
    (γ : Γ) (F : Fn a' N) :
    trHom a a' N h hχ u (Fn.rho a' N ι γ F) = Fn.rho a N ι γ (trHom a a' N h hχ u F) :=
  Fn.ext fun g => by
    show levelTraceFun L L' u (fun y => F.val ((ι γ)⁻¹ * y)) g = levelTraceFun L L' u F.val ((ι γ)⁻¹ * g)
    simp [levelTraceFun, term, mul_assoc]

end LevelTraceInjectivity

open LevelTraceInjectivity in
theorem levInj : LevInj := by
  intro S T Γ 𝒢 _ _ _ _ _ ι L L' a a' N _ _ h hfin hc hχ hop j
  have : Fintype (L.K ⧸ L'.K.subgroupOf L.K) := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := hc
  have hu' : (u⁻¹).val * ((L'.K.subgroupOf L.K).index : S) = 1 := by rw [← hu]; simp
  let P : (coef a' N ι).V →+ (coef a N ι).V := trHom a a' N h hχ u⁻¹
  refine ⟨(HomologicalComplex.homologyMap (cochainsMap (MonoidHom.id Γ)
    (inclHom a a' N ι h hχ hop)) j).hom, ?_⟩
  refine homologyMap_injective _ (fun i => cochainMapValues P i) (fun i k y => cochains_comm P
    (fun γ x => trHom_rho a a' N ι h hχ u⁻¹ γ x) i k y) (fun i x => ?_) j
  funext g
  exact Fn.ext (a := a) (N := N) fun y => levelTraceFun_apply_of_mem (x g).2 u⁻¹ hu' y

end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightProductBounds
open ArithmeticGroupCohomology.HeightQuadraticForm
variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem qform_mulVec (A Q : Matrix κ κ ℂ) (z : κ → ℂ) : hermitianQuadraticValue Q (A *ᵥ z) = hermitianQuadraticValue (Aᴴ * Q * A) z := by
  unfold hermitianQuadraticValue
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem qform_single (Q : Matrix κ κ ℂ) (j : κ) : hermitianQuadraticValue Q (Pi.single j 1) = (Q j j).re := by
  unfold hermitianQuadraticValue
  simp

theorem conj_back (g : GL κ ℂ) (Q : Matrix κ κ ℂ) : g.valᴴ * ((g⁻¹).valᴴ * Q * (g⁻¹).val) * g.val = Q := by
  have h1 : g.valᴴ * (g⁻¹).valᴴ = 1 := by
    rw [← conjTranspose_mul, show (g⁻¹).val * g.val = 1 from Units.inv_mul g, conjTranspose_one]
  have h2 : (g⁻¹).val * g.val = 1 := Units.inv_mul g
  calc _ = (g.valᴴ * (g⁻¹).valᴴ) * Q * ((g⁻¹).val * g.val) := by simp only [Matrix.mul_assoc]
    _ = Q := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

theorem entry_sq_le (g : GL κ ℂ) (Q : Matrix κ κ ℂ) (c : ℝ) (δ : ℝ)
    (hδ : ∀ z, δ * ‖z‖ ^ 2 ≤ hermitianQuadraticValue ((c : ℂ) • ((g⁻¹).valᴴ * Q * (g⁻¹).val)) z) (hδ0 : 0 ≤ δ) (i j : κ) :
    δ * ‖g.val i j‖ ^ 2 ≤ c * (Q j j).re := by
  have e : hermitianQuadraticValue ((c : ℂ) • ((g⁻¹).valᴴ * Q * (g⁻¹).val)) (g.val *ᵥ Pi.single j 1) = c * (Q j j).re := by
    rw [qform_mulVec, Matrix.mul_smul, Matrix.smul_mul, conj_back, qform_single, Matrix.smul_apply, smul_eq_mul,
      Complex.re_ofReal_mul]
  have hn : ‖g.val i j‖ ≤ ‖g.val *ᵥ Pi.single j 1‖ := by
    have := norm_le_pi_norm (g.val *ᵥ Pi.single j 1) i
    simpa [mulVec_single_one] using this
  calc δ * ‖g.val i j‖ ^ 2 ≤ δ * ‖g.val *ᵥ Pi.single j 1‖ ^ 2 := by gcongr
    _ ≤ _ := (hδ _).trans e.le

theorem le_of_sq_le {x c : ℝ} (h : x ^ 2 ≤ c) (hx : 0 ≤ x) : x ≤ max 1 c := by
  by_cases h1 : x ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    exact le_max_of_le_right (by nlinarith)

end ArithmeticGroupCohomology.HeightProductBounds
end
end
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightProductBounds
open ArithmeticGroupCohomology.HeightQuadraticForm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem diag_bd {κ : Type} [Fintype κ] [DecidableEq κ] {X : Type} [TopologicalSpace X]
    (f : X → AutomorphicRepresentationsGL.CP E → Matrix κ κ ℂ) (hf : Continuous f) (C : Set X) (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ w j, (f x w j j).re ≤ M := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (f := fun x => ∑ w, ∑ j, ‖f x w j j‖)
    (Continuous.continuousOn (by
      refine continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun j _ => ?_
      exact (((continuous_apply w).comp hf).matrix_elem j j).norm))
  refine ⟨max M 0, le_max_right _ _, fun x hx w j => ?_⟩
  have h1 := hM x hx
  have h2 : ‖f x w j j‖ ≤ ∑ w, ∑ j, ‖f x w j j‖ :=
    (Finset.single_le_sum (f := fun j => ‖f x w j j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun w => ∑ j, ‖f x w j j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ w))
  have h3 := Complex.re_le_norm (f x w j j)
  have h4 := Real.le_norm_self (∑ w, ∑ j, ‖f x w j j‖)
  exact le_max_of_le_left (by linarith)

theorem arch_U (C : Set (MajorantSpace E)) (hC : IsCompact C) : ∃ B : ℝ, ∀ γ : UUq E, (∃ x ∈ C, γ • x ∈ C) →
    ∀ w i j, ‖AutomorphicRepresentationsGL.coE w (UnitaryLift.mat γ i j)‖ ≤ B := by
  obtain ⟨δ, hδ, -, hb⟩ := exists_coercive_family_of_isCompact_posDef ((fun Q : MajorantSpace E => Q.1) '' C) (hC.image continuous_subtype_val)
    (by rintro _ ⟨Q, -, rfl⟩ w; exact (Q.2 w).1)
  obtain ⟨M, hM0, hM⟩ := diag_bd (fun Q : MajorantSpace E => Q.1) continuous_subtype_val C hC
  refine ⟨max 1 (M / δ), fun γ ⟨x, hx, hγx⟩ w i j => ?_⟩
  have h1 := entry_sq_le (atC w γ.1) (x.1 w) 1 δ (fun z => by
    rw [Complex.ofReal_one, one_smul]; exact hb _ ⟨γ • x, hγx, rfl⟩ w z) hδ.le i j
  have e : (atC w γ.1).val i j = AutomorphicRepresentationsGL.coE w (UnitaryLift.mat γ i j) := rfl
  rw [e] at h1
  refine le_of_sq_le ?_ (norm_nonneg _)
  rw [le_div_iff₀ hδ]
  nlinarith [hM x hx w j]

theorem arch_P (C : Set (HyperbolicThreeSpaces E)) (hC : IsCompact C) : ∃ B : ℝ, ∀ t : GL (Fin 2) E,
    (∃ x ∈ C, ∃ y ∈ C, ∀ w, y.1 w = normalizedHermitianFormAction (atC w t) (x.1 w)) →
    ∀ w i j k l, ‖AutomorphicRepresentationsGL.coE w (t.val i j * t.val k l / t.val.det)‖ ≤ B := by
  obtain ⟨δ, hδ, -, hb⟩ := exists_coercive_family_of_isCompact_posDef ((fun Q : HyperbolicThreeSpaces E => Q.1) '' C) (hC.image continuous_subtype_val)
    (by rintro _ ⟨Q, -, rfl⟩ w; exact (Q.2 w).1)
  obtain ⟨M, hM0, hM⟩ := diag_bd (fun Q : HyperbolicThreeSpaces E => Q.1) continuous_subtype_val C hC
  refine ⟨M / δ, fun t ⟨x, hx, y, hy, hxy⟩ w i j k l => ?_⟩
  set g := atC w t
  have hsq : ∀ a b, δ * ‖g.val a b‖ ^ 2 ≤ ‖g.val.det‖ * M := fun a b => by
    have h1 := entry_sq_le g (x.1 w) ‖g.val.det‖ δ (fun z => by
      have := hb y.1 ⟨y, hy, rfl⟩ w z; rw [hxy w] at this; exact this) hδ.le a b
    have := hM x hx w b
    nlinarith [norm_nonneg g.val.det]
  have hd : 0 < ‖g.val.det‖ := CMEmbeddingDeterminant.norm_det_pos g
  have e : AutomorphicRepresentationsGL.coE w (t.val i j * t.val k l / t.val.det) = g.val i j * g.val k l / g.val.det := by
    rw [map_div₀, map_mul, RingHom.map_det]; rfl
  rw [e, norm_div, norm_mul, div_le_div_iff₀ hd hδ]
  have hA := hsq i j
  have hB := hsq k l
  have key : (‖g.val i j‖ * ‖g.val k l‖ * δ) ^ 2 ≤ (M * ‖g.val.det‖) ^ 2 := by
    have : (‖g.val i j‖ * ‖g.val k l‖ * δ) ^ 2 = (δ * ‖g.val i j‖ ^ 2) * (δ * ‖g.val k l‖ ^ 2) := by ring
    rw [this, show (M * ‖g.val.det‖) ^ 2 = (‖g.val.det‖ * M) * (‖g.val.det‖ * M) by ring]
    exact mul_le_mul hA hB (by positivity) (by positivity)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key

end ArithmeticGroupCohomology.HeightProductBounds
end
end
section
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightProductBounds
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem norm_entry_le_one_of_mem_prodUU {k : UUa E} (hk : k ∈ unitaryProductLevel₃ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4))) (u : Pl E) (a b : UnitaryLift.EvenUnitaryIndex 2) :
    ‖AutomorphicRepresentationsGL.ev u (k.1.val a b)‖ ≤ 1 := by
  have h1 : unitaryComponent u k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 4) := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk u)
  have h2 := (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1 (ix4 a) (ix4 b)
  have e : (unitaryComponent u k).val (ix4 a) (ix4 b) = AutomorphicRepresentationsGL.ev u (k.1.val a b) := by
    simp [unitaryComponent, reindexGLFour, localComponentGL]
  rwa [e] at h2

theorem int_of_prodGL {k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) (u : Pl E) :
    (∀ a b, ‖AutomorphicRepresentationsGL.ev u (k.val a b)‖ ≤ 1) ∧ ‖AutomorphicRepresentationsGL.ev u k.val.det‖ = 1 := by
  have h1 : localComponentGL u k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk u)
  refine ⟨fun a b => (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1 a b, ?_⟩
  have := SymplecticTransfer.norm_det_integralGLSubgroup h1
  rw [RingHom.map_det]; exact this

theorem det_unit_bd (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (u : Pl E) :
    ‖AutomorphicRepresentationsGL.ev u g.val.det‖ * ‖AutomorphicRepresentationsGL.ev u (g⁻¹).val.det‖ = 1 := by
  rw [← norm_mul, ← map_mul, ← Matrix.det_mul, show g.val * (g⁻¹).val = 1 from Units.mul_inv g, det_one,
    map_one, norm_one]

theorem det_ratGL₂ (t : GL (Fin 2) E) : (rationalToAdelicGL₅ E 2 t).val.det = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t.val.det := by
  rw [RingHom.map_det]; rfl

theorem fin_P (g g' : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ∃ B : ℝ, ∀ (t : GL (Fin 2) E) (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ)
    (k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) →
    g'⁻¹ * (rationalToAdelicGL₅ E 2 t * GeneralLinearGroup.scalar (Fin 2) z * g) = k →
    ∀ u i j a b, ‖algebraMap E (Fv E u) (t.val i j * t.val a b / t.val.det)‖ ≤ B := by
  obtain ⟨Bf, hBf0, hBf⟩ := conj_bd g g'
  obtain ⟨B1, hB1, hb1⟩ := adele_bd (g'⁻¹).val.det
  obtain ⟨B2, hB2, hb2⟩ := adele_bd g.val.det
  refine ⟨Bf * Bf * (B1 * B2), fun t z k hk he u i j a b => ?_⟩
  set h := rationalToAdelicGL₅ E 2 t * GeneralLinearGroup.scalar (Fin 2) z with hh
  have hint := int_of_prodGL hk
  have hent := hBf h k he (fun u a b => (hint u).1 a b) u
  have eh : h = g' * k * g⁻¹ := by rw [← he]; group
  have hdet : AutomorphicRepresentationsGL.ev u h.val.det = AutomorphicRepresentationsGL.ev u g'.val.det * AutomorphicRepresentationsGL.ev u k.val.det * AutomorphicRepresentationsGL.ev u (g⁻¹).val.det := by
    rw [eh, Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul]
  have hdn : ‖AutomorphicRepresentationsGL.ev u h.val.det‖ * (‖AutomorphicRepresentationsGL.ev u (g'⁻¹).val.det‖ * ‖AutomorphicRepresentationsGL.ev u g.val.det‖) = 1 := by
    rw [hdet, norm_mul, norm_mul, (hint u).2]
    have h1 := det_unit_bd g' u
    have h2 := det_unit_bd g u
    calc _ = (‖AutomorphicRepresentationsGL.ev u g'.val.det‖ * ‖AutomorphicRepresentationsGL.ev u (g'⁻¹).val.det‖) *
          (‖AutomorphicRepresentationsGL.ev u g.val.det‖ * ‖AutomorphicRepresentationsGL.ev u (g⁻¹).val.det‖) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  set ζ := AutomorphicRepresentationsGL.ev u z.val
  have hζ : ζ ≠ 0 := by
    intro h0
    have := congrArg (AutomorphicRepresentationsGL.ev u) z.mul_inv
    rw [map_mul, map_one, show AutomorphicRepresentationsGL.ev u z.val = ζ from rfl, h0, zero_mul] at this
    exact zero_ne_one this
  have eij : ∀ p q, AutomorphicRepresentationsGL.ev u (h.val p q) = algebraMap E (Fv E u) (t.val p q) * ζ := by
    intro p q
    rw [hh, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal, map_mul]; rfl
  have ed : AutomorphicRepresentationsGL.ev u h.val.det = algebraMap E (Fv E u) t.val.det * ζ ^ 2 := by
    rw [hh, Units.val_mul, det_mul, GeneralLinearGroup.coe_scalar, scalar_apply, det_diagonal,
      Fin.prod_univ_two, map_mul, map_mul, det_ratGL₂, ← sq]; rfl
  have hd0 : AutomorphicRepresentationsGL.ev u h.val.det ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hdn; exact zero_ne_one hdn
  have hdt : algebraMap E (Fv E u) t.val.det ≠ 0 := by
    intro h0; rw [ed, h0, zero_mul] at hd0; exact hd0 rfl
  have ratio : algebraMap E (Fv E u) (t.val i j * t.val a b / t.val.det) =
      AutomorphicRepresentationsGL.ev u (h.val i j) * AutomorphicRepresentationsGL.ev u (h.val a b) / AutomorphicRepresentationsGL.ev u h.val.det := by
    rw [eij, eij, ed, map_div₀, map_mul, div_eq_div_iff hdt (mul_ne_zero hdt (pow_ne_zero 2 hζ))]
    ring
  rw [ratio, norm_div, norm_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right hdn]
  exact mul_le_mul (mul_le_mul (hent i j) (hent a b) (norm_nonneg _) hBf0)
    (mul_le_mul (hb1 u) (hb2 u) (norm_nonneg _) (by linarith)) (by positivity) (by positivity)

theorem mk_lift {A : Type} [CommRing A] (x : ProjGenLinGroup (Fin 2) A) : ProjGenLinGroup.mk (liftToGL x) = x :=
  QuotientGroup.out_eq' x

theorem hyperbolicThreeSpaces_smul_apply (γ : PGq E) (x : HyperbolicThreeSpaces E) (w : AutomorphicRepresentationsGL.CP E) : (γ • x).1 w = normalizedHermitianFormAction (atC w (liftToGL γ)) (x.1 w) := by
  conv_lhs => rw [← mk_lift γ]
  rfl

theorem lift_inj (t s : GL (Fin 2) E)
    (h : ∀ i j a b, t.val i j * t.val a b / t.val.det = s.val i j * s.val a b / s.val.det) :
    ProjGenLinGroup.mk t = ProjGenLinGroup.mk s := by
  have hdt : t.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit t)).ne_zero
  have hds : s.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit s)).ne_zero
  obtain ⟨a, b, hab⟩ : ∃ a b, t.val a b ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hdt
    rw [det_fin_two]; simp [hc]
  have hsab : s.val a b ≠ 0 := by
    intro h0
    have := h a b a b
    rw [h0, zero_mul, zero_div] at this
    exact (div_ne_zero (mul_ne_zero hab hab) hdt) this
  set c : E := (s.val.det / s.val a b) / (t.val.det / t.val a b) with hcdef
  have hc : c ≠ 0 := div_ne_zero (div_ne_zero hds hsab) (div_ne_zero hdt hab)
  rw [ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 c hc, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal, Units.val_mk0]
  have := h i j a b
  calc t.val i j * c = (t.val i j * t.val a b / t.val.det) * (s.val.det / s.val a b) := by
        rw [hcdef]; field_simp
    _ = (s.val i j * s.val a b / s.val.det) * (s.val.det / s.val a b) := by rw [this]
    _ = s.val i j := by field_simp

end ArithmeticGroupCohomology.HeightProductBounds
end
end
section
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
open ArithmeticGroupCohomology.HeightProductBounds

theorem propU : ProperlyDiscontinuousUnitary := by
  intro E _ _ _ K hK C hC g g'
  obtain ⟨Ba, hBa⟩ := arch_U C hC
  obtain ⟨Bf, -, hBf⟩ := conj_bd g.1 g'.1
  have hS : (Set.univ.pi fun _ : UnitaryLift.EvenUnitaryIndex 2 => Set.univ.pi fun _ : UnitaryLift.EvenUnitaryIndex 2 =>
      {x : E | (∀ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ max Ba Bf) ∧
        ∀ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ max Ba Bf}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => HeightQuadraticForm.finite_setOf_bounded_at_all_places (max Ba Bf)
  refine (hS.preimage (f := fun γ : UUq E => fun i j => UnitaryLift.mat γ i j) ?_).subset ?_
  · intro a _ b _ h
    exact Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))
  · rintro γ ⟨hx, hk⟩
    have hk' := hK.1 hk
    refine fun i _ j _ => ⟨fun u => ?_, fun w => (hBa γ hx w i j).trans (le_max_left _ _)⟩
    rw [HeightProductBounds.absF_coe_eq_norm]
    exact (hBf (unitaryRationalToAdelic E γ).1 (g'⁻¹ * (unitaryRationalToAdelic E γ * g)).1 rfl (fun u a b => norm_entry_le_one_of_mem_prodUU hk' u a b) u i j).trans
      (le_max_right _ _)

theorem propP : ProperlyDiscontinuousPGL := by
  intro E _ _ _ K hK C hC g g'
  obtain ⟨Ba, hBa⟩ := arch_P C hC
  obtain ⟨Bf, hBf⟩ := fin_P (liftToGL g) (liftToGL g')
  have hS : (Set.univ.pi fun _ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
      {x : E | (∀ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ max Ba Bf) ∧
        ∀ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ max Ba Bf}).Finite :=
    Set.Finite.pi fun _ => HeightQuadraticForm.finite_setOf_bounded_at_all_places (max Ba Bf)
  refine (hS.preimage (f := fun γ : PGq E => fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
    (liftToGL γ).val p.1.1 p.1.2 * (liftToGL γ).val p.2.1 p.2.2 / (liftToGL γ).val.det) ?_).subset ?_
  · intro a _ b _ h
    rw [← mk_lift a, ← mk_lift b]
    exact lift_inj _ _ fun i j k l => congrFun h ((i, j), (k, l))
  · rintro γ ⟨⟨x, hx, hγx⟩, hk⟩
    obtain ⟨k, hkG, hkk⟩ := Subgroup.mem_map.1 (hK.1 hk)
    have e1 : ProjGenLinGroup.mk ((liftToGL g')⁻¹ * (rationalToAdelicGL₅ E 2 (liftToGL γ) * liftToGL g)) = ProjGenLinGroup.mk k := by
      have e0 : ProjGenLinGroup.mk (rationalToAdelicGL₅ E 2 (liftToGL γ)) = rationalToAdelicPGL E γ :=
        (ProjGenLinGroup.map_mk (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (liftToGL γ)).symm.trans (congrArg (rationalToAdelicPGL E) (mk_lift γ))
      rw [hkk, map_mul, map_mul, map_inv, mk_lift g', mk_lift g, e0]
    obtain ⟨z, hz⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 e1
    have hc : GeneralLinearGroup.scalar (Fin 2) z * liftToGL g = liftToGL g * GeneralLinearGroup.scalar (Fin 2) z :=
      ((Subgroup.mem_center_iff.1 (by
        rw [GeneralLinearGroup.center_eq_range_scalar]; exact ⟨z, rfl⟩)) (liftToGL g)).symm
    have he : (liftToGL g')⁻¹ * (rationalToAdelicGL₅ E 2 (liftToGL γ) * GeneralLinearGroup.scalar (Fin 2) z * liftToGL g) = k := by
      rw [← hz, mul_assoc (rationalToAdelicGL₅ E 2 (liftToGL γ)), hc]
      simp only [mul_assoc]
    refine fun p _ => ⟨fun u => ?_, fun w => ?_⟩
    · rw [HeightProductBounds.absF_coe_eq_norm]
      exact (hBf (liftToGL γ) z k hkG he u _ _ _ _).trans (le_max_right _ _)
    · exact (hBa (liftToGL γ) ⟨x, hx, γ • x, hγx, hyperbolicThreeSpaces_smul_apply γ x⟩ w _ _ _ _).trans (le_max_left _ _)

end ArithmeticGroupCohomology
end
end
