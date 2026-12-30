import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix Function
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (prodGL atC absF finiteLatticeHeight)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse archimedeanHeight archimedeanDetNormSq rationalToFiniteAdelic)
noncomputable section
namespace ArtinGaloisProofs.AdelicLocalFiniteness
open ArithmeticGroupCohomology.HeightQuadraticForm ArithmeticGroupCohomology.HeightProductBounds
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem int_of_prod {k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)) (u : Pl E) (a b : ι) :
    ‖AutomorphicRepresentationsGL.ev u (k.val a b)‖ ≤ 1 := by
  have h1 : ArithmeticGroupCohomology.localComponentGL u k ∈ SymplecticTransfer.IntegralGLSubgroup u ι := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hk u)
  exact (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1 a b

theorem finite_setOf_bounded_at_all_places₂ (B : ℝ) :
    {x : E | (∀ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ B) ∧ ∀ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ B}.Finite := by
  set d := ⌊B⌋₊.factorial
  have hd : (d : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  refine ((NumberField.Embeddings.finite_of_norm_le E ℂ (d * B)).image (fun y : E => y / (d : E))).subset ?_
  rintro x ⟨hf, hi⟩
  refine ⟨d * x, ⟨?_, fun φ => ?_⟩, by field_simp⟩
  · obtain ⟨r, hr⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 E) (K := E)
      ((d : E) * x) (fun u => by rw [← v_alg, ← absF_le_one_iff]; exact absF_factorial_mul_le_one u x B (hf u))
    rw [← hr]; exact RingOfIntegers.isIntegral_coe r
  · have hw : ‖φ x‖ ≤ B := by
      have := hi ⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩
      rwa [AutomorphicRepresentationsGL.coE, InfinitePlace.norm_embedding_eq, InfinitePlace.apply] at this
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

theorem vec_fin (B : ℝ) : {v : ι → E | ∃ i0, v i0 = 1 ∧
    ((∀ j u, (absF u (algebraMap E (Fv E u) (v j)) : ℝ) ≤ B) ∧ ∀ j w, ‖AutomorphicRepresentationsGL.coE w (v j)‖ ≤ B)}.Finite := by
  refine (Set.Finite.pi (t := fun _ : ι => {x : E | (∀ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ B) ∧
    ∀ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ B}) fun _ => ArtinGaloisProofs.AdelicLocalFiniteness.finite_setOf_bounded_at_all_places₂ B).subset ?_
  rintro v ⟨-, -, h1, h2⟩ j -
  exact ⟨h1 j, h2 j⟩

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

theorem finite_lines_height_lt (hH : ArtinGalois.RCt.HtAll) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (C : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (B : ℝ) (hC : IsCompact C)
    (hpd : ∀ Q ∈ C, ∀ w, (Q w).PosDef) :
    {ℓ : Projectivization E (ι → E) | ∃ Q ∈ C, archimedeanHeight Q ℓ.rep * finiteLatticeHeight g ℓ.rep < B}.Finite := by
  obtain ⟨hposA, -, hscal, -, hshift, -⟩ := hH E ι
  obtain ⟨c0, hc0, hcb⟩ := hshift g⁻¹
  obtain ⟨δ, hδ, -, hb⟩ := exists_coercive_family_of_isCompact_posDef C hC hpd
  refine ((ArtinGaloisProofs.AdelicLocalFiniteness.vec_fin (ι := ι) (E := E) (1 + c0 * B / δ ^ Fintype.card (AutomorphicRepresentationsGL.CP E))).preimage
    (f := fun ℓ : Projectivization E (ι → E) => normalizeCoordinate ℓ.rep) fun ℓ _ ℓ' _ h => ?_).subset ?_
  · obtain ⟨c, hc, e⟩ := exists_eq_smul_of_nrmz_eq _ _ ℓ.rep_nonzero ℓ'.rep_nonzero h
    rw [← Projectivization.mk_rep ℓ, ← Projectivization.mk_rep ℓ', Projectivization.mk_eq_mk_iff']
    exact ⟨c, e.symm⟩
  rintro ℓ ⟨Q, hQ, hlt⟩
  obtain ⟨i0, h0, c, hc, hv⟩ := exists_nrmz_eq_one_and_eq_smul ℓ.rep ℓ.rep_nonzero
  have hv0 : normalizeCoordinate ℓ.rep ≠ 0 := fun h => by rw [h] at h0; exact zero_ne_one h0
  have e1 : archimedeanHeight Q (normalizeCoordinate ℓ.rep) * finiteLatticeHeight g (normalizeCoordinate ℓ.rep) = archimedeanHeight Q ℓ.rep * finiteLatticeHeight g ℓ.rep := by
    rw [hv]; exact hscal Q g _ c hc
  have hF : finiteLatticeHeight (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (normalizeCoordinate ℓ.rep) ≤ c0 * finiteLatticeHeight g (normalizeCoordinate ℓ.rep) := by
    have := hcb g (normalizeCoordinate ℓ.rep); rwa [mul_inv_cancel] at this
  have hA := hposA Q (normalizeCoordinate ℓ.rep) (hpd Q hQ) hv0
  have key : archimedeanHeight Q (normalizeCoordinate ℓ.rep) * finiteLatticeHeight (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (normalizeCoordinate ℓ.rep) < c0 * B := by
    calc _ ≤ archimedeanHeight Q (normalizeCoordinate ℓ.rep) * (c0 * finiteLatticeHeight g (normalizeCoordinate ℓ.rep)) := mul_le_mul_of_nonneg_left hF hA.le
      _ = c0 * (archimedeanHeight Q (normalizeCoordinate ℓ.rep) * finiteLatticeHeight g (normalizeCoordinate ℓ.rep)) := by ring
      _ < c0 * B := mul_lt_mul_of_pos_left (e1 ▸ hlt) hc0
  exact ⟨i0, h0, core (normalizeCoordinate ℓ.rep) i0 h0 Q δ hδ (fun w z => hb Q hQ w z) (c0 * B) key⟩

theorem arch_G (C C' : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (hC : IsCompact C) (hC' : IsCompact C')
    (hpd' : ∀ Q ∈ C', ∀ w, (Q w).PosDef) : ∃ B : ℝ, ∀ γ : GL ι E,
    (∃ Q ∈ C, (fun w => congruenceByInverse (atC w γ) (Q w)) ∈ C') → ∀ w i j, ‖AutomorphicRepresentationsGL.coE w (γ.val i j)‖ ≤ B := by
  obtain ⟨δ, hδ, -, hb⟩ := exists_coercive_family_of_isCompact_posDef C' hC' hpd'
  obtain ⟨M, -, hM⟩ := ArtinGaloisProofs.AdelicLocalFiniteness.diag_bd (E := E) (fun Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ => Q) continuous_id C hC
  refine ⟨max 1 (M / δ), fun γ ⟨Q, hQ, hγQ⟩ w i j => ?_⟩
  have h1 := entry_sq_le (atC w γ) (Q w) 1 δ (fun z => by
    rw [Complex.ofReal_one, one_smul]; exact hb _ hγQ w z) hδ.le i j
  have e : (atC w γ).val i j = AutomorphicRepresentationsGL.coE w (γ.val i j) := rfl
  rw [e] at h1
  refine le_of_sq_le ?_ (norm_nonneg _)
  rw [le_div_iff₀ hδ]
  nlinarith [hM Q hQ w j]

theorem prop_of (C C' : Set (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ)) (g g' : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hC : IsCompact C)
    (hC' : IsCompact C') (hpd' : ∀ Q ∈ C', ∀ w, (Q w).PosDef) :
    {γ : GL ι E | (∃ Q ∈ C, (fun w => congruenceByInverse (atC w γ) (Q w)) ∈ C') ∧
      g'⁻¹ * (rationalToFiniteAdelic γ * g) ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w ι)}.Finite := by
  obtain ⟨Ba, hBa⟩ := arch_G C C' hC hC' hpd'
  obtain ⟨Bf, -, hBf⟩ := conj_bd g g'
  have hS : (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι =>
      {x : E | (∀ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ max Ba Bf) ∧
        ∀ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ max Ba Bf}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => ArtinGaloisProofs.AdelicLocalFiniteness.finite_setOf_bounded_at_all_places₂ (max Ba Bf)
  refine (hS.preimage (f := fun γ : GL ι E => fun i j => γ.val i j) ?_).subset ?_
  · intro a _ b _ h
    exact Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  · rintro γ ⟨hx, hk⟩
    refine fun i _ j _ => ⟨fun u => ?_, fun w => (hBa γ hx w i j).trans (le_max_left _ _)⟩
    rw [absF_coe_eq_norm]
    exact (hBf (rationalToFiniteAdelic γ) _ rfl (fun u a b => int_of_prod hk u a b) u i j).trans (le_max_right _ _)

end ArtinGaloisProofs.AdelicLocalFiniteness

theorem ArtinGalois.RCt.lfinOf_holds : ArtinGalois.RCt.LfinOf := by
  intro h E ι _ _ _ _ _ g C B hC hpd
  exact ArtinGaloisProofs.AdelicLocalFiniteness.finite_lines_height_lt h g C B hC hpd

theorem ArtinGalois.RCt.propAll_holds : ArtinGalois.RCt.PropAll := by
  intro E ι _ _ _ _ _ C C' g g' hC hC' _ hpd'
  exact ArtinGaloisProofs.AdelicLocalFiniteness.prop_of C C' g g' hC hC' hpd'

end
