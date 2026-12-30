import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.CrystallineComparison
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.Main

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Matrix Family ProP.Count Two.Comparison
open Two (Model)
open Eigenforms.Summands (HasLineOrHyperplane IsSemilinear isSemilinear_periodAlgebra mulVec_mem_of_not_hasEventuallyStableLine)
open ProP.Comparison.Fontaine hiding exists_large_field isSimilitude_per connectedPart tatePoint weilRoot
  isRootSystem_weilRoot
open ProP.Comparison.Fontaine.Parts hiding action_similitude action_commute incl_mul_rep rep_mul_proj
  isUnit_rep dual_mul_contragredient exists_arePeriods

variable {ι : ℂ ≃+* ℂ_[2]} {g r e : ℕ} {Ω : Mat g ℂ} {τ : ℂ ≃+* ℂ} {f : ℕ → Mat (g + g) ℂ} {S : Finset (Mat (g + g) ℤ)}

theorem exists_semilinearPeriods {M : Model ι Ω}
    (finite : ∃ K : IntermediateField ℚ_[2] ℂ_[2], FiniteDimensional ℚ_[2] K ∧ M.IsOver K)
    (alg : ∀ β β', IsAlgebraic ℚ_[2] (ι (null Ω β / null Ω β'))) {N : Set (ℂ ≃+* ℂ)} (hN : N ∈ decomposition ι)
    (hS : ∀ φ ∈ S, IsHom Ω Ω φ) (sen : AnabelianReciprocityLaw.DeRham.AxSenTate 2) (hτ : IsInertial ι τ)
    (hf : ∀ k ≤ e, ∃ (Ω' : Mat g ℂ) (M' : Model ι Ω'), M.Conjugates (τ ^ k) M' ∧
      classes M'.law.quasiLog = act ((f k).map ι) (classes M.integrals)) :
    ∃ (H : Subgroup (ℂ ≃+* ℂ)) (B : Type) (_ : CommRing B) (_ : Algebra ℂ_[2] B) (P : PeriodAlgebra 2 H τ B)
      (W : Submodule ℂ_[2] (Fin (g + g) → ℂ_[2])) (X : Mat (g + g) B),
      (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι ∧ (H : Set (ℂ ≃+* ℂ)) ⊆ N ∧ IsSemilinear ι P ∧
        IsPeriodMatrixOn ι Ω e f P S W X ∧ ∀ A, act A (classes M.integrals) = 0 → Kills A W X := by
  have I := formalGroupHypotheses ι
  have H := I.points g Ω M
  obtain ⟨Z, hZ, commutator⟩ := exists_commutator_mem H I
  have fix : ∀ᶠ σ in decomposition ι, ∀ c ∈ Z, σ c = c := Z.eventually_all.2 fun c hc =>
    decomposition_le_fixing (S := ∅) (by simp) <| Filter.mem_iInf_of_mem c <|
      Filter.mem_iInf_of_mem ((hZ c hc).tower_top _) (Filter.mem_principal_self _)
  obtain ⟨K, fin, normal, hK, small, maps⟩ := exists_large_field I finite alg (Filter.inter_mem hN fix) hS
  obtain ⟨D, i, label, point⟩ := exists_torsion_connectedPart_weilPairing H
  obtain ⟨P⟩ := nonempty_periodRing sen K (isRootSystem_weilRoot ι)
  have hF := I.law g Ω M K hK
  obtain ⟨π, hπ⟩ := ProP.Comparison.periodMapExists 2 g K _ _ P D (isRootSystem_weilRoot ι) hF
  have per := isSimilitude_periodMatrix M
  refine (exists_periodMatrix (ι := ι) (e := e) (f := f) (S := S) (periodAlgebra P hτ)
    (fun t => eighthOfPeriods π (i t)) (M.per⁻¹.map ι) (per.inv.map (ι : ℂ →+* ℂ_[2]))
    (fun σ h => (small σ h).2) (commutator _ fun σ h => ⟨h.1, (small σ h).2, (small σ h).1.2⟩)
    (fun s t => ?_) (fun c t => ?_) (fun s t => eighth_legendre hπ (label s) (label t)) (fun σ h s => ?_)
    (fun φ hφ => ?_) fun k hk t => ?_).elim
    fun X hX => ⟨_, _, _, _, _, _, X, galoisGroup_mem_decomposition, fun σ h => (small σ h).1.1,
      isSemilinear_periodAlgebra sen P hτ, hX.1,
      fun A hA => hX.2 A fun t => mulVec_eighth_eq_zero hπ hF (fun m => ?_) hA _⟩
  · exact (congrArg (eighthOfPeriods π) (i.map_add s t)).trans (eighth_add hπ ..)
  · exact (congrArg (eighthOfPeriods π) (i.map_smul c t)).trans (eighth_smul hπ ..)
  · obtain ⟨t, ht, pt⟩ := exists_conjugate_tatePoint H I H h.1
      ⟨(small σ h).2, fun a β β' => h.2 _ (hK.2 a β β')⟩
      (Varieties.isTateMatrix_tate 2 M.isPeriodMatrix (small σ h).2) s
    simp only [← point] at pt
    exact ⟨t, ht, eighth_gal hπ hτ h pt⟩
  · have h := I.homs _ _ _ _ M M φ (hS φ hφ)
    refine ⟨1, one_ne_zero, M.per.map ι * φ.map (Int.cast : ℤ → ℂ_[2]) * M.per⁻¹.map ι, ?_, fun s => ?_⟩
    · rw [← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ per.isUnit_det]
      simp
    obtain ⟨t, ht, pt⟩ := exists_map_tatePoint H h s
    simp only [← point] at pt
    exact ⟨t, by rwa [one_smul],
      eighth_natural hπ hF h.constantCoeff_eq h.integral (maps φ hφ) (classes_subst_quasiLog h) pt⟩
  · obtain ⟨Ω', M', conj, bounded⟩ := hf k hk
    exact eighth_hodge hπ hF I hτ (Varieties.isInertial_pow hτ k) conj bounded (point · t)
  · rw [← i.map_zero, point, Submodule.coe_zero, tatePoint_eq H labels_zero, map_zero, H.zero.2]

theorem exists_periods_of_not_hasLineOrHyperplane {B : Type} [CommRing B] [Algebra ℂ_[2] B] {H : Subgroup (ℂ ≃+* ℂ)}
    {P : PeriodAlgebra 2 H τ B} {W : Submodule ℂ_[2] (Fin (g + g) → ℂ_[2])} {M : Mat (g + g) B} (R : Summand Ω r)
    (hΩ : IsPeriodMatrix Ω) (h : IsPeriodMatrixOn ι Ω e f P S W M)
    (hH : (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι)
    (hf : ∀ k ≤ e, ∃ F T : Mat (g + g) ℂ_[2], IsSimilitude F ∧ (f k).map ι = F * T ∧
      Kills (Varieties.rosati T * T - 1) W M)
    (hR : ¬HasLineOrHyperplane (decomposition ι) (R.rep ι))
    (hS : R.incl * R.proj ∈ Submodule.span ℂ ((Matrix.map · (Int.cast : ℤ → ℂ)) '' (S : Set _))) :
    (∀ N, Kills N W M → N * R.incl.map ι = 0) ∧
    ∃ A A', ArePeriods P (R.rep ι) (fun k => (firstKind (f k)).map ι * R.incl.map ι) (Set.Iic e) A A' := by
  have hT := Two.Tate.tateRespectsStructure
  have unit (σ) (hσ : σ ∈ H) := isUnit_rep ι R hT hΩ (h.isConjugate σ hσ)
  have incl_mem : ∀ v, R.incl.map ι *ᵥ v ∈ W := mulVec_mem_of_not_hasEventuallyStableLine (mt .inr hR) hH h.action_mem
    h.commutator_mem fun σ hσ => ⟨1, by rw [one_smul, incl_mul_rep ι R hT hΩ (h.isConjugate σ hσ)]⟩
  have dual_mem : ∀ v, dual ι R *ᵥ v ∈ W := mulVec_mem_of_not_hasEventuallyStableLine (ρ := fun σ => (R.rep ι σ)⁻¹ᵀ)
    (fun h => hR (.inl (h.of_mul_eq_one (Filter.mem_of_superset hH fun σ hσ => mul_nonsing_inv _ (unit σ hσ))))) hH
    h.action_mem h.commutator_mem fun σ hσ => dual_mul_contragredient ι R hT hΩ (h.isConjugate σ hσ)
  have col {D : Matrix (Fin (g + g)) (Fin r) ℂ_[2]} (hD : ∀ v, D *ᵥ v ∈ W) (a) : D.col a ∈ W :=
    mulVec_single_one D a ▸ hD _
  have restrict {X Y : Mat (g + g) B} (hX : ∀ v ∈ W, (X - Y) *ᵥ algebraMap ℂ_[2] B ∘ v = 0) :
      X * const B (R.incl.map ι) = Y * const B (R.incl.map ι) := by
    rw [← sub_eq_zero, ← Matrix.sub_mul]
    exact Matrix.ext fun a b => congrFun (hX _ (col incl_mem b)) a
  set A := const B (R.proj.map ι) * (M * const B (R.incl.map ι)) with hA
  have stable : const B (R.incl.map ι) * A = M * const B (R.incl.map ι) := by
    have := commute_of_mem_span ((algebraMap ℂ_[2] B).comp (ι : ℂ →+* ℂ_[2]))
      (fun φ hφ => restrict (h.natural φ hφ)) hS
    rw [show (R.incl * R.proj).map ((algebraMap ℂ_[2] B).comp (ι : ℂ →+* ℂ_[2])) =
      const B (R.incl.map ι) * const B (R.proj.map ι) from Matrix.map_mul] at this
    simpa only [Matrix.mul_assoc, ← const_mul (R.proj.map ι), R.map_proj_mul_map_incl, const_one,
      Matrix.mul_one] using this.symm
  obtain ⟨c, hc, legendre⟩ := h.legendre
  have adjoint : c⁻¹ • (const B (dual ι R)ᵀ * Mᵀ * const B (riemannForm ℂ_[2] g) *
      const B (R.incl.map ι)) * A = P.t • 1 := by
    have : const B (dual ι R)ᵀ *
        ((Mᵀ * riemannForm B g * M - (c • P.t) • riemannForm B g) * const B (R.incl.map ι)) = 0 :=
      Matrix.ext fun a b => legendre _ (col dual_mem a) _ (col incl_mem b)
    rw [← map_riemannForm (algebraMap ℂ_[2] B), ← const_eq, Matrix.sub_mul, Matrix.mul_sub, sub_eq_zero,
      Matrix.smul_mul, Matrix.mul_smul, ← const_mul, ← const_mul, ← Matrix.mul_assoc (dual ι R)ᵀ,
      dual_pairing, const_one, smul_assoc] at this
    rw [smul_mul_assoc, inv_smul_eq_iff₀ hc, ← this]
    simp only [Matrix.mul_assoc, stable]
  have vanish (N) (hN : Kills N W M) : N * R.incl.map ι = 0 := by
    have : Nontrivial B := P.θ.toRingHom.domain_nontrivial
    have regular : IsRegular A.det := by
      have := congrArg det adjoint
      rw [det_mul, det_smul (1 : Mat r B), det_one, mul_one] at this
      exact (isRegular_mul_iff.1 (this ▸ P.isRegular_t.pow _)).2
    have zero : const B N * M * const B (R.incl.map ι) = 0 :=
      Matrix.ext fun a b => congrFun (hN _ (col incl_mem b)) a
    rw [Matrix.mul_assoc, ← stable, ← Matrix.mul_assoc, ← const_mul] at zero
    replace zero := congrArg (· * A.adjugate) zero
    simp only [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.zero_mul] at zero
    refine const_injective (B := B) (Matrix.ext fun a b => regular.left ?_)
    simpa using congrFun₂ zero a b
  refine ⟨vanish, A, _, adjoint, unit, fun σ hσ => ?_, fun k hk => ?_, fun k hk v hv => ?_⟩
  · simp only [hA, map_product, Parts.map_const, restrict (h.gal σ hσ), ← const_eq, Matrix.mul_assoc,
      ← const_mul, incl_mul_rep ι R hT hΩ (h.isConjugate σ hσ)]
  · have := congrArg (fun X => (Matrix.map X (P.gal (τ ^ k))).map P.θ) stable
    simp only [map_product, Parts.map_const, const_self] at this
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc]
    exact Matrix.ext fun a b => congrFun (h.hodge k hk _ (col incl_mem b)) a
  · obtain ⟨F, T, ⟨d, hd, symplectic⟩, frame, kills⟩ := hf k hk
    simp only [map_const_smul, map_product, Parts.map_const, const_self, transpose_map]
    rw [smul_mulVec, ← transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    refine smul_eq_zero_of_right _ (funext fun a => ?_)
    have ha := h.hodge k hk _ (col dual_mem a)
    rw [← mulVec_mulVec, firstKind, ← submatrix_map] at ha hv
    have split (x) : ((f k).map ι).submatrix (Fin.castAdd g) id *ᵥ x =
        F.submatrix (Fin.castAdd g) id *ᵥ T *ᵥ x := by
      rw [frame, mulVec_mulVec]
      rfl
    have fixed := vanish _ kills
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at fixed
    have pairing (x) : x ⬝ᵥ riemannForm ℂ_[2] g *ᵥ R.incl.map ι *ᵥ v =
        T *ᵥ x ⬝ᵥ riemannForm ℂ_[2] g *ᵥ T *ᵥ R.incl.map ι *ᵥ v := by
      conv_lhs => rw [← fixed]
      rw [← vecMul_transpose T x, ← dotProduct_mulVec]
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, Varieties.riemannForm_mul_rosati]
    rw [split] at ha hv
    exact ((pairing _).trans (lagrangian hd symplectic ha hv) :)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
