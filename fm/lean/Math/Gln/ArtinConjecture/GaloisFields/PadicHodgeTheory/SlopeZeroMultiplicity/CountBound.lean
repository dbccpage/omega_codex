import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopeZeroMultiplicity.InertiaFixedRows
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopeZeroMultiplicity.UnramifiedQuotientBound
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopeZeroMultiplicity.EigenvaluePart
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SlopeZeroCount
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev βQ : Qp p ⊗[ℤ_[p]] Bcris p →ₐ[Qp p] TT p := coeffTensorMap (Qp p) (βT ℤ_[p])

theorem βQ_σ (g : Γ p) (x : Qp p ⊗[ℤ_[p]] Bcris p) : βQ (algClosureTensorMap (σB g) x) = sT g (βQ x) :=
  cmap_tmap_eq_tmap_cmap (fun y => βT_σ g y) x

theorem βQ_φ (x : Qp p ⊗[ℤ_[p]] Bcris p) : βQ (coeffTensorMap (Qp p) φB x) = fT (βQ x) :=
  cmap_tmap_eq_tmap_cmap (fun y => βT_φ y) x

theorem βQ_φi (f : ℕ) (x : Qp p ⊗[ℤ_[p]] Bcris p) :
    βQ ((coeffTensorMap (Qp p) φB)^[f] x) = (⇑fT)^[f] (βQ x) :=
  Function.Semiconj.iterate_right (f := βQ) (fun y => βQ_φ y) f x

theorem exists_period_matrix_Bmax {H : Subgroup (Γ p)} {ρ : LRep p n} {f : ℕ} {R : Matrix (Fin n) (Fin n) (Qp p)} (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f R) :
    ∃ P : GL (Fin n) (TT p), (∀ g ∈ H, acT sT ρ g P.val = P.val) ∧
      P.val.map (⇑fT)^[f] = P.val * R.map (algebraMap (Qp p) (TT p)) := by
  obtain ⟨W, h1, h2⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.map βQ.toRingHom W, fun g hg => ?_, ?_⟩
  · have := congrArg (·.map βQ) (h1 g hg)
    simp only [act, Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes] at this
    refine Eq.trans ?_ this
    simp only [acT, Matrix.GeneralLinearGroup.map]
    congr 1
    ext i j
    simp only [Matrix.map_apply]
    exact (βQ_σ g _).symm
  · have := congrArg (·.map βQ) h2
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes] at this
    refine Eq.trans ?_ this
    ext i j
    simp only [Matrix.map_apply, Matrix.GeneralLinearGroup.map]
    exact (βQ_φi f _).symm

theorem root_ne (R : Matrix (Fin n) (Fin n) (Qp p)) (hR : IsUnit R) (α : Qp p) (hα : α ∈ R.charpoly.roots) : α ≠ 0 := by
  rintro rfl
  have h := Matrix.det_eq_prod_roots_charpoly R
  rw [Multiset.prod_eq_zero hα] at h
  exact ((Matrix.isUnit_iff_isUnit_det R).1 hR).ne_zero h

theorem slope_zero_iff (f : ℕ) (f0 : 0 < f) (α : Qp p) (hα : α ≠ 0) :
    (0 : ℝ) = Real.logb p ‖α‖ / f ↔ ‖α‖ = 1 := by
  have hf : (f : ℝ) ≠ 0 := by exact_mod_cast f0.ne'
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · intro h
    have h1 : Real.logb p ‖α‖ = 0 := by
      rcases div_eq_zero_iff.1 h.symm with h2 | h2
      · exact h2
      · exact absurd h2 hf
    rcases Real.logb_eq_zero.1 h1 with h3 | h3 | h3 | h3 | h3 | h3
    · linarith
    · linarith
    · linarith
    · exact absurd (norm_eq_zero.1 h3) hα
    · exact h3
    · linarith [norm_nonneg α]
  · intro h
    rw [h, Real.logb_one, zero_div]

theorem count_le (hUnr : ArtinGalois.AutomorphyLiftingGlobalData.UnrRepEx) (hFS : ArtinGalois.AutomorphyLiftingGlobalData.FrobeniusPeriodicElements₂) (H : Subgroup (Γ p)) (W : LRep p n) (hc : Crys H W)
    (hT : ∀ δ M, HasHT H W δ M → ∀ m ∈ M, m ≤ 0) (s : Multiset ℝ) (hs : ArtinGalois.Data.Slopes H W s) :
    s.count 0 ≤ ArtinGalois.Data.UnrQuot H W := by
  classical
  have hH : IsOpen (H : Set (Γ p)) := hc.1.1
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree hH
  obtain ⟨γ, hγ, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  have f0 : 0 < f := hf.1.1
  obtain ⟨r, N, hWD, hsl⟩ := hs
  have hseq := hsl γ hγ f f0 hd
  have hfm := (EichlerShimuraIwahori.laws_holds p).wd n H W f r N γ hf.1 hc hWD hγ hd
  have hRu : IsUnit (r γ) := (EichlerShimuraIwahori.laws_holds p).unit n H W f _ hfm
  obtain ⟨P, hP, hPf⟩ := exists_period_matrix_Bmax hfm
  have hP0 := inv_F0 hc.1 P hP hT
  obtain ⟨e, Y, Yr, A, hYYr, hAY, hAr, hcnt⟩ := part_ex (K := Qp p) (fun α => ‖α‖ = 1) (r γ)
  have hAdelicDetProperties : A.det ≠ 0 := by
    rw [Matrix.det_eq_prod_roots_charpoly]
    refine Multiset.prod_ne_zero fun h0 => ?_
    have := hAr 0 (Polynomial.isRoot_of_mem_roots h0)
    simp at this
  let Ag : GL (Fin e) (Qp p) := ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hAdelicDetProperties)).unit
  have hAg : Ag.val = A := IsUnit.unit_spec _
  obtain ⟨ρu, hρu, hun, hργ⟩ := hUnr p e f H γ Ag hH hf hγ hd (fun α h => hAr α (hAg ▸ h))
  have hfmu := (EichlerShimuraIwahori.laws_holds p).unr e H ρu f γ hf.1 hρu hun hγ hd
  rw [hργ, hAg] at hfmu
  obtain ⟨U, hU, hUf⟩ := exists_period_matrix_Bmax hfmu
  have hUl := PadicHodge.crystalline_weight_zero_of_unramified p e H ρu hρu hun
  have hU0 := per_F0 hρu U hU (fun δ M hM m hm => by
    rw [hasHodgeTateWeights_unique hM (hUl.2 δ)] at hm
    rw [Multiset.eq_of_mem_replicate hm])
  have hx := x_fix hFS hH f f0 P hP hP0 (r γ) hPf U hU hU0 A hUf Y hAY hun
  have hXZ : (U.val * Y.map (algebraMap (Qp p) (TT p)) * P⁻¹.val) *
      (P.val * Yr.map (algebraMap (Qp p) (TT p)) * U⁻¹.val) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P⁻¹.val, Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc (Y.map _), ← Matrix.map_mul, hYYr,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Units.mul_inv]
  have hle := rank_bound hc.1.2.1 _ _ hXZ hx
  have hcount : s.count 0 = ((r γ).charpoly.roots.filter (fun α => ‖α‖ = 1)).card := by
    rw [hseq, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun α hα => slope_zero_iff f f0 α (root_ne _ hRu α hα)
  omega

end ArtinGaloisProofs.SlopeZeroCount
