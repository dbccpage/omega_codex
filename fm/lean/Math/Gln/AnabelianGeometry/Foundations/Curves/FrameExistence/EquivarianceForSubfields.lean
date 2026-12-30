import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.SubfieldStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.HomomorphismIndependence
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.InverseAutomorphismAction
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.NonTorsionSum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.MatrixLemmas

noncomputable section

open Classical

namespace PadicSections.G.JacobianMapEquivariance

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.HomomorphismIdentity Matrix

theorem eqW (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hHm : HomClosedUnderOperations) (hMx1 : TorsionMapsHaveIntegralMatrices) (hTlE : ExistsTorsionBasisWithWeilPairing) (hRk : HomFinitelyGeneratedIntegral) (hBI : TateMapOnPicard) (hJG : JacobianPointsPassToProducts)
    (hGp : PadicSections.G.ModelStatements.GpE) : PadicSections.G.SubfieldStatements.EqW := by
  intro p l _ k Ω _ _ _ hp hl hU F F' _ _ _ _ M MX hM hMX T₀ Φ dd η i hJ hT ζ ι₀ Ψ hZt hTl
    T₁ Φ₁ dd₁ η₁ i₁ hJ₁ hT₁ φ n₁ r c u hn₁ hu hc0 hcl hId s' s hφs γ hγ γ₁ hγ₁ hl1 hl2 t X X₁ Y Y₁
    hX₁ hY₁ huXY
  haveI : IsAlgClosed Ω := hU.2.2.1
  set G := JacobianPushHom hJ (ka γ) with hGdef
  set G₁ := JacobianPushHom hJ₁ (ka γ₁) with hG₁def
  set G₁' := JacobianPushHom hJ₁ (ka γ₁⁻¹) with hG₁'def
  have hG₁'G₁ : ∀ y, G₁' (G₁ y) = y := by
    intro y; obtain ⟨Z, rfl⟩ := QuotientAddGroup.mk_surjective y
    show ZarhinThetaJacobians.cl T₁ (DegreeZeroDivisorPushHom i₁ (ka γ₁⁻¹) (DegreeZeroDivisorPushHom i₁ (ka γ₁) Z)) = ZarhinThetaJacobians.cl T₁ Z
    rw [PadicSections.G.PlaceDivisorPush.degreeZeroDivisorPushHom_inv_apply]
  have hA := hInducedJacobianMapProperty p k k Ω hp hU M.C hM.2.1.1 hM.2.1 T₀ Φ dd η i hJ hT γ hγ (DegreeZeroDivisorPushHom i (ka γ))
    (DegreeZeroDivisorPushHom i (ka γ⁻¹)) G (JacobianPushHom hJ (ka γ⁻¹)) (degreeZeroDivisorPushHom_spec i _)
    (degreeZeroDivisorPushHom_spec i _) (jacobianPushHom_cl hJ _) (jacobianPushHom_cl hJ _)
  have hA1 := hInducedJacobianMapProperty p k k Ω hp hU MX.C hMX.2.1.1 hMX.2.1 T₁ Φ₁ dd₁ η₁ i₁ hJ₁ hT₁ γ₁ hγ₁
    (DegreeZeroDivisorPushHom i₁ (ka γ₁)) (DegreeZeroDivisorPushHom i₁ (ka γ₁⁻¹)) G₁ G₁' (degreeZeroDivisorPushHom_spec i₁ _)
    (degreeZeroDivisorPushHom_spec i₁ _) (jacobianPushHom_cl hJ₁ _) (jacobianPushHom_cl hJ₁ _)
  have hGH : G ∈ Hom k T₀ T₀ := hA.1.1
  have hG₁'H : G₁' ∈ Hom k T₁ T₁ := hA1.1.2.1
  set w : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁ := fun t => (G₁'.comp (u t)).comp G with hwdef
  have hwH : ∀ t, w t ∈ Hom k T₀ T₁ := by
    intro t
    have h1 := (hHm p k k Ω hp hU _ _ _ T₀ T₀ T₁ hT hT hT₁).2.1 G hGH (u t) (hu t)
    exact (hHm p k k Ω hp hU _ _ _ T₀ T₁ T₁ hT hT₁ hT₁).2.1 _ h1 G₁' hG₁'H
  obtain ⟨g, hg⟩ := TorsionMatrixExistence.exists_padic_matrix_of_addMonoidHom hMx1 ι₀ ι₀ hTl.1 hTl.1 hTl.2.1 G
  obtain ⟨κ, hκr, -, hκex, -⟩ := hBI p l k Ω hp hU F M hM T₀ Φ dd η i hJ hT ζ ι₀ Ψ hTl hl
  have real : ∀ v : Fin (2 * M.C.g) → ℚ_[l], ∃ (x : AddCommGroup.primaryComponent (B.Pic k F) l)
      (D : B.HDiv k F) (D' : B.HDiv k F') (X : T₀.M) (X' : T₁.M), x.1 = QuotientAddGroup.mk D ∧
      (i X : M.C.Dv) = M.md D ∧ ZarhinThetaJacobians.cl T₀ X = ι₀ v ∧ n₁ • φ x = QuotientAddGroup.mk D' ∧
      (i₁ X' : MX.C.Dv) = MX.md D' := by
    intro v
    obtain ⟨X, D, hX, hiX, hκD⟩ := hκex v
    have hmem : (QuotientAddGroup.mk D : B.Pic k F) ∈ AddCommGroup.primaryComponent (B.Pic k F) l := by
      rw [← hκD, ← hκr]; exact ⟨v, rfl⟩
    set x : AddCommGroup.primaryComponent (B.Pic k F) l := ⟨_, hmem⟩
    obtain ⟨a, ha⟩ := hmem
    obtain ⟨D', hD'⟩ := QuotientAddGroup.mk_surjective (n₁ • φ x)
    have hxa : l ^ a • x = 0 := Subtype.ext ha
    have hD'a : l ^ a • D' ∈ Prin k F' := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change l ^ a • (QuotientAddGroup.mk D' : B.Pic k F') = 0
      rw [hD', smul_comm, ← map_nsmul, hxa, map_zero, smul_zero]
    have hdiv := PadicSections.G.ModelDegreeZeroDivisor.md_mem_div0_of_nsmul_mem_prin hU MX hMX D' (l ^ a) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) hD'a
    refine ⟨x, D, D', X, i₁.symm ⟨_, hdiv⟩, rfl, hiX, hX, hD'.symm, by simp⟩
  have hIdw : ∀ (v : Fin (2 * M.C.g) → ℚ_[l]) (x : AddCommGroup.primaryComponent (B.Pic k F) l)
      (D : B.HDiv k F) (D' : B.HDiv k F') (X : T₀.M) (X' : T₁.M), x.1 = QuotientAddGroup.mk D →
      (i X : M.C.Dv) = M.md D → ZarhinThetaJacobians.cl T₀ X = ι₀ v → n₁ • φ x = QuotientAddGroup.mk D' →
      (i₁ X' : MX.C.Dv) = MX.md D' → ZarhinThetaJacobians.cl T₁ X' = ∑ t, w t (ι₀ ((c t : ℚ_[l]) • v)) := by
    intro v x D D' X X' h1 h2 h3 h4 h5
    have hx2 : B.Pic.push s' x.1 ∈ AddCommGroup.primaryComponent (B.Pic k F) l := by
      obtain ⟨a, ha⟩ := x.2
      exact ⟨a, by rw [← map_nsmul, ha, map_zero]⟩
    set x₂ : AddCommGroup.primaryComponent (B.Pic k F) l := ⟨_, hx2⟩
    have e1 : x₂.1 = QuotientAddGroup.mk (B.HDiv.push s' D) := by
      show B.Pic.push s' x.1 = _; rw [h1]; rfl
    have e2 : (i (DegreeZeroDivisorPushHom i (ka γ) X) : M.C.Dv) = M.md (B.HDiv.push s' D) := by
      rw [degreeZeroDivisorPushHom_spec, h2, PadicSections.G.PlaceDivisorPush.div_push M hM s' γ hl1]
    have e3 : ZarhinThetaJacobians.cl T₀ (DegreeZeroDivisorPushHom i (ka γ) X) = ι₀ (g *ᵥ v) := by
      rw [← hg v, ← h3]; rfl
    have e4 : n₁ • φ x₂ = QuotientAddGroup.mk (B.HDiv.push s D') := by
      rw [hφs x x₂ rfl, ← map_zsmul, h4]; rfl
    have e5 : (i₁ (DegreeZeroDivisorPushHom i₁ (ka γ₁) X') : MX.C.Dv) = MX.md (B.HDiv.push s D') := by
      rw [degreeZeroDivisorPushHom_spec, h5, PadicSections.G.PlaceDivisorPush.div_push MX hMX s γ₁ hl2]
    have hI := hId (g *ᵥ v) x₂ _ _ _ _ e1 e2 e3 e4 e5
    have e6 : ∀ t, ι₀ ((c t : ℚ_[l]) • (g *ᵥ v)) = G (ι₀ ((c t : ℚ_[l]) • v)) := fun t => by
      rw [hg, Matrix.mulVec_smul]
    calc ZarhinThetaJacobians.cl T₁ X' = G₁' (G₁ (ZarhinThetaJacobians.cl T₁ X')) := (hG₁'G₁ _).symm
      _ = G₁' (ZarhinThetaJacobians.cl T₁ (DegreeZeroDivisorPushHom i₁ (ka γ₁) X')) := rfl
      _ = ∑ t, w t (ι₀ ((c t : ℚ_[l]) • v)) := by
        rw [hI, map_sum]; simp only [e6]; rfl
  set b : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁ := fun t => u t - w t with hbdef
  have hzero : ∀ v, ∑ t, b t (ι₀ ((c t : ℚ_[l]) • v)) = 0 := by
    intro v
    obtain ⟨x, D, D', X, X', h1, h2, h3, h4, h5⟩ := real v
    have a1 := hId v x D D' X X' h1 h2 h3 h4 h5
    have a2 := hIdw v x D D' X X' h1 h2 h3 h4 h5
    simp only [b, AddMonoidHom.sub_apply, Finset.sum_sub_distrib]
    rw [← a1, ← a2, sub_self]
  obtain ⟨⟨ι₁, Ψ₁, hTl₁⟩, -⟩ := hTlE p k k Ω hp hU MX.C.g MX.C.g T₁ T₁ hT₁ hT₁ l ζ hl hZt
  choose Mt hMt using fun t => TorsionMatrixExistence.exists_padic_matrix_of_addMonoidHom hMx1 ι₀ ι₁ hTl.1 hTl₁.1 hTl₁.2.1 (b t)
  have hbH : ∀ t, b t ∈ Hom k T₀ T₁ := by
    intro t
    have hm := hHm p k k Ω hp hU _ _ _ T₀ T₁ T₁ hT hT₁ hT₁
    have hneg := (hm.1 (w t) (hwH t) (w t) (hwH t)).2
    have := (hm.1 (u t) (hu t) (-w t) hneg).1
    simpa [b, sub_eq_add_neg] using this
  have hsum : ∑ t, (c t : ℚ_[l]) • Mt t = 0 := by
    apply PadicSections.G.MatrixCombinationVanishing.matrix_eq_zero_of_norm_mulVec_le_one
    intro v i'
    have e : ι₁ ((∑ t, (c t : ℚ_[l]) • Mt t) *ᵥ v) = 0 := by
      rw [Matrix.sum_mulVec, map_sum]
      conv_rhs => rw [← hzero v]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← hMt t]
    exact (hTl₁.1 _).1 e i'
  obtain ⟨P, hP⟩ := hGp k Ω p hp hU M.C hM.2.1.1
  have hd1 := (PadicSections.V.CBaseT_base Ω M.C.F hM.2.1.1.1).2.2.2.2.2.1
  have hdeg : (M.C.pnt P - M.C.pnt M.C.inf : M.C.Dv) ∈ B.DegreeZeroDivisors Ω M.C.F := by
    apply AddMonoidHom.mem_ker.2
    rw [map_sub]
    show HDiv.deg (Finsupp.single P 1) - HDiv.deg (Finsupp.single M.C.inf 1) = 0
    simp [HDiv.deg, hd1]
  have hGc := hJG.1 p k k Ω hp hU _ T₀ hT M.C Φ dd η i hM.2.1 hJ P hP (i.symm ⟨_, hdeg⟩) (by simp)
  have hb0 := PadicSections.G.MatrixCombinationVanishing.hom_eq_zero_of_matrix_sum_eq_zero hRk hp hU hT hT₁ ζ ι₀ ι₁ Ψ Ψ₁ hl hTl hTl₁ _ _ hGc c hcl b Mt
    (fun t => ⟨hbH t, hMt t⟩) hsum
  have hw : u t = w t := sub_eq_zero.1 (hb0 t)
  rw [degreeZeroDivisorPushHom_eq i (ka γ) X X₁ hX₁, degreeZeroDivisorPushHom_eq i₁ (ka γ₁) Y Y₁ hY₁]
  show u t (G (ZarhinThetaJacobians.cl T₀ X)) = G₁ (ZarhinThetaJacobians.cl T₁ Y)
  rw [← huXY]
  have e := DFunLike.congr_fun hw (ZarhinThetaJacobians.cl T₀ X)
  rw [e]
  show u t (G (ZarhinThetaJacobians.cl T₀ X)) = G₁ (G₁' (u t (G (ZarhinThetaJacobians.cl T₀ X))))
  obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (u t (G (ZarhinThetaJacobians.cl T₀ X)))
  rw [← hZ]
  show ZarhinThetaJacobians.cl T₁ Z = ZarhinThetaJacobians.cl T₁ (DegreeZeroDivisorPushHom i₁ (ka γ₁) (DegreeZeroDivisorPushHom i₁ (ka γ₁⁻¹) Z))
  rw [PadicSections.G.PlaceDivisorPush.gM_inv2]

end PadicSections.G.JacobianMapEquivariance
