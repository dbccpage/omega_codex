import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.SpecialFibreModel
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ProductPairingsIsogenyAdjoint
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace DerivedPatching.FrobeniusClosedPointReduction
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
variable (c : Cy)
instance algk : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
theorem lz : (c.L.l : c.κ) = 0 := by
  have h1 : ((c.L.l : ℕ) : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  simpa using h3
variable {c}
theorem pts_inj {x y : c.A.Pts} (h : x.1 ≫ c.ia = y.1 ≫ c.ia) : x = y := by
  have e2 : c.A.i ≫ c.A.f = c.A.fs ≫ spm (residue c.𝒪) := c.A.sqs.w
  have ex : x.1 ≫ c.A.fs = 𝟙 _ := x.2
  have ey : y.1 ≫ c.A.fs = 𝟙 _ := y.2
  refine Subtype.ext (c.A.sqs.hom_ext (c.sq.hom_ext ?_ ?_) (ex.trans ey.symm))
  · simpa [Cy.ia] using h
  · rw [Category.assoc, Category.assoc, e2, reassoc_of% ex, reassoc_of% ey]
theorem reduction_comp_specialFibre_inclusion₂ (y : c.A.Lifts) : y.red.1 ≫ c.ia = spm (residue c.𝒪) ≫ y.1 ≫ c.a := by
  have h : y.red.1 ≫ c.A.i = spm (residue c.𝒪) ≫ y.1 := c.A.sqs.lift_fst _ _ _
  rw [Cy.ia, ← Category.assoc, h, Category.assoc]
variable {w : c.D.I} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem ord_pt (hs : ReductionSystemSubspaces₂) (he : RSysEq) (hl : HeckeTypeLattices) (hA : ClosedPointLiftsAndCounts) (G : GD₀ c w v) (p : G.R.P) (δ : LocalGL4 v)
    (ho : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction (G.R.u p))) (hδ : IsFLat (G.R.sys.W₁ p) 1 δ) :
    ∃ (z : Sp c.κ ⟶ (G.J 2 (by omega) (by omega)).C) (φ : Hom (G.R.u p).X (G.R.u (G.R.act p δ)).X),
      (G.J 2 (by omega) (by omega)).Rep c.sκ z (G.R.u p) (G.R.u (G.R.act p δ)) φ ∧ FTy c.toCx w _ _ φ ∧
      z ≫ (G.J 2 (by omega) (by omega)).c₂ = (G.R.pt p).red.1 ≫ c.ia ∧
      z ≫ (G.J 2 (by omega) (by omega)).c₁ = (G.R.pt (G.R.act p δ)).red.1 ≫ c.ia := by
  have deg := G.lw.deg
  have hW := (hs _ _ c.L _ c.κ E v w _ G.R.sys (lz c) deg c.ht p).2.2.2.2.1 ho
  have hT : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 2 := ((hl E v _ deg).2.2 _ hW.2).1 δ hδ
  have hB := ((hl E v _ deg).2.1 2 (by omega) δ hT).1
  obtain ⟨z, e2, e1, hP⟩ := ((hA c w E v G).2.2.2 2 (by omega) (by omega)).2.1 p δ hT
  have k2 : (spm (residue c.𝒪) ≫ z) ≫ (G.J 2 (by omega) (by omega)).c₂ = (G.R.pt p).red.1 ≫ c.ia := by
    rw [Category.assoc, e2, reduction_comp_specialFibre_inclusion₂]
  have k1 : (spm (residue c.𝒪) ≫ z) ≫ (G.J 2 (by omega) (by omega)).c₁ = (G.R.pt (G.R.act p δ)).red.1 ≫ c.ia := by
    rw [Category.assoc, e1, reduction_comp_specialFibre_inclusion₂]
  obtain ⟨φ, hφ⟩ := (G.J 2 (by omega) (by omega)).ex c.sκ (spm (residue c.𝒪) ≫ z) (G.R.u p) (G.R.u (G.R.act p δ))
    (by rw [k2]; exact G.R.holds_at_field p) (by rw [k1]; exact G.R.holds_at_field _)
  have hR := G.R.redJ 2 _ p (by omega) (by omega) δ hT z φ hP hφ
  have hF := ((he _ _ c.L _ c.κ E v w _ G.R.sys (lz c) deg c.ht p δ δ 1 φ φ hB hB hR hR).2 ho hT rfl).2 hδ
  exact ⟨_, φ, hφ, hF, k2, k1⟩
theorem rel_iff (hc : HeckeCorrIntegralPoints) (G : GD₀ c w v) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 4) (x' x : c.A.Pts) : (G.T j).Rel x' x ↔
    ∃ z : Sp c.κ ⟶ (G.J j h₁ h₂).C, z ≫ (G.J j h₁ h₂).c₁ = x'.1 ≫ c.ia ∧ z ≫ (G.J j h₁ h₂).c₂ = x.1 ≫ c.ia :=
  (((hc c w j (G.J j h₁ h₂) E v G.lw h₁ h₂).2.1 (G.T j) (G.hT j h₁ h₂)).1 x' x)
theorem red_smooth {κ : Type} [Field κ] {Y : SmallScheme₄} (f : Y ⟶ Sp κ) (hs : Smooth f) : IsReduced Y := by
  have : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
    have h1 := hs.smooth_appLE (isAffineOpen_top (Sp κ)) hW (le_top : W ≤ f ⁻¹ᵁ ⊤)
    have h2 := (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom)
      (Scheme.ΓSpecIso (CommRingCat.of κ)).commRingCatIsoToRingEquiv.symm.bijective).comp h1
    let := RingHom.toAlgebra ((f.appLE ⊤ W (le_top : W ≤ f ⁻¹ᵁ ⊤)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom)
    have sm : Algebra.Smooth κ Γ(Y, W) := h2
    let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hx⟩ : W)
    have := hW.isLocalization_stalk ⟨x, hx⟩
    have := (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime κ Γ(Y, W)
      (hW.primeIdealOf ⟨x, hx⟩).asIdeal (Y.presheaf.stalk x)).1
    infer_instance
  exact isReduced_of_isReduced_stalk Y
theorem exists_iso_lift_of_isPullback {X Y B B' : SmallScheme₄} {a : X ⟶ Y} {f : X ⟶ B'} {h : Y ⟶ B} {s : B' ⟶ B} (sq : IsPullback a f h s) (σ : Y ≅ Y)
    (hσ : σ.hom ≫ h = h) : ∃ τ : X ≅ X, τ.hom ≫ f = f ∧ τ.hom ≫ a = a ≫ σ.hom := by
  have hi : σ.inv ≫ h = h := by rw [Iso.inv_comp_eq, hσ]
  have e₁ : (a ≫ σ.hom) ≫ h = f ≫ s := by rw [Category.assoc, hσ, sq.w]
  have e₂ : (a ≫ σ.inv) ≫ h = f ≫ s := by rw [Category.assoc, hi, sq.w]
  refine ⟨⟨sq.lift _ _ e₁, sq.lift _ _ e₂, ?_, ?_⟩, sq.lift_snd _ _ _, sq.lift_fst _ _ _⟩
  · refine sq.hom_ext ?_ ?_
    · simp [sq.lift_fst_assoc]
    · simp [sq.lift_snd]
  · refine sq.hom_ext ?_ ?_
    · simp [sq.lift_fst_assoc]
    · simp [sq.lift_snd]
theorem ex_S (hc : HeckeCorrIntegralPoints) (h4 : HeckeCorrTopLegsIso) (G : GD₀ c w v) : ∃ (S : c.A.Xs ≅ c.A.Xs) (h : S.hom ≫ c.A.fs = c.A.fs),
    ∀ x' x : c.A.Pts, (G.T 4).Rel x' x ↔ x' = x.map S.hom h := by
  obtain ⟨i₁, i₂⟩ := h4 c.toCx w (G.J 4 (by omega) le_rfl) E v G.lw
  let J := G.J 4 (by omega) le_rfl
  let σ : c.S.X ≅ c.S.X := (asIso J.c₂).symm ≪≫ asIso J.c₁
  have hσ : σ.hom ≫ c.S.f = c.S.f := by
    have e : J.c₁ ≫ c.S.f = J.c₂ ≫ c.S.f := J.ov
    simp [σ, e]
  obtain ⟨τ, t1, t2⟩ := exists_iso_lift_of_isPullback c.sq σ hσ
  obtain ⟨S, s1, s2⟩ := exists_iso_lift_of_isPullback c.A.sqs τ t1
  have hS : S.hom ≫ c.ia = c.ia ≫ σ.hom := by
    simp only [Cy.ia, Category.assoc]
    rw [reassoc_of% s2, t2]
  refine ⟨S, s1, fun x' x => ?_⟩
  rw [rel_iff hc G 4 (by omega) le_rfl]
  constructor
  · rintro ⟨z, e1, e2⟩
    refine pts_inj ?_
    show x'.1 ≫ c.ia = (x.1 ≫ S.hom) ≫ c.ia
    rw [Category.assoc, hS, ← e1, ← Category.assoc, ← e2]
    simp [σ, J]
  · rintro rfl
    refine ⟨(x.1 ≫ c.ia) ≫ inv J.c₂, ?_, by simp [J]⟩
    have k : (x.1 ≫ S.hom) ≫ c.ia = x.1 ≫ c.ia ≫ σ.hom := by rw [Category.assoc, hS]
    show _ = (x.1 ≫ S.hom) ≫ c.ia
    rw [k]
    simp [σ, J]
end DerivedPatching.FrobeniusClosedPointReduction
