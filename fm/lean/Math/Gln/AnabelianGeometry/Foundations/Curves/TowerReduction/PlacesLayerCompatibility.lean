import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.PlacesLayerExistence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionPlaces.UnramifiedIntermediate

noncomputable section
namespace PadicSections
namespace G
namespace LayerReductionCompat

open PadicSections.B PadicSections.V LayerPlaceReduction LayerReductionUnique

theorem compat {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb] (halgT : Algebra.IsAlgebraic Fb Tb)
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x))
    (M : IntermediateField F A) [FiniteDimensional F M] [IsGalois F M]
    (hdeg : ∃ a : ℕ, Module.finrank F M = l ^ a) (hunr : twUnramOff E F A S0 M)
    (hle : M ≤ twT E F A l S0)
    (M₁ : IntermediateField F A) [FiniteDimensional F M₁] [IsGalois F M₁]
    (hdeg₁ : ∃ a : ℕ, Module.finrank F M₁ = l ^ a) (hunr₁ : twUnramOff E F A S0 M₁)
    (hle₁ : M₁ ≤ twT E F A l S0) (hMM : M ≤ M₁)
    (W : ValuationSubring (twT E F A l S0)) (hW : W ≠ ⊤)
    (hc : ∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W)
    (V : ValuationSubring Tb) (hV : Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V)
    (h₁ : ra B r M₁ hle₁ W V) : ra B r M hle W V := by
  have hEc : IsAlgClosed E := hE.1
  have hlE : (l : E) ≠ 0 := TowerValuationRingUnique.natCast_ne_zero_of_residueField₂ l hl0
  let iEM : Algebra M (twT E F A l S0) := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower F M (twT E F A l S0) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨FbE, _, _, _, _, RE, hAE, ψE, hψE, hψFE, -⟩ :=
    pack hE hl hl0 R B hBc r hrk hrF M hdeg hunr (fun _ => rfl)
  let iEE : Algebra M M₁ := (IntermediateField.inclusion hMM).toAlgebra
  have : IsScalarTower F M M₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E M M₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional M M₁ := Module.Finite.of_restrictScalars_finite F M M₁
  have : IsGalois M M₁ := IsGalois.tower_top_of_isGalois F M M₁
  have hdegE : ∃ b : ℕ, Module.finrank M M₁ = l ^ b := by
    obtain ⟨a, ha⟩ := hdeg₁
    have h1 := Module.finrank_mul_finrank F M M₁
    rw [ha] at h1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hl).1 (Dvd.intro_left _ h1)
    exact ⟨i, hi⟩
  have hcu₁ : IsUnramifiedOffPlaces S0 M₁ :=
    (trivial_inertia_iff_unramified E F A l hEc R.Gr.fun_F hl hlE S0 M₁ inferInstance inferInstance hdeg₁).1 hunr₁
  have hu : ∀ P : HPlace E F, ∃ t, IsUnif P t := (CBaseT_base E F R.Gr.fun_F).2.1
  have hcuE := isUnramifiedOffPlaces_over_intermediate (E := E) (F := F) (K := M) (F' := M₁) S0 hu
    (fun x => Algebra.IsIntegral.isIntegral x) hcu₁
  obtain ⟨Fb₂, _, _, _, _, R₂, hA12, hres12, -, huniq2, hred2, -⟩ :=
    unramifiedTowerHasGoodReduction_holds E O M FbE (PlacesOverSet S0) l hE hl hl0 RE M₁ hdegE hcuE
  let iE1M : Algebra M₁ (twT E F A l S0) := (IntermediateField.inclusion hle₁).toAlgebra
  have : IsScalarTower M M₁ (twT E F A l S0) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F M₁ (twT E F A l S0) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hA2 : R₂.Gr.A = B.comap (algebraMap M₁ (twT E F A l S0)) := by
    refine (huniq2 _ ?_).symm
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hAE.symm
  obtain ⟨ψ₂, hψ₂⟩ := residue_hom_res_eq_algebraMap B r hrk R₂.Gr hA2
  have hcomp : ψ₂.comp (algebraMap FbE Fb₂) = ψE := by
    ext y
    obtain ⟨a, rfl⟩ := RE.Gr.res_surj y
    have ha2 : algebraMap M M₁ (a : M) ∈ R₂.Gr.A := by
      have : (a : M) ∈ R₂.Gr.A.comap (algebraMap M M₁) := by rw [hA12]; exact a.2
      exact this
    have e1 : RE.Gr.res a = RE.Gr.red (a : M) := (goodRed_red_eq_res RE.Gr (a : M) a.2).symm
    rw [RingHom.comp_apply, e1, ← hred2 (a : M) a.2, goodRed_red_eq_res R₂.Gr _ ha2, hψ₂,
      goodRed_red_eq_res RE.Gr (a : M) a.2, hψE]
    rfl
  have hcomp' : ∀ y, ψ₂ (algebraMap FbE Fb₂ y) = ψE y := fun y => by
    rw [← RingHom.comp_apply, hcomp]
  have : Algebra.IsAlgebraic F (twT E F A l S0) :=
    (isGalois_proLTower E F A l S0).to_normal.toIsAlgebraic
  have hplM : ∀ (K : IntermediateField F A) [Algebra K (twT E F A l S0)]
      [IsScalarTower F K (twT E F A l S0)], ∃ P : HPlace E K,
        P.1 = W.comap (algebraMap K (twT E F A l S0)) := by
    intro K _ _
    refine ⟨⟨W.comap (algebraMap K (twT E F A l S0)), fun c => ?_,
      valuationSubring_comap_ne_top_of_isAlgebraic (Algebra.IsAlgebraic.tower_top (K := F) K) W hW⟩, rfl⟩
    show algebraMap K (twT E F A l S0) (algebraMap E K c) ∈ W
    rw [IsScalarTower.algebraMap_apply E F K, ← IsScalarTower.algebraMap_apply F K]
    exact hc c
  obtain ⟨P₁, hP₁⟩ := hplM M₁
  obtain ⟨PE, hPE⟩ := hplM M
  have hneE : V.comap ψE ≠ ⊤ := by
    let : Algebra FbE Tb := ψE.toAlgebra
    have : IsScalarTower Fb FbE Tb := IsScalarTower.of_algebraMap_eq fun c => (hψFE c).symm
    have : Algebra.IsAlgebraic Fb Tb := halgT
    have : Algebra.IsAlgebraic FbE Tb := Algebra.IsAlgebraic.tower_top (K := Fb) FbE
    exact valuationSubring_comap_ne_top_of_isAlgebraic inferInstance V hV.1
  have hkE : ∀ c : IsLocalRing.ResidueField O, algebraMap _ FbE c ∈ V.comap ψE := by
    intro c
    show ψE _ ∈ V
    rw [IsScalarTower.algebraMap_apply (IsLocalRing.ResidueField O) Fb FbE, hψFE]
    exact hV.2 c
  let WbE : HPlace (IsLocalRing.ResidueField O) FbE := ⟨V.comap ψE, hkE, hneE⟩
  have hne2 : V.comap ψ₂ ≠ ⊤ := by
    intro h
    apply hneE
    rw [← hcomp, ← ValuationSubring.comap_comap, h]
    ext x; simp [ValuationSubring.mem_comap]
  let Wb₂ : HPlace (IsLocalRing.ResidueField O) Fb₂ := ⟨V.comap ψ₂, fun c => by
      show ψ₂ _ ∈ V
      rw [IsScalarTower.algebraMap_apply (IsLocalRing.ResidueField O) FbE Fb₂, hcomp']
      exact hkE c, hne2⟩
  have h2 : R₂.Gr.RedAt P₁ Wb₂ :=
    (redAt_iff B r M₁ hle₁ (fun _ => rfl) R₂.Gr hA2 ψ₂ hψ₂ W V P₁ hP₁ Wb₂ rfl).2 h₁
  have hE2 := hres12 P₁ Wb₂ PE WbE
    (by rw [hPE, hP₁, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq])
    (by
      show V.comap ψE = (V.comap ψ₂).comap (algebraMap FbE Fb₂)
      rw [ValuationSubring.comap_comap, hcomp]) h2
  exact (redAt_iff B r M hle (fun _ => rfl) RE.Gr hAE ψE hψE W V PE hPE WbE rfl).1 hE2

end LayerReductionCompat
end G
end PadicSections
