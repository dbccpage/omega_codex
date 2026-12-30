import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Points
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem RootEv.exists_isLocalRing_anal_RR (n : ℕ) :
    ∃ _ : IsLocalRing (RootPowerSeriesRing O n), AnalyticLocalRing O (RootPowerSeriesRing O n) ∧
      ∀ r : RootPowerSeriesRing O n, MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff r) = 0 → r ∈ maximalIdeal (RootPowerSeriesRing O n) := by
  haveI : IsCNL (ResidueField O) := {}
  haveI : IsCNL (R0 O n) := {}
  haveI : IsCNL (RootPowerSeriesRing O n) := {}
  haveI : IsLocalHom (algebraMap O (RootPowerSeriesRing O n)) := ⟨fun c u => by
    have v := (u.map MvPowerSeries.constantCoeff).map MvPowerSeries.constantCoeff
    simp only [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C] at v
    exact isUnit_of_map_unit (residue O) c v⟩
  refine ⟨inferInstance, inferInstance, fun r h u => ?_⟩
  exact not_isUnit_zero (h ▸ (u.map MvPowerSeries.constantCoeff).map MvPowerSeries.constantCoeff)

theorem RootEv.cc_chr {τ : Type} (c : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (h : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (chr O c f) = 1 := by
  have H := PowerSeries.HasSubst.of_constantCoeff_zero h
  unfold chr
  rw [PowerSeries.eq_X_mul_shift_add_const ((PowerSeries.binomialSeries ℤ_[p] c).map _), PowerSeries.subst_add H,
    PowerSeries.subst_mul H, PowerSeries.subst_X H, PowerSeries.subst_C]
  simp [h]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff]
  simp

theorem RootEv.constantCoeff_fv_eq (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv; split_ifs <;> simp

theorem RootEv.mkR_map_eq_one {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S) (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (hχ : ∀ x g, φ (χ x g) = 1) (hE : ∀ x y g, φ (E x y g) = 0) (g : 𝔾 p) :
    (mkR D χ E g).map φ = 1 := by
  have h : ∀ k, (rE χ E k).map φ = 1 := fun k => by
    ext x y
    simp only [rE, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> simp [hχ, hE]
  unfold mkR; split_ifs
  exacts [h _, h _, Matrix.map_one _ φ.map_zero φ.map_one]

theorem RootEv.frm_map {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S) (z : Fin (n + 1) → Fin (n + 1) → R)
    (hz : ∀ x y, φ (z x y) = 0) : (frm z).map φ = 1 := by
  ext x y
  simp only [frm, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp [hz]

theorem RootEv.star_map {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
    (m : ∀ r, φ r = 0 → r ∈ maximalIdeal R) (g : 𝔾 p) (t : Fin n → R) (l : Unit → R) (y : Mat n R) (hy : y.map φ = 1) :
    (star D (disc n) t l g y).map φ = 1 := by
  by_cases e : g ∈ D.E.E
  · rwa [star_of_mem e]
  have u : IsScaledMulUnit (disc n) t l y := disc_ok.unit_of_res fun i k => m _ (by
    have q := congrFun₂ hy i k
    rw [Matrix.map_apply] at q
    rw [Matrix.sub_apply, map_sub, q, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp)
  have q := congrArg (Matrix.map · φ) (disc_ok.mul_star e u)
  simp only [map_scaledMul, Matrix.transpose_map, hy, Matrix.transpose_one, Matrix.map_one _ φ.map_zero φ.map_one] at q
  rwa [disc_ok.one_mul] at q

theorem RootEv.mkPt_co {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
    (m : ∀ r, φ r = 0 → r ∈ maximalIdeal R) (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R)
    (η : TamePrime D.K → Fin (n + 1) → R) (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (hχ : ∀ x g, φ (χ x g) = 1) (hE : ∀ x y g, φ (E x y g) = 0) (hη : ∀ v i, φ (η v i) = 0)
    (hz : ∀ v x y, φ (z v x y) = 0) (a) : φ ((mkPt D χ E η z (0 : Fin n → R)).co a) = 0 := by
  have one : ∀ {y : Mat n R}, y.map φ = 1 → ∀ i k, φ ((y - 1) i k) = 0 := fun {y} hy i k => by
    have q := congrFun₂ hy i k
    rw [Matrix.map_apply] at q
    rw [Matrix.sub_apply, map_sub, q, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have el : ∀ {y : Mat n R}, y.map φ = 1 → ∀ a : ElementCoordinate n, φ (a.val (⟨y, 0⟩ : El n R)) = 0 := fun {y} hy a =>
    match a with
    | .y i k => one hy i k
    | .e _ => φ.map_zero
  have hR := RootEv.mkR_map_eq_one (D := D) φ χ E hχ hE
  rcases a with ((((_ | ⟨v, g, i⟩) | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩) | a | ⟨g, i, k⟩)
  · exact φ.map_zero
  · show φ (χ i g.1.1 - 1) = 0
    simp [hχ]
  · exact φ.map_zero
  · refine el ?_ a
    rw [Matrix.diagonal_map φ.map_zero]
    simp [hχ]
  · exact el (hR _) a
  · exact hη v i
  · refine el ?_ a
    rw [map_scaledMul, hR, RootEv.star_map φ m _ _ _ _ (RootEv.frm_map φ _ (hz _)), disc_ok.one_mul]
  · exact φ.map_zero
  · exact one (hR g) i k

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem root_ev (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n : ℕ) :
    (∀ i, (rootPt O s l h a n).hom O (Ser.X O i) = (rootPt O s l h a n).co i) ∧
      ∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.constantCoeff ((rootPt O s l h a n).co i)) = 0 := by
  obtain ⟨_, an, mm⟩ := RootEv.exists_isLocalRing_anal_RR (O := O) n
  have small : ∀ i, ((MvPowerSeries.constantCoeff (σ := Fin (n + 1)) (R := ResidueField O)).comp
      MvPowerSeries.constantCoeff) ((rootPt O s l h a n).co i) = 0 := by
    refine RootEv.mkPt_co _ (fun r hr => mm r hr) _ _ _ _ (fun x g => ?_) (fun x y g => ?_) (fun v i => ?_) (fun v x y => ?_)
    · simp [rootChi, RootEv.cc_chr _ _ (RootEv.constantCoeff_fv_eq a n _ x)]
    · simp [rootEntry]
    · have he := ((exists_M (O := O) s h a n).choose_spec (RootBound₂ O s h a n) (M0_le_rootBound s h a n) v).choose_spec.1 i
      simpa [rootCharts] using he
    · simp [rootTrivialisingElement]
  exact ⟨fun i => Ser.ev_X (fun j => mm _ (small j)) i, small⟩

end ArtinAllFieldsProofs.GrowthAtP
end
end
