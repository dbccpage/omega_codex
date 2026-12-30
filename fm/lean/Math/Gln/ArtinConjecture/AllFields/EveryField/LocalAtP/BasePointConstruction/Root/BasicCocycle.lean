import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.SolutionFrame
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem chr_add' {τ : Type} (c d : ℤ_[p]) (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O (c + d) f = chr O c f * chr O d f := by
  unfold chr
  rw [PowerSeries.binomialSeries_add, map_mul, PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero hf)]

theorem chr_zero' {τ : Type} (f : MvPowerSeries τ (ResidueField O)) (hf : MvPowerSeries.constantCoeff f = 0) :
    chr O (0 : ℤ_[p]) f = 1 := by
  unfold chr
  rw [PowerSeries.binomialSeries_zero, map_one, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero hf),
    map_one]

theorem constantCoeff_fv_cocycle (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv
  split_ifs <;> simp

theorem sub2_has {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0) :
    MvPowerSeries.HasSubst (fun i : Fin 2 => if i = 0 then u else v) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by split_ifs <;> assumption

theorem sub2_mul {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (F G : MvPowerSeries (Fin 2) (ResidueField O)) : sub2 u v (F * G) = sub2 u v F * sub2 u v G :=
  MvPowerSeries.subst_mul (sub2_has hu hv) F G

theorem sub2_sub {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (F G : MvPowerSeries (Fin 2) (ResidueField O)) : sub2 u v (F - G) = sub2 u v F - sub2 u v G :=
  MvPowerSeries.subst_sub (sub2_has hu hv) F G

theorem sub2_chr {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (c : ℤ_[p]) (i : Fin 2) : sub2 u v (chr O c (MvPowerSeries.X i)) = chr O c (if i = 0 then u else v) := by
  unfold sub2 chr PowerSeries.subst
  have hX : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries (Fin 2) (ResidueField O))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  rw [MvPowerSeries.subst_comp_subst_apply hX (sub2_has hu hv), MvPowerSeries.subst_X (sub2_has hu hv)]

theorem kb_decide_eq_kindOf (s : Seeds D) (m : ℕ) : kb s (decide (m < 3 * D.N)) = kindOf s m := by
  unfold kb kindOf
  by_cases h : m < 3 * D.N <;> simp [h]

theorem subst_parameterSeries_cocycleU {n : ℕ} (s : Seeds D) (a M : ℕ) (x y : Fin (n + 1)) (g : 𝔾 p) :
    sub2 (fv (O := O) D a n M x) (fv D a n M y) (cU O s (decide (a + x.1 < 3 * D.N)) g) = chr O (kindOf s (a + x.1) g) (fv D a n M x) := by
  unfold cU
  rw [sub2_chr (constantCoeff_fv_cocycle a n M x) (constantCoeff_fv_cocycle a n M y), kb_decide_eq_kindOf]
  simp

theorem subst_parameterSeries_cocycleV {n : ℕ} (s : Seeds D) (a M : ℕ) (x y : Fin (n + 1)) (g : 𝔾 p) :
    sub2 (fv (O := O) D a n M x) (fv D a n M y) (cV O s (decide (a + y.1 < 3 * D.N)) g) = chr O (kindOf s (a + y.1) g) (fv D a n M y) := by
  unfold cV
  rw [sub2_chr (constantCoeff_fv_cocycle a n M x) (constantCoeff_fv_cocycle a n M y), kb_decide_eq_kindOf]
  simp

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

theorem mem_inf_of_mem_F_inf_E (s : Seeds D) {g : 𝔾 p} (m : g ∈ D.F ⊓ D.E.E) : g ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E :=
  ⟨s.galois.le m.1, m.2⟩

theorem kind_add (s : Seeds D) (m : ℕ) {g h : 𝔾 p} (mg : g ∈ D.F ⊓ D.E.E) (mh : h ∈ D.F ⊓ D.E.E) :
    kindOf s m (g * h) = kindOf s m g + kindOf s m h := by
  unfold kindOf
  split_ifs
  · exact s.anti'.add _ (mem_inf_of_mem_F_inf_E s mg) _ (mem_inf_of_mem_F_inf_E s mh)
  · exact s.anti.add _ (mem_inf_of_mem_F_inf_E s mg) _ (mem_inf_of_mem_F_inf_E s mh)

theorem kind_anti (s : Seeds D) (m : ℕ) {g : 𝔾 p} (mg : g ∈ D.F ⊓ D.E.E) :
    kindOf s m (complexConjugation p * g * (complexConjugation p)⁻¹) = -kindOf s m g := by
  unfold kindOf
  split_ifs
  · exact s.anti'.anti _ (mem_inf_of_mem_F_inf_E s mg)
  · exact s.anti.anti _ (mem_inf_of_mem_F_inf_E s mg)

theorem kind_one (s : Seeds D) (m : ℕ) : kindOf s m 1 = 0 := by
  have h := kind_add s m (one_mem (D.F ⊓ D.E.E)) (one_mem (D.F ⊓ D.E.E))
  rw [mul_one] at h
  linear_combination -h

theorem chi_one (s : Seeds D) (a n M : ℕ) (x : Fin (n + 1)) : rootChi O s a n M x 1 = 1 := by
  unfold rootChi
  rw [kind_one, chr_zero' _ (constantCoeff_fv_cocycle a n M x), map_one]

theorem chi_mul (s : Seeds D) (a n M : ℕ) (x : Fin (n + 1)) {g h : 𝔾 p} (mg : g ∈ D.F ⊓ D.E.E) (mh : h ∈ D.F ⊓ D.E.E) :
    rootChi O s a n M x (g * h) = rootChi O s a n M x g * rootChi O s a n M x h := by
  unfold rootChi
  rw [kind_add s _ mg mh, chr_add' _ _ _ (constantCoeff_fv_cocycle a n M x), map_mul]

theorem chi_anti (s : Seeds D) (a n M : ℕ) (x : Fin (n + 1)) {g : 𝔾 p} (mg : g ∈ D.F ⊓ D.E.E) :
    rootChi O s a n M x (complexConjugation p * g * (complexConjugation p)⁻¹) * rootChi O s a n M x g = 1 := by
  unfold rootChi
  rw [← map_mul, ← chr_add' _ _ _ (constantCoeff_fv_cocycle a n M x), kind_anti s _ mg, neg_add_cancel, chr_zero' _ (constantCoeff_fv_cocycle a n M x), map_one]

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

def zOf (a n M : ℕ) (x y : Fin (n + 1)) (u w : MvPowerSeries (Fin 2) (ResidueField O)) : RootPowerSeriesRing O n :=
  MvPowerSeries.X (x, y) * MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y) u) -
    MvPowerSeries.X (y, x) * MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x) w)

theorem mkR_root_offDiag_eq (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ)
    {x y : Fin (n + 1)} (hxy : x ≠ y) {g : 𝔾 p} (mg : g ∈ D.F ⊓ D.E.E) (u w : MvPowerSeries (Fin 2) (ResidueField O))
    (hu : Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g =
      u * (cV O s (decide (a + y.1 < 3 * D.N)) g - cU O s (decide (a + x.1 < 3 * D.N)) g))
    (hw : Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) (complexConjugation p * g * (complexConjugation p)⁻¹) *
      cU O s (decide (a + y.1 < 3 * D.N)) g * cV O s (decide (a + x.1 < 3 * D.N)) g =
      w * (cU O s (decide (a + y.1 < 3 * D.N)) g - cV O s (decide (a + x.1 < 3 * D.N)) g)) :
    mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g x y =
      zOf (D := D) a n M x y u w * (rootChi O s a n M y g - rootChi O s a n M x g) := by
  have hx := constantCoeff_fv_cocycle (O := O) (D := D) a n M x
  have hy := constantCoeff_fv_cocycle (O := O) (D := D) a n M y
  have e1 : MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y)
      (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g)) =
      (MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y) u) : RootPowerSeriesRing O n) *
        (rootChi O s a n M y g - rootChi O s a n M x g) := by
    rw [hu, sub2_mul hx hy, sub2_sub hx hy, subst_parameterSeries_cocycleU, subst_parameterSeries_cocycleV]
    simp only [rootChi, map_mul, map_sub]
  have e2 : (MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x)
      (Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) (complexConjugation p * g * (complexConjugation p)⁻¹))) : RootPowerSeriesRing O n) *
        rootChi O s a n M y g * rootChi O s a n M x g =
      MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x) w) * (rootChi O s a n M y g - rootChi O s a n M x g) := by
    have := congrArg (fun t => (MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x) t) : RootPowerSeriesRing O n)) hw
    simp only [sub2_mul hy hx, sub2_sub hy hx, subst_parameterSeries_cocycleU, subst_parameterSeries_cocycleV, map_mul, map_sub] at this
    simpa only [rootChi] using this
  have ax := chi_anti (O := O) s a n M x mg
  have ay := chi_anti (O := O) s a n M y mg
  have hF : g ∈ D.F := mg.1
  have hE : g ∈ D.E.E := mg.2
  simp only [mkR, hF, hE, if_true]
  rcases lt_or_gt_of_ne hxy with h | h
  · simp only [rE, Matrix.of_apply, hxy, h, if_true, if_false]
    unfold rootEntry zOf
    linear_combination (MvPowerSeries.X (x, y) : RootPowerSeriesRing O n) * e1 - (MvPowerSeries.X (y, x) : RootPowerSeriesRing O n) * e2
  · simp only [rE, Matrix.of_apply, hxy, not_lt.2 h.le, if_false]
    unfold rootEntry zOf
    rw [c_c_conj]
    linear_combination (-(MvPowerSeries.X (y, x) : RootPowerSeriesRing O n)) * e2 + (MvPowerSeries.X (x, y) : RootPowerSeriesRing O n) * e1 +
      (MvPowerSeries.X (x, y) : RootPowerSeriesRing O n) * MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y)
        (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g)) *
          rootChi O s a n M x (complexConjugation p * g * (complexConjugation p)⁻¹) * rootChi O s a n M x g * ay +
      (MvPowerSeries.X (x, y) : RootPowerSeriesRing O n) * MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y)
        (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g)) * ax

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

theorem dmul_disc_comm_of_offDiag_eq {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) (Y Z : Mat n R)
    (cross : ∀ x y, x ≠ y → Y x y * (Z y y - Z x x) = Z x y * (Y y y - Y x x)) :
    scaledMul (disc n) t (fun _ => 0) Y Z = scaledMul (disc n) t (fun _ => 0) Z Y := by
  ext i k
  rw [dmul_disc_apply, dmul_disc_apply]
  split_ifs with h
  · ring
  · linear_combination cross i k h

theorem cross_of_frac {R ι : Type} [CommRing R] [IsDomain R] {f d : ι → R} {c : FractionRing R}
    (h : ∀ i, algebraMap R (FractionRing R) (f i) = c * algebraMap R (FractionRing R) (d i)) (i j : ι) :
    f i * d j = f j * d i := by
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_mul, map_mul, h i, h j]
  ring

theorem mkR_root_diag_eq_rootChi (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ)
    (x : Fin (n + 1)) {g : 𝔾 p} (mg : g ∈ D.F ⊓ D.E.E) :
    mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g x x = rootChi O s a n M x g := by
  have hF : g ∈ D.F := mg.1
  have hE : g ∈ D.E.E := mg.2
  simp only [mkR, hF, hE, if_true, rE, Matrix.of_apply]

theorem mkR_root_offDiag_eq_rootEntry (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ)
    {x y : Fin (n + 1)} (hxy : x ≠ y) {g : 𝔾 p} (mg : g ∈ D.F ⊓ D.E.E) :
    mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) g x y = rootEntry O s Eu a n M x y g := by
  have hF : g ∈ D.F := mg.1
  have hE : g ∈ D.E.E := mg.2
  have ax := chi_anti (O := O) s a n M x mg
  have ay := chi_anti (O := O) s a n M y mg
  simp only [mkR, hF, hE, if_true]
  rcases lt_or_gt_of_ne hxy with h | h
  · simp only [rE, Matrix.of_apply, hxy, h, if_true, if_false]
  · simp only [rE, Matrix.of_apply, hxy, not_lt.2 h.le, if_false]
    unfold rootEntry
    rw [c_c_conj]
    linear_combination (MvPowerSeries.X (x, y) : RootPowerSeriesRing O n) * MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y)
        (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g)) *
          rootChi O s a n M x (complexConjugation p * g * (complexConjugation p)⁻¹) * rootChi O s a n M x g * ay +
      (MvPowerSeries.X (x, y) : RootPowerSeriesRing O n) * MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y)
        (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g)) * ax

theorem rootEntry_cross (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ)
    (x y : Fin (n + 1)) (g h : 𝔾 p)
    (Hu : Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g *
        (cV O s (decide (a + y.1 < 3 * D.N)) h - cU O s (decide (a + x.1 < 3 * D.N)) h) =
      Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) h *
        (cV O s (decide (a + y.1 < 3 * D.N)) g - cU O s (decide (a + x.1 < 3 * D.N)) g))
    (Hw : Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) (complexConjugation p * g * (complexConjugation p)⁻¹) *
        cU O s (decide (a + y.1 < 3 * D.N)) g * cV O s (decide (a + x.1 < 3 * D.N)) g *
        (cU O s (decide (a + y.1 < 3 * D.N)) h - cV O s (decide (a + x.1 < 3 * D.N)) h) =
      Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) (complexConjugation p * h * (complexConjugation p)⁻¹) *
        cU O s (decide (a + y.1 < 3 * D.N)) h * cV O s (decide (a + x.1 < 3 * D.N)) h *
        (cU O s (decide (a + y.1 < 3 * D.N)) g - cV O s (decide (a + x.1 < 3 * D.N)) g)) :
    rootEntry O s Eu a n M x y g * (rootChi O s a n M y h - rootChi O s a n M x h) =
      rootEntry O s Eu a n M x y h * (rootChi O s a n M y g - rootChi O s a n M x g) := by
  have hx := constantCoeff_fv_cocycle (O := O) (D := D) a n M x
  have hy := constantCoeff_fv_cocycle (O := O) (D := D) a n M y
  have e1 := congrArg (fun t => (MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y) t) : RootPowerSeriesRing O n)) Hu
  simp only [sub2_mul hx hy, sub2_sub hx hy, subst_parameterSeries_cocycleU, subst_parameterSeries_cocycleV, map_mul, map_sub] at e1
  have e2 := congrArg (fun t => (MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x) t) : RootPowerSeriesRing O n)) Hw
  simp only [sub2_mul hy hx, sub2_sub hy hx, subst_parameterSeries_cocycleU, subst_parameterSeries_cocycleV, map_mul, map_sub] at e2
  unfold rootEntry
  simp only [rootChi]
  linear_combination (MvPowerSeries.X (x, y) : RootPowerSeriesRing O n) * e1 - (MvPowerSeries.X (y, x) : RootPowerSeriesRing O n) * e2

theorem root_comm (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ)
    (tu : ∀ k₁ k₂, ∀ w' : D.K.Prime, w' ∈ s.S.primes → ¬ Wild w' →
      ∃ c : FractionRing (MvPowerSeries (Fin 2) (ResidueField O)), ∀ g : Dec w',
        algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O))) (Eu k₁ k₂ g.1.1) =
          c * algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O))) (cV O s k₂ g.1.1 - cU O s k₁ g.1.1))
    (tc : ∀ k₁ k₂, ∀ w' : D.K.Prime, w' ∈ s.S.primes → ¬ Wild w' →
      ∃ c : FractionRing (MvPowerSeries (Fin 2) (ResidueField O)), ∀ g : Dec w',
        algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O)))
            (Eu k₁ k₂ (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * cU O s k₁ g.1.1 * cV O s k₂ g.1.1) =
          c * algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O))) (cU O s k₁ g.1.1 - cV O s k₂ g.1.1))
    (t : Fin n → RootPowerSeriesRing O n) :
    ∀ v : TamePrime D.K, v.1 ∈ s.S.primes →
      scaledMul (disc n) t (fun _ => 0) (mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) (tau v.1))
          (mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) (frob v.1)) =
        scaledMul (disc n) t (fun _ => 0) (mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) (frob v.1))
          (mkR D (rootChi O s a n M) (rootEntry O s Eu a n M) (tau v.1)) := by
  intro v hv
  have mt := mem_inf_subgroups (D := D) (tau v.1)
  have mf := mem_inf_subgroups (D := D) (frob v.1)
  let gt : Dec v.1 := ⟨tau v.1, tau_mem v.2⟩
  let gf : Dec v.1 := ⟨frob v.1, frob_mem v.1⟩
  apply dmul_disc_comm_of_offDiag_eq
  intro x y hxy
  rw [mkR_root_offDiag_eq_rootEntry s Eu a n M hxy mt, mkR_root_offDiag_eq_rootEntry s Eu a n M hxy mf, mkR_root_diag_eq_rootChi s Eu a n M x mt,
    mkR_root_diag_eq_rootChi s Eu a n M y mt, mkR_root_diag_eq_rootChi s Eu a n M x mf, mkR_root_diag_eq_rootChi s Eu a n M y mf]
  obtain ⟨cu, hcu⟩ := tu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) v.1 hv v.2
  obtain ⟨cc, hcc⟩ := tc (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) v.1 hv v.2
  exact rootEntry_cross s Eu a n M x y _ _ (cross_of_frac hcu gt gf) (cross_of_frac hcc gt gf)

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

theorem sub2_zero' {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0) :
    sub2 u v (0 : MvPowerSeries (Fin 2) (ResidueField O)) = 0 := by
  rw [sub2, ← MvPowerSeries.coe_substAlgHom (sub2_has hu hv), map_zero]

theorem sub2_add' {n : ℕ} {u v : R0 O n} (hu : MvPowerSeries.constantCoeff u = 0) (hv : MvPowerSeries.constantCoeff v = 0)
    (F G : MvPowerSeries (Fin 2) (ResidueField O)) : sub2 u v (F + G) = sub2 u v F + sub2 u v G := by
  unfold sub2
  rw [← MvPowerSeries.coe_substAlgHom (sub2_has hu hv), map_add]

theorem root_e1 (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (h1 : ∀ k₁ k₂, Eu k₁ k₂ 1 = 0) (a n M : ℕ) (x y : Fin (n + 1)) : rootEntry O s Eu a n M x y 1 = 0 := by
  have hx := constantCoeff_fv_cocycle (O := O) (D := D) a n M x
  have hy := constantCoeff_fv_cocycle (O := O) (D := D) a n M y
  unfold rootEntry
  rw [mul_one, mul_inv_cancel, h1, h1, sub2_zero' hx hy, sub2_zero' hy hx]
  simp

theorem rootE_mul_cocycle (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O))
    (hc : ∀ k₁ k₂, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E,
      Eu k₁ k₂ (g * h) = cU O s k₁ g * Eu k₁ k₂ h + Eu k₁ k₂ g * cV O s k₂ h) (a n M : ℕ) :
    ∀ x y, x < y → ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E,
      rootEntry O s Eu a n M x y (g * h) = rootChi O s a n M x g * rootEntry O s Eu a n M x y h +
        rootEntry O s Eu a n M x y g * rootChi O s a n M y h := by
  intro x y _ g mg h mh
  have hx := constantCoeff_fv_cocycle (O := O) (D := D) a n M x
  have hy := constantCoeff_fv_cocycle (O := O) (D := D) a n M y
  have e1 := congrArg (fun t => (MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y) t) : RootPowerSeriesRing O n))
    (hc (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g mg h mh)
  simp only [sub2_mul hx hy, sub2_add' hx hy, subst_parameterSeries_cocycleU, subst_parameterSeries_cocycleV, map_mul, map_add] at e1
  have ec : complexConjugation p * (g * h) * (complexConjugation p)⁻¹ = (complexConjugation p * g * (complexConjugation p)⁻¹) * (complexConjugation p * h * (complexConjugation p)⁻¹) := by group
  have e2 := congrArg (fun t => (MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x) t) : RootPowerSeriesRing O n))
    (hc (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) _ (k_conj mg) _ (k_conj mh))
  simp only [sub2_mul hy hx, sub2_add' hy hx, subst_parameterSeries_cocycleU, subst_parameterSeries_cocycleV, map_mul, map_add] at e2
  have ay := chi_anti (O := O) s a n M y mg
  have ax := chi_anti (O := O) s a n M x mh
  unfold rootEntry
  rw [ec, chi_mul s a n M x mg mh, chi_mul s a n M y mg mh]
  simp only [rootChi] at e1 e2 ay ax ⊢
  linear_combination (MvPowerSeries.X (x, y) : RootPowerSeriesRing O n) * e1 -
    (MvPowerSeries.X (y, x) : RootPowerSeriesRing O n) * MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (fv D a n M x)) *
      MvPowerSeries.C (chr O (kindOf s (a + x.1) h) (fv D a n M x)) * MvPowerSeries.C (chr O (kindOf s (a + y.1) g) (fv D a n M y)) *
      MvPowerSeries.C (chr O (kindOf s (a + y.1) h) (fv D a n M y)) * e2 -
    (MvPowerSeries.X (y, x) : RootPowerSeriesRing O n) * MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x)
      (Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) (complexConjugation p * h * (complexConjugation p)⁻¹))) *
      MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (fv D a n M x)) * MvPowerSeries.C (chr O (kindOf s (a + x.1) h) (fv D a n M x)) *
      MvPowerSeries.C (chr O (kindOf s (a + y.1) h) (fv D a n M y)) * ay -
    (MvPowerSeries.X (y, x) : RootPowerSeriesRing O n) * MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x)
      (Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) (complexConjugation p * g * (complexConjugation p)⁻¹))) *
      MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (fv D a n M x)) * MvPowerSeries.C (chr O (kindOf s (a + y.1) g) (fv D a n M y)) *
      MvPowerSeries.C (chr O (kindOf s (a + y.1) h) (fv D a n M y)) * ax

end ArtinAllFieldsProofs.GrowthAtP
end
end
