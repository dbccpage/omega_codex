import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LocalConjugation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion

variable {B : Base} {D : Datum B}

lemma levelSubgroup_le₂ (n cc : ℕ) : LevelSubgroup D n (cc + 1) ≤ LevelSubgroup D n cc := by
  intro u hu
  rw [ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup₄] at hu ⊢
  intro w
  obtain ⟨h1, h2, h3, h4⟩ := hu w
  exact ⟨h1, fun h => localLevel_anti (Nat.le_succ cc) (h2 h), h3, h4⟩

lemma lev_up {n cc : ℕ} {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc)
    (hP : ∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w u ∈ BlockCongruenceSubgroup D w (D.N - 1) (cc + 1)) : u ∈ LevelSubgroup D n (cc + 1) := by
  rw [ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup₄] at hu ⊢
  intro w
  obtain ⟨h1, -, h3, h4⟩ := hu w
  exact ⟨h1, hP w, h3, h4⟩

lemma lev_up_off {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ D.P w) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc)
    (hs : IsSupportedOnPlaces (· = w) u) : u ∈ LevelSubgroup D n (cc + 1) :=
  lev_up hu fun w' hw' => by
    have hne : ¬ w' = w := fun e => hw (e ▸ hw')
    rw [hs w' hne]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ _ _

def LocalLevelOneSubgroup (n : ℕ) (w : RamanujanSelberg.Pl D.K) : Subgroup (LocalGeneralLinear D w) := Subgroup.comap (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N) (LevelSubgroup D n 1)

lemma mem_Jsub_iff_mem_Jw {n : ℕ} {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) (g : LocalGeneralLinear D w) : g ∈ LocalLevelOneSubgroup n w ↔ g ∈ BlockCongruenceSubgroup D w (D.N - 1) 1 := by
  unfold LocalLevelOneSubgroup
  rw [Subgroup.mem_comap]
  constructor
  · intro h
    rw [ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup₄] at h
    have := (h w).2.1 hP
    rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
  · intro h
    refine ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup_loc hP (LevelSubgroup D n 1).one_mem (fun w' hw' => ?_) ?_
    · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw', map_one]
    · rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]

lemma loc_mem_levelSubgroup {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) {g : LocalGeneralLinear D w} (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D n cc :=
  ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup_loc hP (LevelSubgroup D n cc).one_mem (fun w' hw' => by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw', map_one])
    (by rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self])

lemma loc_supported_at_place {w : RamanujanSelberg.Pl D.K} (g : LocalGeneralLinear D w) : IsSupportedOnPlaces (· = w) (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) :=
  fun w' hw' => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' g

theorem F_glob {n cc : ℕ} (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) {π : w.adicCompletion D.K}
    (hπ : IsUnif (D := D) π) {t : FiniteAdelicGL₁₁ D} (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t)
    {v : FiniteAdelicGL₁₁ D} (hv : v ∈ LevelSubgroup D n cc) (hvs : IsSupportedOnPlaces (· = w) v) :
    ∃ b ∈ LevelSubgroup D n (cc + 1), ∃ b' ∈ LevelSubgroup D n (cc + 1), v * t = b * t * b' := by
  have hg : atW D w v ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
    rw [ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup₄] at hv; exact (hv w).2.1 hP
  have hT : (atW D w t).val = Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π) := ht.1
  obtain ⟨b0, b0', hb0, hb0', e⟩ := F_loc (LocalLevelOneSubgroup n w) (mem_Jsub_iff_mem_Jw hP) hcc hπ (atW D w t) hT (atW D w v) hg
  refine ⟨ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N b0, loc_mem_levelSubgroup hP hb0, ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N b0', loc_mem_levelSubgroup hP hb0', ?_⟩
  apply ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq
  intro w'
  by_cases hw' : w' = w
  · subst hw'
    rw [map_mul, map_mul, map_mul, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, e]
    group
  · rw [map_mul, map_mul, map_mul, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw', ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw', hvs w' hw', ht.2 w' hw']
    simp

theorem G_glob {n cc : ℕ} {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) {π : w.adicCompletion D.K}
    (hπ : IsUnif (D := D) π) {t : FiniteAdelicGL₁₁ D} (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t)
    {a : FiniteAdelicGL₁₁ D} (ha : a ∈ LevelSubgroup D n (cc + 1)) (has : IsSupportedOnPlaces (· = w) a) (h : t⁻¹ * a * t ∈ LevelSubgroup D n cc) :
    t⁻¹ * a * t ∈ LevelSubgroup D n (cc + 1) := by
  refine lev_up h fun w' hw' => ?_
  by_cases hww : w' = w
  · subst hww
    have hT : (atW D w' t).val = Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w' π) := ht.1
    have ha' : atW D w' a ∈ BlockCongruenceSubgroup D w' (D.N - 1) (cc + 1) := by
      rw [ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup₄] at ha; exact (ha w').2.1 hw'
    have hO : atW D w' (t⁻¹ * a * t) ∈ BlockCongruenceSubgroup D w' (D.N - 1) cc := by
      rw [ArtinGaloisProofs.ColumnClearing.mem_levelSubgroup₄] at h; exact (h w').2.1 hw'
    rw [map_mul, map_mul, map_inv] at hO ⊢
    exact G_loc hπ (atW D w' t) hT ha' hO.1
  · rw [map_mul, map_mul, map_inv, has w' hww, ht.2 w' hww]
    simp only [inv_one, mul_one]
    exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ _ _

end ArtinGaloisProofs.LevelInclusion
