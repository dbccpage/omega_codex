import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.StabiliserFiniteness
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ArithmeticGroupTypeFP
open ArtinGalois.Fam
variable {B : Base} (D : Datum B)

theorem localComponent_localEmbedding_self₃ (w : RamanujanSelberg.Pl D.K) (k : GL (Fin D.N) (w.adicCompletion D.K)) :
    atW D w (ArithmeticGroupCohomology.localToAdelicGL w k) = k := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd w _ _) = _
  rw [AutomorphicRepresentationsGL.ev_update_self]

theorem localComponent_localEmbedding_of_ne₃ {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (k : GL (Fin D.N) (w.adicCompletion D.K)) :
    atW D w' (ArithmeticGroupCohomology.localToAdelicGL w k) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show AutomorphicRepresentationsGL.ev w' (AutomorphicRepresentationsGL.upd w _ _) = _
  rw [AutomorphicRepresentationsGL.ev_update_ne h, Units.val_one]
  by_cases hab : a = b
  · subst hab; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; exact map_one (AutomorphicRepresentationsGL.ev w')
  · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hab]; exact map_zero (AutomorphicRepresentationsGL.ev w')

theorem cmp_eq (w : RamanujanSelberg.Pl D.K) (g : FiniteAdelicGL₁₁ D) : ArithmeticGroupCohomology.localComponentGL w g = atW D w g := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rfl

theorem mem_integralGL_iff₃ (w : RamanujanSelberg.Pl D.K) (k : GL (Fin D.N) (w.adicCompletion D.K)) : k ∈ IntegralGeneralLinear₃ D w ↔ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin D.N) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  simp only [IntegralGeneralLinear₃, SymplecticTransfer.IsIntegralMatrix₃, Valued.toNormedField.norm_le_one_iff]
  exact Iff.rfl

theorem bad_cases (n : ℕ) (w : RamanujanSelberg.Pl D.K) (h1 : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (h2 : ¬ D.LiesAbovePlaceSet₂ D.P w) (h3 : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w := by
  rintro ⟨v, hv, hov⟩
  rcases hv with (hv | hv) | hv
  · by_cases hP : v ∈ D.P
    · exact h2 ⟨v, hP, hov⟩
    · exact h1 ⟨v, ⟨hv, hP⟩, hov⟩
  · exact h2 ⟨v, hv, hov⟩
  · exact h3 ⟨v, hv, hov⟩

theorem localComponent_mem_integralGL_of_level {n c : ℕ} {g : FiniteAdelicGL₁₁ D} (hg : g ∈ LevelSubgroupConditions D n c) (w : RamanujanSelberg.Pl D.K) : atW D w g ∈ IntegralGeneralLinear₃ D w := by
  obtain ⟨h1, h2, h3, h4⟩ := hg w
  by_cases c1 : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w
  · exact ⟨(h1 c1).1, (h1 c1).2.1⟩
  by_cases c2 : D.LiesAbovePlaceSet₂ D.P w
  · exact (h2 c2).1
  by_cases c3 : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w
  · exact (h3 c3).1
  exact h4 (bad_cases D n w c1 c2 c3)

theorem levelSubgroup_le₂ (n c : ℕ) : LevelSubgroup D n c ≤ ArithmeticGroupCohomology.prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) := by
  intro g hg
  have hs : g ∈ LevelSubgroupConditions D n c := by rw [← (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n c).1]; exact hg
  simp only [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro w
  rw [cmp_eq, ← mem_integralGL_iff₃]
  exact localComponent_mem_integralGL_of_level D hs w

theorem loc_cont (w : RamanujanSelberg.Pl D.K) : Continuous (ArithmeticGroupCohomology.localToAdelicGL (ι := Fin D.N) w) := by
  show Continuous (Units.map (AutomorphicRepresentationsGL.jM (ι := Fin D.N) w))
  exact Continuous.units_map (AutomorphicRepresentationsGL.jM w) (continuous_matrix fun a b =>
    (AutomorphicRepresentationsGL.continuous_update_finiteAdele w (a := (1 : Matrix (Fin D.N) (Fin D.N) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) a b) (by
      rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _])).comp (continuous_id.matrix_elem a b))

theorem mem_levelSubgroup₄ {n c : ℕ} {g : FiniteAdelicGL₁₁ D} : g ∈ LevelSubgroup D n c ↔ g ∈ LevelSubgroupConditions D n c := by
  show g ∈ (LevelSubgroup D n c : Set (FiniteAdelicGL₁₁ D)) ↔ _
  rw [(ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n c).1]

def ProductLevelLocalFactor (n c : ℕ) (w : RamanujanSelberg.Pl D.K) : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) :=
  (LevelSubgroup D n c).comap (ArithmeticGroupCohomology.localToAdelicGL w) ⊓ SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)

theorem isOpen_productLevelLocalFactor (n c : ℕ) (w : RamanujanSelberg.Pl D.K) : IsOpen (ProductLevelLocalFactor D n c w : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
  simp only [ProductLevelLocalFactor, Subgroup.coe_inf, Subgroup.coe_comap]
  exact ((ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n c).2.1.preimage (loc_cont D w)).inter SymplecticTransfer.integralGLSubgroup_open

theorem Jl_eq_integralGL_of_not_mem (n c : ℕ) (w : RamanujanSelberg.Pl D.K) (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w) :
    ProductLevelLocalFactor D n c w = SymplecticTransfer.IntegralGLSubgroup w (Fin D.N) := by
  refine le_antisymm inf_le_right fun k hk => ⟨?_, hk⟩
  show ArithmeticGroupCohomology.localToAdelicGL w k ∈ LevelSubgroup D n c
  rw [mem_levelSubgroup₄]
  intro w'
  by_cases e : w' = w
  · subst e
    rw [localComponent_localEmbedding_self₃]
    refine ⟨fun h => absurd ?_ hw, fun h => absurd ?_ hw, fun h => absurd ?_ hw, fun _ => (mem_integralGL_iff₃ D w' k).2 hk⟩
    · obtain ⟨v, hv, hov⟩ := h; exact ⟨v, Or.inl (Or.inl hv.1), hov⟩
    · obtain ⟨v, hv, hov⟩ := h; exact ⟨v, Or.inl (Or.inr hv), hov⟩
    · obtain ⟨v, hv, hov⟩ := h; exact ⟨v, Or.inr hv, hov⟩
  · rw [localComponent_localEmbedding_of_ne₃ D e]
    exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ _ _,
      fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints⟩

theorem over_finite (v : RamanujanSelberg.Pl D.F) : {w : RamanujanSelberg.Pl D.K | PlaceLiesAbove w v}.Finite := by
  have hm0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hm : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 D.F) ∈ v.asIdeal := Ideal.absNorm_mem _
  have hI : Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 D.K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm0
  refine (Ideal.finite_factors hI).subset fun w hw => ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact (ArtinGaloisProofs.LevelSubgroupCompactOpen.natCast_mem_asIdeal_iff_of_liesOver hw _).2 hm

theorem bad_finite (n : ℕ) : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w}.Finite := by
  have hZ : ((↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F))).Finite := by
    refine ((D.S0.finite_toSet.union (D.S0.finite_toSet)).union ?_).subset
      (Set.union_subset_union_left _ (Set.union_subset_union_right _ ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub))
    unfold Datum.AuxiliaryPlaceSet₂
    split_ifs
    · exact Set.finite_empty
    · exact Set.finite_range _
  refine (hZ.biUnion fun v _ => over_finite D v).subset fun w hw => ?_
  obtain ⟨v, hv, hov⟩ := hw
  exact Set.mem_biUnion hv hov

theorem productLevel_isLevel (n c : ℕ) : IntegralDuality.IsGeneralLinearLevel (E := D.K) (N := D.N) (LevelSubgroup D n c) := by
  refine ⟨levelSubgroup_le₂ D n c, ProductLevelLocalFactor D n c, ⟨fun w => ⟨isOpen_productLevelLocalFactor D n c w, inf_le_right⟩, ?_⟩, ?_⟩
  · refine (bad_finite D n).subset fun w hw => ?_
    by_contra h
    exact hw (Jl_eq_integralGL_of_not_mem D n c w h)
  · intro g hg
    simp only [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg
    rw [mem_levelSubgroup₄]
    intro w
    have h := (mem_levelSubgroup₄ D).1 (hg w).1 w
    rwa [cmp_eq, localComponent_localEmbedding_self₃] at h
end ArtinGaloisProofs.ArithmeticGroupTypeFP
