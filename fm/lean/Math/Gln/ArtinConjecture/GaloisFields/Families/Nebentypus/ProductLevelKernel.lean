import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.FinitePartCharacter
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightNebentypus
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.NebentypusWeightPart

variable {B : Base} {D : Datum B}

theorem loc_near (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) :
    ∀ᶠ g in 𝓝 (1 : GL (Fin D.N) (w.adicCompletion D.K)),
      InLocalLevelSubgroup D 0 cc w g ∧ PiF χ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := by
  obtain ⟨xn, hxn, hxn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  have hne : Valued.v (baseToCompletion (D := D) w (xn : D.F)) ≠ 0 := by
    unfold baseToCompletion
    rw [map_ne_zero, map_ne_zero, map_ne_zero]
    exact_mod_cast hxn0
  obtain ⟨k0, hk0⟩ := ArtinGaloisProofs.NebentypusWeightPart.exists_exp_lt hne
  have hent : ∀ i j, ∀ᶠ g in 𝓝 (1 : GL (Fin D.N) (w.adicCompletion D.K)),
      Valued.v (g.val i j - if i = j then 1 else 0) ≤ WithZero.exp (-((max (max M k0) (cc + 1) : ℕ) : ℤ)) ∧
      Valued.v (g⁻¹.val i j - if i = j then 1 else 0) ≤ WithZero.exp (-((max (max M k0) (cc + 1) : ℕ) : ℤ)) := by
    intro i j
    refine Filter.Eventually.and ?_ ?_
    · refine (ArtinGaloisProofs.ProductLevelGenEigenspace.ev_near w (max (max M k0) (cc + 1)) (φ := fun g => g.val i j)
        (Units.continuous_val.matrix_elem i j)).mono fun g hg => ?_
      rw [Units.val_one, Matrix.one_apply] at hg
      exact hg
    · refine (ArtinGaloisProofs.ProductLevelGenEigenspace.ev_near w (max (max M k0) (cc + 1)) (φ := fun g => g⁻¹.val i j)
        ((Units.continuous_val.comp continuous_inv).matrix_elem i j)).mono fun g hg => ?_
      rw [inv_one, Units.val_one, Matrix.one_apply] at hg
      exact hg
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hent i)] with g hg
  have hle : ∀ (x : w.adicCompletion D.K) (a : ℕ), a ≤ max (max M k0) (cc + 1) →
      Valued.v x ≤ WithZero.exp (-((max (max M k0) (cc + 1) : ℕ) : ℤ)) → Valued.v x ≤ WithZero.exp (-(a : ℤ)) :=
    fun x a ha hx => hx.trans (by rw [WithZero.exp_le_exp]; omega)
  have hint : ∀ (h : GL (Fin D.N) (w.adicCompletion D.K)) i j,
      Valued.v (h.val i j - if i = j then 1 else 0) ≤ WithZero.exp (-((max (max M k0) (cc + 1) : ℕ) : ℤ)) →
      Valued.v (h.val i j) ≤ 1 := fun h i j hh => by
    have h1 : Valued.v (h.val i j - if i = j then 1 else 0) ≤ 1 := by
      simpa using hle _ 0 (Nat.zero_le _) hh
    have h2 : Valued.v (if i = j then (1 : w.adicCompletion D.K) else 0) ≤ 1 := by split_ifs <;> simp
    have := (Valued.v.map_add _ _).trans (max_le h1 h2)
    rwa [sub_add_cancel] at this
  have hGO : ∀ h : GL (Fin D.N) (w.adicCompletion D.K), (h = g ∨ h = g⁻¹) → h ∈ IntegralGeneralLinear₃ D w := by
    rintro h (rfl | rfl)
    · exact ⟨fun i j => hint _ i j (hg i j).1, fun i j => hint _ i j (hg i j).2⟩
    · exact ⟨fun i j => hint _ i j (hg i j).2, fun i j => by rw [inv_inv]; exact hint _ i j (hg i j).1⟩
  have hJ : ∀ h : GL (Fin D.N) (w.adicCompletion D.K), (h = g ∨ h = g⁻¹) → ∀ k a : ℕ, a ≤ max (max M k0) (cc + 1) →
      h ∈ BlockCongruenceSubgroup D w k a := by
    intro h hh k a ha
    refine ⟨hGO h hh, fun i j hij => ?_⟩
    have hne' : i ≠ j := by rintro rfl; split_ifs at hij <;> omega
    have hv : Valued.v (h.val i j - if i = j then 1 else 0) ≤ WithZero.exp (-((max (max M k0) (cc + 1) : ℕ) : ℤ)) := by
      rcases hh with rfl | rfl
      exacts [(hg i j).1, (hg i j).2]
    rw [if_neg hne', sub_zero] at hv
    exact hle _ a ha hv
  refine ⟨⟨fun _ => ⟨(hGO g (.inl rfl)).1, (hGO g (.inl rfl)).2, fun i j => ⟨xn, hxn, ?_⟩⟩,
    fun _ => hJ g (.inl rfl) _ _ (by omega), fun _ => hJ g (.inl rfl) _ _ (by omega), fun _ => hGO g (.inl rfl)⟩, ?_⟩
  · exact (hle _ k0 (by omega) (hg i j).1).trans hk0.le
  rw [nebentypusFinitePart_loc]
  split_ifs with hP
  · have h := In_h hP
    rw [localFinitePart_loc_eq_pow χ h, Psi_near χ h hcc (hJ g (.inl rfl) _ _ (by omega)) (hJ g⁻¹ (.inr rfl) _ _ (by omega)) M
      (hM w hP h) ?_, one_zpow]
    simpa using hle _ M (by omega) (hg (iN D) (iN D)).1
  · rfl

def finitePartKernel (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) : Subgroup (FiniteAdelicGL₁₁ D) where
  carrier := {x | x ∈ LevelSubgroup D 0 cc ∧ PiF χ x = 1}
  one_mem' := ⟨one_mem _, nebentypusFinitePart_one χ⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [nebentypusFinitePart_mul χ hM hcc hMc ha.1 hb.1, ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    have := nebentypusFinitePart_mul χ hM hcc hMc ha.1 (inv_mem ha.1)
    rw [mul_inv_cancel, nebentypusFinitePart_one, ha.2, one_mul] at this
    exact this.symm⟩

def LocalKernelLevel (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) (w : RamanujanSelberg.Pl D.K) :
    Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) :=
  (finitePartKernel χ hM hcc hMc).comap (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N)

def Upr (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) : Subgroup (FiniteAdelicGL₁₁ D) :=
  ⨅ w, (LocalKernelLevel χ hM hcc hMc w).comap (atW D w)

theorem mem_Upr (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) (x : FiniteAdelicGL₁₁ D) :
    x ∈ Upr χ hM hcc hMc ↔ ∀ w, atW D w x ∈ LocalKernelLevel χ hM hcc hMc w := by
  simp [Upr, Subgroup.mem_iInf]

theorem not_mem_pPlaces_of_not_mem_badPlaces {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : ¬ D.LiesAbovePlaceSet₂ D.P w :=
  fun ⟨v, hv, hov⟩ => hw ⟨v, ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv, hov⟩

theorem notRn0 (w : RamanujanSelberg.Pl D.K) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ 0) w := by
  rintro ⟨v, hv, _⟩
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  simp at hv

theorem localKernelLevel_eq_integralGL (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) {w : RamanujanSelberg.Pl D.K}
    (hw : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : LocalKernelLevel χ hM hcc hMc w = RamanujanSelberg.KO w D.N := by
  have hw' : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ 0) w := by
    rintro ⟨v, hv, hov⟩
    rcases hv with (hv | hv) | hv
    · exact hw ⟨v, hv, hov⟩
    · exact not_mem_pPlaces_of_not_mem_badPlaces hw ⟨v, hv, hov⟩
    · exact notRn0 w ⟨v, hv, hov⟩
  ext g
  rw [ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂]
  constructor
  · intro hg
    exact ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w g).1 hg.1).2.2.2 hw'
  · intro hg
    refine ⟨(ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w g).2 ⟨fun ⟨v, hv, h⟩ => (hw ⟨v, hv.1, h⟩).elim,
      fun h => (not_mem_pPlaces_of_not_mem_badPlaces hw h).elim, fun h => (notRn0 w h).elim, fun _ => hg⟩, ?_⟩
    rw [nebentypusFinitePart_loc, if_neg (not_mem_pPlaces_of_not_mem_badPlaces hw)]

theorem lev (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) (hyp226 : D.Neat) :
    ArtinGalois.CuspidalCohomologyInputs.Lev D (Upr χ hM hcc hMc) (LocalKernelLevel χ hM hcc hMc) {w | D.LiesAbovePlaceSet₂ D.S0 w} := by
  have hS : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ D.S0 w}.Finite := ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Finset.finite_toSet _)
  refine ⟨⟨fun g => ?_, ?_⟩, hS, fun w hw => localKernelLevel_eq_integralGL χ hM hcc hMc hw, fun w => ?_, ?_⟩
  · rw [mem_Upr]
    refine forall_congr' fun w => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
    rintro ⟨h, hh, he⟩
    have : atW D w g = h := Units.ext he.symm
    rw [this]
    exact hh
  · refine Filter.eventually_cofinite.2 (hS.subset fun w hw => ?_)
    by_contra hb
    exact hw (localKernelLevel_eq_integralGL χ hM hcc hMc hb)
  · have ho : IsOpen (LocalKernelLevel χ hM hcc hMc w : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
      filter_upwards [loc_near χ hM hcc w] with g hg
      exact ⟨(ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w g).2 hg.1, hg.2⟩
    refine ⟨ho, (ArtinGaloisProofs.DoubleCosetLeftReps.isOpen_and_isCompact_KO (v := w) (n := D.N)).2.of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ ho) ?_⟩
    intro g hg
    have h := ArtinGaloisProofs.ProductLevelGenEigenspace.inLocalLevelSubgroup_mem_integralGL ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w g).1 hg.1)
    exact ⟨fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h.1 i j),
      fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h.2 i j)⟩
  · obtain ⟨w, hw, ht⟩ := hyp226
    exact ⟨w, fun k hk => ht k (((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w k).1 hk.1).1 hw)⟩

theorem Upr_le (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) :
    Upr χ hM hcc hMc ≤ LevelSubgroup D 0 cc := by
  intro x hx
  have hset := (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D 0 cc hcc).1
  rw [← SetLike.mem_coe, hset]
  intro w
  exact (ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w _).1 (((mem_Upr χ hM hcc hMc x).1 hx w).1)

theorem nebentypusFinitePart_eq_one_of_mem_productLevel (χ : Arith D) {M cc : ℕ} (hM : IsUniformConductorBound χ M) (hcc : 1 ≤ cc) (hMc : M ≤ cc) {x : FiniteAdelicGL₁₁ D}
    (hx : x ∈ Upr χ hM hcc hMc) : PiF χ x = 1 := by
  refine finprod_mem_eq_one_of_forall_eq_one fun w hw => ?_
  have h := In_h hw
  have h1 := ((mem_Upr χ hM hcc hMc x).1 hx w).2
  have hw' : D.LiesAbovePlaceSet₂ D.P w := hw
  rw [nebentypusFinitePart_loc, if_pos hw', localFinitePart_loc_eq_pow χ h] at h1
  rw [NebentypusFinitePartAt, dif_pos h]
  exact h1

end ArtinGaloisProofs.LowestWeightNebentypus
