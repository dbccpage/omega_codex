import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem normDetCharacter_mem (U : Subgroup (WeightGroup D)) (g : FiniteAdelicGL₁₁ D) {cc : ℕ} (hcc : 1 ≤ cc)
    (hJ : ∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc ∧ (atW D w g)⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc)
    (hU : ∀ (w : RamanujanSelberg.Pl D.K) (h : ∃ v : D.P, PlaceLiesAbove w v.1) (x : (w.adicCompletionIntegers D.K)ˣ)
      (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) = (atW D w g).val (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U) : normDetCharacter D g ∈ U := by
  rw [ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq]
  refine ArtinGaloisProofs.NebentypusWeightPart.fp_mem U _ _ fun w hw => ?_
  have h : ∃ v : D.P, PlaceLiesAbove w v.1 := by
    obtain ⟨v, hv, hov⟩ := hw
    exact ⟨⟨v, hv⟩, hov⟩
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := hJ w hw
  have he := ArtinGaloisProofs.NebentypusWeightPart.eps_spec ArtinGalois.Fam.locNorm_holds h hcc h1 h2
  exact U.zpow_mem (hU w h (ArtinGaloisProofs.NebentypusWeightPart.toUnit _ (ArtinGaloisProofs.NebentypusWeightPart.entry_val_one hcc h1 h2)) _ rfl he) _

theorem fac_one {w : RamanujanSelberg.Pl D.K} {u : FiniteAdelicGL₁₁ D} (hw : Valued.v (lowerBlockDet D (B.b + 1) (atW D w u) - 1) < 1) :
    ArtinGaloisProofs.NebentypusDeterminant.fac n w u = 1 := by
  by_cases h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n)
  · have h1 : Valued.v (lowerBlockDet D (B.b + 1) (atW D w u)) = 1 := by
      have := Valuation.map_eq_of_sub_lt (Valued.v : Valuation (w.adicCompletion D.K) _) (y := lowerBlockDet D (B.b + 1) (atW D w u))
        (x := (1 : w.adicCompletion D.K))
      rw [map_one] at this
      exact this hw
    have e1 := ArtinGaloisProofs.NebentypusDeterminant.eps_mul (x'' := (1 : w.adicCompletion D.K)) h.choose_spec (map_one _) (map_one _)
      (by rw [one_mul, sub_self, map_zero]; exact zero_lt_one)
    have e2 := ArtinGaloisProofs.NebentypusDeterminant.eps_mul (x'' := lowerBlockDet D (B.b + 1) (atW D w u)) h.choose_spec (map_one _) (map_one _)
      (by rw [one_mul]; exact hw)
    rw [ArtinGaloisProofs.NebentypusDeterminant.fac_eq n w u h, e2, ← e1, left_eq_mul.1 e1, map_one, toAdd_one, Pi.single_zero, ofAdd_zero, one_zpow]
  · unfold ArtinGaloisProofs.NebentypusDeterminant.fac
    rw [dif_neg h]

theorem continuous_lowerBlockDet (w : RamanujanSelberg.Pl D.K) (k : ℕ) :
    Continuous fun g : GL (Fin D.N) (w.adicCompletion D.K) => lowerBlockDet D k g := by
  unfold lowerBlockDet
  exact Continuous.matrix_det (continuous_matrix fun i j => Units.continuous_val.matrix_elem i.1 j.1)

theorem ev_near (w : RamanujanSelberg.Pl D.K) (m : ℕ) {φ : GL (Fin D.N) (w.adicCompletion D.K) → w.adicCompletion D.K}
    (hc : Continuous φ) : ∀ᶠ g in 𝓝 1, Valued.v (φ g - φ 1) ≤ WithZero.exp (-(m : ℤ)) := by
  have ho := (ArtinGaloisProofs.LevelSubgroupCompactOpen.clopen_le (D := D) w (-(m : ℤ))).isOpen
  exact (ho.preimage (hc.sub continuous_const)).mem_nhds (by
    show Valued.v (φ 1 - φ 1) ≤ _
    simp)

variable {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

theorem upLoc_near (hfin : IsOfFinOrder χ.μ) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) {cc : ℕ}
    (hcc : 1 ≤ cc) (w : RamanujanSelberg.Pl D.K) : ∀ᶠ g in 𝓝 (1 : GL (Fin D.N) (w.adicCompletion D.K)), g ∈ UpLoc f cc w := by
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.NebentypusLocalLevels.ker_open χ hfin
  obtain ⟨xn, hxn, hxn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  have hne : Valued.v (baseToCompletion (D := D) w (xn : D.F)) ≠ 0 := by
    unfold baseToCompletion
    rw [map_ne_zero, map_ne_zero, map_ne_zero]
    exact_mod_cast hxn0
  obtain ⟨k0, hk0⟩ := ArtinGaloisProofs.NebentypusWeightPart.exists_exp_lt hne
  have hm : ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (x : (w.adicCompletionIntegers D.K)ˣ)
      (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U := by
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.weightGroup_mem_nhds_of_congr_one U h.choose
      obtain ⟨_, _, hc3⟩ := ArtinGalois.Fam.locNorm_holds B D h.choose.1 w h.choose.2 h.choose_spec
      obtain ⟨m, hm⟩ := hc3 k
      exact ⟨m, fun _ x y h1 h2 => hk y (hm x y h1 h2)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨m, hm⟩ := hm
  have hent : ∀ i j, ∀ᶠ g in 𝓝 (1 : GL (Fin D.N) (w.adicCompletion D.K)),
      Valued.v (g.val i j - if i = j then 1 else 0) ≤ WithZero.exp (-((max (max m k0) (cc + 1) : ℕ) : ℤ)) ∧
      Valued.v (g⁻¹.val i j - if i = j then 1 else 0) ≤ WithZero.exp (-((max (max m k0) (cc + 1) : ℕ) : ℤ)) := by
    intro i j
    refine Filter.Eventually.and ?_ ?_
    · refine (ev_near w (max (max m k0) (cc + 1)) (φ := fun g => g.val i j) (Units.continuous_val.matrix_elem i j)).mono
        fun g hg => ?_
      rw [Units.val_one, Matrix.one_apply] at hg
      exact hg
    · refine (ev_near w (max (max m k0) (cc + 1)) (φ := fun g => g⁻¹.val i j)
        ((Units.continuous_val.comp continuous_inv).matrix_elem i j)).mono fun g hg => ?_
      rw [inv_one, Units.val_one, Matrix.one_apply] at hg
      exact hg
  have hdet := ev_near w 1 (continuous_lowerBlockDet (D := D) w (B.b + 1))
  rw [ArtinGaloisProofs.NebentypusDeterminant.lowerBlockDet_one] at hdet
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hent i), hdet] with g hg hgd
  have hle : ∀ (x : w.adicCompletion D.K) (a : ℕ), a ≤ max (max m k0) (cc + 1) →
      Valued.v x ≤ WithZero.exp (-((max (max m k0) (cc + 1) : ℕ) : ℤ)) → Valued.v x ≤ WithZero.exp (-(a : ℤ)) :=
    fun x a ha hx => hx.trans (by rw [WithZero.exp_le_exp]; omega)
  have hint : ∀ (h : GL (Fin D.N) (w.adicCompletion D.K)) i j,
      Valued.v (h.val i j - if i = j then 1 else 0) ≤ WithZero.exp (-((max (max m k0) (cc + 1) : ℕ) : ℤ)) →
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
  have hJ : ∀ h : GL (Fin D.N) (w.adicCompletion D.K), (h = g ∨ h = g⁻¹) → ∀ k a : ℕ, a ≤ max (max m k0) (cc + 1) →
      h ∈ BlockCongruenceSubgroup D w k a := by
    intro h hh k a ha
    refine ⟨hGO h hh, fun i j hij => ?_⟩
    have hne' : i ≠ j := by rintro rfl; split_ifs at hij <;> omega
    have hv : Valued.v (h.val i j - if i = j then 1 else 0) ≤ WithZero.exp (-((max (max m k0) (cc + 1) : ℕ) : ℤ)) := by
      rcases hh with rfl | rfl
      exacts [(hg i j).1, (hg i j).2]
    rw [if_neg hne', sub_zero] at hv
    exact hle _ a ha hv
  refine ⟨⟨fun _ => ⟨(hGO g (.inl rfl)).1, (hGO g (.inl rfl)).2, fun i j => ⟨xn, hxn, ?_⟩⟩,
    fun _ => hJ g (.inl rfl) _ _ (by omega), fun _ => hJ g (.inl rfl) _ _ (by omega), fun _ => hGO g (.inl rfl)⟩, ?_⟩
  · exact (hle _ k0 (by omega) (hg i j).1).trans hk0.le
  intro x hx
  obtain rfl := (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g x).1 hx
  have hat : ∀ u, u ≠ w → atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := fun u hu => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g
  have hJ1 : ∀ u k a, (1 : GL (Fin D.N) (u.adicCompletion D.K)) ∈ BlockCongruenceSubgroup D u k a := by
    intro u k a
    refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j hij => ?_⟩
    · rw [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    · rw [inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    · have hne' : i ≠ j := by rintro rfl; split_ifs at hij <;> omega
      simp [Matrix.one_apply_ne hne']
  have hW : normDetCharacter D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) ∈ U.toSubgroup := by
    refine normDetCharacter_mem _ _ hcc (fun u _ => ?_) fun u h x y hx hy => ?_
    · by_cases hu : u = w
      · subst hu
        rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
        exact ⟨hJ g (.inl rfl) _ _ (by omega), hJ g⁻¹ (.inr rfl) _ _ (by omega)⟩
      · rw [hat u hu, inv_one]; exact ⟨hJ1 u _ _, hJ1 u _ _⟩
    · by_cases hu : u = w
      · subst hu
        rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at hx
        refine hm h x y ?_ hy
        rw [hx]
        simpa using hle _ m (by omega) (hg (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D)).1
      · obtain ⟨k, hk⟩ := ArtinGaloisProofs.NebentypusWeightPart.weightGroup_mem_nhds_of_congr_one U h.choose
        obtain ⟨_, _, hc3⟩ := ArtinGalois.Fam.locNorm_holds B D h.choose.1 u h.choose.2 h.choose_spec
        obtain ⟨m', hm'⟩ := hc3 k
        refine hk y (hm' x y ?_ hy)
        rw [hx, hat u hu]
        simp
  have hL : logLowerBlockDet D n (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := by
    rw [ArtinGaloisProofs.NebentypusDeterminant.logDet_eq_finprod_local_factors]
    refine finprod_mem_eq_one_of_forall_eq_one fun u _ => fac_one ?_
    by_cases hu : u = w
    · subst hu
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
      exact lt_of_le_of_lt hgd (ArtinGaloisProofs.NebentypusWeightPart.exp_neg_lt_one le_rfl)
    · rw [hat u hu, ArtinGaloisProofs.NebentypusDeterminant.lowerBlockDet_one, sub_self, map_zero]; exact zero_lt_one
  rw [ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_eq hE, hL, map_inv, hU _ hW, inv_one, inv_one, map_one, one_mul]

theorem mem_integralGL_of_inLocalLevelSubgroup {cc : ℕ} {w : RamanujanSelberg.Pl D.K} {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : InLocalLevelSubgroup D n cc w g) :
    g ∈ IntegralGeneralLinear₃ D w := by
  by_cases h : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w
  · obtain ⟨v, hv, hov⟩ := h
    by_cases hP : D.LiesAbovePlaceSet₂ D.P w
    · exact (hg.2.1 hP).1
    rcases hv with (hv | hv) | hv
    · have h' := hg.1 ⟨v, ⟨hv, fun hvP => hP ⟨v, hvP, hov⟩⟩, hov⟩
      exact ⟨h'.1, h'.2.1⟩
    · exact (hP ⟨v, hv, hov⟩).elim
    · exact (hg.2.2.1 ⟨v, hv, hov⟩).1
  · exact hg.2.2.2 h

theorem lev_of (hyp226 : D.Neat) (hfin : IsOfFinOrder χ.μ)
    (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) {cc : ℕ} (hcc : 1 ≤ cc) {U' : Subgroup (FiniteAdelicGL₁₁ D)}
    {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} (hP : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' Uw)
    (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w) :
    ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} := by
  refine ⟨hP, (ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite (D := D) n).subset ?_, fun w hw => ?_, fun w => ?_, ?_⟩
  · rintro w ⟨v, hv, hov⟩
    exact ⟨v, hv.elim (fun h => Or.inl (Or.inl h)) Or.inr, hov⟩
  · ext g
    rw [ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂, ← SetLike.mem_coe, hUw]
    refine ⟨fun hg => mem_integralGL_of_inLocalLevelSubgroup hg.1, fun hg => ⟨?_, fun x hx => ?_⟩⟩
    · exact ⟨fun ⟨v, hv, h⟩ => (hw ⟨v, Or.inl hv.1, h⟩).elim, fun h => (ArtinGaloisProofs.DoubleCosetSumOperator.notP hw h).elim,
        fun h => (ArtinGaloisProofs.DoubleCosetSumOperator.notRn hw h).elim, fun _ => hg⟩
    · obtain rfl := (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g x).1 hx
      have hN : ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w :=
        ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 fun u hu => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g
      have h1 : (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N) 1 = (1 : FiniteAdelicGL₁₁ D) := map_one _
      have h0 : invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1 := by
        have := mem_of_mem_nhds (upLoc_near hfin hE hcc w)
        exact this.2 1 ((ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w 1 1).2 h1.symm)
      rw [← h0]
      simp only [invNebentypusAtPoint, ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq hw hN, ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace hw hN]
  · have ho : IsOpen (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) :=
      Subgroup.isOpen_of_mem_nhds _ (g := 1) (by rw [hUw]; exact upLoc_near hfin hE hcc w)
    refine ⟨ho, (ArtinGaloisProofs.DoubleCosetLeftReps.isOpen_and_isCompact_KO (v := w) (n := D.N)).2.of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ ho) ?_⟩
    rw [hUw]
    intro g hg
    have h := mem_integralGL_of_inLocalLevelSubgroup hg.1
    exact ⟨fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h.1 i j),
      fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h.2 i j)⟩
  · obtain ⟨w, hw, ht⟩ := hyp226
    refine ⟨w, fun k hk => ht k ?_⟩
    rw [← SetLike.mem_coe, hUw] at hk
    exact hk.1.1 hw

end ArtinGaloisProofs.GenEigenspaceTensorSums
