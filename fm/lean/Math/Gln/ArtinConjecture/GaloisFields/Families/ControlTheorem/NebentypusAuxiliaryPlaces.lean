import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.IntegralFormControl
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.ProductLevelIsLevel
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientBaseChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.HidaControlLevel
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem dn0 (a b : DiamondGroupModPow D 0) : a = b := by
  apply Multiplicative.toAdd.injective
  funext i
  exact Subsingleton.elim (α := ZMod 1) _ _

def nebentypusAuxiliaryPart (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) : DiamondGroupModPow D 0 →* (Ql B.p)ˣ :=
  (Units.map f0.toMonoidHom).comp (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c 0) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)))

variable {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p}

theorem eps_eq (hE : EvS χ 0 f0) (u : FiniteAdelicGL₁₁ D) :
    invNebentypusAtWeightPoint f0 u = χ.μ (normDetCharacter D u)⁻¹ * nebentypusAuxiliaryPart f0 (logLowerBlockDet D 0 u)⁻¹ := by
  unfold invNebentypusAtWeightPoint
  rw [map_mul]
  congr 1
  exact Units.ext (hE.1.2.1 _)

set_option maxHeartbeats 800000 in
theorem eps_hom (hfin : IsOfFinOrder χ.μ) (hE : EvS χ 0 f0) :
    ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc,
      invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v := by
  obtain ⟨c0, hc⟩ := ArtinGaloisProofs.NebentypusLocalLevels.mu_hom (n := 0) hfin
  refine ⟨max c0 1, fun cc hcc => ?_⟩
  have hcc1 : 1 ≤ cc := le_of_max_le_right hcc
  refine ⟨hcc1, fun u hu v hv => ?_⟩
  have e1 := hc cc (le_of_max_le_left hcc) u hu v hv
  have e2 : logLowerBlockDet D 0 (u * v) = logLowerBlockDet D 0 u * logLowerBlockDet D 0 v := dn0 _ _
  calc invNebentypusAtWeightPoint f0 (u * v) = χ.μ (normDetCharacter D (u * v))⁻¹ * nebentypusAuxiliaryPart f0 (logLowerBlockDet D 0 (u * v))⁻¹ := eps_eq hE _
    _ = (χ.μ (normDetCharacter D u) * χ.μ (normDetCharacter D v))⁻¹ * nebentypusAuxiliaryPart f0 (logLowerBlockDet D 0 u * logLowerBlockDet D 0 v)⁻¹ := by rw [map_inv, e1, e2]
    _ = (χ.μ (normDetCharacter D u)⁻¹ * nebentypusAuxiliaryPart f0 (logLowerBlockDet D 0 u)⁻¹) * (χ.μ (normDetCharacter D v)⁻¹ * nebentypusAuxiliaryPart f0 (logLowerBlockDet D 0 v)⁻¹) := by
        rw [mul_inv, mul_inv, map_mul, map_inv χ.μ (normDetCharacter D u), map_inv χ.μ (normDetCharacter D v)]
        exact mul_mul_mul_comm _ _ _ _
    _ = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v := by rw [← eps_eq hE, ← eps_eq hE]

theorem eps_one {cc : ℕ} (hm : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v) :
    invNebentypusAtWeightPoint f0 (1 : FiniteAdelicGL₁₁ D) = 1 := by
  have := hm 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact left_eq_mul.1 this

def nebentypusKernel (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (cc : ℕ)
    (hm : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v) : Subgroup (FiniteAdelicGL₁₁ D) where
  carrier := {x | x ∈ LevelSubgroup D 0 cc ∧ invNebentypusAtWeightPoint f0 x = 1}
  one_mem' := ⟨one_mem _, eps_one hm⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [hm a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    have := hm a ha.1 a⁻¹ (inv_mem ha.1)
    rw [mul_inv_cancel, eps_one hm, ha.2, one_mul] at this
    exact this.symm⟩

def LocalLevelSubgroup (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (cc : ℕ)
    (hm : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v) (w : RamanujanSelberg.Pl D.K) :
    Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) :=
  (nebentypusKernel f0 cc hm).comap (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N)

theorem localLevelSubgroup_eq_KO_of_not_in {cc : ℕ} (hcc : 1 ≤ cc)
    (hm : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v) (w : RamanujanSelberg.Pl D.K)
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w) : LocalLevelSubgroup f0 cc hm w = RamanujanSelberg.KO w D.N := by
  ext g
  rw [ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂]
  constructor
  · intro hg
    have h := ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w g).1 hg.1).2.2.2
    refine h fun ⟨v, hv, hov⟩ => ?_
    rcases hv with (hv | hv) | hv
    · exact hw ⟨v, Or.inl hv, hov⟩
    · exact ArtinGaloisProofs.DoubleCosetSumOperator.notP hw ⟨v, hv, hov⟩
    · exact hw ⟨v, Or.inr hv, hov⟩
  · intro hg
    have hN : ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w :=
      ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 fun u hu => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g
    refine ⟨ArtinGaloisProofs.DoubleCosetSumOperator.mem_LevelSubgroup_of_loc hw cc (fun u hu => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g)
      (by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact hg), ?_⟩
    have e : invNebentypusAtWeightPoint f0 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = invNebentypusAtWeightPoint f0 1 := by
      simp only [invNebentypusAtWeightPoint, ArtinGaloisProofs.DoubleCosetSumOperator.normDetCharacter_eq hw hN, ArtinGaloisProofs.DoubleCosetSumOperator.logD_eq_logD_one_of_supportedAtPlace hw hN]
    rw [e]
    exact eps_one hm

theorem near (hfin : IsOfFinOrder χ.μ) (hE : EvS χ 0 f0) {cc : ℕ} (hcc : 1 ≤ cc)
    (hmul : ∀ u ∈ LevelSubgroup D 0 cc, ∀ v ∈ LevelSubgroup D 0 cc, invNebentypusAtWeightPoint f0 (u * v) = invNebentypusAtWeightPoint f0 u * invNebentypusAtWeightPoint f0 v) (w : RamanujanSelberg.Pl D.K) :
    ∀ᶠ g in 𝓝 (1 : GL (Fin D.N) (w.adicCompletion D.K)), g ∈ LocalLevelSubgroup f0 cc hmul w := by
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
    · refine (ArtinGaloisProofs.ProductLevelGenEigenspace.ev_near (D := D) w (max (max m k0) (cc + 1)) (φ := fun g => g.val i j) (Units.continuous_val.matrix_elem i j)).mono
        fun g hg => ?_
      rw [Units.val_one, Matrix.one_apply] at hg
      exact hg
    · refine (ArtinGaloisProofs.ProductLevelGenEigenspace.ev_near (D := D) w (max (max m k0) (cc + 1)) (φ := fun g => g⁻¹.val i j)
        ((Units.continuous_val.comp continuous_inv).matrix_elem i j)).mono fun g hg => ?_
      rw [inv_one, Units.val_one, Matrix.one_apply] at hg
      exact hg
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hent i)] with g hg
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
  show ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D 0 cc ∧ invNebentypusAtWeightPoint f0 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1
  refine ⟨(ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w g).2 ⟨fun _ => ⟨(hGO g (.inl rfl)).1, (hGO g (.inl rfl)).2, fun i j => ⟨xn, hxn, ?_⟩⟩,
    fun _ => hJ g (.inl rfl) _ _ (by omega), fun _ => hJ g (.inl rfl) _ _ (by omega), fun _ => hGO g (.inl rfl)⟩, ?_⟩
  · exact (hle _ k0 (by omega) (hg i j).1).trans hk0.le
  have hat : ∀ u, u ≠ w → atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := fun u hu => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu g
  have hJ1 : ∀ u k a, (1 : GL (Fin D.N) (u.adicCompletion D.K)) ∈ BlockCongruenceSubgroup D u k a := by
    intro u k a
    refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j hij => ?_⟩
    · rw [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    · rw [inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    · have hne' : i ≠ j := by rintro rfl; split_ifs at hij <;> omega
      simp [Matrix.one_apply_ne hne']
  have hW : normDetCharacter D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) ∈ U.toSubgroup := by
    refine ArtinGaloisProofs.ProductLevelGenEigenspace.normDetCharacter_mem _ _ hcc (fun u _ => ?_) fun u h x y hx hy => ?_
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
  have hL : logLowerBlockDet D 0 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := dn0 _ _
  rw [eps_eq hE, hL, map_inv, hU _ hW, inv_one, inv_one, map_one, one_mul]

end ArtinGaloisProofs.HidaControlLevel
