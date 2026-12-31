import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.InvolutionTwist
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryPart.LocalNebentypus
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrdinaryPartLine
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open ArtinGalois.CyclicBaseChangeInputs (IsChi secondBlockDet)
open ArtinGalois.ParahoricJacquetModule (ParahoricCongruenceSubgroup)
open DworkFamily.St (Ql)

section gen
variable {x : LocalCorrespondence.LF} {N c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem mem_maximalCompact_iff_valuation_le_one (hN : 1 ≤ N) (g : x.G N) :
    g ∈ RamanujanSelberg.KO x.v N ↔ (∀ a b, Valued.v (g.val a b) ≤ 1) ∧ ∀ a b, Valued.v (g⁻¹.val a b) ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  refine ⟨fun h => ⟨(ArtinGaloisProofs.f42.mem_integralGL_iff_det_unit.1 h).1, (ArtinGaloisProofs.f42.mem_integralGL_iff_det_unit.1 (inv_mem h)).1⟩, fun h => ArtinGaloisProofs.f42.mem_integralGL_iff_det_unit.2 ⟨h.1, ?_⟩⟩
  have hm : Valued.v g.val.det * Valued.v g⁻¹.val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  refine le_antisymm (ArtinGaloisProofs.f42.v_minor h.1) ?_
  rw [← hm]
  exact mul_le_of_le_one_right' (ArtinGaloisProofs.f42.v_minor h.2)

theorem mem_Jc_iff (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) (hN : 1 ≤ N) (g : x.G N) : g ∈ ParahoricCongruenceSubgroup (x := x) (n := N) (N - 1) c ϖ ↔
    g ∈ RamanujanSelberg.KO x.v N ∧ ∀ a b : Fin N, N - 1 ≤ a.val → b.val < N - 1 → Valued.v (g.val a b) ≤ Valued.v ((ϖ : x.K) ^ c) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [show m + 1 - 1 = m from rfl, ArtinGaloisProofs.f42.mem_parahoricCongruence_succ_iff hu hc]
  refine and_congr_right fun _ => ⟨fun h a b ha hb => ?_, fun h a ha => h _ a (by simp) (ArtinGaloisProofs.f42.lt_iff.2 ha)⟩
  obtain rfl : a = ArtinGaloisProofs.f42.LastIndex₄ m := Fin.ext (by have := a.isLt; simp; omega)
  exact h b (ArtinGaloisProofs.f42.lt_iff.1 hb)

theorem lowerBlockDet_pred_eq_last_entry (hN : 1 ≤ N) (g : x.G N) : secondBlockDet (N - 1) g = g.val ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  exact ArtinGaloisProofs.f42.secondBlockDet_eq_last_entry g

theorem character_mul_of_mem_parahoric (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (hN : 1 ≤ N) {g h : x.G N} (hg : g ∈ ParahoricCongruenceSubgroup (x := x) (n := N) (N - 1) c ϖ)
    (hh : h ∈ ParahoricCongruenceSubgroup (x := x) (n := N) (N - 1) c ϖ) : χ (secondBlockDet (N - 1) (g * h)) = χ (secondBlockDet (N - 1) g) * χ (secondBlockDet (N - 1) h) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [show m + 1 - 1 = m from rfl] at hg hh ⊢
  rw [ArtinGaloisProofs.f42.secondBlockDet_eq_last_entry, ArtinGaloisProofs.f42.secondBlockDet_eq_last_entry, ArtinGaloisProofs.f42.secondBlockDet_eq_last_entry]
  exact ArtinGaloisProofs.f42.chi_mul hχ hc ((ArtinGaloisProofs.f42.mem_parahoricCongruence_succ_iff hχ.1 hc).1 hg) ((ArtinGaloisProofs.f42.mem_parahoricCongruence_succ_iff hχ.1 hc).1 hh)
end gen

section place
variable {B : Base} {D : Datum B}

theorem one_le_N : 1 ≤ D.N := by have := B.h7; simp only [Datum.N]; omega

def localThetaTwist (D : Datum B) (w : RamanujanSelberg.Pl D.K) : (LocalCorrespondence.lf w).G D.N →* (LocalCorrespondence.lf w).G D.N :=
  if Str D w then MonoidHom.id _ else thHom D.N (LocalCorrespondence.lf w).K

theorem localThetaTwist_involutive (w : RamanujanSelberg.Pl D.K) (g : (LocalCorrespondence.lf w).G D.N) : localThetaTwist D w (localThetaTwist D w g) = g := by
  unfold localThetaTwist
  split_ifs
  · rfl
  · exact th_th' g

variable {w : RamanujanSelberg.Pl D.K} {cc : ℕ} {ϖ : (LocalCorrespondence.lf w).Kˣ}

theorem v_pow (hu : RamanujanSelberg.Unif (LocalCorrespondence.lf w).v ϖ) (k : ℕ) :
    (Valued.v ((ϖ : (LocalCorrespondence.lf w).K) ^ k) : WithZero (Multiplicative ℤ)) = WithZero.exp (-(k : ℤ)) := by
  rw [map_pow, show Valued.v (ϖ : (LocalCorrespondence.lf w).K) = WithZero.exp (-1 : ℤ) from hu, ← WithZero.exp_nsmul]
  congr 1
  try simp

theorem mem_parahoric_iff_localThetaTwist (hu : RamanujanSelberg.Unif (LocalCorrespondence.lf w).v ϖ) (hc : 1 ≤ cc) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc ↔ localThetaTwist D w g ∈ ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (n := D.N) (D.N - 1) cc ϖ := by
  by_cases hs : Str D w
  · rw [show localThetaTwist D w g = g by rw [localThetaTwist, if_pos hs]; rfl, mem_Jc_iff hu hc one_le_N, v_pow hu, mem_maximalCompact_iff_valuation_le_one one_le_N]
    refine and_congr Iff.rfl (forall₂_congr fun i j => ?_)
    rw [if_pos hs, and_imp]
  · have e : localThetaTwist D w g = thHom D.N (LocalCorrespondence.lf w).K g := by rw [localThetaTwist, if_neg hs]
    rw [e, ← inv_mem_iff, ← map_inv, mem_Jc_iff hu hc one_le_N, v_pow hu, mem_maximalCompact_iff_valuation_le_one one_le_N, ← map_inv, inv_inv]
    have hv : ∀ a b, (thHom D.N (LocalCorrespondence.lf w).K g⁻¹).val a b = g.val b a := fun a b => by
      show ((g⁻¹)⁻¹).val b a = _
      rw [inv_inv]
    have hv' : ∀ a b, (thHom D.N (LocalCorrespondence.lf w).K g).val a b = g⁻¹.val b a := fun a b => rfl
    simp only [hv, hv']
    refine and_congr (and_congr ⟨fun h a b => h b a, fun h a b => h b a⟩ ⟨fun h a b => h b a, fun h a b => h b a⟩)
      ⟨fun h a b ha hb => h b a (by rw [if_neg hs]; exact ⟨hb, ha⟩), fun h i j hij => ?_⟩
    rw [if_neg hs] at hij
    exact h j i hij.2 hij.1

theorem inv_mem_Jw (hu : RamanujanSelberg.Unif (LocalCorrespondence.lf w).v ϖ) (hc : 1 ≤ cc) {g : GL (Fin D.N) (w.adicCompletion D.K)}
    (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) : g⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
  rw [mem_parahoric_iff_localThetaTwist hu hc] at hg ⊢
  rw [map_inv]
  exact inv_mem hg

theorem levelSubgroup_iff {n : ℕ} (hP : D.LiesAbovePlaceSet₂ D.P w) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    InLocalLevelSubgroup D n cc w g ↔ g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
  refine ⟨fun h => h.2.1 hP, fun h => ⟨fun h0 => ?_, fun _ => h, fun hR => (notRn' hP hR).elim, fun hn => ?_⟩⟩
  · obtain ⟨v, hv, hov⟩ := hP
    obtain ⟨v', hv', hov'⟩ := h0
    obtain rfl : v = v' := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hov'
    exact absurd hv hv'.2
  · obtain ⟨v, hv, hov⟩ := hP
    exact absurd ⟨v, Or.inl (Or.inr hv), hov⟩ hn

variable {c : Coef B} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {χ : Arith D}

theorem complexNebentypus_eq_char_lowerBlockDet (hm : ∀ τ, χ.m τ = 0) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))))
    (h : ∃ v : D.P, PlaceLiesAbove w v.1) (hP : D.LiesAbovePlaceSet₂ D.P w) (hc : 1 ≤ cc) {χw : (LocalCorrespondence.lf w).K →*₀ ℂ} (hχ : IsChi cc ϖ χw)
    (hw : ∀ z : (LocalCorrespondence.lf w).K, Valued.v z = 1 → χw z = Psi χ h z) {g : GL (Fin D.N) (w.adicCompletion D.K)}
    (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    inverseNebentypusValue f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = χw (secondBlockDet (D.N - 1) (localThetaTwist D w g)) := by
  have hgi := inv_mem_Jw hχ.1 hc hg
  rw [complexNebentypus_single_place χ h hm hE hP hc hg hgi, ← hw _ (ArtinGaloisProofs.NebentypusWeightPart.entry_val_one hc hg hgi)]
  by_cases hs : Str D w
  · rw [if_pos hs, zpow_one, show localThetaTwist D w g = g by rw [localThetaTwist, if_pos hs]; rfl, lowerBlockDet_pred_eq_last_entry one_le_N]
    rfl
  · have e1 := (mem_parahoric_iff_localThetaTwist hχ.1 hc g).1 hg
    have e2 := (mem_parahoric_iff_localThetaTwist hχ.1 hc g⁻¹).1 hgi
    have hmul := character_mul_of_mem_parahoric hχ hc one_le_N e1 e2
    rw [← map_mul, mul_inv_cancel, map_one, lowerBlockDet_pred_eq_last_entry one_le_N, lowerBlockDet_pred_eq_last_entry one_le_N (localThetaTwist D w g⁻¹)] at hmul
    rw [if_neg hs, _root_.zpow_neg_one]
    refine inv_eq_of_mul_eq_one_left ?_
    have e3 : (localThetaTwist D w g⁻¹).val ⟨D.N - 1, by have := one_le_N (D := D); omega⟩
        ⟨D.N - 1, by have := one_le_N (D := D); omega⟩ = g.val (ArtinGaloisProofs.NebentypusWeightPart.iN D) (ArtinGaloisProofs.NebentypusWeightPart.iN D) := by
      rw [localThetaTwist, if_neg hs]
      show ((g⁻¹)⁻¹).val _ _ = _
      rw [inv_inv]; rfl
    rw [e3, Units.val_one, Matrix.one_apply_eq, map_one] at hmul
    exact hmul.symm

theorem level_iff (hm : ∀ τ, χ.m τ = 0) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))))
    (h : ∃ v : D.P, PlaceLiesAbove w v.1) (hP : D.LiesAbovePlaceSet₂ D.P w) (hc : 1 ≤ cc) {χw : (LocalCorrespondence.lf w).K →*₀ ℂ} (hχ : IsChi cc ϖ χw)
    (hw : ∀ z : (LocalCorrespondence.lf w).K, Valued.v z = 1 → χw z = Psi χ h z) (g : (LocalCorrespondence.lf w).G D.N) :
    localThetaTwist D w g ∈ UpLoc f cc w ↔ g ∈ ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (n := D.N) (D.N - 1) cc ϖ ∧ χw (secondBlockDet (D.N - 1) g) = 1 := by
  show InLocalLevelSubgroup D n cc w _ ∧ _ ↔ _
  rw [levelSubgroup_iff hP]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := complexNebentypus_eq_char_lowerBlockDet hm hE h hP hc hχ hw h1
    rw [localThetaTwist_involutive] at h3
    refine ⟨by simpa [localThetaTwist_involutive] using (mem_parahoric_iff_localThetaTwist hχ.1 hc _).1 h1, ?_⟩
    rw [← h3, ArtinGalois.Fam.inverseNebentypusValue, h2 _ ((ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w _ _).2 rfl), inv_one, Units.val_one, map_one]
  · rintro ⟨h1, h2⟩
    have h1' : localThetaTwist D w g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := (mem_parahoric_iff_localThetaTwist hχ.1 hc _).2 (by rwa [localThetaTwist_involutive])
    refine ⟨h1', fun y hy => ?_⟩
    obtain rfl := (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w _ y).1 hy
    have h3 := complexNebentypus_eq_char_lowerBlockDet hm hE h hP hc hχ hw h1'
    rw [localThetaTwist_involutive, h2, ArtinGalois.Fam.inverseNebentypusValue] at h3
    exact inv_eq_one.1 (Units.ext (B.iC.injective (by rw [h3, Units.val_one, map_one])))

theorem mem_nebentypusEigenspace (hm : ∀ τ, χ.m τ = 0) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))))
    (h : ∃ v : D.P, PlaceLiesAbove w v.1) (hP : D.LiesAbovePlaceSet₂ D.P w) (hc : 1 ≤ cc) {χw : (LocalCorrespondence.lf w).K →*₀ ℂ} (hχ : IsChi cc ϖ χw)
    (hw : ∀ z : (LocalCorrespondence.lf w).K, Valued.v z = 1 → χw z = Psi χ h z) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
    (Uw : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (v : ArtinGalois.CohomologicalHeckeSystems.Fix σ Uw) :
    v ∈ NebentypusEigenspace f cc w σ Uw ↔ ∀ g ∈ ParahoricCongruenceSubgroup (x := LocalCorrespondence.lf w) (n := D.N) (D.N - 1) cc ϖ,
      σ.π (localThetaTwist D w g) (v : σ.V) = χw (secondBlockDet (D.N - 1) g) • (v : σ.V) := by
  simp only [NebentypusEigenspace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro H g hg
    have hg' : localThetaTwist D w g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := (mem_parahoric_iff_localThetaTwist hχ.1 hc _).2 (by rwa [localThetaTwist_involutive])
    have hl := (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w (localThetaTwist D w g) _).2 rfl
    have h2 := H (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (localThetaTwist D w g))
      ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hc w _).2 ((levelSubgroup_iff hP _).2 hg'))
      (fun u hu => by
        show (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (localThetaTwist D w g))).val = 1
        rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu, Units.val_one])
      (localThetaTwist D w g) hl.1
    rw [h2, complexNebentypus_eq_char_lowerBlockDet hm hE h hP hc hχ hw hg', localThetaTwist_involutive]
  · intro H u hu hu' g hg
    obtain rfl := (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g u).1 ⟨hg, fun y hy => Units.ext (hu' y hy)⟩
    have hg' : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := (levelSubgroup_iff hP _).1 ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hc w g).1 hu)
    have h2 := H (localThetaTwist D w g) ((mem_parahoric_iff_localThetaTwist hχ.1 hc g).1 hg')
    rw [localThetaTwist_involutive] at h2
    rw [h2, complexNebentypus_eq_char_lowerBlockDet hm hE h hP hc hχ hw hg']

end place
end ArtinGaloisProofs.OrdinaryPartLine
