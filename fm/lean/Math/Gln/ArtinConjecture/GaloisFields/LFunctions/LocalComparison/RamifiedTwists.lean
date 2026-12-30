import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.MultiplicityIdentity
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part01
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e22
variable {x : LF} {n : ℕ}

theorem exChar {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (x : LF) (μ : x.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) :
    ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ ∀ w, χ (a x w) = μ w := by
  obtain ⟨M⟩ := Fin0.modelNonempty_holds x
  let V : WD x 1 :=
    { ρ := ((Matrix.scalar (Fin 1)).toMonoidHom.comp (Units.coeHom ℂ)).comp μ
      N := 0
      smooth := by
        convert hμ using 2
        funext w
        simp [Matrix.scalar_apply, Matrix.diagonal_eq_one, funext_iff]
      nil := IsNilpotent.zero
      rel := fun w => by simp
      ss := fun w => by
        have e : (Matrix.scalar (Fin 1) (μ w : ℂ)).mulVecLin = (μ w : ℂ) • LinearMap.id := by
          refine LinearMap.ext fun v => funext fun i => ?_
          simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
        show Module.End.IsSemisimple (Matrix.scalar (Fin 1) (μ w : ℂ)).mulVecLin
        rw [e]
        exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id }
  have hch := (Fin1.parameterFacts_holds LocalCorrespondence.dic).isCh x M 1 V
  obtain ⟨χ', hc', hχ'⟩ := ((WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil).ch1 M.pt _).1 hch
  refine ⟨EpsilonFactorRankOne.chi M χ', EpsilonFactorRankOne.chi_cont M χ' hc', fun w => Units.ext ?_⟩
  rw [← EpsilonFactorRankOne.det_eq M V χ' hχ' w _ ((LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL x M).1 w)]
  simp [V, Matrix.det_fin_one, Matrix.scalar_apply]

theorem open_ker {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (x : LF) (χ : x.Kˣ →* ℂˣ) (hχ : Continuous χ) :
    IsOpen {w | χ (a x w) = 1} := by
  obtain ⟨σ, hσ⟩ := LocalCorrespondence.generic_induced_data_holds.one x χ hχ
  convert (r x 1 σ).smooth using 2
  funext w
  have e := hL.2.2.cc x 1 σ χ hσ w
  rw [Matrix.det_fin_one] at e
  refine propext ⟨fun h => ?_, fun h => Units.ext ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simpa [h] using e
  · rw [Units.val_one, ← e, h]
    simp

theorem isSemisimple_smul₂ {f : Module.End ℂ (Fin n → ℂ)} (c : ℂ) (h : f.IsSemisimple) : (c • f).IsSemisimple :=
  Module.End.IsSemisimple_smul c h

def tw (V : WD x n) (ν : x.W →* ℂˣ) (hν : IsOpen {w | ν w = 1}) : WD x n where
  ρ := { toFun := fun w => (ν w : ℂ) • V.ρ w
         map_one' := by simp
         map_mul' := fun w w' => by simp [smul_smul, mul_comm] }
  N := V.N
  smooth := by
    have h := hν.inter V.smooth
    let ρ' : x.W →* Mat n :=
      { toFun := fun w => (ν w : ℂ) • V.ρ w
        map_one' := by simp
        map_mul' := fun w w' => by simp [smul_smul, mul_comm] }
    refine Subgroup.isOpen_mono (H₁ := ν.ker ⊓ (MonoidHom.ker V.ρ)) (H₂ := MonoidHom.ker ρ') ?_ h
    rintro w ⟨h1, h2⟩
    show (ν w : ℂ) • V.ρ w = 1
    rw [show ν w = 1 from h1, show V.ρ w = 1 from h2]
    simp
  nil := V.nil
  rel w := by
    show (ν w : ℂ) • V.ρ w * V.N = nrm 1 w • (V.N * ((ν w : ℂ) • V.ρ w))
    rw [Matrix.smul_mul, V.rel, Matrix.mul_smul, smul_comm]
  ss w := by
    show Module.End.IsSemisimple ((ν w : ℂ) • V.ρ w).mulVecLin
    rw [show ((ν w : ℂ) • V.ρ w).mulVecLin = (ν w : ℂ) • (V.ρ w).mulVecLin by ext1 v; simp [Matrix.smul_mulVec]]
    exact isSemisimple_smul₂ _ (V.ss w)

theorem tw_by {a : ArtinMapFamily} {V : WD x n} {χ : x.Kˣ →* ℂˣ} (h : IsOpen {w | χ.comp (a x) w = 1}) :
    ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a V χ (tw V (χ.comp (a x)) h) := ⟨rfl, fun _ => rfl⟩

theorem tw_dual {V V' : WD x n} (hV : V.IsDual V') (ν ν' : x.W →* ℂˣ) (h : IsOpen {w | ν w = 1})
    (h' : IsOpen {w | ν' w = 1}) (hn : ∀ w, ν w * ν' w = 1) : (tw V ν h).IsDual (tw V' ν' h') := by
  obtain ⟨B, hN, hB⟩ := hV
  refine ⟨B, hN, fun w => ?_⟩
  show ((ν w : ℂ) • V.ρ w)ᵀ * B.val * ((ν' w : ℂ) • V'.ρ w) = B.val
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB, ← Units.val_mul, hn,
    Units.val_one, one_smul]

theorem dual_det {V V' : WD x n} (hV : V.IsDual V') (w : x.W) : (V.ρ w).det * (V'.ρ w).det = 1 := by
  obtain ⟨B, -, hB⟩ := hV
  have e := congrArg Matrix.det (hB w)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
  have hb : B.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 B.isUnit).ne_zero
  exact mul_right_cancel₀ hb (by linear_combination e)

theorem detOn_congr {A B : Mat n} {T : Submodule ℂ (Fin n → ℂ)} (h : ∀ v ∈ T, A.mulVecLin v = B.mulVecLin v) :
    detOn A T = detOn B T := by
  unfold detOn
  by_cases hA : ∀ v ∈ T, A.mulVecLin v ∈ T
  · have hB : ∀ v ∈ T, B.mulVecLin v ∈ T := fun v hv => h v hv ▸ hA v hv
    rw [dif_pos hA, dif_pos hB]
    congr 1
    ext v
    exact congrFun (h v v.2) _
  · rw [dif_neg hA, dif_neg (fun hB => hA fun v hv => (h v hv).symm ▸ hB v hv)]

theorem eps_phi (ε : EpsilonFactorFunction) (V : WD x n) {Φ Φ' : x.W} (h : deg Φ = -1) (h' : deg Φ' = -1) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s = V.eps ε Φ' ψ s := by
  have h0 : deg (Φ'⁻¹ * Φ) = 0 := by simp [deg] at h h' ⊢; omega
  have key : ∀ v ∈ V.inv, V.ρ Φ *ᵥ v = V.ρ Φ' *ᵥ v := by
    intro v hv
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv
    conv_lhs => rw [show Φ = Φ' * (Φ'⁻¹ * Φ) by group, map_mul, ← Matrix.mulVec_mulVec, hv _ h0]
  unfold LocalCorrespondence.WD.eps
  rw [detOn_congr (T := V.inv) (B := -(x.q : ℂ) ^ (-s) • V.ρ Φ') (fun v hv => by simp [Matrix.smul_mulVec, key v hv]),
    detOn_congr (T := V.inertiaInvariantsKerMonodromy) (B := -(x.q : ℂ) ^ (-s) • V.ρ Φ') (fun v hv => by simp [Matrix.smul_mulVec, key v hv.1])]

theorem eps_exp {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (D : Ms x) (V : WD x n) :
    ∃ (b : ℂ) (f : ℤ), b ≠ 0 ∧ ∀ Φ, deg Φ = -1 → ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-((f : ℂ) * s)) := by
  obtain ⟨Φ, hΦ⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).phi x
  obtain ⟨b, f, hb, h⟩ := (hP.2.1 a ε r hL x D n V Φ hΦ).1
  exact ⟨b, f, hb, fun Φ' hΦ' s => by rw [eps_phi ε V hΦ' hΦ, h]⟩

theorem condLe {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (D : Ms x) (V : WD x n) :
    ∃ c : ℕ, ∀ c', c ≤ c' → ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c' := by
  obtain ⟨b, f, -, h⟩ := eps_exp hP hL D V
  refine ⟨f.natAbs, fun c' hc Φ hΦ => ⟨b, f, ?_, h Φ hΦ⟩⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hc

def circHom : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _
    { toFun := fun t => Additive.ofMul (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) (Complex.exp_ne_zero _))
      map_zero' := by apply Additive.toMul.injective; apply Units.ext; simp
      map_add' := fun s t => by
        apply Additive.toMul.injective; apply Units.ext
        simp [mul_add, Complex.exp_add] }
    (fun t ht => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ht
      apply Additive.toMul.injective; apply Units.ext
      simp [Complex.exp_eq_one_iff]
      exact ⟨k, by ring⟩)

theorem circHom_inj {t : AddCircle (1 : ℚ)} (h : circHom t = 0) : t = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h' := congrArg (fun z : Additive ℂˣ => ((Additive.toMul z : ℂˣ) : ℂ)) h
  simp [circHom, Complex.exp_eq_one_iff] at h'
  obtain ⟨k, hk⟩ := h'
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (t : ℂ) = (k : ℂ) := mul_left_cancel₀ h2 (by linear_combination hk)
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩)
  have : t = (k : ℚ) := by exact_mod_cast this
  simp [this]

theorem exRam (x : LF) (M : ℕ) : ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧
    ∃ u : x.Kˣ, ‖(u : x.K) - 1‖ ≤ (x.q : ℝ) ^ (-(M : ℤ)) ∧ χ u ≠ 1 := by
  have hq : (0 : ℝ) < x.q := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm x.v) : 0 < x.q)
  obtain ⟨t, ht0, ht⟩ := NormedField.exists_norm_lt x.K (lt_min (zero_lt_one : (0 : ℝ) < 1) (zpow_pos hq (-(M : ℤ))))
  have ht0' : t ≠ 0 := norm_pos_iff.1 ht0
  have hu : (1 + t) ≠ 0 := by
    intro h
    have : t = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at ht
    exact absurd (ht.trans_le (min_le_left _ _)) (lt_irrefl _)
  let u : x.Kˣ := Units.mk0 _ hu
  have hr : 0 < ‖t‖ := ht0
  have hr1 : ‖t‖ < 1 := ht.trans_le (min_le_left _ _)
  have one_v : ∀ v : x.Kˣ, ‖(v : x.K) - 1‖ < ‖t‖ → ‖(v : x.K)‖ = 1 := fun v hv => by
    have h1 : ‖(v : x.K) - 1‖ < ‖(1 : x.K)‖ := by rw [norm_one]; exact hv.trans hr1
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
    rw [sub_add_cancel, max_eq_right h1.le, norm_one] at this
    exact this
  let H : Subgroup x.Kˣ :=
    { carrier := {v | ‖(v : x.K) - 1‖ < ‖t‖}
      one_mem' := by show ‖((1 : x.Kˣ) : x.K) - 1‖ < ‖t‖; rw [Units.val_one, sub_self, norm_zero]; exact hr
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, Units.val_mul] at ha hb ⊢
        rw [show (a : x.K) * b - 1 = (a : x.K) * ((b : x.K) - 1) + ((a : x.K) - 1) by ring]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ha)
        rw [norm_mul, one_v a ha, one_mul]; exact hb
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [Units.val_inv_eq_inv_val, show ((a : x.K))⁻¹ - 1 = -(((a : x.K) - 1) / (a : x.K)) by
          field_simp; ring, norm_neg, norm_div, one_v a ha, div_one]
        exact ha }
  have hH : IsOpen (H : Set x.Kˣ) := isOpen_lt (Continuous.norm (Units.continuous_val.sub continuous_const)) continuous_const
  have hm : (u : x.Kˣ ⧸ H) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    intro h
    have h' : ‖(1 + t) - 1‖ < ‖t‖ := h
    simp at h'
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (a := Additive.ofMul (u : x.Kˣ ⧸ H))
    (by simpa using hm)
  let χ : x.Kˣ →* ℂˣ := (AddMonoidHom.toMultiplicative (circHom.comp c)).comp (QuotientGroup.mk' H)
  refine ⟨χ, ?_, u, ?_, fun e => hc (circHom_inj (congrArg Additive.ofMul e))⟩
  · refine continuous_of_continuousAt_one χ ?_
    refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
    filter_upwards [hH.mem_nhds H.one_mem] with v hv
    show 1 = χ v
    have e : (QuotientGroup.mk' H) v = 1 := (QuotientGroup.eq_one_iff v).2 hv
    show 1 = (AddMonoidHom.toMultiplicative (circHom.comp c)) ((QuotientGroup.mk' H) v)
    rw [e]; exact (map_one _).symm
  · show ‖(1 + t) - 1‖ ≤ _
    simpa using (ht.trans_le (min_le_right _ _)).le

end ArtinGaloisProofs.e_e22
end
