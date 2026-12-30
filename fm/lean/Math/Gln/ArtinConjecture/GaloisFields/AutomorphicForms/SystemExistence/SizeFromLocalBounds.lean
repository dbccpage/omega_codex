import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.ScalarComponents
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k]

theorem size_struct {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {O₁ O₂ : ℕ}
    {Lf : LocFam Tw n g} (hok : IsGoodLocalFamily T Tw n gc g O₁ O₂ Lf) (hinv : ∀ x, g.c (g.c x) = x)
    (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) (hμ : IsSupportedOffS T Tw n gc μ)
    (F : Finset (places k).V) (Bv : (places k).V → ℝ) (av : (places k).V → ℕ) (yv : (places k).V → ℕ → ℝ)
    (hPB : ∀ v, LocalFactorBounds n g (Lf.loc i μ v) v (Bv v) (av v) (yv v))
    (hout : ∀ v ∉ F, Bv v ≤ 1 ∧ av v = 0) :
    0 < ∏ v ∈ F, (places k).q v ^ max (av v) 1 ∧
    (∀ s, g.InAdelicSymmetricSpace s → ‖Lf.Φf i μ s‖ ≤ ∏ v ∈ F, max (Bv v) 1) ∧
    (∀ s, g.InAdelicSymmetricSpace s → Lev (∏ v ∈ F, (places k).q v ^ max (av v) 1) fun x => Lf.Φf i μ (g.act s x)) ∧
    (∀ s, g.InAdelicSymmetricSpace s → Lf.Φf i μ s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ ∀ w i' j',
      Valued.v (((∏ v ∈ F, (places k).q v ^ max (av v) 1 : ℕ) : w.adicCompletion k) *
        (cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val i' j') ≤ 1) ∧
    (∀ s, g.InAdelicSymmetricSpace s → Lf.Φf i μ s ≠ 0 → ∀ (r : ℕ) (h : r ≤ 2 * n + 1), 1 ≤ r → 2 * r < 2 * n + 1 →
      (∀ w, ArtinGalois.KA.lowMinor (cpt w s).val r h ≠ 0) → ∀ T' : Finset (RamanujanSelberg.Pl k), (∀ w ∈ T', conjOf w ∈ T') →
      (∀ w, (((∏ v ∈ F, (places k).q v ^ max (av v) 1 : ℕ) : 𝓞 k) ∈ w.asIdeal) → w ∈ T') →
      (∀ v ∈ F, 0 ≤ yv v r) ∧ ∏ w ∈ T', ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤ ∏ v ∈ F, yv v r) := by
  set Lv : ℕ := ∏ v ∈ F, (places k).q v ^ max (av v) 1 with hLv
  have hdvd : ∀ v, (places k).q v ^ av v ∣ Lv := by
    intro v
    by_cases hv : v ∈ F
    · exact (pow_dvd_pow _ (le_max_left _ _)).trans (Finset.dvd_prod_of_mem _ hv)
    · rw [(hout v hv).2, pow_zero]; exact one_dvd _
  refine ⟨Finset.prod_pos (fun v _ => pow_pos (q_ge_one v) _), fun s hs => ?_, fun s hs => ?_, fun s hs hne => ?_,
    fun s hs hne r h hr1 hr2 hmin T' hT' hL => ?_⟩
  ·
    have hsup := loc_support hok i μ hμ s hs
    unfold LocFam.Φf
    rw [if_pos hs]
    refine norm_finprod_le _ hsup F (fun v => max (Bv v) 1) (fun v _ => le_max_right _ _) (fun v => ?_)
    have hb := (hPB v).1 s hs
    by_cases hv : v ∈ F
    · rw [if_pos hv]; exact le_trans hb (le_max_left _ _)
    · rw [if_neg hv]; exact le_trans hb (hout v hv).1
  ·
    intro u hu1 hu x
    show Lf.Φf i μ (g.act s (x * u)) = Lf.Φf i μ (g.act s x)
    rw [act_act]
    have hs' := act_mem_symmetricSpace_of_involutive₄ g hinv x hs
    unfold LocFam.Φf
    rw [if_pos (act_mem_symmetricSpace_of_involutive₄ g hinv u hs'), if_pos hs']
    refine finprod_congr fun v => (hPB v).2.1 _ u hs' (fun w hw => ⟨(hu w).1, fun i' j' => ?_⟩)
    exact le_trans ((hu w).2 i' j') (val_dvd w (hdvd v))
  ·
    have hsup := loc_support hok i μ hμ s hs
    have hne' : ∀ v, Lf.loc i μ v s ≠ 0 := by
      unfold LocFam.Φf at hne
      rw [if_pos hs] at hne
      exact finprod_ne_zero_factor _ hsup hne
    have hKO := component_mem_integralGL_cofinite s
    rw [Filter.eventually_cofinite] at hKO
    let Fk : Finset (places k).V := hKO.toFinset.image rep
    let F' := F ∪ Fk
    have hz : ∀ v, ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ (∀ w, w ∉ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v → z.val.2 w = 1) ∧
        ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, ∀ i' j', Valued.v ((((places k).q v ^ av v : ℕ) : w.adicCompletion k) *
          (cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val i' j') ≤ 1 := by
      intro v
      obtain ⟨z, h1, h2, -, h3⟩ := (hPB v).2.2.1 s hs (hne' v)
      exact ⟨z, h1, h2, h3⟩
    choose zs hz1 hz2 hz3 using hz
    obtain ⟨hZ1, hZ2, hZ3⟩ := z_prod g F' zs (fun v _ => hz1 v) (fun v _ => hz2 v)
    refine ⟨∏ v ∈ F', zs v, hZ1, fun w i' j' => ?_⟩
    have hw := mem_above_rep w
    rw [component_scalarGL_mul_apply]
    by_cases hv : rep w ∈ F'
    · rw [hZ2 (rep w) hv w hw]
      have := hz3 (rep w) w hw i' j'
      rw [component_scalarGL_mul_apply] at this
      obtain ⟨m, hm⟩ := hdvd (rep w)
      have e : ((Lv : ℕ) : w.adicCompletion k) * ((zs (rep w)).val.2 w * (cpt w s).val i' j') =
          (m : w.adicCompletion k) * ((((places k).q (rep w) ^ av (rep w) : ℕ) : w.adicCompletion k) *
            ((zs (rep w)).val.2 w * (cpt w s).val i' j')) := by
        rw [hm]; push_cast; ring
      rw [e, map_mul]
      exact (mul_le_mul' (val_nat_le_one w m) this).trans_eq (one_mul 1)
    · rw [hZ3 w (fun v' hv' hw' => hv (by rw [above_unique hw hw']; exact hv')), one_mul]
      have hK : cpt w s ∈ RamanujanSelberg.KO w _ := by
        by_contra hK
        exact hv (Finset.mem_union_right _ (Finset.mem_image_of_mem rep (hKO.mem_toFinset.mpr hK)))
      rw [map_mul]
      calc Valued.v ((Lv : w.adicCompletion k)) * Valued.v ((cpt w s).val i' j') ≤ 1 * 1 :=
            mul_le_mul' (val_nat_le_one w Lv) (valuation_entry_le_one_of_mem_integralGL w hK i' j')
        _ = 1 := one_mul 1
  ·
    have hsup := loc_support hok i μ hμ s hs
    have hne' : ∀ v, Lf.loc i μ v s ≠ 0 := by
      unfold LocFam.Φf at hne
      rw [if_pos hs] at hne
      exact finprod_ne_zero_factor _ hsup hne
    have hloc : ∀ v, ∏ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤ yv v r ∧
        (av v = 0 → ∏ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤ 1) :=
      fun v => (hPB v).2.2.2 s hs (hne' v) r h hr1 hr2 hmin
    have hy0 : ∀ v ∈ F, 0 ≤ yv v r :=
      fun v _ => le_trans (Finset.prod_nonneg (fun w _ => norm_nonneg _)) (hloc v).1
    refine ⟨hy0, ?_⟩
    have hFsub : F ⊆ T'.image rep := by
      intro v hv
      have hmem : v.1 ∈ T' := hL v.1 (by
        obtain ⟨m, hm⟩ : (places k).q v ∣ Lv :=
          (dvd_pow_self _ (by omega : max (av v) 1 ≠ 0)).trans (Finset.dvd_prod_of_mem _ hv)
        rw [hm, Nat.cast_mul]
        exact Ideal.mul_mem_right _ _ (q_mem v))
      refine Finset.mem_image.mpr ⟨v.1, hmem, ?_⟩
      exact above_unique (mem_above_rep v.1) (mem_above.mpr (Or.inl rfl)) 
    rw [prod_group T' hT']
    calc ∏ v ∈ T'.image rep, ∏ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖
        ≤ ∏ v ∈ T'.image rep, (if v ∈ F then yv v r else 1) :=
          Finset.prod_le_prod₀ (fun v _ => Finset.prod_nonneg (fun w _ => norm_nonneg _)) (fun v _ => by
            split_ifs with hv
            · exact (hloc v).1
            · exact (hloc v).2 (hout v hv).2)
      _ = ∏ v ∈ F, yv v r := by
          rw [← Finset.prod_subset hFsub (fun v _ hv => if_neg hv)]
          exact Finset.prod_congr rfl (fun v hv => if_pos hv)

theorem max_le_of {B c K D E : ℝ} (hB : B ≤ c * D) (hcK : max c 1 ≤ K) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    max B 1 ≤ K * D * E := by
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hcK
  have hDE : 1 ≤ D * E := one_le_mul_of_one_le_of_one_le hD hE
  refine max_le ?_ ?_
  · calc B ≤ c * D := hB
      _ ≤ max c 1 * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max c 1 * (D * E) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith [le_max_right c 1])
      _ ≤ K * (D * E) := mul_le_mul_of_nonneg_right hcK (by linarith)
      _ = K * D * E := by ring
  · calc (1 : ℝ) ≤ 1 * 1 := by norm_num
      _ ≤ K * (D * E) := mul_le_mul hK1 hDE (by norm_num) (by linarith)
      _ = K * D * E := by ring

theorem le_of_c {y c K D E : ℝ} (hy : y ≤ c * D * E) (hcK : max c 1 ≤ K) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    y ≤ K * D * E := by
  calc y ≤ c * D * E := hy
    _ ≤ max c 1 * D * E := by
        have := mul_le_mul_of_nonneg_right (le_max_left c 1) (mul_nonneg hD hE)
        linarith [mul_assoc c D E, mul_assoc (max c 1) D E]
    _ ≤ K * D * E := by
        have := mul_le_mul_of_nonneg_right hcK (mul_nonneg hD hE)
        linarith [mul_assoc (max c 1) D E, mul_assoc K D E]

theorem prod_ite_const {ι : Type} (F S : Finset ι) (hS : S ⊆ F) (K : ℝ) :
    ∏ v ∈ F, (if v ∈ S then K else 1) = K ^ S.card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]

end ArtinGaloisProofs.TestSystemExistence
