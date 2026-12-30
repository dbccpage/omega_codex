import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory Filter IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k]

theorem val_nat_le_one (w : RamanujanSelberg.Pl k) (m : ℕ) : Valued.v ((m : w.adicCompletion k)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (by simp))

theorem val_dvd (w : RamanujanSelberg.Pl k) {a b : ℕ} (h : a ∣ b) :
    Valued.v ((b : w.adicCompletion k)) ≤ Valued.v ((a : w.adicCompletion k)) := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.cast_mul, map_mul]
  calc Valued.v ((a : w.adicCompletion k)) * Valued.v ((m : w.adicCompletion k))
      ≤ Valued.v ((a : w.adicCompletion k)) * 1 := by gcongr; exact val_nat_le_one w m
    _ = _ := mul_one _

theorem valuation_entry_le_one_of_mem_integralGL (w : RamanujanSelberg.Pl k) {r : ℕ} {X : GL (Fin r) (w.adicCompletion k)} (hX : X ∈ RamanujanSelberg.KO w r) (i j : Fin r) :
    Valued.v (X.val i j) ≤ 1 := by
  obtain ⟨Y, rfl⟩ := hX
  exact (HeightOneSpectrum.mem_adicCompletionIntegers ..).mp (Y.val i j).2

theorem valued_sub_one_le_one_of_mem_KO (w : RamanujanSelberg.Pl k) {r : ℕ} {X : GL (Fin r) (w.adicCompletion k)} (hX : X ∈ RamanujanSelberg.KO w r) (i j : Fin r) :
    Valued.v ((X.val - 1) i j) ≤ 1 := by
  rw [Matrix.sub_apply]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (valuation_entry_le_one_of_mem_integralGL w hX i j) ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp

variable [IsCMField k]

theorem bar_bar (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x) {N : ℕ} (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  ext i j
  simp [GlobalChoices.bar, hinv]

theorem bar_mul (g : GlobalChoices k) {N : ℕ} (x y : RamanujanSelberg.G k N) : g.bar (x * y) = g.bar x * g.bar y := map_mul _ _ _

theorem bar_inv (g : GlobalChoices k) {N : ℕ} (x : RamanujanSelberg.G k N) : g.bar x⁻¹ = (g.bar x)⁻¹ := map_inv _ _

theorem act_mem_symmetricSpace_of_involutive₄ (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x) {N : ℕ} {s : RamanujanSelberg.G k N} (x : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) :
    g.InAdelicSymmetricSpace (g.act s x) := by
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act at *
  rw [bar_mul, bar_mul, bar_inv, bar_bar g hinv]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group

theorem q_ge_one (v : (places k).V) : 1 ≤ (places k).q v := by
  show 1 ≤ Ideal.absNorm v.1.asIdeal
  exact Nat.one_le_iff_ne_zero.mpr (fun h => v.1.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))

omit [IsCMField k] in
theorem one_le_residueCard₂ (w : RamanujanSelberg.Pl k) : (1 : ℝ) ≤ RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))

theorem T_ge_one (Tw : Tower2 k) (e : ℕ) : (1 : ℝ) ≤ Tw.T e := by
  unfold Tower.T
  exact Finset.one_le_prod₀ (fun w _ => one_le_pow₀ (one_le_residueCard₂ w))

theorem prod_deep_le (Tw : Tower2 k) (e : ℕ) (F : Finset (places k).V) :
    ∏ v ∈ F.filter (fun v => v.1 ∈ Tw.Sd), (((places k).q v : ℕ) : ℝ) ^ e ≤ Tw.T e := by
  unfold Tower.T
  have hinj : Set.InjOn (fun v : (places k).V => (v.1 : RamanujanSelberg.Pl k)) ↑(F.filter (fun v => v.1 ∈ Tw.Sd)) :=
    fun a _ b _ h => Subtype.ext h
  have e1 : ∏ v ∈ F.filter (fun v => v.1 ∈ Tw.Sd), (((places k).q v : ℕ) : ℝ) ^ e =
      ∏ w ∈ (F.filter (fun v => v.1 ∈ Tw.Sd)).image (fun v : (places k).V => (v.1 : RamanujanSelberg.Pl k)), RamanujanSelberg.q w ^ e := by
    rw [Finset.prod_image hinj]; rfl
  rw [e1]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ (fun w _ => by unfold RamanujanSelberg.q; positivity)
    (fun w _ _ => one_le_pow₀ (one_le_residueCard₂ w))
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact (Finset.mem_filter.mp hv).2

theorem pow_le_split (q : ℝ) (hq : 1 ≤ q) (b e r C : ℕ) (P : Prop) [Decidable P]
    (hb : b ≤ (if P then r * e else 0) + C) : q ^ b ≤ (if P then (q ^ e) ^ r else 1) * q ^ C := by
  calc q ^ b ≤ q ^ ((if P then r * e else 0) + C) := pow_le_pow_right₀ hq hb
    _ = _ := by split_ifs <;> simp [pow_add, ← pow_mul, mul_comm]

set_option maxHeartbeats 800000 in
theorem gLevrP : ProductLevelOnCorner := by
  intro hC k _ _ k' L K _ _ hS T gc hB g n O₁ O₂ Tw Lf hn hN hok R
  obtain ⟨hinv, -⟩ := hC k hB g.c g.hc
  obtain ⟨C₁, hC₁⟩ := hok.1.corner R
  obtain ⟨C₂, Rs, t, -, -, -, -, -, -, hm⟩ := hok.2.main
  let F : Finset (places k).V := (W0 T Tw n gc).S ∪ Rs
  let P : (places k).V → Prop := fun v => IsSplitPlaceOfS T Tw n gc v ∧ v.1 ∈ Tw.Sd
  let b : ℕ → ℕ → (places k).V → ℕ := fun e r v =>
    if IsSplitPlaceOfS T Tw n gc v then (if v.1 ∈ Tw.Sd then r * e + C₁ else C₁) else if v ∈ Rs then ⌈C₂⌉₊ else 0
  have hbP : ∀ e r v, b e r v ≤ (if P v then r * e else 0) + (C₁ + ⌈C₂⌉₊) := by
    intro e r v
    by_cases h1 : IsSplitPlaceOfS T Tw n gc v
    · by_cases h2 : v.1 ∈ Tw.Sd
      · have hP : P v := ⟨h1, h2⟩
        simp only [b, if_pos h1, if_pos h2, if_pos hP]; omega
      · have hP : ¬ P v := fun h => h2 h.2
        simp only [b, if_pos h1, if_neg h2, if_neg hP]; omega
    · have hP : ¬ P v := fun h => h1 h.1
      simp only [b, if_neg h1, if_neg hP]; split_ifs <;> omega
  let K0 : ℝ := ∏ v ∈ F, (((places k).q v : ℕ) : ℝ) ^ (C₁ + ⌈C₂⌉₊)
  refine ⟨K0, fun i r hr hrn => ?_⟩
  let Lv : ℕ := ∏ v ∈ F, (places k).q v ^ b i.1 r v
  have hq1 : ∀ v, 1 ≤ (places k).q v := q_ge_one
  have hdvd : ∀ v, (places k).q v ^ b i.1 r v ∣ Lv := by
    intro v
    by_cases hv : v ∈ F
    · exact Finset.dvd_prod_of_mem _ hv
    · have h2 : v ∉ Rs := fun h => hv (Finset.mem_union_right _ h)
      have h3 : ¬ IsSplitPlaceOfS T Tw n gc v := fun h => hv (Finset.mem_union_left _ h.1)
      have hb : b i.1 r v = 0 := by simp only [b, if_neg h3, if_neg h2]
      rw [hb, pow_zero]; exact one_dvd _
  refine ⟨Lv, Finset.prod_pos (fun v _ => pow_pos (hq1 v) _), ?_, ?_⟩
  · have hfac : ∀ v ∈ F, (((places k).q v : ℕ) : ℝ) ^ b i.1 r v ≤
        (if P v then ((((places k).q v : ℕ) : ℝ) ^ i.1) ^ r else 1) * (((places k).q v : ℕ) : ℝ) ^ (C₁ + ⌈C₂⌉₊) :=
      fun v _ => pow_le_split _ (by exact_mod_cast hq1 v) _ _ _ _ _ (hbP i.1 r v)
    have hpos : ∀ v ∈ F, (0 : ℝ) ≤ (((places k).q v : ℕ) : ℝ) ^ b i.1 r v := fun v _ => by positivity
    calc ((Lv : ℕ) : ℝ) = ∏ v ∈ F, (((places k).q v : ℕ) : ℝ) ^ b i.1 r v := by simp only [Lv]; push_cast; rfl
      _ ≤ ∏ v ∈ F, ((if P v then ((((places k).q v : ℕ) : ℝ) ^ i.1) ^ r else 1) *
            (((places k).q v : ℕ) : ℝ) ^ (C₁ + ⌈C₂⌉₊)) := Finset.prod_le_prod₀ hpos hfac
      _ = (∏ v ∈ F.filter P, (((places k).q v : ℕ) : ℝ) ^ i.1) ^ r * K0 := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_pow]
      _ ≤ (Tw.T i.1) ^ r * K0 := by
          have hK0 : 0 ≤ K0 := Finset.prod_nonneg (fun v _ => by positivity)
          have hA : ∏ v ∈ F.filter P, (((places k).q v : ℕ) : ℝ) ^ i.1 ≤ Tw.T i.1 := by
            have hsub : F.filter P ⊆ F.filter (fun v => v.1 ∈ Tw.Sd) := by
              intro v hv
              rw [Finset.mem_filter] at hv ⊢
              exact ⟨hv.1, hv.2.2⟩
            refine le_trans (Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun v _ => by positivity)
              (fun v _ _ => one_le_pow₀ (by exact_mod_cast hq1 v))) (prod_deep_le Tw i.1 F)
          gcongr
      _ ≤ (Tw.T i.1) ^ (Module.finrank ℚ k * r) * K0 := by
          have hK0 : 0 ≤ K0 := Finset.prod_nonneg (fun v _ => by positivity)
          gcongr
          · exact T_ge_one Tw i.1
          · exact Nat.le_mul_of_pos_left r Module.finrank_pos
      _ = K0 * Tw.T i.1 ^ (Module.finrank ℚ k * r) := mul_comm _ _
  · intro s u hs hu1 hu
    have h0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
    have hcong : ∀ v : (places k).V, ∀ w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v, cpt w u ∈ RamanujanSelberg.KO w r ∧ ∀ a c, Valued.v (((cpt w u).val - 1) a c) ≤
        Valued.v ((((places k).q v ^ b i.1 r v : ℕ)) : w.adicCompletion k) :=
      fun v w _ => ⟨(hu w).1, fun a c => le_trans ((hu w).2 a c) (val_dvd w (hdvd v))⟩
    unfold LocFam.Φf
    rw [if_pos (act_mem_symmetricSpace_of_involutive₄ g hinv _ hs), if_pos hs]
    refine finprod_congr (fun v => ?_)
    by_cases hv : IsSplitPlaceOfS T Tw n gc v
    · have h := hcong v
      have hb : b i.1 r v = (if v.1 ∈ Tw.Sd then r * i.1 + C₁ else C₁) := if_pos hv
      rw [hb] at h
      exact hC₁ i v hv r hr hrn s u hs h
    · have h := hcong v
      have hb : b i.1 r v = (if v ∈ Rs then ⌈C₂⌉₊ else 0) := if_neg hv
      rw [hb] at h
      exact (hm i 0 h0 v hv).2.2.2.1 r hrn s u hs h

end ArtinGaloisProofs.TestSystemExistence
