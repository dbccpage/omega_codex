import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

abbrev PB (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) (B : ℝ) : Type :=
  {p : SAdicSymplecticGroup F S0 n × ℝ // (∀ v i j, ‖(p.1.2 v).val i j‖ ≤ B) ∧ 0 < p.2}

theorem cont_re (w : InfinitePlace F) : Continuous fun g : SAdicSymplecticGroup F S0 n => (g.1 w).val :=
  continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)
theorem cont_S (v : S0) : Continuous fun g : SAdicSymplecticGroup F S0 n => (g.2 v).val :=
  continuous_subtype_val.comp ((continuous_apply v).comp continuous_snd)

def par (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
    (B : ℝ) : CellEstimates.Params F n (PB F S0 n B) where
  g p := archimedeanComponent₂ p.1.1
  u p := p.1.2
  g_cont := continuous_pi fun _ => (cont_re _).comp (continuous_fst.comp continuous_subtype_val)
  g_unit p _ := (SymplecticGroup.symplectic_det (p.1.1.1 _).2).ne_zero
  u_cont := continuous_snd.comp continuous_subtype_val
  u_pos p := p.2.2

theorem gnorm_ginf_eq_ht (g : SAdicSymplecticGroup F S0 n) : CellEstimates.gnorm (archimedeanComponent₂ g) = ht g := by
  rw [ht, CellEstimates.gnorm, ← (plE F).iSup_comp]
  refine iSup_congr fun w => ?_
  rw [placeEquiv_apply_eq_realEmbedding, ginf_re_eq_val, SymplecticGroup.coe_inv']
  rfl

open Classical in
def toGL (m : Matrix (Fin n) (Fin n) F) : GL (Fin n) F := if h : IsUnit m then h.unit else 1
theorem toGL_val (a : GL (Fin n) F) : toGL a.val = a := by simp [toGL]

def totalWhittakerProduct (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (gL : Mat n F) (T : ℕ) (a : GL (Fin n) F) (g : SAdicSymplecticGroup F S0 n) : ℂ :=
  (∏ w, wre w ((siegelLeviBlockMatrix a * gL).map (re w) * scalarLeviMatrix n ℝ T * (g.1 w).val)) *
  (∏ v, wS v ((siegelLeviBlockMatrix a * gL).map (toV v.1) * scalarLeviMatrix n _ T * (g.2 v).val))

open Classical in
def ser (𝓕 : Frames F S0 n) (Rep : (Fin n → F) → Set (GL (Fin n) F))
    (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (W : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ) (γ : ℝ → ℂ) (B : ℝ) :
    CellEstimates.Series F n 𝓕.Lag (PB F S0 n B) where
  reps := {m | ∃ y, ∃ a ∈ Rep y, a.val = m}
  w L T m p := if IsPrimeToPlaces S0 T then totalWhittakerProduct wre wS (𝓕.g L) T (toGL m) p.1.1 else 0
  W L t m := W L t (toGL m)
  Γ := γ

theorem eVec_vecMul (hn : 1 ≤ n) {R : Type} [Field R] (a : Matrix (Fin n) (Fin n) R) :
    lastBasisVector n R ᵥ* a = a ⟨n - 1, by omega⟩ := by
  have : lastBasisVector n R = Pi.single ⟨n - 1, by omega⟩ 1 := by
    funext i
    rw [lastBasisVector, Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]; simp only; omega
  rw [this, single_one_vecMul]; rfl
theorem last_iff (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) F) (y : Fin n → F) :
    (∀ i : Fin n, i.1 + 1 = n → a i = y) ↔ lastBasisVector n F ᵥ* a = y := by
  rw [eVec_vecMul hn]
  refine ⟨fun h => h _ (by simp only; omega), fun h i hi => ?_⟩
  rw [← h]; congr 1; apply Fin.ext; simp only; omega

theorem levi_map_mul_scalarLevi_mul_mem_symplectic {R : Type} [Field R] (f : F →+* R) {gL : Mat n F} (hg : gL ∈ Sp n F) {T : ℕ}
    (hT : 1 ≤ T) (a : GL (Fin n) F) (g : Sp n R) : (siegelLeviBlockMatrix a * gL).map f * scalarLeviMatrix n R T * g.val ∈ Sp n R := by
  refine mul_mem (mul_mem (SymplecticGroup.map_mem (mul_mem (mM_mem_symplectic a) hg) f) (mT_mem_symplectic ?_)) g.2
  rw [← map_natCast f]
  exact (map_ne_zero f).2 (Nat.cast_ne_zero.2 (by omega))

theorem ser_bounds (hR : StReal) (hS : StFinS) (hW : StW1) (hn : 1 ≤ n) {𝓕 : Frames F S0 n}
    {fr : CellEstimates.Frames S0 n 𝓕.Lag} (hc : Compat 𝓕 fr) {Rep : (Fin n → F) → Set (GL (Fin n) F)}
    (hRep : IsReps Rep) {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
    {W : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ} {γ : ℝ → ℂ} {b1 κ κ' : ℝ} (hb : 0 ≤ b1) (hκ : κ' < κ)
    (w1 : W1 𝓕 W b1) (cW : ∀ L a, Continuous fun τ => W L τ a) (w2 : ∀ w, RealTorusDecayBound (wre w) κ)
    (w3 : ∀ v, LocalWhittakerBound (wS v)) (cγ : Continuous γ) (gγ : ∃ C m : ℝ, ∀ τ, ‖γ τ‖ ≤ C * (1 + |τ|) ^ m)
    (B : ℝ) : (ser 𝓕 Rep wre wS W γ B).Bounds fr (par F S0 n B) b1 κ' := by
  obtain ⟨⟨Cv, hCv, h1⟩, C, h2⟩ := hW F S0 n 𝓕 W b1 hb w1
  choose CS hCS1 hCS using fun v => hS F S0 n 𝓕 v (wS v) B (w3 v)
  refine ⟨?_, ?_, cγ, ?_, fun L a => cW L _, ⟨Cv, hCv, ?_⟩, ⟨C, ?_⟩, ?_, ⟨∏ v, CS v, ?_⟩, ?_⟩
  · rintro _ ⟨y, a, -, rfl⟩
    exact ((isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
  · rintro _ ⟨y, a, ha, rfl⟩ _ ⟨y', a', ha', rfl⟩ ν hν h1 e
    have hy : y' = y := by
      rw [← (hRep y).1 a ha, ← (hRep y').1 a' ha', e, ← vecMul_vecMul]
      congr 1
      rw [eVec_vecMul hn]
      funext j
      rw [lastBasisVector]
      split_ifs with hj
      · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext (by simp only; omega)]; exact h1 _
      · exact hν (show j < ⟨n - 1, by omega⟩ from by rw [Fin.lt_def]; simp only; omega)
    subst hy
    obtain ⟨a₀, -, hu⟩ := (hRep y').2 a' ((hRep y').1 a' ha')
    have e1 := hu a ⟨ha, ν, ⟨h1, fun i j hij => hν hij⟩, e⟩
    have e2 := hu a' ⟨ha', 1, ⟨fun i => one_apply_eq i, fun i j hij => one_apply_ne hij.ne'⟩,
      (Matrix.one_mul _).symm⟩
    rw [e1, e2]
  · obtain ⟨C, m, h⟩ := gγ
    refine ⟨|C|, ⌈m⌉₊, fun t => (h t).trans ?_⟩
    have : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
    rw [← Real.rpow_natCast]
    exact mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le this (Nat.le_ceil m))
      (by positivity) (abs_nonneg C)
  · rintro L t _ ⟨y, a, -, rfl⟩ h
    simp only [ser, toGL_val] at h
    exact h1 L t a h
  · rintro L t _ ⟨y, a, -, rfl⟩
    simp only [ser, toGL_val]
    exact h2 L t a
  · intro L T a
    by_cases hT : IsPrimeToPlaces S0 T
    · have hT1 := CellEstimates.IsPrimeToExceptionalSet.one_le hT
      have e : (ser 𝓕 Rep wre wS W γ B).w L T a = fun p => totalWhittakerProduct wre wS (𝓕.g L) T (toGL a) p.1.1 :=
        funext fun p => if_pos hT
      rw [e]
      have hp : Continuous fun p : PB F S0 n B => p.1.1 := continuous_fst.comp continuous_subtype_val
      refine (continuous_finsetProd _ fun w _ => ?_).mul (continuous_finsetProd _ fun v _ => ?_)
      · exact (w2 w).1.comp_continuous (continuous_const.mul ((cont_re w).comp hp))
          fun p => levi_map_mul_scalarLevi_mul_mem_symplectic _ (𝓕.mem L) hT1 _ _
      · exact (w3 v).1.comp_continuous (continuous_const.mul ((cont_S v).comp hp))
          fun p => levi_map_mul_scalarLevi_mul_mem_symplectic _ (𝓕.mem L) hT1 _ _
    · have e : (ser 𝓕 Rep wre wS W γ B).w L T a = fun p => 0 := funext fun p => if_neg hT
      rw [e]
      exact continuous_const
  · rintro L T p _ ⟨y, a, -, rfl⟩ hT h v hv k hk
    have hT' : IsPrimeToPlaces S0 T := hT
    simp only [ser, toGL_val, if_pos hT', totalWhittakerProduct] at h
    have h3 := (hCS ⟨v, hv⟩ L T _ a hT' (p.2.1 _)).2
      (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) _ (Finset.mem_univ _)) k hk
    have h4 : CS ⟨v, hv⟩ ≤ ∏ v, CS v := by
      classical
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨v, hv⟩)]
      exact le_mul_of_one_le_right (zero_le_one.trans (hCS1 _))
        (Finset.one_le_prod₀ fun v _ => hCS1 v)
    exact ⟨(inv_anti₀ (zero_lt_one.trans_le (hCS1 _)) h4).trans h3.1, h3.2.trans h4⟩
  · intro A' _
    choose CR hCR0 hCR using fun w => hR F S0 n (wre w) κ κ' A' hn (w2 w) hκ
    refine ⟨(∏ w, CR w) * ∏ v, CS v, ?_⟩
    rintro L T p _ ⟨y, a, -, rfl⟩ hT
    have hT' : IsPrimeToPlaces S0 T := hT
    simp only [ser, toGL_val, if_pos hT', totalWhittakerProduct, norm_mul, norm_prod]
    rw [mul_right_comm, hc.1, hc.2.1, ← (plE F).prod_comp, ← Finset.prod_mul_distrib]
    have h3 := fun w => hCR w _ (𝓕.mem L) T p.1.1 a w (CellEstimates.IsPrimeToExceptionalSet.one_le hT)
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => h3 w)
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (hCS v L T _ a hT' (p.2.1 _)).1)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun w _ => (norm_nonneg _).trans (h3 w))

theorem ser_coef (hF : CellEstimates.StFubini) (hn : 1 ≤ n) {𝓕 : Frames F S0 n}
    {fr : CellEstimates.Frames S0 n 𝓕.Lag} {Rep : (Fin n → F) → Set (GL (Fin n) F)}
    (hRep : IsReps Rep) {wre : InfinitePlace F → Mat n ℝ → ℂ} {wS : (v : S0) → Mat n (Fv F v) → ℂ}
    {W : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ} {γ : ℝ → ℂ} {b1 κ' ς B : ℝ} (hb : 0 ≤ b1) (hς : 0 ≤ ς)
    {sg : ℤ} (hs : sg = 1 ∨ sg = -1) (hκ : ς + CellEstimates.db n (Module.finrank ℚ F) b1 ≤ κ')
    (hB : (ser 𝓕 Rep wre wS W γ B).Bounds fr (par F S0 n B) b1 κ') (L : 𝓕.Lag) {T : ℕ}
    (hT : IsPrimeToPlaces S0 T) (y : Fin n → F) (p : PB F S0 n B) :
    (ser 𝓕 Rep wre wS W γ B).coef S0 (par F S0 n B) sg ς L T y p =
      coeff 𝓕 Rep wre wS W γ sg ς L T y p.1.1 p.1.2 := by
  rw [hF F S0 n _ _ fr _ _ b1 κ' ς sg hn hb hς (by exact_mod_cast hs) hκ hB L T y p hT, coeff]
  congr 2
  funext t
  let f : Rep y → {a // a ∈ (ser 𝓕 Rep wre wS W γ B).reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y} :=
    fun a => ⟨a.1.val, ⟨y, a.1, a.2, rfl⟩, (last_iff hn _ _).2 ((hRep y).1 _ a.2)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a a' h => Subtype.ext (Units.ext (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, ⟨y', a, ha, rfl⟩, h⟩
    have : y' = y := by rw [← (hRep y').1 a ha, (last_iff hn _ _).1 h]
    subst this
    exact ⟨⟨a, ha⟩, rfl⟩
  rw [← tsum_mul_left, ← (Equiv.ofBijective f hf).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [Equiv.ofBijective_apply]
  simp only [f, ser, toGL_val, if_pos hT, totalWhittakerProduct, term, CellEstimates.dJ, par, finiteAbsAway_eq_finiteAbsOutside,
    absR_nat hT, Complex.ofReal_intCast, ← pow_mul, mul_comm (Module.finrank ℚ F) n,
    div_eq_mul_inv p.1.2]
  ring
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

def toL (x : Rn F S0 n) : CellEstimates.Rn S0 n := (fun i σ => x.1 ((plE F).symm σ) i, fun i v => x.2 v i)
def ofL (x : CellEstimates.Rn S0 n) : Rn F S0 n := (fun w i => x.1 i (re w), fun v i => x.2 i v)
theorem continuous_toSAdicVectors : Continuous (toL : Rn F S0 n → CellEstimates.Rn S0 n) := by unfold toL; fun_prop
theorem continuous_ofSAdicVectors : Continuous (ofL : CellEstimates.Rn S0 n → Rn F S0 n) := by unfold ofL; fun_prop
theorem ofSAdicVectors_toSAdicVectors (x : Rn F S0 n) : ofL (toL x) = x := by simp [ofL, toL, symm_re]
theorem toSAdicVectors_emb (r : Fin n → F) : toL (emb S0 r) = CellEstimates.emb S0 r := by
  simp [toL, emb, CellEstimates.emb, re_symm, toCompletion_eq_finitePlace_embedding]
theorem norm_toSAdicVectors_fst_le (x : Rn F S0 n) : ‖(toL x).1‖ ≤ ‖x.1‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun σ =>
      (norm_le_pi_norm (x.1 ((plE F).symm σ)) i).trans (norm_le_pi_norm x.1 _)
theorem norm_toSAdicVectors_fst (x : Rn F S0 n) : ‖(toL x).1‖ = ‖x.1‖ :=
  (norm_toSAdicVectors_fst_le x).antisymm <| (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      have := (norm_le_pi_norm ((toL x).1 i) (re w)).trans (norm_le_pi_norm (toL x).1 i)
      simpa [toL, symm_re] using this
theorem dense_emb (h : DenseRange (CellEstimates.emb S0 (n := n))) :
    DenseRange (emb S0 : (Fin n → F) → Rn F S0 n) := by
  have := (Function.RightInverse.surjective (ofSAdicVectors_toSAdicVectors (S0 := S0) (n := n))).denseRange.comp h continuous_ofSAdicVectors
  convert this using 1
  funext r
  rw [Function.comp, ← toSAdicVectors_emb, ofSAdicVectors_toSAdicVectors]

def szS (g : GS F S0 n) : ℝ := ∑ v, ∑ i, ∑ j, ‖(g v).val i j‖
theorem continuous_sAdicSize : Continuous (szS : GS F S0 n → ℝ) := by
  unfold szS
  refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => Continuous.norm ?_
  have h : Continuous fun g : GS F S0 n => (g v).val := continuous_subtype_val.comp (continuous_apply v)
  exact h.matrix_elem i j
theorem norm_entry_le_sAdicSize (g : GS F S0 n) (v i j) : ‖(g v).val i j‖ ≤ szS g :=
  (Finset.single_le_sum (f := fun j => ‖(g v).val i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans <|
  (Finset.single_le_sum (f := fun i => ∑ j, ‖(g v).val i j‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans <|
  Finset.single_le_sum (f := fun v => ∑ i, ∑ j, ‖(g v).val i j‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.mem_univ v)

theorem glue (c : (Fin n → F) → SAdicSymplecticGroup F S0 n → ℝ → ℂ) (M : ℝ)
    (h : ∀ B : ℝ, CellEstimates.Prop46 S0 n (par F S0 n B).parameterSizeBound (fun r p => c r p.1.1 p.1.2) M) :
    DenseRange (emb S0 : (Fin n → F) → Rn F S0 n) ∧ PoincareCoefficientExtension c M := by
  classical
  have hd := (h 0).1
  choose Cx hc he hb using fun B => (h B).2
  have uniq : ∀ B B' x (p : PB F S0 n B) (p' : PB F S0 n B'), p.1 = p'.1 →
      Cx B x p = Cx B' x p' := fun B B' x p p' e => by
    have := hd.equalizer (g := fun x => Cx B x p) (h := fun x => Cx B' x p')
      ((hc B).comp (Continuous.prodMk_left p)) ((hc B').comp (Continuous.prodMk_left p'))
      (funext fun r => by simp only [Function.comp, he, e])
    exact congrFun this x
  refine ⟨dense_emb hd, fun x g u => if hu : 0 < u then
    Cx (szS g.2) (toL x) ⟨(g, u), norm_entry_le_sAdicSize g.2, hu⟩ else 0, ?_, ?_, ?_⟩
  · intro p₀ hp₀
    have hs : {p : Rn F S0 n × SAdicSymplecticGroup F S0 n × ℝ | szS p.2.1.2 < szS p₀.2.1.2 + 1} ∈ nhds p₀ :=
      (continuous_sAdicSize.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).continuousAt.eventually
        (gt_mem_nhds (by simp))
    rw [← continuousWithinAt_inter hs]
    have hp₁ : szS p₀.2.1.2 < szS p₀.2.1.2 + 1 := by simp
    generalize szS p₀.2.1.2 + 1 = B at hp₁
    refine ContinuousOn.continuousWithinAt ?_ ⟨hp₀, hp₁⟩
    rw [continuousOn_iff_continuous_domRestrict]
    let f : ({p : Rn F S0 n × SAdicSymplecticGroup F S0 n × ℝ | 0 < p.2.2} ∩ {p | szS p.2.1.2 < B} : Set _) →
        CellEstimates.Rn S0 n × PB F S0 n B := fun p =>
      (toL p.1.1, ⟨p.1.2, fun v i j => (norm_entry_le_sAdicSize _ v i j).trans p.2.2.le, p.2.1⟩)
    have hf : Continuous f := (continuous_toSAdicVectors.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    convert (hc B).comp hf using 1
    funext p
    exact (dif_pos p.2.1).trans (uniq _ _ _ _ _ rfl)
  · intro r g u hu
    simp only [dif_pos hu, toSAdicVectors_emb, he]
  · intro 𝒦 h𝒦
    obtain ⟨B, hB⟩ := (h𝒦.image continuous_sAdicSize).bddAbove
    obtain ⟨C, hC⟩ := hb B
    refine ⟨C, fun x g u hg hu => ?_⟩
    have := hC (toL x) ⟨(g, u), fun v i j => (norm_entry_le_sAdicSize _ v i j).trans (hB ⟨_, hg, rfl⟩), hu⟩
    simp only [dif_pos hu]
    rw [uniq B (szS g.2) _ _ ⟨(g, u), norm_entry_le_sAdicSize g.2, hu⟩ rfl] at this
    simpa only [CellEstimates.Params.parameterSizeBound, par, gnorm_ginf_eq_ht, norm_toSAdicVectors_fst, add_assoc] using this
end AdelicSymplecticBasics
end
end
