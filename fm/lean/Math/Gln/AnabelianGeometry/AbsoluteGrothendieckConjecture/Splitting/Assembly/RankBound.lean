import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.RadicalRationality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.LevelCardinality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.LevelCount

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_sum_lb {X : Type} (Ξ : Set X) (hΞ : Ξ.Finite) (f : X → ℕ) (m : ℕ) (Bad : Set X) (hB : Bad.Finite)
    (h : ∀ x ∈ Ξ, x ∉ Bad → f x = m) : m * Ξ.ncard ≤ ∑ᶠ x ∈ Ξ, f x + m * Bad.ncard := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hΞ, Set.ncard_eq_toFinset_card _ hΞ, Set.ncard_eq_toFinset_card _ hB]
  have h1 : ∑ x ∈ hΞ.toFinset, m ≤ ∑ x ∈ hΞ.toFinset, (f x + if x ∈ hB.toFinset then m else 0) :=
    Finset.sum_le_sum fun x hx => by
      split_ifs with hb
      · omega
      · rw [h x (by simpa using hx) (by simpa using hb)]; omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at h1
  have h2 : (hΞ.toFinset.filter fun x => x ∈ hB.toFinset).card ≤ hB.toFinset.card :=
    Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
  nlinarith

theorem as_lim (m c : ℕ) (τ : ℝ) (h : ∀ k : ℕ, (m : ℝ) ≤ τ + m * c / (p : ℝ) ^ k) : (m : ℝ) ≤ τ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have t : Filter.Tendsto (fun k : ℕ => τ + m * c / (p : ℝ) ^ k) Filter.atTop (nhds (τ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))
  simpa using ge_of_tendsto' t h

theorem kg_le_of_finsum_kz_le (A : ChainFormData p) (hc : ∃ c : ℕ, ∀ k : ℕ, Set.ncard {ζ | ζ ∈ Lev p A.h k ∧ (A.kz ζ ≠ A.kg ∨
      Module.finrank ℂ_[p] (A.SpanOfValuesAt ζ) ≠ Module.finrank (padicIntMvPowerSeries p A.h) A.J)} * p ^ k ≤ c * p ^ (k * A.h)) (τ : ℝ)
    (hτ : ∀ k : ℕ, ((∑ᶠ ζ ∈ Lev p A.h k, A.kz ζ : ℕ) : ℝ) ≤ τ * ((p ^ (k * A.h) : ℕ) : ℝ)) : (A.kg : ℝ) ≤ τ := by
  obtain ⟨c, hc⟩ := hc
  refine as_lim (p := p) _ c τ fun k => ?_
  have hf := as_lev_fin (p := p) A.h k
  have h3 := as_sum_lb (Lev p A.h k) hf A.kz A.kg {ζ | ζ ∈ Lev p A.h k ∧ (A.kz ζ ≠ A.kg ∨
      Module.finrank ℂ_[p] (A.SpanOfValuesAt ζ) ≠ Module.finrank (padicIntMvPowerSeries p A.h) A.J)} (hf.subset fun ζ hz => hz.1)
    fun ζ hz hb => by
      by_contra hne
      exact hb ⟨hz, Or.inl hne⟩
  have h4 := hc k
  have h1 := hτ k
  rw [as_lev_card] at h3
  generalize (∑ᶠ ζ ∈ Lev p A.h k, A.kz ζ) = S at h1 h3
  generalize Set.ncard _ = n at h3 h4
  have hq : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hQ : (0 : ℝ) < (p : ℝ) ^ (k * A.h) := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h3' : (A.kg : ℝ) * (p : ℝ) ^ (k * A.h) ≤ S + A.kg * n := by exact_mod_cast h3
  have h4' : (n : ℝ) ≤ c / (p : ℝ) ^ k * (p : ℝ) ^ (k * A.h) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]; exact_mod_cast h4
  push_cast at h1
  refine le_of_mul_le_mul_right ?_ hQ
  have h5 := mul_le_mul_of_nonneg_left h4' (Nat.cast_nonneg A.kg : (0 : ℝ) ≤ A.kg)
  rw [mul_div_assoc]
  nlinarith

theorem as_ineq (h C k m τ : ℝ) (hC : 2 ≤ C) (h1 : h + C * k ≤ C * (1 + m)) (h2 : m ≤ τ) :
    h + C * k ≤ C * (1 + τ) := by nlinarith

theorem add_mul_le_mul_one_add (h C k τ : ℝ) (hC : 2 ≤ C) (h1 : h ≤ 1) (h2 : k ≤ τ) : h + C * k ≤ C * (1 + τ) := by nlinarith

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def divisibleClassSubgroup {W : Subgroup F} {h : ℕ} {ab : F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p W fun y => ab y i) (k : ℕ) :
    Subgroup F where
  carrier := {v | v ∈ W ∧ ∀ j, (p : ℤ_[p]) ^ k ∣ ab v j}
  mul_mem' := fun {x y} hx hy => ⟨W.mul_mem hx.1 hy.1, fun j => by
    have := (hab j).2 x hx.1 y hy.1
    simp only at this
    rw [this]; exact dvd_add (hx.2 j) (hy.2 j)⟩
  one_mem' := ⟨W.one_mem, fun j => by
    have := SplittingTower₂.tw_hom_one (hab j)
    rw [this]; exact dvd_zero _⟩
  inv_mem' := fun {x} hx => ⟨W.inv_mem hx.1, fun j => by
    have := SplittingTower₂.tw_hom_inv (hab j) hx.1
    rw [this]; exact (hx.2 j).neg_right⟩

theorem isOpen_divisibleClassSubgroup {W : Subgroup F} (hW : IsOpen (W : Set F)) {h : ℕ} {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, IsHom p W fun y => ab y i) (k : ℕ) : IsOpen (divisibleClassSubgroup hab k : Set F) := by
  have ho : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
    have : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = Metric.closedBall 0 ((p : ℝ) ^ (-k : ℤ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
        Ideal.mem_span_singleton]
    rw [this]
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne'
  have : (divisibleClassSubgroup hab k : Set F) = (W : Set F) ∩ ⋂ j, ((W : Set F) ∩ (fun y => ab y j) ⁻¹' {x | (p : ℤ_[p]) ^ k ∣ x}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact ⟨fun h => ⟨h.1, fun j => ⟨h.1, h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩
  rw [this]
  exact hW.inter (isOpen_iInter_of_finite fun j => (hab j).1.isOpen_inter_preimage hW ho)

theorem as_ev_th_lev {h k : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ζ ∈ Lev p h k) {a : Fin h → ℤ_[p]}
    (ha : ∀ j, (p : ℤ_[p]) ^ k ∣ a j) : ev p ζ (th p a) = 1 := by
  rw [ChainComplexLemmas.ap_th_grp, ((DeterminantFactorization.w64_EV p h).2.2 k ζ hζ).2.1]
  refine Finset.prod_eq_one fun j _ => ?_
  have : PadicInt.toZModPow k (a j) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact ha j
  rw [this, ZMod.val_zero, pow_zero]

set_option maxHeartbeats 800000 in
theorem groupRankBound_of_floorSatisfiesDuality (hSym : UniformWeightSurfaceGroups.SymAuxiliaryStatement p) (hTow : UniformWeightSurfaceGroups.TowerProperty p) (hQuo : Quo_Cut p) (hOk : FloorSatisfiesDuality p)
    (hReal : Real_Cut p) (hPtW : TorsionPointWeightsExist p) (hPt : Pt_Cut p) (hShp : Shp_Cut p) (hGen : Gen_Cut p) (hR : R_Cut p) :
    GroupRankBound p := by
  intro H0 F _ _ _ _ _ _ ρ g a b s hH hN V hV
  obtain ⟨hfin, hsym, -, h0, -⟩ := hSym H0 F ρ g a b s hH
  refine ⟨Set.ncard {k | s k ≠ 0} + 2, fun U hU hNU hUV τ hτ => ?_⟩
  have hκ : (kap p U (TowerIntersection p ρ V) : ℝ) ≤ τ := by simpa using hτ U hU hNU le_rfl
  have hC : (2 : ℝ) ≤ ((Set.ncard {k | s k ≠ 0} + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left _ _
  obtain ⟨hT, -, ⟨H1, hH1, hH10, hk1⟩, -⟩ := hTow H0 F ρ g a b s hH V hV
  obtain ⟨H2, hH2, hH20, hk2⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH.1.2.1 hH.1.2.2.2.2.1 _ hU
  obtain ⟨h, act, Nm, ab, ψ, hLat, hP, hG, hCh, hh, hY, hWt⟩ := hQuo H0 F ρ g a b s hH U (Rad p U (TowerIntersection p ρ V))
    (H1 ⊓ H2) hU (hH1.inter hH2) (inf_le_left.trans hH10) (fun σ hσ => hk2 σ hσ.2) (as_Rad_rat hH.1 hU)
    fun σ hσ l _ φ φ' e e' hφ => as_Rad_stab hH.1 hU σ (hk2 σ hσ.2) (hk1 σ hσ.1) l φ φ' e e' hφ
  rw [← hh]
  by_cases h2 : 2 ≤ h
  swap
  · have : (h : ℝ) ≤ 1 := by exact_mod_cast (by omega : h ≤ 1)
    exact add_mul_le_mul_one_add _ _ _ _ hC this hκ
  have hfR : ∀ c, (⟨_, OpenSubgroupModule.OpenSubgroupAbelianisation.ab_form_hom hCh.1 c⟩ : ContinuousPadicComplexHoms p U) ∈ Rad p U (TowerIntersection p ρ V) := fun c => (hY _).2 ⟨c, fun _ => rfl⟩
  have hkf : ∀ c, ∀ y ∈ TowerIntersection p ρ V, form c (ab y) = 0 := fun c y hy =>
    (mem_formsVanishingOn _).1 ((as_mem_Rad _).1 (hfR c)).1 ⟨y, hNU hy⟩ hy
  have hkN : ∀ y ∈ TowerIntersection p ρ V, ab y = 0 := fun y hy => funext fun j => SplittingTower₂.padicInt_eq_zero_of_coe_complex_eq_zero (by
    simpa [form, Pi.single_apply] using hkf (Pi.single j 1) y hy)
  have hNn : ∀ v ∈ U, ∀ y ∈ TowerIntersection p ρ V, v * y * v⁻¹ ∈ TowerIntersection p ρ V := fun v hv y hy =>
    Subgroup.mem_iInf.2 fun j => (hT j).2.2.1 v (fun y => ⟨fun h => by
      have := V.mul_mem (V.mul_mem (V.inv_mem (hUV hv)) h) (hUV hv)
      simpa [mul_assoc] using this, fun h => V.mul_mem (V.mul_mem (hUV hv) h) (V.inv_mem (hUV hv))⟩) y
      (Subgroup.mem_iInf.1 hy j)
  obtain ⟨g', s', hs', hRe⟩ := hReal H0 F ρ g a b s hH U hU
  obtain ⟨Um, T, hA, hch⟩ := hRe (TowerIntersection p ρ V) h act Nm ab ψ h2 hLat hP hCh (fun y _ hy => hkN y hy)
    fun σ hσ => hk1 σ (hG hσ).1
  obtain ⟨hpt, heig⟩ := hPtW H0 F ρ g a b s hH hN V U hV hU hNU hUV g' s' h act ab ψ Um h2 hs' hP hCh hkN hch
  have hidx : U.index ≠ 0 := by
    have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen _ hU
    exact Subgroup.index_ne_zero_of_finite
  have hO := (hOk F _ (TowerIntersection p ρ V) g' h s' ab ψ hH.1.2.2.1 hU hs' hCh fun y _ hy => hkN y hy).1
  have hGal : (al p s' ab ψ (TowerIntersection p ρ V)).Gal act Um Nm T fun k => U.index * s k :=
    ⟨hO, hA, hfin.subset fun k hk h => hk (by simp [h]), fun k => congrArg _ (hsym k),
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero hidx (by omega)), hpt⟩
  obtain ⟨hS1, hS2⟩ := hShp F U (TowerIntersection p ρ V) g' h s' ab ψ hH.1.1 h2 hH.1.2.2.1 hU hs' hCh hNU hNn hkN
  have hinj : ∀ c : Fin h → ℂ_[p], (∀ v : U, form c (ab v) = 0) → c = 0 := fun c hc => funext fun j => by
    obtain ⟨v, hv, e⟩ := hCh.2.1 (Pi.single j 1)
    have h1 := hc ⟨v, hv⟩
    rw [e] at h1
    exact (as_form_single c j).symm.trans h1
  have hPl : (al p s' ab ψ (TowerIntersection p ρ V)).Plus act := by
    refine ⟨fun w c hw hc => ?_, fun x => Iff.trans ⟨?_, ?_⟩ (hS2 x).symm⟩
    · have hw' := (hWt w c).1 hw
      rcases lt_trichotomy w 0 with hl | rfl | hl
      · exact absurd (hinj c (congrFun (hN V U hV hU hNU hUV w _ hl hw' fun u hu => hkf c u hu))) hc
      · have hz := as_no_zero hPt hGal ((heig 0 _).2 ⟨_, hw', rfl⟩) ((hS2 _).2 ⟨_, hfR c, rfl⟩).2
        refine absurd (funext fun j => ?_) hc
        obtain ⟨t, ht⟩ := hO.1 (Pi.single j 1)
        have e1 : form c (∑ r, t r • (al p s' ab ψ (TowerIntersection p ρ V)).δ r) = 0 := by
          refine Finset.sum_induction _ (fun y => form c y = 0) (fun y z hy hz => ?_) (as_form_zero (h := h) c)
            fun r _ => ?_
          · exact (SplittingTower₂.tw_form_add c y z).trans (by rw [hy, hz, add_zero])
          · exact (SplittingTower₂.tw_form_smul c _ _).trans (mul_eq_zero_of_right _ (congrFun hz r))
        rw [← ht] at e1
        exact (as_form_single (h := h) c j).symm.trans e1
      · omega
    · rintro ⟨c, rfl⟩
      exact ⟨_, hfR c, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      obtain ⟨c, hc⟩ := (hY φ).1 hφ
      exact ⟨c, funext fun r => hc _⟩
  have hRR := hR _ act Um Nm T _ hGal hPl
  have hsup : {k | (fun k => U.index * s k) k ≠ 0} = {k | s k ≠ 0} := by ext k; simp [hidx]
  rw [hsup] at hRR
  have hk1' : kap p U (TowerIntersection p ρ V) = (al p s' ab ψ (TowerIntersection p ρ V)).kz 1 := by
    have := (hS1 U 0 {1} le_rfl (fun v hv _ => hv) (by
      ext ζ
      refine ⟨fun e => ?_, fun e => funext fun i => by simpa using e.1 i⟩
      have hl : ζ ∈ Lev p h 0 := fun i => by rw [e]; simp
      exact ⟨hl, fun v _ => as_ev_th_lev hl fun j => by simp⟩)).2.2.1
    exact this.trans (finsum_mem_singleton (a := (1 : Fin h → ℂ_[p])) (f := (al p s' ab ψ (TowerIntersection p ρ V)).kz))
  have hkg : (((al p s' ab ψ (TowerIntersection p ρ V)).kg : ℕ) : ℝ) ≤ τ := by
    refine kg_le_of_finsum_kz_le _ (hGen _ hO).2 τ fun k => ?_
    obtain ⟨-, hcard, hsum, -⟩ := hS1 (divisibleClassSubgroup hCh.1 k) k (Lev p h k) (fun v hv => hv.1) (fun v hv hd => ⟨hv, hd⟩) (by
      ext ζ
      exact ⟨fun e => ⟨e, fun v hv => as_ev_th_lev e hv.2⟩, fun e => e.1⟩)
    have h1 := hτ (divisibleClassSubgroup hCh.1 k) (isOpen_divisibleClassSubgroup hU hCh.1 k) (fun y hy => ⟨hNU hy, fun j => by simp [hkN y hy]⟩)
      fun v hv => hv.1
    rw [← hcard, as_lev_card, hsum] at h1
    exact h1
  rw [hk1']
  have hRR' : (h : ℝ) + ((Set.ncard {k | s k ≠ 0} + 2 : ℕ) : ℝ) * ((al p s' ab ψ (TowerIntersection p ρ V)).kz 1 : ℕ) ≤
      ((Set.ncard {k | s k ≠ 0} + 2 : ℕ) : ℝ) * (1 + ((al p s' ab ψ (TowerIntersection p ρ V)).kg : ℕ)) := by exact_mod_cast hRR
  exact as_ineq _ _ _ _ _ hC hRR' hkg

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
