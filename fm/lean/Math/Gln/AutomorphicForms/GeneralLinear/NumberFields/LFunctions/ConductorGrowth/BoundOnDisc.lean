import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.TestVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

variable (k)
theorem s_disc (co' : St_cond k) (sy : St_sym k) (sp : St_space k) (li : St_lie k) (nb : SobolevNormRules k) (bu : St_bump k) (be : St_best k) (al : St_all k)
    (om : St_omega k) (sl : SlabMellinBound k) (lo : St_loc k) (uf : UnfoldingEulerProduct k) : St_disc k := by
  rintro (_ | m) hM S - un ⟨_ | n, h', φ₀', h₀'⟩ γ lt hπ
  · omega
  · omega
  · omega
  replace lt : n + 1 ≤ m := Nat.le_of_lt_succ lt
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨uγ, η', φ', M', t', hη', in', sm', lev', one', fk'⟩ := exists_pi co' sy sp li hD un hπ
  obtain ⟨N, hN, sp⟩ := sp m S D hD un
  obtain ⟨b₁, C₁, be⟩ := be m
  obtain ⟨b₂, C₂, al⟩ := al m S D N b₁ hD un hN
  obtain ⟨b₃, C₃, om⟩ := om m N b₂ C₁ (TestVectorModel.univ hN)
  refine ⟨uγ, (n + 1) * (m + 1) + b₃, fun R => ?_⟩
  obtain ⟨ε, hε, lo⟩ := lo m n lt S D N t' η' γ φ' (R + m) hD un hN in' one' fk'
  obtain ⟨𝒜, ρ, C₄, bm, bu⟩ := bu m (n + 1) lt ε hε
  obtain ⟨N', ν, Z, Z', hN', hν, dZ, dZ', nZ, lo⟩ := lo 𝒜 bm
  obtain ⟨r, C₅, sl⟩ := sl m (n + 1) lt N' η' M' φ' (R + m) n.succ_pos (TestVectorModel.univ hN') hη' in'.2.1 in'.1 sm' lev'
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (R + m)).exists_bound_of_continuousOn
    (dZ.continuous.continuousOn.inv₀ fun s hs => nZ s (by simpa using hs))
  obtain ⟨B', hB'⟩ := (isCompact_closedBall (0 : ℂ) (R + m)).exists_bound_of_continuousOn dZ'.continuous.continuousOn
  refine ⟨(|C₅ * ((ν.sum fun _ c => ‖c‖) * (C₄ r * C₁ (ρ r)))| * |C₃ * C₂ * C₁ 0 * C₁ b₁| + |B'|) * B, ?_⟩
  rintro ⟨_, h, φ₀, h₀⟩ α a l rfl hf C
  obtain ⟨-, t, ht, bx, ec⟩ := sy _ S a l (par_eigen hf) C
  obtain ⟨uα, η, V, hη, hV, mem, ex, all⟩ := sp _ _ _ α a l t hf C ht
  refine ⟨uα, ?_⟩
  have pr : ∀ {δ : Sys k}, (∀ v ∉ S, ∀ z ∈ δ v, ‖z‖ = 1) → ∀ v ∉ S, (δ v).prod ≠ 0 := fun u v hv =>
    Multiset.prod_ne_zero fun z => by simpa using u v hv 0 z
  obtain ⟨w, hw, w₁, hw₁, sw, sw₁, half, nw, dom⟩ := be V l _ hV (fun φ hφ => (all φ hφ).2.2) ht.1 bx.1 ex
  have cw : IsSmoothCuspidalOfLevel N t w := ⟨((mem w).1 hw).1.1, sw, bx, (all w hw).1⟩
  have low := om η t _ w hη ((mem w).1 hw).1.2.1 cw half (fun r => (nw r).1) (al η α t _ _ w uα ((mem w).1 hw).1 cw (nw b₁).1
    (mul_nonneg ((norm_nonneg _).trans (nb.mono _ _ 0 _ 1 _ _ _ (nw 0).1 le_rfl le_rfl norm_one.le).1) (norm_nonneg _))
    fun φ A hφ => dom φ A ((mem φ).2 hφ))
  obtain ⟨φ₁, h₁, s₁, e₁, n₁⟩ := bu V w₁ hV hw₁ sw₁
  have e₂ : ∀ g, glInfiniteComponent g = 1 → co 1 0 φ₁ g = co 1 0 w₁ g := fun g hg => by simpa [bm.one] using e₁ 1 g hg
  obtain ⟨φ, eφ, sφ, nφ⟩ := nb.map m r (pinf t.val) _ φ₁ ν (fun y hy => (hν y hy).1) s₁
  obtain ⟨lv, e₃, ints⟩ := lo η α t φ₁ φ (pr uα) ((mem _).1 h₁) bx.2 (all _ h₁).1 (fun x g hg => by rw [e₁ x g hg, e₂ g hg]) eφ
  have inφ := TestVectorClass.act ((mem _).1 h₁).1 hν eφ
  obtain ⟨dJ, bJ⟩ := sl t _ φ ⟨inφ.1, sφ, bx, lv⟩ (nφ (n₁ r _ _ bx.1 (nw _).2))
  obtain ⟨M, hM', lev⟩ := lv.ex (TestVectorModel.univ hN') bx.2
  rw [← e₂ 1 (map_one _), ← e₃, ec] at low
  rw [ec] at bJ
  have c1 := one_le_analyticConductor S a l 0
  have uf := fun s => uf m (n + 1) lt S η η' α γ M M' φ φ' s n.succ_pos un inφ in' (fun v hv => ⟨pr uα v hv, pr uγ v hv⟩) sφ hM' lev lev'
  simp only [(ints _).1, (ints _).2] at uf
  generalize analyticConductor S a l 0 = c at *
  generalize co 1 0 φ 1 = x at *
  generalize hJ : (fun s => ∫ g in {g | lnd g < 0}, ig (lt.trans m.le_succ) (n + 1) φ φ' s g ∂qm k (n + 1) (n + 1)) = J at dJ
  simp only [show ∀ s, ∫ g in {g | lnd g < 0}, ig (lt.trans m.le_succ) (n + 1) φ φ' s g ∂qm k (n + 1) (n + 1) = J s from congrFun hJ] at bJ uf
  have x0 : x ≠ 0 := by rintro rfl; norm_num at low
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((m : ℝ) - n) / 2 := ⟨_, rfl⟩
  have mn : (n : ℝ) + 1 ≤ m := by exact_mod_cast lt
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hs : ∀ s : ℂ, ‖s‖ < R → ‖s - κ‖ < R + m := fun s hs => (norm_sub_le _ _).trans_lt (by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  refine ⟨fun s => (J (s - κ) + x * Z' (s - κ)) / (x * Z (s - κ)), ?_, fun s h => ⟨?_, fun h1 => ?_⟩⟩
  · refine DifferentiableOn.div (.add (dJ.comp (by fun_prop) fun s h => ?_) (by fun_prop)) (by fun_prop) fun s h =>
      mul_ne_zero x0 (nZ _ (hs s (by simpa using h)).le)
    exact (abs_lt.1 ((abs_re_le_norm _).trans_lt (hs s (by simpa using h)))).1
  · have i1 := bJ _ ((abs_re_le_norm _).trans (hs s h).le)
    have i2 := hB (s - κ) (by simpa using (hs s h).le)
    have i3 := (hB' (s - κ) (by simpa using (hs s h).le)).trans (le_abs_self _)
    have i4 : ‖x⁻¹‖ ≤ |C₃ * C₂ * C₁ 0 * C₁ b₁| * c ^ (b₃ : ℝ) := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 x0), Real.rpow_natCast]
      refine low.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (norm_nonneg _)))
    have i5 : |(s - κ).re| ≤ |s.re| + m := by
      rw [sub_re, ofReal_re]; refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (a := κ) (by linarith)]; linarith
    replace i1 := i1.trans (mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le c1 (z := (n + 1 : ℕ) * |s.re| + ((n + 1) * (m + 1) : ℕ))
      (by push_cast; nlinarith)) (by positivity) (abs_nonneg _))
    have e : (J (s - κ) + x * Z' (s - κ)) / (x * Z (s - κ)) = (J (s - κ) * x⁻¹ + Z' (s - κ)) * (Z (s - κ))⁻¹ := by
      have := nZ _ (hs s h).le; field_simp
    have i6 := Real.one_le_rpow c1 (z := (n + 1 : ℕ) * |s.re| + ((n + 1) * (m + 1) + b₃ : ℕ)) (by positivity)
    simp only [e, norm_mul]
    rw [mul_right_comm]
    refine mul_le_mul ((norm_add_le _ _).trans ?_) i2 (norm_nonneg _) (by positivity)
    rw [add_mul, norm_mul]
    refine add_le_add ((mul_le_mul i1 i4 (norm_nonneg _) (by positivity)).trans_eq ?_) (i3.trans (le_mul_of_one_le_right (abs_nonneg _) i6))
    rw [Nat.cast_add _ b₃, ← add_assoc, Real.rpow_add (by positivity) _ b₃]; ring
  · have := uf (s - κ) x0 (by simp [one']) (by simp at h1 ⊢; linarith) (mul_ne_zero x0 (nZ _ (hs s h).le))
    convert this using 5
    simp [hκ]

end GeneralLinearForms.Growth
