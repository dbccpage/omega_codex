import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.GeneratingSubring
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.EquivalentNorm
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FontaineTheta.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.NormEstimate
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Twist
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.Main02
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P2_K LtL_P4_S LtL_P4_T LtL_P4_R LtL_P4_N

theorem P4_e {l q : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (ϖ : k.1) (hU : HilbertFormsHodgeTate.IsUniformizerWithResiduePower k ϖ q) : ∃ e : ℕ, ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹ := by
  obtain ⟨-, -, ϖ', q', hUf', hd, -⟩ := PadicSections.G.LocalFieldUniformizerData.U0_of l k
  have h1 : ‖(ϖ' : ℂ_[l])‖ ≤ ‖(ϖ : ℂ_[l])‖ := (hU.2.2.2 _ ϖ'.2).1 hUf'.2.1
  have h2 : ‖(ϖ : ℂ_[l])‖ ≤ ‖(ϖ' : ℂ_[l])‖ := (hUf'.2.2.2 _ ϖ.2).1 hU.2.1
  have heq : ‖(ϖ' : ℂ_[l])‖ = ‖(ϖ : ℂ_[l])‖ := le_antisymm h1 h2
  obtain ⟨i, hi⟩ := hd (l : ℂ_[l]) (by simp) (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  rw [heq] at hi
  have hϖ0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.mpr (by exact_mod_cast hU.1)
  have hϖ1 := hU.2.1
  have hi0 : 0 ≤ i := by
    by_contra hneg
    push Not at hneg
    have : 1 < ‖(ϖ : ℂ_[l])‖ ^ i := one_lt_zpow_of_neg₀ hϖ0 hϖ1 hneg
    rw [← hi] at this
    exact absurd (norm_prime_padicComplex_lt_one₇ l) (not_lt.mpr this.le)
  refine ⟨i.toNat, ?_⟩
  rw [← nl l, hi, ← zpow_natCast, Int.toNat_of_nonneg hi0]

theorem P4_of (hdz : FixedFieldOfFrobeniusSq) : P4 := by
  intro l f _ k ϖ hU
  obtain ⟨B, _, O, sh, R, _, D, te, θ, hB⟩ := HilbertFormsHodgeTate.bmaxPeriodRingExistence_of tilt_Tx_holds PadicSections.G.RamifiedWittVectorsMain.M1_of l k ϖ (l ^ (2 * f)) hU
  obtain ⟨hAcl, hinj, ν, hνna, hνte, hν⟩ := p1_holds l B O sh k ϖ (l ^ (2 * f)) R D te θ hB
  have H1 := HilbertFormsHodgeTate.B1_of l B O sh k ϖ (l ^ (2 * f)) R D te θ hB
  have hB2 := HilbertFormsHodgeTate.B2_of HilbertFormsHodgeTate.twoGeneratorIdeal_holds
  obtain ⟨X, u, hF⟩ := HilbertFormsHodgeTate.B4_of HilbertFormsHodgeTate.B1_of hB2 (HilbertFormsHodgeTate.B3_of HilbertFormsHodgeTate.B1_of hB2 G0_holds) l B O sh k ϖ (l ^ (2 * f)) R D te θ hB
  obtain ⟨b, hb0, hbχ⟩ := P2_holds l B O sh k ϖ (l ^ (2 * f)) R D te θ X u hB hF
  obtain ⟨e, he⟩ := P4_e k ϖ hU
  obtain ⟨hfree, φ₃, hφc, phi_te_eq_pow⟩ := p3_holds l e B O sh k ϖ (l ^ (2 * f)) R D te θ (S0 D te).topologicalClosure hB he rfl
  have hρ0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.mpr (by exact_mod_cast hU.1)
  set N : RingNorm R := mkN ν ‖(ϖ : ℂ_[l])‖ hρ0 (fun y => (hν y).1) with hN
  let s : ℂ_[l] → Syn R N := fun z => toS N (te (fl D z) : R)
  have hN1 : ∀ y, ‖(ϖ : ℂ_[l])‖ * ‖y‖ ≤ N y := fun y => (hν y).1
  have hN2 : ∀ y, N y ≤ ‖y‖ := fun y => (hν y).2.1
  have hpow : ∀ y (n : ℕ), 0 < n → N (y ^ n) = N y ^ n := fun y n hn => (hν y).2.2.2 n hn
  have hφ1 : ∀ c : O, φ₃ ⟨_, te_mem_topologicalClosure D te c⟩ = ⟨_, te_mem_topologicalClosure D te (c ^ l)⟩ := fun c => by
    apply Subtype.ext; rw [phi_te_eq_pow]; simp
  have hφ2 : ∀ c : O, (φ₃.comp φ₃) ⟨_, te_mem_topologicalClosure D te c⟩ = ⟨_, te_mem_topologicalClosure D te (c ^ (l ^ 2))⟩ := fun c => by
    rw [RingHom.comp_apply, hφ1, hφ1, ← pow_mul, sq]
  have hφn : ∀ (n : ℕ) (c : O), (⇑(φ₃.comp φ₃))^[n] ⟨_, te_mem_topologicalClosure D te c⟩ = ⟨_, te_mem_topologicalClosure D te (c ^ ((l ^ 2) ^ n))⟩ := by
    intro n; induction n with
    | zero => intro c; simp
    | succ n ih => intro c; rw [Function.iterate_succ_apply', ih, hφ2, ← pow_mul, ← pow_succ]
  have hkey : ∀ c : k.1, (c ^ l ^ 2 = c ∨ ∃ d, c = algebraMap ℚ_[l] k.1 d) →
      ∃ h : D.al c ∈ (S0 D te).topologicalClosure, (φ₃.comp φ₃) ⟨D.al c, h⟩ = ⟨D.al c, h⟩ := by
    rintro c (hc2 | ⟨d, rfl⟩)
    · obtain ⟨bb, hbq, -, hbb⟩ := exists_teichmuller_eq_al D te θ hB c 2 two_pos (by
        have := congrArg (fun z : k.1 => (z : ℂ_[l])) hc2; push_cast at this; exact this)
      refine ⟨hbb ▸ te_mem_topologicalClosure D te bb, ?_⟩
      have e : (⟨D.al c, hbb ▸ te_mem_topologicalClosure D te bb⟩ : (S0 D te).topologicalClosure) = ⟨_, te_mem_topologicalClosure D te bb⟩ :=
        Subtype.ext hbb.symm
      rw [e, hφ2]
      exact Subtype.ext (by simp only [hbq])
    · exact ⟨al_padic_mem_closure D te d, continuous_ringHom_fixes_padic D te (φ₃.comp φ₃) (hφc.comp hφc) d⟩
  refine ⟨Syn R N, inferInstance, ⟨⟨D.al, D.ac, D.Φ, θ, s, D.A, (S0 D te).topologicalClosure, φ₃.comp φ₃, X, u, b,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  ·
    have hone : N 1 ≤ 1 := by
      have h := hpow 1 2 two_pos
      rw [one_pow] at h
      have h0 : 0 ≤ N 1 := apply_nonneg _ _
      nlinarith
    have _ : CompleteSpace R := D.uf.2.2.1
    refine ⟨ul N _ hρ0 hN1 hN2 (fun x y => hνna x y) hone, ?_, ?_, hU.2.1, ?_, ?_, ?_, hb0, hinj⟩
    · obtain ⟨f', hf', hff⟩ := hU.2.2.1
      have := Nat.pow_right_injective (Fact.out : l.Prime).two_le hff
      omega
    · rw [← nl l]; exact l_le D
    · exact closed N _ hρ0 hN1 hN2 _ hAcl
    · exact (closed N _ hρ0 hN1 hN2 _ (Subring.isClosed_topologicalClosure _))
    · refine ⟨?_, fun x y hx hy => ⟨?_, ?_, ?_⟩⟩
      · show N ((te (fl D 1) : R) - 1) ≤ _
        refine (hN2 _).trans ?_
        have := norm_teichmuller_sub_le_of_sharp_eq D te θ hB (fl D 1) 1 (by rw [sh_fl D 1 (by simp)]; simp)
        simpa using this
      · show N (te (fl D x) : R) ≤ _
        rw [mkN_apply, hνte, sh_fl D x hx]; exact le_max_left _ _
      · show N ((te (fl D (x + y)) : R) - te (fl D x) - te (fl D y)) ≤ _
        have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
        refine (hN2 _).trans (norm_teichmuller_sub_sub_le_of_sharp_add D te θ hB _ _ _ ?_)
        rw [sh_fl D _ hxy, sh_fl D _ hx, sh_fl D _ hy]
      · show N ((te (fl D (x * y)) : R) - te (fl D x) * te (fl D y)) ≤ _
        have hxy : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
        refine (hN2 _).trans ?_
        have e : ((te (fl D x) : D.A) : R) * te (fl D y) = te (fl D x * fl D y) := by rw [map_mul]; rfl
        rw [e]
        refine norm_teichmuller_sub_le_of_sharp_eq D te θ hB _ _ ?_
        rw [sh_fl D _ hxy]; push_cast; rw [map_mul, sh_fl D _ hx, sh_fl D _ hy]
  ·
    intro c
    refine ⟨hB.2.1 c, D.frb.2.1 c, fun y => (hν y).2.2.1 c, (hU.2.2.2 _ c.2).1, fun hc => ⟨(D.cst c hc).1, ?_, ?_⟩, ?_⟩
    · show N ((te (fl D c) : R) - D.al c) ≤ _
      exact (hN2 _).trans (slc D te θ hB c hc)
    · have h1 := (hU.2.2.2 (c : ℂ_[l]) c.2).2 hc
      have h2 := (hU.2.2.2 ((c ^ (l ^ (2 * f)) - c : k.1) : ℂ_[l]) (c ^ (l ^ (2 * f)) - c).2).1 (by push_cast; exact h1)
      push_cast at h2; exact h2
    · exact hkey c
  ·
    intro z hz
    refine ⟨(hB.1 _).2.trans (sh_fl D z hz), (te _).2, te_mem_topologicalClosure D te _, ?_⟩
    show (((φ₃.comp φ₃) ⟨_, te_mem_topologicalClosure D te (fl D z)⟩ : (S0 D te).topologicalClosure) : R) = (te (fl D z) : R) ^ l ^ 2
    rw [hφ2]; simp [map_pow]
  ·
    have hpp : ∀ y : R, (∀ i, X ^ i ∣ D.Φ y) → D.Φ y = 0 := by
      intro y hy
      have hρ1 := hU.2.1
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖(ϖ : ℂ_[l])‖ ^ m * ‖y‖ ≤ 1 := by
        rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
        · exact ⟨0, by rw [← h0]; simp⟩
        · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) hρ1
          refine ⟨m, ?_⟩
          rw [lt_one_div (pow_pos hρ0 m) hpos] at hm
          calc ‖(ϖ : ℂ_[l])‖ ^ m * ‖y‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m * (1 / ‖(ϖ : ℂ_[l])‖ ^ m) := by gcongr
            _ = 1 := by field_simp
      have hnc : ‖((ϖ ^ m : k.1) : ℂ_[l])‖ = ‖(ϖ : ℂ_[l])‖ ^ m := by push_cast; rw [norm_pow]
      set y' := D.al (ϖ ^ m) * y with hy'
      have hy'n : ‖y'‖ ≤ 1 := by rw [hy', (D.nr y).1, hnc]; exact hm
      have hΦy' : D.Φ y' = D.al (ϖ ^ m) * D.Φ y := by rw [hy', map_mul, D.frb.2.1]
      have hb : ∀ i : ℕ, ‖D.Φ y'‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i := by
        intro i
        obtain ⟨w, hw⟩ := hy (2 * i)
        refine hF.pp i y' (D.al (ϖ ^ m) * w) hy'n ?_
        rw [hΦy', hw]
        have : D.al (ϖ ^ m) * (X ^ (2 * i) * w) - X ^ (2 * i) * (D.al (ϖ ^ m) * w) = 0 := by ring
        rw [this, norm_zero]; positivity
      have h0 : ‖D.Φ y'‖ = 0 :=
        le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1) (Eventually.of_forall hb))
          (norm_nonneg _)
      rw [hΦy', (D.nr _).1, hnc] at h0
      have : ‖D.Φ y‖ = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (pow_pos hρ0 m).ne'
        · exact h
      exact norm_eq_zero.mp this
    obtain ⟨C, hC, hCb⟩ := bdd D te (φ₃.comp φ₃) (hφc.comp hφc)
    have hX0 : ∀ y : R, X * y = 0 → y = 0 := fun y h => by
      have := (hF.th.2.2 y).2.2.1
      rw [h, norm_zero] at this
      exact norm_eq_zero.mp this.symm
    have hφb : ∀ y : (S0 D te).topologicalClosure, N (((φ₃.comp φ₃) y : (S0 D te).topologicalClosure) : R) ≤ N (y : R) := by
      intro y
      refine le_of_pow _ _ (C / ‖(ϖ : ℂ_[l])‖) (apply_nonneg _ _) (apply_nonneg _ _) (by positivity) fun n hn => ?_
      rw [← hpow _ n hn, ← hpow _ n hn, ← SubmonoidClass.coe_pow, ← map_pow, ← SubmonoidClass.coe_pow]
      calc N (((φ₃.comp φ₃) (y ^ n) : (S0 D te).topologicalClosure) : R) ≤ ‖(((φ₃.comp φ₃) (y ^ n) : (S0 D te).topologicalClosure) : R)‖ := hN2 _
        _ ≤ C * ‖((y ^ n : (S0 D te).topologicalClosure) : R)‖ := hCb _
        _ ≤ C * (N ((y ^ n : (S0 D te).topologicalClosure) : R) / ‖(ϖ : ℂ_[l])‖) := by
            gcongr; rw [le_div_iff₀ hρ0, mul_comm]; exact hN1 _
        _ = C / ‖(ϖ : ℂ_[l])‖ * N ((y ^ n : (S0 D te).topologicalClosure) : R) := by ring
    have hΦφ : ∀ y : (S0 D te).topologicalClosure, D.Φ (y : R) = (((⇑(φ₃.comp φ₃))^[f] y : (S0 D te).topologicalClosure) : R) := by
      intro y
      have hG := eq_cl D te (D.Φ.comp (S0 D te).topologicalClosure.subtype)
        ((S0 D te).topologicalClosure.subtype.comp ((φ₃.comp φ₃) ^ f))
        (D.frb.1.comp continuous_subtype_val)
        (continuous_subtype_val.comp (by rw [RingHom.coe_pow]; exact (hφc.comp hφc).iterate f))
        (by
          simp only [RingHom.comp_apply, Subring.coe_subtype]
          rw [D.frb.2.1]
          have := ringHom_fixes_al_prime_inv D te ((φ₃.comp φ₃) ^ f) (Subring.le_topologicalClosure _ (al_prime_inv_mem_generatingSubring D te))
          rw [this])
        (fun c => by
          simp only [RingHom.comp_apply, Subring.coe_subtype]
          rw [H1.1 c, RingHom.coe_pow, hφn, ← pow_mul]
          simp [map_pow])
        y
      simp only [RingHom.comp_apply, Subring.coe_subtype, RingHom.coe_pow] at hG
      exact hG
    refine ⟨fun y => ⟨?_, ?_, fun h => (D.frb.2.2 ⟨y, h⟩).1, hX0 y, (hF.th.2.2 y).2.2.2, hpp y⟩,
      fun y => ⟨hφb y, hΦφ y⟩⟩
    · show ‖θ y‖ ≤ N y
      exact contr_th ν _ hρ0 hN1 hpow θ hB.2.2 y
    · show N (D.Φ y) ≤ N y
      exact contr ν _ hρ0 hN1 hN2 hpow D.Φ (fun y n => map_pow _ _ _) 1 one_pos (fun y => by rw [one_mul]; exact H1.2.1 y) y
  ·
    intro σ hσ
    obtain ⟨⟨g, hg⟩, hθac⟩ := H1.2.2 σ hσ
    refine ⟨(hF.ga σ hσ).1, hbχ σ hσ, (D.act σ hσ).2.1, fun z hz => ?_, fun y => ⟨(hθac y).1, ?_, (hθac y).2.2⟩⟩
    · show N (D.ac σ (te (fl D z) : R) - te (fl D (σ z))) ≤ _
      rw [(hg _).2]
      refine (hN2 _).trans (norm_teichmuller_sub_le_of_sharp_eq D te θ hB _ _ ?_)
      rw [(hg _).1, sh_fl D z hz, sh_fl D _ (by rw [hσ.1 z]; exact hz)]
    · show N (D.ac σ y) ≤ N y
      exact contr ν _ hρ0 hN1 hN2 hpow (D.ac σ) (fun y n => map_pow _ _ _) 1 one_pos
        (fun y => by rw [one_mul]; exact (hθac y).2.1) y
  ·
    intro I n _ y ε h1 h2
    exact hdz l B O sh k ϖ _ R D te θ _ φ₃ e hB he rfl hφc phi_te_eq_pow I n y ε h1 h2
end PadicSections.G.LocalCurveModels
