import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.LogarithmicDerivative.Eigenvalue.MeansOfTwists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.LogarithmicDerivative.Statement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem monoC_neg_one : S.mono 0 (C (-1 : Cp)) = -1 := by
  rw [show (-1 : Cp) = 0 - 1 by ring, monoC_sub, map_zero, mono_zero_fn,
    mono_zero_one₂, zero_sub]

theorem approxLogDeriv_snorm_neg {x : S.Ainf} (hx : hasRestrictedRepresentative S x) : S.snorm (-x) = S.snorm x := by
  have h := snorm_C_mul S (-1) hx
  rw [norm_neg, norm_one, one_mul, monoC_neg_one, neg_one_mul] at h
  exact h

theorem snorm_sub_le {x z : S.Ainf} (hx : hasRestrictedRepresentative S x) (hz : hasRestrictedRepresentative S z) :
    S.snorm (x - z) ≤ max (S.snorm x) (S.snorm z) := by
  rw [sub_eq_add_neg, ← approxLogDeriv_snorm_neg S hz]
  exact snorm_add' S hx (hasRep_neg S hz)

theorem be_nsmul (k : ℕ) (a : padicRationalSpace p S.h) : S.be (k • a) = (k : Cp) * S.be a := by
  simp only [W4Base.be, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, nsmul_eq_mul, mul_assoc]

theorem pow_mul_be_latticeQuotientRep (m M : ℕ) (κ : Fin S.h → Fin (p ^ M)) :
    (p : Cp) ^ (m + M) * S.be (latticeQuotientRep S m M κ) = S.be (latticeModPowRep S.h M κ) := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : latticeModPowRep S.h M κ = (p ^ (m + M) : ℕ) • latticeQuotientRep S m M κ := by
    rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.R.ppow_smul, latticeQuotientRep, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hp), one_smul]
  rw [e, be_nsmul]
  push_cast
  ring

theorem snorm_prod_pos_of_mem_A {n : ℕ}
    (hmul : ∀ x ∈ S.A n ⊤, ∀ y ∈ S.A n ⊤, S.snorm (x * y) = S.snorm x * S.snorm y)
    (h1 : 0 < S.snorm 1) {κ : Type*} (s : Finset κ) (f : κ → S.Ainf) (hf : ∀ i, f i ∈ S.A n ⊤)
    (hp : ∀ i, 0 < S.snorm (f i)) : 0 < S.snorm (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hmul _ (hf a) _ (Subring.prod_mem _ fun i _ => hf i)]
    exact mul_pos (hp a) ih

variable {S}

set_option maxHeartbeats 1000000 in
theorem approx_logDeriv_eigenvalue_estimate (hW : W4Norm S) {L : LeafData S} (Y : leafFunctionData S L) (C0 : ℝ)
    (hC0 : LeafDerivationBound S L Y C0) (m M : ℕ) (hm : L.n0 ≤ m) {Q1 Q2 : S.Ainf}
    (hQ1 : Q1 ∈ S.A (m + M) ⊤) (hQ2 : Q2 ∈ S.A (m + M) ⊤) (h1 : Q1 ≠ 0) (h2 : Q2 ≠ 0)
    (y : Cp) (ε : ℝ)
    (hyp : S.snorm (Y.dA (m + M) Q1 * Q2 - Q1 * Y.dA (m + M) Q2 - S.mono 0 (C y) * (Q1 * Q2)) ≤
      ε * (S.snorm Q1 * S.snorm Q2)) :
    ∃ b ∈ S.lat 0, ‖y - S.be b‖ ≤ max (C0 * ((p : ℝ) ^ M)⁻¹) ((p : ℝ) ^ (S.h * M) * ε) := by
  classical
  have hT : S.T ⊆ (S.lat m : Set (padicRationalSpace p S.h)) := fun t ht => S.lat_mono hm (L.n0_T ht)
  have hTn : S.T ⊆ (S.lat (m + M) : Set (padicRationalSpace p S.h)) :=
    fun t ht => S.lat_mono (Nat.le_add_right m M) (hT ht)
  obtain ⟨hmul, -, hdef⟩ :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S hW ⊤ isClosed_univ le_top (m + M) hTn
  have hAmn : S.A m ⊤ ≤ S.A (m + M) ⊤ := S.A_mono (Nat.le_add_right m M) ⊤
  have hnn : ∀ x, 0 ≤ S.snorm x := snorm_nonneg₂ S
  have hpos : ∀ x ∈ S.A (m + M) ⊤, x ≠ 0 → 0 < S.snorm x :=
    fun x hx hx0 => lt_of_le_of_ne (hnn x) (fun h => hx0 (hdef x hx h.symm))
  have hone : (1 : S.Ainf) ≠ 0 := fun h => h1 (by rw [← mul_one Q1, h, mul_zero])
  have hsn1 : 0 < S.snorm 1 := hpos 1 (Subring.one_mem _) hone
  have hmono_le : ∀ a, S.snorm (S.mono a 1) ≤ 1 := fun a => by
    rw [snorm_mono S hW a (Subring.one_mem _)]
    exact gauss_one_le S
  have hR := fun {x : S.Ainf} (hx : x ∈ S.A (m + M) ⊤) => hasRep_of_mem S hx
  obtain ⟨ι, _, ζ, i0, mul, hcard, htriv, hroot, horth, hi0, hbij, hmulζ⟩ := exists_characters_latticeQuotientGroup S m M
  have hζT : ∀ i, ∀ t ∈ S.T, ζ i t = 0 := fun i t ht => htriv i t (hT ht)
  have hnorm1 : ∀ i v, ‖additiveCharValue (ζ i) v‖ = 1 := fun i v => additiveCharValue_norm (ζ i) (hroot i v)
  have hp0 : (p : Cp) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hNcast : (Fintype.card ι : Cp) = (p : Cp) ^ (S.h * M) := by rw [hcard, Nat.cast_pow]
  have hN : (Fintype.card ι : Cp) ≠ 0 := by rw [hNcast]; exact pow_ne_zero _ hp0
  have hnormNinv : ‖(Fintype.card ι : Cp)⁻¹‖ = (p : ℝ) ^ (S.h * M) := by
    rw [hNcast, norm_inv, norm_pow, S.norm_p, inv_pow, inv_inv]
  have hpM : ‖(p : Cp) ^ M‖ = ((p : ℝ) ^ M)⁻¹ := by rw [norm_pow, S.norm_p, inv_pow]
  have hpMnn : (0 : ℝ) ≤ ((p : ℝ) ^ M)⁻¹ := by positivity
  obtain ⟨Nm, hNmdef⟩ : ∃ x, x = ∏ i, charTwistQuotientHom S (ζ i) (hζT i) Q2 := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ x, x = ∏ i ∈ Finset.univ.erase i0, charTwistQuotientHom S (ζ i) (hζT i) Q2 :=
    ⟨_, rfl⟩
  have hNmR : Nm = Q2 * R := by
    have := Finset.mul_prod_erase Finset.univ (fun i => charTwistQuotientHom S (ζ i) (hζT i) Q2)
      (Finset.mem_univ i0)
    rw [charTwistQuotientHom_eq_self_of_trivial S (ζ i0) (hζT i0) hi0 hQ2] at this
    rw [hNmdef, hRdef, this]
  have hRmem : R ∈ S.A (m + M) ⊤ := by
    rw [hRdef]; exact Subring.prod_mem _ fun i _ => charTwistQuotientHom_mem_A S _ _ hQ2
  have hNmA : Nm ∈ S.A (m + M) ⊤ := by rw [hNmR]; exact Subring.mul_mem _ hQ2 hRmem
  have hNm_inv : ∀ j, charTwistQuotientHom S (ζ j) (hζT j) Nm = Nm := by
    intro j
    have e : ∀ i, charTwistQuotientHom S (ζ j) (hζT j) (charTwistQuotientHom S (ζ i) (hζT i) Q2) =
        charTwistQuotientHom S (ζ (mul j i)) (hζT (mul j i)) Q2 := by
      intro i
      rw [charTwistQuotientHom_comp]
      exact tw_agree S _ _ _ _ (fun a ha => by rw [AddMonoidHom.add_apply, hmulζ j i a ha]) hQ2
    rw [hNmdef, map_prod]
    simp only [e]
    exact Fintype.prod_bijective (mul j) (hbij j) _ _ (fun i => rfl)
  have hNm_m : Nm ∈ S.A m ⊤ := mem_A_of_charTwistQuotientHom_fixed S ζ hζT m M htriv horth hN hNmA hNm_inv
  have hQ1pos := hpos Q1 hQ1 h1
  have hyp260 := hpos Q2 hQ2 h2
  have hRpos : 0 < S.snorm R := by
    rw [hRdef]
    refine snorm_prod_pos_of_mem_A S hmul hsn1 _ _ (fun i => charTwistQuotientHom_mem_A S _ _ hQ2) fun i => ?_
    rw [snorm_twQ S (ζ i) (hζT i) (hnorm1 i) (hR hQ2)]
    exact hyp260
  obtain ⟨P, hPdef⟩ : ∃ x, x = Q1 * R := ⟨_, rfl⟩
  have hPmem : P ∈ S.A (m + M) ⊤ := by rw [hPdef]; exact Subring.mul_mem _ hQ1 hRmem
  have hPn : S.snorm P = S.snorm Q1 * S.snorm R := by rw [hPdef, hmul _ hQ1 _ hRmem]
  have hNmn : S.snorm Nm = S.snorm Q2 * S.snorm R := by rw [hNmR, hmul _ hQ2 _ hRmem]
  have hPpos : 0 < S.snorm P := by rw [hPn]; exact mul_pos hQ1pos hRpos
  have hNmpos : 0 < S.snorm Nm := by rw [hNmn]; exact mul_pos hyp260 hRpos
  have hdA := fun (k : ℕ) {x : S.Ainf} (hx : x ∈ S.A (m + M) ⊤) => dA_mem_A (Y := Y) k (m + M) hx
  have hEmem : Y.dA (m + M) Q1 * Q2 - Q1 * Y.dA (m + M) Q2 - S.mono 0 (C y) * (Q1 * Q2) ∈
      S.A (m + M) ⊤ :=
    Subring.sub_mem _ (Subring.sub_mem _ (Subring.mul_mem _ (hdA _ hQ1) hQ2)
      (Subring.mul_mem _ hQ1 (hdA _ hQ2)))
      (Subring.mul_mem _ (mono_zero_C_mem_A₂ S _ _) (Subring.mul_mem _ hQ1 hQ2))
  obtain ⟨E', hE'def⟩ : ∃ x, x = Y.dA (m + M) P * Nm - P * Y.dA (m + M) Nm -
      S.mono 0 (C y) * (P * Nm) := ⟨_, rfl⟩
  have hE'mem : E' ∈ S.A (m + M) ⊤ := by
    rw [hE'def]
    exact Subring.sub_mem _ (Subring.sub_mem _ (Subring.mul_mem _ (hdA _ hPmem) hNmA)
      (Subring.mul_mem _ hPmem (hdA _ hNmA)))
      (Subring.mul_mem _ (mono_zero_C_mem_A₂ S _ _) (Subring.mul_mem _ hPmem hNmA))
  have hE' : E' = R * R * (Y.dA (m + M) Q1 * Q2 - Q1 * Y.dA (m + M) Q2 -
      S.mono 0 (C y) * (Q1 * Q2)) := by
    rw [hE'def, hPdef, hNmR]
    simp only [dA_mul_leibniz (Y := Y)]
    ring
  have hε : 0 ≤ ε := by
    have h := (hnn _).trans hyp
    have hq : 0 < S.snorm Q1 * S.snorm Q2 := mul_pos hQ1pos hyp260
    by_contra hneg
    have hneg' : ε < 0 := lt_of_not_ge hneg
    nlinarith [mul_neg_of_neg_of_pos hneg' hq]
  have hE'bd : S.snorm E' ≤ ε * (S.snorm P * S.snorm Nm) := by
    rw [hE', hmul _ (Subring.mul_mem _ hRmem hRmem) _ hEmem, hmul _ hRmem _ hRmem]
    calc S.snorm R * S.snorm R * S.snorm (Y.dA (m + M) Q1 * Q2 - Q1 * Y.dA (m + M) Q2 -
          S.mono 0 (C y) * (Q1 * Q2)) ≤ S.snorm R * S.snorm R * (ε * (S.snorm Q1 * S.snorm Q2)) :=
          mul_le_mul_of_nonneg_left hyp (mul_nonneg (hnn _) (hnn _))
      _ = ε * (S.snorm P * S.snorm Nm) := by rw [hPn, hNmn]; ring
  obtain ⟨c, hc, hPe⟩ := exists_eq_sum_mono_latticeModPowRep_mul S m M hPmem
  have hPe' : P = ∑ κ, S.mono (latticeQuotientRep S m M κ) 1 * c κ := hPe
  have : Nonempty (Fin S.h → Fin (p ^ M)) :=
    ⟨fun _ => ⟨0, pow_pos (Fact.out : p.Prime).pos M⟩⟩
  obtain ⟨κ0, -, hκ0⟩ := Finset.exists_max_image Finset.univ (fun κ => S.snorm (c κ))
    Finset.univ_nonempty
  have humem : ∀ κ, S.mono (latticeQuotientRep S m M κ) 1 ∈ S.A (m + M) ⊤ :=
    fun κ => mono_one_mem S (latticeQuotientRep_mem S m M κ)
  have hPle : S.snorm P ≤ S.snorm (c κ0) := by
    rw [hPe']
    refine (hasRestrictedRepresentative_sum_and_snorm_le S Finset.univ _
      (fun κ _ => hR (Subring.mul_mem _ (humem κ) (hAmn (hc κ)))) (hnn _) fun κ _ => ?_).2
    rw [hmul _ (humem κ) _ (hAmn (hc κ))]
    calc S.snorm (S.mono (latticeQuotientRep S m M κ) 1) * S.snorm (c κ) ≤ 1 * S.snorm (c κ) :=
          mul_le_mul_of_nonneg_right (hmono_le _) (hnn _)
      _ ≤ S.snorm (c κ0) := by rw [one_mul]; exact hκ0 κ (Finset.mem_univ κ)
  have hcpos : 0 < S.snorm (c κ0) := lt_of_lt_of_le hPpos hPle
  have hpiP := weightedTwistMean_comp S ζ hζT m M htriv horth hN c hc κ0
  rw [← hPe'] at hpiP
  set w : ι → Cp := fun i => (Fintype.card ι : Cp)⁻¹ * (additiveCharValue (ζ i) (latticeQuotientRep S m M κ0))⁻¹
    with hwdef
  have hdNm_fix : ∀ i, charTwistQuotientHom S (ζ i) (hζT i) (Y.dA (m + M) Nm) = Y.dA (m + M) Nm := by
    intro i
    rw [← dA_charTwistQuotientHom, hNm_inv]
  have hpiE' : weightedTwistMean S ζ hζT w E' =
      Y.dA (m + M) (S.mono (latticeQuotientRep S m M κ0) 1 * c κ0) * Nm -
        S.mono (latticeQuotientRep S m M κ0) 1 * c κ0 * Y.dA (m + M) Nm -
        S.mono 0 (C y) * (S.mono (latticeQuotientRep S m M κ0) 1 * c κ0 * Nm) := by
    rw [hE'def, weightedTwistMean_sub, weightedTwistMean_sub, weightedTwistMean_C_mul,
      weightedTwistMean_mul_fix S ζ hζT w hNm_inv, weightedTwistMean_mul_fix S ζ hζT w hdNm_fix,
      weightedTwistMean_mul_fix S ζ hζT w hNm_inv, ← dA_weightedTwistMean, hpiP]
  obtain ⟨X, hXdef⟩ : ∃ x, x = S.mono 0 (C (S.be (latticeModPowRep S.h M κ0) - y)) * (c κ0 * Nm) :=
    ⟨_, rfl⟩
  obtain ⟨Wt, hWtdef⟩ : ∃ x, x = Y.dA (m + M) (c κ0) * Nm - c κ0 * Y.dA (m + M) Nm := ⟨_, rfl⟩
  have hid : weightedTwistMean S ζ hζT w E' = S.mono (latticeQuotientRep S m M κ0) 1 * (X + Wt) := by
    rw [hpiE', dA_mul_leibniz (Y := Y), dA_mono_one_eq_C_mul, pow_mul_be_latticeQuotientRep, hXdef, hWtdef,
      monoC_sub]
    ring
  have hcA : c κ0 ∈ S.A (m + M) ⊤ := hAmn (hc κ0)
  have hpibd : S.snorm (weightedTwistMean S ζ hζT w E') ≤ (p : ℝ) ^ (S.h * M) * S.snorm E' :=
    weightedTwistMean_bound S ζ hζT w hnorm1 (by positivity) (fun i => by
      rw [hwdef, norm_mul, hnormNinv, norm_inv, hnorm1, inv_one, mul_one]) hE'mem
  have hXWmem : X + Wt ∈ S.A (m + M) ⊤ := by
    rw [hXdef, hWtdef]
    exact Subring.add_mem _ (Subring.mul_mem _ (mono_zero_C_mem_A₂ S _ _) (Subring.mul_mem _ hcA hNmA))
      (Subring.sub_mem _ (Subring.mul_mem _ (hdA _ hcA) hNmA) (Subring.mul_mem _ hcA (hdA _ hNmA)))
  have hXWt : S.snorm (X + Wt) ≤ S.snorm (weightedTwistMean S ζ hζT w E') := by
    have hu'u : S.mono (-latticeQuotientRep S m M κ0) 1 * S.mono (latticeQuotientRep S m M κ0) 1 = 1 := by
      rw [mono_mul_mono_eq, neg_add_cancel, mul_one, mono_zero_one]
    have hu'mem : S.mono (-latticeQuotientRep S m M κ0) 1 ∈ S.A (m + M) ⊤ :=
      mono_one_mem S (neg_mem (latticeQuotientRep_mem S m M κ0))
    calc S.snorm (X + Wt) = S.snorm (S.mono (-latticeQuotientRep S m M κ0) 1 *
          (S.mono (latticeQuotientRep S m M κ0) 1 * (X + Wt))) := by rw [← mul_assoc, hu'u, one_mul]
      _ = S.snorm (S.mono (-latticeQuotientRep S m M κ0) 1) *
          S.snorm (S.mono (latticeQuotientRep S m M κ0) 1 * (X + Wt)) :=
          hmul _ hu'mem _ (Subring.mul_mem _ (humem κ0) hXWmem)
      _ ≤ 1 * S.snorm (S.mono (latticeQuotientRep S m M κ0) 1 * (X + Wt)) :=
          mul_le_mul_of_nonneg_right (hmono_le _) (hnn _)
      _ = S.snorm (weightedTwistMean S ζ hζT w E') := by rw [one_mul, hid]
  have hdlev : ∀ {x : S.Ainf}, x ∈ S.A m ⊤ →
      S.snorm (Y.dA (m + M) x) ≤ C0 * ((p : ℝ) ^ M)⁻¹ * S.snorm x := by
    intro x hx
    rw [dA_add_level, snorm_C_mul S _ (hasRep_of_mem S (dA_mem_A (Y := Y) m m hx)),
      hpM]
    calc ((p : ℝ) ^ M)⁻¹ * S.snorm (Y.dA m x) ≤ ((p : ℝ) ^ M)⁻¹ * (C0 * S.snorm x) :=
          mul_le_mul_of_nonneg_left (hC0 m hm x hx) hpMnn
      _ = C0 * ((p : ℝ) ^ M)⁻¹ * S.snorm x := by ring
  have hWt : S.snorm Wt ≤ C0 * ((p : ℝ) ^ M)⁻¹ * (S.snorm (c κ0) * S.snorm Nm) := by
    rw [hWtdef]
    refine (snorm_sub_le S (hR (Subring.mul_mem _ (hdA _ hcA) hNmA))
      (hR (Subring.mul_mem _ hcA (hdA _ hNmA)))).trans (max_le ?_ ?_)
    · rw [hmul _ (hdA _ hcA) _ hNmA]
      calc S.snorm (Y.dA (m + M) (c κ0)) * S.snorm Nm ≤
            C0 * ((p : ℝ) ^ M)⁻¹ * S.snorm (c κ0) * S.snorm Nm :=
            mul_le_mul_of_nonneg_right (hdlev (hc κ0)) (hnn _)
        _ = _ := by ring
    · rw [hmul _ hcA _ (hdA _ hNmA)]
      calc S.snorm (c κ0) * S.snorm (Y.dA (m + M) Nm) ≤
            S.snorm (c κ0) * (C0 * ((p : ℝ) ^ M)⁻¹ * S.snorm Nm) :=
            mul_le_mul_of_nonneg_left (hdlev hNm_m) (hnn _)
        _ = _ := by ring
  have hX : S.snorm X = ‖S.be (latticeModPowRep S.h M κ0) - y‖ * (S.snorm (c κ0) * S.snorm Nm) := by
    rw [hXdef, snorm_C_mul S _ (hR (Subring.mul_mem _ hcA hNmA)), hmul _ hcA _ hNmA]
  have hXle : S.snorm X ≤ max (S.snorm (X + Wt)) (S.snorm Wt) := by
    have e : X = (X + Wt) - Wt := by ring
    have hWtmem : Wt ∈ S.A (m + M) ⊤ := by
      rw [hWtdef]
      exact Subring.sub_mem _ (Subring.mul_mem _ (hdA _ hcA) hNmA) (Subring.mul_mem _ hcA (hdA _ hNmA))
    calc S.snorm X = S.snorm ((X + Wt) - Wt) := by rw [← e]
      _ ≤ _ := snorm_sub_le S (hR hXWmem) (hR hWtmem)
  have hK : 0 < S.snorm (c κ0) * S.snorm Nm := mul_pos hcpos hNmpos
  refine ⟨latticeModPowRep S.h M κ0, natCast_vector_mem_lat_zero (S := S) _, ?_⟩
  rw [norm_sub_rev]
  have key : ‖S.be (latticeModPowRep S.h M κ0) - y‖ * (S.snorm (c κ0) * S.snorm Nm) ≤
      max (C0 * ((p : ℝ) ^ M)⁻¹) ((p : ℝ) ^ (S.h * M) * ε) * (S.snorm (c κ0) * S.snorm Nm) := by
    rw [← hX]
    refine hXle.trans (max_le ?_ ?_)
    · calc S.snorm (X + Wt) ≤ S.snorm (weightedTwistMean S ζ hζT w E') := hXWt
        _ ≤ (p : ℝ) ^ (S.h * M) * S.snorm E' := hpibd
        _ ≤ (p : ℝ) ^ (S.h * M) * (ε * (S.snorm P * S.snorm Nm)) :=
            mul_le_mul_of_nonneg_left hE'bd (by positivity)
        _ ≤ (p : ℝ) ^ (S.h * M) * (ε * (S.snorm (c κ0) * S.snorm Nm)) := by
            gcongr
        _ = ((p : ℝ) ^ (S.h * M) * ε) * (S.snorm (c κ0) * S.snorm Nm) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hK.le
    · exact hWt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK.le)
  exact le_of_mul_le_mul_right key hK

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters
