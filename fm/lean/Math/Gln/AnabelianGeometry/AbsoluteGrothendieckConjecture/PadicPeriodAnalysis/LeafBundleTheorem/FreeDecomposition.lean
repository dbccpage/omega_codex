import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.ComponentBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyPowerSeries

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem exists_digits_latticeModPowRep_add_smul (j : ℕ) (b : padicRationalSpace p S.h) (hb : b ∈ S.lat 0) :
    ∃ κ : Fin S.h → Fin (p ^ j), ∃ d ∈ S.lat 0, b = latticeModPowRep S.h j κ + ((p : ℚ_[p]) ^ j) • d := by
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => by simpa using hb i
  let x : Fin S.h → ℤ_[p] := fun i => ⟨b i, hb1 i⟩
  have hspec : ∀ i, ∃ y : ℤ_[p], x i - ((x i).appr j : ℤ_[p]) = (p : ℤ_[p]) ^ j * y := by
    intro i
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec j (x i))
    exact ⟨y, by rw [← hy, mul_comm]⟩
  choose y hy using hspec
  refine ⟨fun i => ⟨(x i).appr j, PadicInt.appr_lt _ _⟩, fun i => (y i : ℚ_[p]), fun i => ?_, ?_⟩
  · simpa using PadicInt.norm_le_one (y i)
  · funext i
    have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (hy i)
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at h
    simp only [latticeModPowRep, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hxi : ((x i : ℤ_[p]) : ℚ_[p]) = b i := rfl
    rw [hxi] at h
    linear_combination h

theorem lat_smul_pow {m : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat m) :
    ((p : ℚ_[p]) ^ m) • a ∈ S.lat 0 := by
  intro k
  have hpk : ‖((p : ℚ_[p]) ^ m)‖ = ((p : ℝ) ^ m)⁻¹ := by rw [norm_pow, Padic.norm_p, inv_pow]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hpk, pow_zero]
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [inv_mul_le_iff₀ hp0, mul_one]
  exact ha k

theorem lat_inv_smul {m : ℕ} {d : padicRationalSpace p S.h} (hd : d ∈ S.lat 0) :
    ((p : ℚ_[p]) ^ m)⁻¹ • d ∈ S.lat m := by
  intro k
  have hpk : ‖((p : ℚ_[p]) ^ m)⁻¹‖ = (p : ℝ) ^ m := by rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hpk]
  have hk := hd k
  simp only [pow_zero] at hk
  calc (p : ℝ) ^ m * ‖d k‖ ≤ (p : ℝ) ^ m * 1 :=
        mul_le_mul_of_nonneg_left hk (pow_nonneg (by positivity) _)
    _ = (p : ℝ) ^ m := mul_one _

theorem exists_eq_sum_mono_latticeModPowRep_mul (n j : ℕ) {x : S.Ainf} (hx : x ∈ S.A (n + j) ⊤) :
    ∃ c : (Fin S.h → Fin (p ^ j)) → S.Ainf, (∀ κ, c κ ∈ S.A n ⊤) ∧
      x = ∑ κ, S.mono (((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ) 1 * c κ := by
  classical
  obtain ⟨N, a, f, h, rfl⟩ := exists_eq_sum_fin_mono S (n + j) ⊤ hx
  have hb : ∀ i, ((p : ℚ_[p]) ^ (n + j)) • a i ∈ S.lat 0 := fun i => lat_smul_pow S (h i).1
  choose κ d hd heq using fun i => exists_digits_latticeModPowRep_add_smul S j _ (hb i)
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha : ∀ i, a i = ((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j (κ i) + ((p : ℚ_[p]) ^ n)⁻¹ • d i := by
    intro i
    funext k
    have h1 := congrFun (heq i) k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 ⊢
    have hpn : ((p : ℚ_[p]) ^ (n + j)) ≠ 0 := pow_ne_zero _ hp
    have hpn' : ((p : ℚ_[p]) ^ n) ≠ 0 := pow_ne_zero _ hp
    apply mul_left_cancel₀ hpn
    rw [h1, mul_add, ← mul_assoc, mul_inv_cancel₀ hpn, one_mul, ← mul_assoc, pow_add,
      mul_comm ((p : ℚ_[p]) ^ n) _, mul_inv_cancel_right₀ hpn']
  refine ⟨fun κ0 => ∑ i with κ i = κ0, S.mono (((p : ℚ_[p]) ^ n)⁻¹ • d i) (f i), fun κ0 => ?_, ?_⟩
  · exact Subring.sum_mem _ fun i _ =>
      Subring.subset_closure ⟨_, lat_inv_smul S (hd i), f i, (h i).2, rfl⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := Finset.univ) (fun i _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun κ0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := (Finset.mem_filter.1 hi).2
    rw [mono_mul_mono_eq_mono_add_mul, one_mul, ← h1, ← ha i]

theorem latticeModPowRep_inj (n j : ℕ) (κ κ' : Fin S.h → Fin (p ^ j))
    (h : ((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ - ((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ'
      ∈ S.lat n) : κ = κ' := by
  funext i
  apply Fin.ext
  have hi := h i
  set k : ℤ := ((κ i : ℕ) : ℤ) - ((κ' i : ℕ) : ℤ) with hk
  have hval : (((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ -
      ((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ') i = ((p : ℚ_[p]) ^ (n + j))⁻¹ * (k : ℚ_[p]) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, latticeModPowRep, hk]
    push_cast
    ring
  rw [hval, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at hi
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hk1 : ‖(k : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    rw [pow_add] at hi
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp0 _
    have hpj : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 _
    have h3 : (p : ℝ) ^ j * ‖(k : ℚ_[p])‖ ≤ 1 := by
      have : (p : ℝ) ^ n * ((p : ℝ) ^ j * ‖(k : ℚ_[p])‖) ≤ (p : ℝ) ^ n * 1 := by
        rw [mul_one, ← mul_assoc]; exact hi
      exact le_of_mul_le_mul_left this hpn
    calc ‖(k : ℚ_[p])‖ = ((p : ℝ) ^ j)⁻¹ * ((p : ℝ) ^ j * ‖(k : ℚ_[p])‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpj.ne', one_mul]
      _ ≤ ((p : ℝ) ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpj.le)
      _ = ((p : ℝ) ^ j)⁻¹ := mul_one _
  have hdvd := (Padic.norm_int_le_pow_iff_dvd k j).1 hk1
  have habs : |k| < (p : ℤ) ^ j := by
    have h1 : ((κ i : ℕ) : ℤ) < (p : ℤ) ^ j := by exact_mod_cast (κ i).2
    have h2 : ((κ' i : ℕ) : ℤ) < (p : ℤ) ^ j := by exact_mod_cast (κ' i).2
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd (by exact_mod_cast hdvd) habs
  omega

set_option maxHeartbeats 400000 in
theorem snorm_le_mul_snorm_sum_latticeModPowRep (hW : W4Norm S) (n j : ℕ) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) :
    ∃ C : ℝ, ∀ c : (Fin S.h → Fin (p ^ j)) → S.Ainf, (∀ κ, c κ ∈ S.A n ⊤) →
      ∀ κ, S.snorm (c κ) ≤ C * S.snorm (∑ κ', S.mono (((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ') 1 * c κ') := by
  classical
  have hTnj : S.T ⊆ (S.lat (n + j) : Set (padicRationalSpace p S.h)) := fun t ht => S.lat_mono (Nat.le_add_right n j) (hT ht)
  have hN : (0 : ℝ) < ‖((Nat.card (latticeModSmallSubgroup S (n + j)) : ℕ) : Cp)‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (card_Q_pos S (n + j)).ne')
  refine ⟨‖((Nat.card (latticeModSmallSubgroup S (n + j)) : ℕ) : Cp)‖⁻¹, fun c hc κ0 => ?_⟩
  obtain ⟨hex, -⟩ := componentSpectralBound_thm S hW n hT
  choose s g hsg hdist hceq using fun κ => hex (c κ) (hc κ)
  set a : (Fin S.h → Fin (p ^ j)) → padicRationalSpace p S.h := fun κ => ((p : ℚ_[p]) ^ (n + j))⁻¹ • latticeModPowRep S.h j κ
    with hadef
  set sig : Finset (Σ _ : Fin S.h → Fin (p ^ j), padicRationalSpace p S.h) := Finset.univ.sigma s with hsig
  set e : (Σ _ : Fin S.h → Fin (p ^ j), padicRationalSpace p S.h) → padicRationalSpace p S.h := fun σ => a σ.1 + σ.2 with hedef
  have hamem : ∀ κ, a κ ∈ S.lat (n + j) := fun κ => lat_inv_smul S (natCast_vector_mem_lat_zero (S := S) _)
  have hdistinct : ∀ σ ∈ sig, ∀ τ ∈ sig, e σ - e τ ∈ AddSubgroup.closure S.T → σ = τ := by
    rintro ⟨κ, b⟩ hσ ⟨κ', b'⟩ hτ h
    have hb := (hsg κ b (Finset.mem_sigma.1 hσ).2).1
    have hb' := (hsg κ' b' (Finset.mem_sigma.1 hτ).2).1
    have hT' : e ⟨κ, b⟩ - e ⟨κ', b'⟩ ∈ S.lat n := hT ((mem_closure_T S).1 h)
    have hkk : κ = κ' := by
      apply latticeModPowRep_inj S n j
      have : a κ - a κ' = (e ⟨κ, b⟩ - e ⟨κ', b'⟩) - (b - b') := by simp only [hedef]; abel
      rw [← hadef] at *
      show a κ - a κ' ∈ S.lat n
      rw [this]
      exact sub_mem hT' (sub_mem hb hb')
    subst hkk
    have hbb : b - b' ∈ AddSubgroup.closure S.T := by
      have : b - b' = e ⟨κ, b⟩ - e ⟨κ, b'⟩ := by simp only [hedef]; abel
      rw [this]; exact h
    rw [hdist κ b (Finset.mem_sigma.1 hσ).2 b' (Finset.mem_sigma.1 hτ).2 hbb]
  have hinj : Set.InjOn e sig := by
    intro σ hσ τ hτ h
    exact hdistinct σ hσ τ hτ (by rw [h, sub_self]; exact zero_mem _)
  set F : padicRationalSpace p S.h → S.PS := fun v => ∑ σ ∈ sig with e σ = v, g σ.1 σ.2 with hFdef
  have hFe : ∀ σ ∈ sig, F (e σ) = g σ.1 σ.2 := by
    intro σ hσ
    simp only [hFdef]
    rw [Finset.sum_filter, Finset.sum_eq_single σ]
    · exact if_pos rfl
    · intro τ hτ hne
      rw [if_neg]
      intro h
      exact hne (hinj hτ hσ h)
    · intro h; exact absurd hσ h
  have hx : ∑ κ', S.mono (a κ') 1 * c κ' = ∑ v ∈ sig.image e, S.mono v (F v) := by
    rw [Finset.sum_image hinj]
    rw [hsig, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [hceq κ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [mono_mul_mono_eq_mono_add_mul, one_mul, hFe ⟨κ, b⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hb⟩)]
  have hbound : ∀ b ∈ s κ0, S.gauss (g κ0 b) ≤
      ‖((Nat.card (latticeModSmallSubgroup S (n + j)) : ℕ) : Cp)‖⁻¹ *
        S.snorm (∑ κ', S.mono (a κ') 1 * c κ') := by
    intro b hb
    have hσ : (⟨κ0, b⟩ : Σ _ : Fin S.h → Fin (p ^ j), padicRationalSpace p S.h) ∈ sig :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, hb⟩
    have h1 := norm_card_mul_gauss_le_snorm S hW (n + j) hTnj (sig.image e) F ?_ ?_ (e ⟨κ0, b⟩)
      (Finset.mem_image_of_mem e hσ)
    · rw [hFe _ hσ, ← hx] at h1
      rw [le_inv_mul_iff₀ hN]
      exact h1
    · intro v hv
      obtain ⟨σ, hσ', rfl⟩ := Finset.mem_image.1 hv
      refine ⟨add_mem (hamem σ.1) (S.lat_mono (Nat.le_add_right n j) (hsg σ.1 σ.2 (Finset.mem_sigma.1 hσ').2).1), ?_⟩
      rw [hFe σ hσ']
      exact (hsg σ.1 σ.2 (Finset.mem_sigma.1 hσ').2).2
    · intro v hv w hw hvw
      obtain ⟨σ, hσ', rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨τ, hτ', rfl⟩ := Finset.mem_image.1 hw
      rw [hdistinct σ hσ' τ hτ' hvw]
  rw [hceq κ0]
  refine (hasRestrictedRepresentative_sum_and_snorm_le S (s κ0) _ (fun b hb => hasRep_of_mem S (n := n)
    (Subring.subset_closure ⟨b, (hsg κ0 b hb).1, g κ0 b, (hsg κ0 b hb).2, rfl⟩))
    (mul_nonneg (inv_nonneg.2 hN.le) (snorm_nonneg₂ S _)) fun b hb => ?_).2
  rw [snorm_mono S hW _ (hsg κ0 b hb).2]
  exact hbound b hb

theorem levelExtensionFree_thm : levelExtensionFree S := by
  intro hW n j hT
  exact ⟨fun x hx => exists_eq_sum_mono_latticeModPowRep_mul S n j hx, snorm_le_mul_snorm_sum_latticeModPowRep S hW n j hT⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
