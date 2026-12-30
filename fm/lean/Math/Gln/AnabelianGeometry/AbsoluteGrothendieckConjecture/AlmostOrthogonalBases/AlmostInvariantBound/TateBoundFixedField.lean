import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.TateBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FixedFieldFinite

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem norm_prod_sub_prod_mul_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → Cp) {r δ : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (ha : ∀ z ∈ s, ‖a z‖ = r) (hb : ∀ z ∈ s, ‖b z‖ = r)
    (hab : ∀ z ∈ s, ‖a z - b z‖ ≤ δ) :
    ‖∏ z ∈ s, a z - ∏ z ∈ s, b z‖ * r ≤ δ * r ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp; positivity
  | insert z s hz ih =>
    have ih' := ih (fun w hw => ha w (Finset.mem_insert_of_mem hw))
      (fun w hw => hb w (Finset.mem_insert_of_mem hw)) (fun w hw => hab w (Finset.mem_insert_of_mem hw))
    rw [Finset.prod_insert hz, Finset.prod_insert hz, Finset.card_insert_of_notMem hz]
    have e : a z * ∏ w ∈ s, a w - b z * ∏ w ∈ s, b w =
        a z * (∏ w ∈ s, a w - ∏ w ∈ s, b w) + (a z - b z) * ∏ w ∈ s, b w := by ring
    have hB : ‖∏ w ∈ s, b w‖ = r ^ s.card := by
      rw [norm_prod, Finset.prod_congr rfl fun w hw => hb w (Finset.mem_insert_of_mem hw),
        Finset.prod_const]
    rw [e]
    have h1 := IsUltrametricDist.norm_add_le_max (a z * (∏ w ∈ s, a w - ∏ w ∈ s, b w))
      ((a z - b z) * ∏ w ∈ s, b w)
    rw [norm_mul, norm_mul, ha z (Finset.mem_insert_self _ _), hB] at h1
    have hz1 := hab z (Finset.mem_insert_self _ _)
    calc _ ≤ max (r * ‖∏ w ∈ s, a w - ∏ w ∈ s, b w‖) (‖a z - b z‖ * r ^ s.card) * r :=
          mul_le_mul_of_nonneg_right h1 hr
      _ = max (r * (‖∏ w ∈ s, a w - ∏ w ∈ s, b w‖ * r)) (‖a z - b z‖ * r ^ s.card * r) := by
          rw [max_mul_of_nonneg _ _ hr]; ring_nf
      _ ≤ δ * r ^ (s.card + 1) := by
          refine max_le ?_ ?_
          · calc r * (‖∏ w ∈ s, a w - ∏ w ∈ s, b w‖ * r) ≤ r * (δ * r ^ s.card) :=
                  mul_le_mul_of_nonneg_left ih' hr
              _ = δ * r ^ (s.card + 1) := by ring
          · calc ‖a z - b z‖ * r ^ s.card * r ≤ δ * r ^ s.card * r := by gcongr
              _ = δ * r ^ (s.card + 1) := by ring

theorem tateBoundOnField_mono (S : W4Base p Cp G) {F : Subfield Cp} {H : Subgroup G} {i : ℕ} {c c' : ℝ}
    (h : tateBoundOnField S F H i c) (hcc : c ≤ c') : tateBoundOnField S F H i c' := by
  intro ν x hx δ hδ
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 1 H.one_mem (trivialAtLevel_one S ν))
  refine (h ν x hx δ hδ).trans (mul_le_mul_of_nonneg_right ?_ hδ0)
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

theorem trivialAtLevel_conj (S : W4Base p Cp G) {ν : ℕ} {σ τ : G} (hτ : τ ∈ S.De)
    (h : trivialAtLevel S ν σ) : trivialAtLevel S ν (τ⁻¹ * σ * τ) := by
  have hρ : latticeRepresentation S τ = 1 := latticeRepresentation_eq_one_of_fixes S τ hτ
  have hρi : latticeRepresentation S τ⁻¹ = 1 := by rw [map_inv, hρ, inv_one]
  have hχ : S.chi τ = 1 := S.chi_eq_one_of_fixes τ hτ
  refine ⟨fun v j => ?_, ?_⟩
  · rw [map_mul, map_mul, hρ, hρi, one_mul, mul_one]; exact h.1 v j
  · rw [map_mul, map_mul, hχ, map_inv, hχ, inv_one, one_mul, mul_one]; exact h.2

theorem exists_tateBoundOnField_fix (S : W4Base p Cp G) (hB : admissibleBase S) (hTBi : tateBoundCyclotomicPow S)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (i : ℕ) (hi : 1 ≤ i) :
    ∃ cT : ℝ, tateBoundOnField S (S.fix H) H i cT := by
  classical
  haveI := S.G_compact
  haveI : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set H0 := H.normalCore with hyp171
  have hH0open : IsOpen (H0 : Set G) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (Subgroup.isClosed_of_isOpen H hH))
  have hH0le : H0 ≤ H := H.normalCore_le
  have hH0n : H0.Normal := H.normalCore_normal
  set M := Nat.card (G ⧸ H) with hM
  have hex : ∀ m : ℕ, ∃ c : ℝ, tateBoundOnField S S.F' H0 (i * (m + 1)) c := fun m =>
    exists_tateBoundOnField_of_tateBoundCyclotomicPow S hB hTBi H0 hH0open (i * (m + 1)) (by nlinarith)
  choose c hc using hex
  set cT := ∑ m ∈ Finset.range M, |c m| with hcT
  have hcle : ∀ m < M, c m ≤ cT := fun m hm =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |c m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hm))
  have hcT0 : 0 ≤ cT := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨cT, fun ν x hx δ hδ => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 1 H.one_mem (trivialAtLevel_one S ν))
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; exact mul_nonneg (Real.rpow_pos_of_pos hp0 _).le hδ0
  obtain ⟨O, hO1, hO2, hOc⟩ := exists_finite_orbit_card_le_index S H hH x hx
  have hxO : x ∈ O := by simpa using hO1 1 S.De.one_mem
  obtain ⟨k, hk⟩ : ∃ k, O.card = k + 1 := ⟨O.card - 1, by
    have := Finset.card_pos.mpr ⟨x, hxO⟩; omega⟩
  have hkM : k < M := by have := hOc; omega
  set N := ∏ z ∈ O, z with hN
  have hnormz : ∀ z ∈ O, ‖z‖ = ‖x‖ := by
    intro z hz; obtain ⟨τ, -, rfl⟩ := hO2 z hz; exact S.isom τ x
  have hNnorm : ‖N‖ = ‖x‖ ^ (k + 1) := by
    rw [hN, norm_prod, Finset.prod_congr rfl hnormz, Finset.prod_const, hk]
  have hNF : N ∈ S.F' := by
    apply axSenTateForBase_thm S
    intro τ hτ
    have hinj : Set.InjOn (fun z : Cp => τ • z) O := fun a _ b _ h => smul_left_cancel τ h
    have himg : O.image (fun z : Cp => τ • z) = O := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨σ, hσ, rfl⟩ := hO2 z hz
        rw [← mul_smul]
        exact hO1 _ (S.De.mul_mem hτ hσ)
      · rw [Finset.card_image_of_injOn hinj]
    rw [hN, Finset.smul_prod']
    conv_rhs => rw [← himg]
    rw [Finset.prod_image hinj]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hdefN : ∀ σ ∈ H0, trivialAtLevel S ν σ →
      ‖S.ι (S.chi σ : ℤ_[p]) ^ (i * (k + 1)) * σ • N - N‖ ≤ δ * ‖x‖ ^ k := by
    intro σ hσ hl
    set lam := S.ι (S.chi σ : ℤ_[p]) ^ i with hlam
    have hlamn : ‖lam‖ = 1 := by rw [hlam, norm_pow, iota_unit, one_pow]
    have hz : ∀ z ∈ O, ‖lam * σ • z - z‖ ≤ δ := by
      intro z hz
      obtain ⟨τ, hτ, rfl⟩ := hO2 z hz
      have hσ' : τ⁻¹ * σ * τ ∈ H := hH0le (by
        have := hH0n.conj_mem σ hσ τ⁻¹; rwa [inv_inv] at this)
      have hl' := trivialAtLevel_conj S hτ hl
      have h1 := hδ _ hσ' hl'
      have hχ : S.chi (τ⁻¹ * σ * τ) = S.chi σ := by
        rw [map_mul, map_mul, S.chi_eq_one_of_fixes τ hτ, map_inv, S.chi_eq_one_of_fixes τ hτ, inv_one, one_mul, mul_one]
      rw [hχ] at h1
      have hτlam : τ • lam = lam := by rw [hlam, smul_pow', smul_iota_padicInt]
      have e1 : τ • ((τ⁻¹ * σ * τ) • x) = σ • (τ • x) := by
        rw [← mul_smul, ← mul_smul]; congr 1; group
      have e : lam * σ • (τ • x) - τ • x = τ • (lam * (τ⁻¹ * σ * τ) • x - x) := by
        rw [smul_sub, smul_mul', hτlam, e1]
      rw [e, S.isom]; exact h1
    have hprod := norm_prod_sub_prod_mul_le O (fun z => lam * σ • z) (fun z => z) (norm_nonneg x) hδ0
      (fun z hz => by rw [norm_mul, hlamn, one_mul, S.isom, hnormz z hz]) hnormz hz
    have hfac : ∏ z ∈ O, lam * σ • z = S.ι (S.chi σ : ℤ_[p]) ^ (i * (k + 1)) * σ • N := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hN, Finset.smul_prod', hlam, ← pow_mul, hk]
    rw [hfac, hk, pow_succ, ← mul_assoc] at hprod
    exact le_of_mul_le_mul_right hprod hxpos
  have hbd := (tateBoundOnField_mono S (hc k) (hcle k hkM)) ν N hNF _ hdefN
  rw [hNnorm, pow_succ] at hbd
  have hpos : 0 < ‖x‖ ^ k := pow_pos hxpos _
  have : ‖x‖ ^ k * ‖x‖ ≤ ‖x‖ ^ k * ((p : ℝ) ^ ((ν : ℝ) + cT) * δ) := by
    calc _ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * (δ * ‖x‖ ^ k) := hbd
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hpos

end

end AbsoluteGrothendieck.UniformSenBounds.Core
