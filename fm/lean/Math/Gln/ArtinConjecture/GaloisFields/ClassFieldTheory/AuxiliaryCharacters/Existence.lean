import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.ComponentCount
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_chars
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL ArtinGalois.InducedDatumApproximation
open ArtinGaloisProofs.AutomorphicInductionCharacters (ae_refl ae_symm ae_trans ae_mul)
open ArtinGaloisProofs.BaseChangeFibres (HasPowerSaving pair_symm pair_left pair_right pair_sum hasPowerSaving_formDatum hasPowerSaving_res hasPowerSaving_ind hasPowerSaving_sum conv_form conv_sum)
open ArtinGaloisProofs.e_r1 (sph_one)

theorem chars_of (hM : Main) (hB : Base) (hMk : Markers) (hFl : ArtinGalois.EL.PrescribedLocalFields) : Chars := by
  intro F K _ _ _ _ _
  have hk := hB.hk
  have hNP := hB.nearPar
  obtain ⟨D⟩ := (hB.mackey F K K).1
  obtain ⟨c₀, hA, hb, hu⟩ := exists_diag D
  have D2 : ∀ c c' : Fin D.r, letI := algF D c; letI := algF D c'; Dec F (D.M c) (D.M c') := fun c c' => by
    letI := algF D c; letI := algF D c'
    exact Classical.choice (hB.mackey F (D.M c) (D.M c')).1
  let L : DworkFamily.St.Fld := (⨆ c, D.M c) ⊔ ⨆ c, ⨆ c', ⨆ n,
    (letI := algF D c; letI := algF D c'; (D2 c c').M n)
  haveI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hle1 : ∀ c, D.M c ≤ L := fun c => (le_iSup (fun c => D.M c) c).trans le_sup_left
  have hle2 : ∀ c c' n, (letI := algF D c; letI := algF D c'; (D2 c c').M n) ≤ L := fun c c' n =>
    (le_iSup_of_le c (le_iSup_of_le c' (le_iSup_of_le n le_rfl))).trans le_sup_right
  obtain ⟨ℓ, hℓm, hℓp⟩ : ∃ ℓ : ℕ → ℕ, StrictMono ℓ ∧ ∀ i, (ℓ i).Prime ∧ ArtinGalois.FieldTowers.SplitsCompletely (ℓ i) L :=
    ⟨_, Nat.nth_strictMono (hFl.2 L), Nat.nth_mem_of_infinite (hFl.2 L)⟩
  have hp : ∀ i, (ℓ i).Prime := fun i => (hℓp i).1
  have hSL : ∀ i, Spl (ℓ i) L := fun i P hP => (hℓp i).2 P hP
  have hSc : ∀ i c, Spl (ℓ i) (D.M c) := fun i c => spl_fld (hle1 c) (hSL i)
  have hSn : ∀ i c c' n, (letI := algF D c; letI := algF D c'; Spl (ℓ i) ((D2 c c').M n)) := fun i c c' n => by
    letI := algF D c; letI := algF D c'
    exact spl_fld (hle2 c c' n) (hSL i)
  obtain ⟨η, w, hηw⟩ := exists_marks (B := K) hMk ℓ hp
  refine ⟨η, fun i => ⟨(hηw i).2.1, (hηw i).2.2.1⟩, ?_⟩
  intro χ χ' hχ hχ'
  have hχn : χ.n = 1 := hχ.1
  have hχ'n : χ'.n = 1 := hχ'.1
  have hηn : ∀ i, (η i).n = 1 := fun i => (hηw i).2.1.1
  obtain ⟨χ'', hχ''n, h''⟩ := dual_form hB χ' hχ'n
  obtain ⟨i₁, hi₁⟩ := eventually_unr hM hNP hℓm hp χ (sph_one hk χ hχn)
  obtain ⟨i₂, hi₂⟩ := eventually_unr hM hNP hℓm hp χ'' (sph_one hk χ'' hχ''n)
  choose g hgn hg using fun i => twist_form hB χ (η i) hχn (hηn i)
  choose B hBn hBB using fun i => twist_form hB χ'' (η i) hχ''n (hηn i)
  have unr_gB : ∀ i p, max i₁ i₂ ≤ p → p ≤ i → ∀ u : RamanujanSelberg.Pl K, (ℓ p : 𝓞 K) ∈ u.asIdeal → u ≠ w i →
      Unr u (g i).φ ∧ Unr u (B i).φ := by
    intro i p hpp hpi u hu hne
    have hηu : Unr u (η i).φ := (hηw i).2.2.2.2 u ⟨p, hpi, hu⟩ hne
    exact ⟨(unr_prod hM hB χ (g i) (η i) hχn (hgn i) (hηn i) (hg i) u
        (hi₁ p (le_of_max_le_left hpp) u hu)).2 hηu,
      (unr_prod hM hB χ'' (B i) (η i) hχ''n (hBn i) (hηn i) (hBB i) u
        (hi₂ p (le_of_max_le_right hpp) u hu)).2 hηu⟩
  have ram_gB : ∀ i, max i₁ i₂ ≤ i → ¬ Unr (w i) (g i).φ ∧ ¬ Unr (w i) (B i).φ := by
    intro i hi
    have hw := (hηw i).1
    exact ⟨fun h => (hηw i).2.2.2.1 ((unr_prod hM hB χ (g i) (η i) hχn (hgn i) (hηn i) (hg i) (w i)
        (hi₁ i (le_of_max_le_left hi) _ hw)).1 h),
      fun h => (hηw i).2.2.2.1 ((unr_prod hM hB χ'' (B i) (η i) hχ''n (hBn i) (hηn i) (hBB i) (w i)
        (hi₂ i (le_of_max_le_right hi) _ hw)).1 h)⟩
  choose G hGn hGae hGunr using fun i (c : Fin D.r) => comp_form hM hB D c (B i) (g i) (hBn i) (hgn i)
  have ramG : ∀ i, max i₁ i₂ ≤ i → ∀ c, c ≠ c₀ →
      ∃ Q : RamanujanSelberg.Pl (D.M c), (ℓ i : 𝓞 (D.M c)) ∈ Q.asIdeal ∧ ¬ Unr Q (G i c).φ := by
    intro i hi c hc
    have hc' : A1 D c ≠ A2 D c := fun e => hc (hu c e)
    obtain ⟨Q, hQ⟩ := (letI := D.a₁ c; exists_over (K := D.M c) (w i))
    have hQℓ : (ℓ i : 𝓞 (D.M c)) ∈ Q.asIdeal := by
      letI := D.a₁ c
      exact (mem_under _ Q).1 (hQ ▸ (hηw i).1)
    have hne := under_ne hM D hc' (hSc i c) Q hQℓ
    have q1 : (letI := D.a₁ c; Q.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ Q.asIdeal.inertiaDeg (𝓞 K) = 1) := by
      letI := D.a₁ c
      exact spl_rel (hSc i c) Q hQℓ
    have q2 : (letI := D.a₂ c; Q.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ Q.asIdeal.inertiaDeg (𝓞 K) = 1) := by
      letI := D.a₂ c
      exact spl_rel (hSc i c) Q hQℓ
    have hu2 : Unr (letI := D.a₂ c; Q.under (𝓞 K)) (g i).φ := by
      refine (unr_gB i i hi le_rfl _ ?_ fun e => hne (hQ.trans e.symm)).1
      letI := D.a₂ c
      exact (mem_under _ Q).2 hQℓ
    refine ⟨Q, hQℓ, fun hG => ?_⟩
    have h1 := ((hGunr i c Q q1 q2).2 hu2).1 hG
    rw [hQ] at h1
    exact (ram_gB i hi).2 h1
  have unrG : ∀ i p, max i₁ i₂ ≤ p → p < i → ∀ c (Q : RamanujanSelberg.Pl (D.M c)), (ℓ p : 𝓞 (D.M c)) ∈ Q.asIdeal →
      Unr Q (G i c).φ := by
    intro i p hpp hpi c Q hQ
    have q1 : (letI := D.a₁ c; Q.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ Q.asIdeal.inertiaDeg (𝓞 K) = 1) := by
      letI := D.a₁ c
      exact spl_rel (hSc p c) Q hQ
    have q2 : (letI := D.a₂ c; Q.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ Q.asIdeal.inertiaDeg (𝓞 K) = 1) := by
      letI := D.a₂ c
      exact spl_rel (hSc p c) Q hQ
    have u1 : (ℓ p : 𝓞 K) ∈ (letI := D.a₁ c; Q.under (𝓞 K)).asIdeal := by
      letI := D.a₁ c
      exact (mem_under _ Q).2 hQ
    have u2 : (ℓ p : 𝓞 K) ∈ (letI := D.a₂ c; Q.under (𝓞 K)).asIdeal := by
      letI := D.a₂ c
      exact (mem_under _ Q).2 hQ
    have hw := (hηw i).1
    have n1 : (letI := D.a₁ c; Q.under (𝓞 K)) ≠ w i := fun e =>
      hpi.ne (sub_one hℓm hp (w i) (show (ℓ p : 𝓞 K) ∈ (w i).asIdeal from e ▸ u1) hw)
    have n2 : (letI := D.a₂ c; Q.under (𝓞 K)) ≠ w i := fun e =>
      hpi.ne (sub_one hℓm hp (w i) (show (ℓ p : 𝓞 K) ∈ (w i).asIdeal from e ▸ u2) hw)
    exact ((hGunr i c Q q1 q2).1 (unr_gB i p hpp hpi.le _ u1 n1).2).2 (unr_gB i p hpp hpi.le _ u2 n2).1
  refine ⟨max i₁ i₂, ?_, ?_⟩
  ·
    intro i hi
    have hc : ∀ c, RestrictionsAgreeOnComponent D (g i) (g i) c ↔ c = c₀ := restrictionsAgreeOnComponent_self_iff hM hB D c₀ hA hu (hSc i) (g i) (hgn i)
      (w i) (hηw i).1 (ram_gB i hi).1 fun u hu hne => (unr_gB i i hi le_rfl u hu hne).1
    have p := pair_ind' hM hB D (g i) (g i) (hgn i) (hgn i)
    have hsum : (∑ c, if RestrictionsAgreeOnComponent D (g i) (g i) c then (1 : ℂ) else 0) = 1 := by
      simp only [hc]
      simp
    rw [hsum] at p
    have hae : EqAtAlmostAllPlaces (ind F (cuspFormDatum (g i))) (ind F (cuspFormDatum χ * cuspFormDatum (η i))) := ArtinGaloisProofs.AutomorphicInductionCharacters.ind_ae (hg i)
    have Gg : HasPowerSaving (ind F (cuspFormDatum (g i))) := hasPowerSaving_ind (hasPowerSaving_formDatum hM.lrs _ (sph_one hk _ (hgn i)))
    have Gc : HasPowerSaving (ind F (cuspFormDatum χ * cuspFormDatum (η i))) := gb_of_bounded fun v m =>
      ArtinGaloisProofs.AutomorphicInductionCharacters.ind_le zero_le_one (fun w m => (ArtinGaloisProofs.AutomorphicInductionCharacters.char_mul hk χ (η i) hχn (hηn i) w m).1) v m
    exact pair_right (pair_left p hae Gg Gc Gg) hae Gc Gg Gc
  · intro r hr i hi j hj
    let S : ℕ → Dat F := fun i v m => ∑ c : {c // c ≠ c₀}, InducedComponentDatum D c (cuspFormDatum (G i c)) v m
    have hrS : ∀ i, EqAtAlmostAllPlaces (r i) (S i) := fun i => by
      rw [hr i]
      exact r_ae hB D c₀ hA hb χ χ' χ'' (η i) (g i) (B i) h'' (hηw i).2.2.1 (hg i) (hBB i) (G i) (hGae i)
    let kk : ℕ → ℕ → {c // c ≠ c₀} → {c // c ≠ c₀} → ℕ := fun i j c c' =>
      letI := algF D c.1; letI := algF D c'.1
      ∑ n, if RestrictionsAgreeOnComponent (D2 c'.1 c.1) (G j c'.1) (G i c.1) n then 1 else 0
    have hpair : ∀ i j c c', Pair (InducedComponentDatum D c.1 (cuspFormDatum (G i c.1))) (InducedComponentDatum D c'.1 (cuspFormDatum (G j c'.1))) (kk i j c c') := by
      intro i j c c'
      letI := algF D c.1; letI := algF D c'.1
      have := pair_ind' hM hB (D2 c'.1 c.1) (G j c'.1) (G i c.1) (hGn j c'.1) (hGn i c.1)
      have e : ((kk i j c c' : ℕ) : ℂ) = ∑ n, if RestrictionsAgreeOnComponent (D2 c'.1 c.1) (G j c'.1) (G i c.1) n then (1 : ℂ) else 0 := by
        show ((∑ n, (if RestrictionsAgreeOnComponent (D2 c'.1 c.1) (G j c'.1) (G i c.1) n then 1 else 0 : ℕ) : ℕ) : ℂ) = _
        push_cast
        rfl
      rw [e]
      exact this
    have hconv : ∀ i (c : {c // c ≠ c₀}), Conv (InducedComponentDatum D c.1 (cuspFormDatum (G i c.1))) := fun i c => by
      letI := algF D c.1
      exact conv_ind (conv_form hM.orth (sph_one hk _ (hGn i c.1)))
    have hPS : ∀ i j, Pair (S i) (S j) ((∑ c, ∑ c', kk i j c c' : ℕ) : ℂ) := fun i j =>
      pair_sum_sum (hconv i) (hconv j) (hpair i j)
    have GS : ∀ i, HasPowerSaving (S i) := fun i => hasPowerSaving_sum fun c => by
      letI := algF D c.1
      exact hasPowerSaving_ind (hasPowerSaving_formDatum hM.lrs _ (sph_one hk _ (hGn i c.1)))
    have Gr : ∀ i, HasPowerSaving (r i) := fun i => by
      refine gb_of_bounded (C := (Module.finrank F K : ℝ) * Module.finrank F K + Module.finrank F K) fun v m => ?_
      rw [hr i]
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.star_apply]
      have b1 := ArtinGaloisProofs.AutomorphicInductionCharacters.ind_le zero_le_one
        (fun w m => (ArtinGaloisProofs.AutomorphicInductionCharacters.char_mul hk χ (η i) hχn (hηn i) w m).1) v m
      have b2 := ArtinGaloisProofs.AutomorphicInductionCharacters.ind_le zero_le_one
        (fun w m => (ArtinGaloisProofs.AutomorphicInductionCharacters.char_mul hk χ' (η i) hχ'n (hηn i) w m).1) v m
      have b3 := ArtinGaloisProofs.AutomorphicInductionCharacters.ind_le zero_le_one
        (fun w m => (ArtinGaloisProofs.AutomorphicInductionCharacters.char_mul hk χ χ' hχn hχ'n w m).2) v m
      rw [one_mul] at b1 b2 b3
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_star]
      exact add_le_add (mul_le_mul b1 b2 (norm_nonneg _) (Nat.cast_nonneg _)) b3
    refine ⟨∑ c, ∑ c', kk i j c c', ?_, ?_, ?_⟩
    · exact pair_right (pair_left (hPS i j) (ae_symm (hrS i)) (GS i) (Gr i) (GS j)) (ae_symm (hrS j))
        (Gr i) (GS j) (Gr j)
    · refine count_le D c₀ D2 (kk i j) fun c c' => ?_
      simp only [kk]
      letI := algF D c.1; letI := algF D c'.1
      refine (Finset.sum_le_sum (g := fun _ => 1) fun n _ => ?_).trans (le_of_eq (by simp))
      · exact (show (if RestrictionsAgreeOnComponent (D2 c'.1 c.1) (G j c'.1) (G i c.1) n then 1 else 0) ≤ 1 by split_ifs <;> simp)
    · intro hij
      have hz : ∀ c c', kk i j c c' = 0 := by
        intro c c'
        simp only [kk]
        letI := algF D c.1; letI := algF D c'.1
        refine Finset.sum_eq_zero fun n _ => if_neg ?_
        rcases lt_or_gt_of_ne hij with h | h
        · obtain ⟨Q, hQ, hram⟩ := ramG i hi c.1 c.2
          exact not_near_r hM hB (D2 c'.1 c.1) (G j c'.1) (G i c.1) (hGn j c'.1) (hGn i c.1) n
            (hSn i c'.1 c.1 n) Q hQ hram fun Q' hQ' => unrG j i hi h c'.1 Q' hQ'
        · obtain ⟨Q, hQ, hram⟩ := ramG j hj c'.1 c'.2
          exact not_near_l hM hB (D2 c'.1 c.1) (G j c'.1) (G i c.1) (hGn j c'.1) (hGn i c.1) n
            (hSn j c'.1 c.1 n) Q hQ hram fun Q' hQ' => unrG i j hj h c.1 Q' hQ'
      simp [hz]
end ArtinGaloisProofs.e_chars
