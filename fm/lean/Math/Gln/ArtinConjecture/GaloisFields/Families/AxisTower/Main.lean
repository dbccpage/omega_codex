import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.RadicalPrime
import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.TraceElement
import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.LimitSubfields
import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Chain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.CyclicStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.PrimeDegreeTower
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob)

theorem ArtinGalois.Fam.F10_three.n_join_holds : ArtinGalois.Fam.F10_three.N_join := by
  unfold ArtinGalois.Fam.F10_three.N_join
  intro hPeriodBoundChainProperty hStep _ hUp hI hS hFk hT hG h101
  have hFU := ArtinGalois.Fam.F10_three.pFrobUp_holds
  unfold AxisOpenLocus AllAx
  intro B D c A 𝔊 φ0 𝓕 a hseed Ω _ m L e _ hLim hev
  obtain ⟨k, M, l, hl, hM⟩ := hPeriodBoundChainProperty B D A m L e hev
  have hN : 0 < D.N := by show 0 < B.p; have := B.h7; omega
  have hMle : ∀ i ≤ k, ∀ᶠ n in NatHyperfilter₂, M i n ≤ L m n := fun i hi => by
    filter_upwards [hM] with n hn
    exact hn.2.1 ▸ ArtinGaloisProofs.F10_three.chain_le (fun j hj => (hn.2.2 j hj).1) i k hi le_rfl
  have hgal : ∀ (j : Fin k) (s : Bool), ∃ (w : ℕ → RamanujanSelberg.Pl D.K) (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat) (τ : A.AxisIwasawaAlgebra c), Off D w ∧
      (∀ n, Lies (P n) (w n) ∧ IsFrob D.K (P n) (f n)) ∧
      (∀ᶠ n in NatHyperfilter₂, (B.p : Zb) ∉ P n ∧ f n ∈ Gal (M j n) ∧ f n ∉ Gal (M (j + 1) n) ∧ Ine (P n) ≤ Gal (M (j + 1) n)) ∧
      IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (f n)⁻¹).trace) τ ∧
      if s then ArtinSoluble.Iwasawa.aug _ _ τ ≠ 0 else τ ∉ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical := by
    intro j s
    refine hG B D A c hseed.2.2.1 (M j) (M (j + 1)) (l j) (hl j j.2)
      (ArtinGaloisProofs.F10_three.limField_mono hLim (hMle (j + 1) j.2)) ?_ s
    filter_upwards [hM] with n hn
    have hc := fun i hi => (hn.2.2 i hi).1
    exact ⟨hn.1 ▸ ArtinGaloisProofs.F10_three.chain_le hc 0 j (Nat.zero_le _) j.2.le, hn.2.2 j j.2⟩
  choose w P f τ hOff hPf hev' hτ hcond using hgal
  set hh : Fin k → Bool → 𝓕.TT := fun j s => -(𝓕.FamilyHeckePolynomial (w j s)).coeff 1 with hhdef
  have hα : ∀ j s, a.α (hh j s) = τ j s := fun j s => ArtinGaloisProofs.F10_three.alpha_tr hS a (hOff j s) (hPf j s) (hτ j s)
  refine ⟨∏ j, hh j true, ∏ j, hh j false, ?_, ?_, ?_⟩
  · intro x hx
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    rw [ArtinGaloisProofs.F10_three.seedPoint_eq_augmentation hUp hFk h101 a hseed hx, hα]
    have h1 : ArtinSoluble.Iwasawa.aug _ _ (τ j true) ≠ 0 := by simpa using hcond j true
    intro h0
    exact h1 (Subtype.ext h0)
  · intro hmem
    have hpr := ArtinGaloisProofs.F10_three.rad_prime B c A.dW
    change a.α (∏ j, hh j false) ∈ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical at hmem
    rw [map_prod] at hmem
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    rw [hα] at hj
    have h2 : τ j false ∉ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical := by simpa using hcond j false
    exact h2 hj
  · intro χ x Fs hApp hor
    obtain ⟨s, hs⟩ : ∃ s, ∀ j, x (hh j s) ≠ 0 := by
      rcases hor with h | h
      · rw [map_prod] at h
        exact ⟨true, fun j => Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ _)⟩
      · rw [map_prod] at h
        exact ⟨false, fun j => Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ _)⟩
    obtain ⟨H, C, rfl, hH, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
    have hP := (hFk B D c H C 𝓕.can hH).2 φ0 𝓕
    have happr := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hA : ∀ j, ∃ av : ℕ → Multiset ℂ, (∀ᶠ n in NatHyperfilter₂, SatAt (w j s n) (Fs n) (av n)) ∧
        PolynomialTendsto (fun n => hp B (av n)) ((𝓕.FamilyHeckePolynomial (w j s)).map x) := fun j => happr χ x Fs (w j s) hApp (hOff j s)
    choose av hsat hplim using hA
    have hsum : ∀ j, ∀ᶠ n in NatHyperfilter₂, (av j n).sum ≠ 0 := by
      intro j
      have ht := hplim j 1
      simp only [Polynomial.coeff_map] at ht
      have hne : x ((𝓕.FamilyHeckePolynomial (w j s)).coeff 1) ≠ 0 := by
        intro h0; apply hs j; simp only [hhdef, map_neg, h0, neg_zero]
      filter_upwards [ht.eventually_ne hne] with n hn
      intro h0; apply hn; rw [(ArtinGaloisProofs.F10_three.hp_coeff (B := B) (av j n)).2, h0]; simp
    have hcu : ∀ᶠ n in NatHyperfilter₂, IsAlmostSphericalCuspForm (Fs n) := by
      obtain ⟨fn, hfn, -⟩ := hApp.2.1
      filter_upwards [hfn] with n hn
      exact ⟨hn.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form hn.1⟩
    filter_upwards [hM, Filter.eventually_all.2 hsum, Filter.eventually_all.2 hsat,
      Filter.eventually_all.2 fun j => hev' j s, hcu] with n hMn hsn hsatn hevn hcun
    obtain ⟨hM0, hMk, hstep⟩ := hMn
    have : IsTotallyComplex D.K := ArtinGaloisProofs.CyclicTowerPrimeRefinement.totCx_of_le D.hEK
    suffices hX : ∀ (X : Fld), M k n = X → ∀ [NumberField X], ∃ φ' : RamanujanSelberg.G X D.N → ℂ, IsCuspidalBaseChange₃ (Fs n) φ' from hX (L m n) hMk
    rintro X rfl _
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have hY : ∀ (Y : Fld), D.K = Y → ∀ [NumberField Y], ∃ φ' : RamanujanSelberg.G Y D.N → ℂ, IsCuspidalBaseChange₃ (Fs n) φ' := by
        rintro Y rfl _; exact ⟨Fs n, ArtinGaloisProofs.F10_three.baseChange_self hcun⟩
      exact hY _ hM0.symm
    · have hc := fun j hj => (hstep j hj).1
      have hfd : ∀ i, 1 ≤ i → i ≤ k → FiniteDimensional ℚ (M i n) := fun i h1 h2 => by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact (hc j (by omega)).2.1
      have hle : ∀ i, i ≤ k → D.K ≤ M i n := fun i hi =>
        hM0 ▸ ArtinGaloisProofs.F10_three.chain_le hc 0 i (Nat.zero_le _) hi
      have hreach : ∀ i ≤ k, Reach D.K (M i n) := fun i hi => hM0 ▸ ArtinGaloisProofs.F10_three.chain_reach hc i hi
      have key : ∀ i, 1 ≤ i → i ≤ k → ∀ [NumberField (M i n)], ∃ φ' : RamanujanSelberg.G (M i n) D.N → ℂ, IsCuspidalBaseChange₃ (Fs n) φ' := by
        intro i
        induction i with
        | zero => intro h; omega
        | succ i ih =>
          intro _ h2 _
          have hj : i < k := by omega
          obtain ⟨-, hfi, hfi', hine⟩ := hevn ⟨i, hj⟩
          obtain ⟨hLies, hFrob⟩ := hPf ⟨i, hj⟩ s n
          have hcyc := hc i hj
          rcases Nat.eq_zero_or_pos i with hi0 | hipos
          · subst hi0
            have hcyc' : ArtinGalois.Data.CycExt (l 0) D.K (M 1 n) := hM0 ▸ hcyc
            have hf0 : f ⟨0, hj⟩ s n ∈ Gal D.K := hM0 ▸ hfi
            exact hStep hI D.K (M 1 n) (l 0) (hl 0 hj) hcyc' D.N hN (Fs n) hcun (w ⟨0, hj⟩ s n) (P ⟨0, hj⟩ s n)
              (f ⟨0, hj⟩ s n) (av ⟨0, hj⟩ n) hLies hFrob hf0 hfi' hine (hsatn ⟨0, hj⟩) (hsn ⟨0, hj⟩)
          · have : NumberField (M i n) := ArtinGaloisProofs.F8T_tower.numberField_of (hfd i hipos hj.le)
            obtain ⟨φi, hφi⟩ := ih hipos hj.le
            have : IsTotallyComplex (M i n) := ArtinGaloisProofs.F8T_tower.isTotallyComplex_of_le₉ (hle i hj.le)
            obtain ⟨u, hu1, hu2, hu3⟩ := hFU D.K (M i n) (hle i hj.le) (w ⟨i, hj⟩ s n) (P ⟨i, hj⟩ s n)
              (f ⟨i, hj⟩ s n) hLies hFrob hfi
            have hsu : SatAt u φi (av ⟨i, hj⟩ n) := by
              have := (hT B D.K (M i n) D.N hN (hreach i hj.le) (Fs n) φi hφi).1 u (w ⟨i, hj⟩ s n) 1
                (av ⟨i, hj⟩ n) hu3 (hsatn ⟨i, hj⟩)
              simpa using this
            obtain ⟨φ', hφ'⟩ := hStep hI (M i n) (M (i + 1) n) (l i) (hl i hj) hcyc D.N hN φi ⟨hφi.2.1, hφi.2.2.2.1⟩ u
              (P ⟨i, hj⟩ s n) (f ⟨i, hj⟩ s n) (av ⟨i, hj⟩ n) hu1 hu2 hfi hfi' hine hsu (hsn ⟨i, hj⟩)
            exact ⟨φ', ArtinGaloisProofs.DescendedBaseChange.baseChange_trans₄ (hle i hj.le) hcyc.1 hφi hφ'⟩
      have := ArtinGaloisProofs.F8T_tower.numberField_of (hfd k hkpos le_rfl)
      exact key k hkpos le_rfl
