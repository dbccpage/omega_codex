import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.RotationCase
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)
open ArtinGalois.Fam

theorem ArtinGalois.Fam.AugmentationLimit.n_join_holds : ArtinGalois.Fam.AugmentationLimit.N_join := by
  unfold ArtinGalois.Fam.AugmentationLimit.N_join
  intro hRad hDed
  unfold ArtinGalois.Fam.F10_gal.Core
  intro _ _hIns hO hS h0 _h2 B D A c hc L1 L2 l hl hLim hev s
  have hK : ∀ᶠ n in NatHyperfilter₂, D.K ≤ L1 n := hev.mono fun n h => h.1
  by_cases hA : ∀ᶠ n in NatHyperfilter₂, ∃ g ∈ Gal (L1 n), g ∉ Gal (L2 n) ∧ A.ω g = -1
  · exact ArtinGaloisProofs.AugmentationLimit.caseA A hO hS hc hK hA s
  have hB : ∀ᶠ n in NatHyperfilter₂, ∀ g ∈ Gal (L1 n), g ∉ Gal (L2 n) → A.ω g = 1 := by
    have hn : ∀ᶠ n in NatHyperfilter₂, ¬ ∃ g ∈ Gal (L1 n), g ∉ Gal (L2 n) ∧ A.ω g = -1 := Ultrafilter.eventually_not.2 hA
    filter_upwards [hn] with n hn g hg hg2
    rcases A.ωpm g with e | e
    · exact e
    · exact absurd ⟨g, hg, hg2, e⟩ hn
  have hex : ∀ᶠ n in NatHyperfilter₂, ∃ g ∈ Gal (L1 n), g ∉ Gal (L2 n) ∧ g ∈ Gal A.TildeCompositumField := by
    filter_upwards [hev, hB] with n hn hb
    exact ArtinGaloisProofs.AugmentationLimit.exists_mem_gal_notMem_mem_gal_Kt A hl hn.1 hn.2.1 hn.2.2 hb
  let σ : ℕ → AbsGaloisRat := fun n => if h : ∃ g ∈ Gal (L1 n), g ∉ Gal (L2 n) ∧ g ∈ Gal A.TildeCompositumField then h.choose else 1
  have hσK : ∀ n, σ n ∈ Gal A.TildeCompositumField := by
    intro n
    simp only [σ]
    split_ifs with h
    · exact h.choose_spec.2.2
    · exact one_mem _
  have hσ : ∀ᶠ n in NatHyperfilter₂, σ n ∈ Gal (L1 n) ∧ σ n ∉ Gal (L2 n) := by
    filter_upwards [hex] with n hn
    have e : σ n = hn.choose := dif_pos hn
    rw [e]
    exact ⟨hn.choose_spec.1, hn.choose_spec.2.1⟩
  obtain ⟨N, hNfd, hKN, b, hpow⟩ := ArtinGaloisProofs.AugmentationLimit.exists_eventually_pow_mem_gal (D := D) hLim
  have he : 0 < B.p ^ b := pow_pos B.fp.out.pos b
  have hkeep : ∀ᶠ n in NatHyperfilter₂, ∀ h ∈ Gal N, σ n * (h ^ B.p ^ b)⁻¹ ∈ Gal (L1 n) ∧
      σ n * (h ^ B.p ^ b)⁻¹ ∉ Gal (L2 n) := by
    filter_upwards [hσ, hpow, hev] with n hs hp hv h hh
    have h2 : (h ^ B.p ^ b)⁻¹ ∈ Gal (L2 n) := inv_mem (hp h hh)
    have h21 : Gal (L2 n) ≤ Gal (L1 n) := ArtinGaloisProofs.F8E_8a.gal_mono hv.2.1.1
    refine ⟨mul_mem hs.1 (h21 h2), fun hm => hs.2 ?_⟩
    have := mul_mem hm (inv_mem h2)
    rwa [mul_inv_cancel_right] at this
  cases s
  · obtain ⟨i0, m0, hsep⟩ := ArtinGaloisProofs.AugmentationLimit.choose_sep A h0 N hNfd (B.p ^ b) he
    have hh : ∀ n, ∃ h ∈ Gal N ⊓ Gal A.TildeCompositumField, Function.Injective fun x =>
        PadicInt.toZModPow m0 (A.xj x (σ n * (h ^ B.p ^ b)⁻¹)⁻¹ i0) := fun n => hsep (σ n) (hσK n)
    choose hn hmem hinj using hh
    let g : ℕ → AbsGaloisRat := fun n => σ n * (hn n ^ B.p ^ b)⁻¹
    have hgK : ∀ n, (g n)⁻¹ ∈ Gal A.TildeCompositumField := fun n =>
      inv_mem (mul_mem (hσK n) (inv_mem (pow_mem (hmem n).2 _)))
    obtain ⟨τ, hτ⟩ := ArtinGaloisProofs.AugmentationLimit.exists_lim A hS (fun n => (A.InducedAxisMatrix c (g n)⁻¹).trace)
    refine ⟨g, τ, ?_, hτ, ?_⟩
    · filter_upwards [hkeep] with n hk
      exact hk _ (hmem n).1
    · show τ ∉ _
      obtain ⟨_, hunit, hp⟩ := ArtinGaloisProofs.AugmentationLimit.p_max hO c
      have hrew : (fun n => (A.InducedAxisMatrix c (g n)⁻¹).trace) = fun n => ∑ x, algebraMap c.O (A.AxisIwasawaAlgebra c)
          (A.psiIntegral c (ArtinGaloisProofs.AugmentationLimit.cj A x (g n)⁻¹)) * ArtinSoluble.Iwasawa.of c.O (A.xi (ArtinGaloisProofs.AugmentationLimit.cj A x (g n)⁻¹)) :=
        funext fun n => ArtinGaloisProofs.AugmentationLimit.trace_induced_eq_sum A (hgK n)
      rw [hrew] at hτ
      have : Nonempty (Fin B.p) := ⟨⟨0, by have := B.h7; omega⟩⟩
      refine hRad B.p A.dW c.O (IsLocalRing.maximalIdeal c.O) (IsLocalRing.maximalIdeal.isMaximal c.O) hp (Fin B.p)
        i0 m0 (fun n x => A.psiIntegral c (ArtinGaloisProofs.AugmentationLimit.cj A x (g n)⁻¹))
        (fun n x => A.xi (ArtinGaloisProofs.AugmentationLimit.cj A x (g n)⁻¹)) τ ?_ ?_ hτ
      · intro n x
        have hm : ArtinGaloisProofs.AugmentationLimit.cj A x (g n)⁻¹ ∈ Gal (D.kF ⊔ A.M) :=
          ArtinGaloisProofs.F8E_8b.mem_gal_kF_sup_M_of_mem_gal_Kt A (ArtinGaloisProofs.AugmentationLimit.conjugate_mem_gal A x (hgK n))
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
        push_cast
        rw [ArtinGaloisProofs.F8E_8b.coe_integralCharacter_eq_entry A hc hm]
        exact (A.prop _ hm).ne
      · exact Eventually.of_forall fun n => hinj n
  · obtain ⟨h, hh, τ, hτ, hne⟩ := ArtinGaloisProofs.AugmentationLimit.caseB_true A hO hS hc hDed hNfd hKN (B.p ^ b) he σ hσK
    refine ⟨fun n => σ n * (h ^ B.p ^ b)⁻¹, τ, ?_, hτ, hne⟩
    filter_upwards [hkeep] with n hk
    exact hk h hh.1
