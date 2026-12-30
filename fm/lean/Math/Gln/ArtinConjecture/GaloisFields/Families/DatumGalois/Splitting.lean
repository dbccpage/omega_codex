import Gln.ArtinConjecture.GaloisFields.Families.DatumGalois.CharacterWeights
set_option autoImplicit false
open scoped Classical Pointwise
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt Kf sqrtF TotReal)
noncomputable section
namespace ArtinGaloisProofs.F0K_gal

theorem coprime_relIndex {N H : Subgroup AbsGaloisRat} (hnorm : ∀ g ∈ H, ∀ k ∈ N, g * k * g⁻¹ ∈ N)
    (hfin : N.relIndex H ≠ 0) {p n : ℕ} [hp : Fact p.Prime] (hpn : p.Coprime n) (hpow : ∀ g ∈ H, g ^ n ∈ N) :
    Nat.Coprime (N.relIndex H) p := by
  have hN : (N.subgroupOf H).Normal := ⟨fun k hk g => by
    rw [Subgroup.mem_subgroupOf] at hk ⊢
    simpa using hnorm g.1 g.2 k.1 hk⟩
  haveI : (N.subgroupOf H).FiniteIndex := ⟨hfin⟩
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro hdvd
  have hcard : Nat.card (H ⧸ N.subgroupOf H) = N.relIndex H := rfl
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ N.subgroupOf H) p (hcard ▸ hdvd)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : ((g : H ⧸ N.subgroupOf H)) ^ n = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_pow]
    exact hpow g.1 g.2
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hx] at h2
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).1 hpn h2

variable {B : ArtinGalois.Fam.Base} {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {d11 : ReflectionTowerDatum d10}

theorem relIndex_ne (D : ArtinGalois.Fam.Datum B) : (Gal D.K).relIndex (Gal D.F) ≠ 0 := by
  intro h0
  have e := Subgroup.relIndex_mul_index (RegularReciprocity.PadicHodgeComparison.gal_anti D.hFK)
  rw [h0, zero_mul] at e
  have e2 : (Gal D.K).index = Module.finrank ℚ D.K :=
    (IntermediateField.finrank_eq_fixingSubgroup_index Qb D.K).symm
  have hpos : 0 < Module.finrank ℚ D.K := Module.finrank_pos
  omega

theorem stab_K {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) : ArtinGaloisProofs.b1_omega.Stab D.F D.K := by
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have hQ : d1.Q' ≤ D.F := (ArtinGaloisProofs.b1_omega.F_facts d9).2.2.2.trans hFD.1
  have hL : ArtinGaloisProofs.b1_omega.Stab D.F d1.L := fun g hg x hx => d1.gal g (RegularReciprocity.PadicHodgeComparison.gal_anti hQ hg) x hx
  have hF : ArtinGaloisProofs.b1_omega.Stab D.F D.F := fun g hg x hx => by rw [RegularReciprocity.PadicHodgeComparison.mem_gal.1 hg x hx]; exact hx
  rw [hD.2.1]
  unfold Kf
  exact ArtinGaloisProofs.b1_omega.Stab_sup (ArtinGaloisProofs.b1_omega.Stab_sup (ArtinGaloisProofs.b1_omega.Stab_sup hL (ArtinGaloisProofs.b1_omega.Stab_k _)) hF)
    (ArtinGaloisProofs.b1_omega.Stab_cyc _ _)

theorem Kf_le (F : Fld) : Kf d7 F ≤ Kf d7 d9.F ⊔ F := by
  unfold Kf
  refine sup_le (sup_le (sup_le ?_ ?_) le_sup_right) ?_
  · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
  · exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
  · exact le_sup_of_le_left le_sup_right

theorem cop_K {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    Nat.Coprime ((Gal D.K).relIndex (Gal D.F)) B.p := by
  obtain ⟨n, hn, hg⟩ := ArtinGaloisProofs.b1_omega.W_exp d9
  refine coprime_relIndex (fun g hg k hk => ArtinGaloisProofs.b1_omega.Gal_conj (stab_K hD) hg hk) (relIndex_ne D) hn ?_
  intro g hgF
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have h1 : g ^ n ∈ Gal (d9.K ⊔ sqrtF (d2.l1 : ℚ)) := hg g (RegularReciprocity.PadicHodgeComparison.gal_anti hFD.1 hgF)
  have h2 : g ^ n ∈ Gal (Kf d7 d9.F) := RegularReciprocity.PadicHodgeComparison.gal_anti le_sup_left h1
  rw [hD.2.1]
  exact RegularReciprocity.PadicHodgeComparison.gal_anti (Kf_le (d9 := d9) D.F) (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨h2, pow_mem hgF n⟩)

theorem core (hyp : ArtinGalois.Fam.F0_join.Hyp) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) {σ : AbsGaloisRat}
    (hσ : σ ∈ Gal d2.kp) : ∃ h ∈ Gal D.K, σ⁻¹ * h ∈ Gal d6.Mt := by
  obtain ⟨g, hg, gL, gk, gc, gM⟩ := hyp.2.2.1 B.p d1 d2 d3 d4 d5 d6 d7 d8 d9 1 (one_mem _) 1 1 (one_mem _) σ hσ
  have := ArtinGaloisProofs.F0K_psi.finiteDimensional_K_sup_Mt (d6 := d6) d9
  obtain ⟨h, hh, e⟩ := ArtinGaloisProofs.b1_omega.surj d10.hΩ.1 (ArtinGaloisProofs.F0K_psi.stable_K_sup_Mt d9) d10.hΩ.2.2.2.2.1 g hg
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have hKsub : d9.K ≤ d9.K ⊔ d6.Mt := le_sup_left
  have Lle : d1.L ≤ d9.K := by unfold I9.K Kf; exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have kle : d2.k ≤ d9.K := by unfold I9.K Kf; exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have cle : cyc B.p ≤ d9.K := by unfold I9.K Kf; exact le_sup_right
  have hK : h ∈ Gal D.K := by
    rw [hD.2.1]
    unfold Kf
    refine ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨?_, ?_⟩,
      RegularReciprocity.PadicHodgeComparison.gal_anti hFD.2 hh⟩, ?_⟩
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (Lle hx)), gL x hx, AlgEquiv.one_apply]
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (kle hx)), gk x hx, AlgEquiv.one_apply]
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (cle hx)), gc x hx, AlgEquiv.one_apply]
  have hσM : ∀ x ∈ d6.Mt, h x = σ x := fun x hx => by
    rw [← e x (le_sup_right (a := d9.K) hx)]; exact gM x hx
  refine ⟨h, hK, RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => ?_⟩
  rw [AlgEquiv.mul_apply, hσM x hx, ArtinGaloisProofs.F0K_psi.inv_app]

theorem onto (hyp : ArtinGalois.Fam.F0_join.Hyp) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) (a : ZMod B.p) (e : ℤ)
    (he : e = 1 ∨ e = -1) : ∃ g ∈ Gal D.K, d6.c g = a ∧ d2.ω g = e := by
  obtain ⟨σ, hσ, hca, hωa⟩ := d6.onto a e he
  obtain ⟨h, hK, hk⟩ := core hyp hD hσ
  obtain ⟨hkp, hc0, hw0⟩ := (d6.hMt _).1 hk
  have eh : h = σ * (σ⁻¹ * h) := by group
  refine ⟨h, hK, ?_, ?_⟩
  · rw [eh, d6.cocyc σ hσ _ hkp, hc0, mul_zero, add_zero, hca]
  · have hs : h (ArtinGalois.Data.sq (d2.l1 : ℚ)) = σ (ArtinGalois.Data.sq (d2.l1 : ℚ)) :=
      ArtinGaloisProofs.F0K_psi.app_of_inv σ h _ (ArtinGaloisProofs.F0K_psi.omega_eq_one_iff_apply_sqrt.1 hw0)
    rw [← hωa]
    simp only [I2.ω, ArtinGalois.Data.quad, hs]

theorem finiteDimensional_F_sup_Mt (D : ArtinGalois.Fam.Datum B) : FiniteDimensional ℚ (D.F ⊔ d6.Mt : Fld) := by
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.fd_M d6
  have : FiniteDimensional ℚ d6.Mt := ArtinGaloisProofs.b1_omega.fd_of_le (ArtinGaloisProofs.F0K_psi.Mt_le_sup_sqrtF d6)
  infer_instance

theorem totallyReal_F_sup_Mt (hyp : ArtinGalois.Fam.F0_join.Hyp) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    TotReal (D.F ⊔ d6.Mt) :=
  ArtinGaloisProofs.b1_omega.TotReal_sup (fun c hc x hx => d10.hΩ.2.2.1 c hc x ((ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD).2 hx))
    (hyp.1 B.p d1 d2 d3 d4 d5 d6).2.2

theorem big_le {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    D.K ⊔ (D.F ⊔ d6.Mt) ≤ (Kf d7 d9.F ⊔ d6.Mt) ⊔ D.F := by
  rw [hD.2.1]
  refine sup_le ((Kf_le (d9 := d9) D.F).trans (sup_le_sup_right le_sup_left _)) (sup_le le_sup_right ?_)
  exact le_sup_of_le_left le_sup_right

theorem unr_K {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) (P : Ideal Zb) (hP : P.IsMaximal) :
    Ine P ⊓ Gal D.F ≤ Gal (D.K ⊔ (D.F ⊔ d6.Mt)) := by
  intro g hg
  rw [Subgroup.mem_inf] at hg
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have h1 : g ∈ Gal (Kf d7 d9.F ⊔ d6.Mt) :=
    RegularReciprocity.PadicHodgeComparison.mem_gal.2 (d9.large.1 P hP g (Subgroup.mem_inf.2 ⟨hg.1, RegularReciprocity.PadicHodgeComparison.gal_anti hFD.1 hg.2⟩))
  exact RegularReciprocity.PadicHodgeComparison.gal_anti (big_le hD) (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨h1, hg.2⟩)

theorem spl_K {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) (P : Ideal Zb) (hP : Over B.p P) :
    DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (D.K ⊔ (D.F ⊔ d6.Mt)) := by
  intro g hg
  rw [Subgroup.mem_inf] at hg
  have hFD := ArtinGaloisProofs.F0K_psi.F_le_and_le_omega hD
  have h1 : g ∈ Gal (Kf d7 d9.F ⊔ d6.Mt) :=
    RegularReciprocity.PadicHodgeComparison.mem_gal.2 (d9.large.2.1 P hP g (Subgroup.mem_inf.2 ⟨hg.1, RegularReciprocity.PadicHodgeComparison.gal_anti hFD.1 hg.2⟩))
  exact RegularReciprocity.PadicHodgeComparison.gal_anti (big_le hD) (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨h1, hg.2⟩)

end ArtinGaloisProofs.F0K_gal
