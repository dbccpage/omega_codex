import Gln.ArtinConjecture.GaloisFields.Families.DatumGalois.CharacterRestriction
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.KrullTopology
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.BaseFields

set_option autoImplicit false
open scoped Classical Pointwise
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Ground CycExt Kf sqrtF)
noncomputable section
namespace ArtinGaloisProofs.F0K_psi

theorem inv_app (g : AbsGaloisRat) (z : Qb) : g⁻¹ (g z) = z := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem app_of_inv (s g : AbsGaloisRat) (z : Qb) (h : (s⁻¹ * g) z = z) : g z = s z := by
  calc g z = s (s⁻¹ (g z)) := by rw [← AlgEquiv.mul_apply s, mul_inv_cancel, AlgEquiv.one_apply]
    _ = s z := by rw [← AlgEquiv.mul_apply s⁻¹ g, h]

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}

theorem omega_eq_one_iff_apply_sqrt {g : AbsGaloisRat} : d2.ω g = 1 ↔ g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := by
  unfold I2.ω ArtinGalois.Data.quad
  split_ifs with h
  · simp [h]
  · simp [h]

theorem c_one (d6 : I6 d5) : d6.c 1 = 0 := by
  have h := d6.cocyc 1 (one_mem _) 1 (one_mem _)
  have w1 : d2.ω 1 = 1 := omega_eq_one_iff_apply_sqrt.2 rfl
  rw [mul_one, w1, Int.cast_one, one_mul] at h
  exact left_eq_add.1 h

theorem c_sub (d6 : I6 d5) {x y : AbsGaloisRat} (hx : x ∈ Gal d2.kp) (hy : y ∈ Gal d2.kp) (hω : d2.ω x = 1) :
    d6.c (x⁻¹ * y) = d6.c y - d6.c x := by
  have hi : d2.ω x⁻¹ = 1 := by
    apply omega_eq_one_iff_apply_sqrt.2
    have h := omega_eq_one_iff_apply_sqrt.1 hω
    calc x⁻¹ (ArtinGalois.Data.sq (d2.l1 : ℚ)) = x⁻¹ (x (ArtinGalois.Data.sq (d2.l1 : ℚ))) := by rw [h]
      _ = _ := inv_app _ _
  have h1 := d6.cocyc x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, c_one, hω, Int.cast_one, one_mul] at h1
  rw [d6.cocyc x⁻¹ (inv_mem hx) y hy, hi, Int.cast_one, one_mul]
  linear_combination -h1

theorem stable_Mt (d6 : I6 d5) {F : Fld} (hF : d2.kp ≤ F) : ArtinGaloisProofs.b1_omega.Stab F d6.Mt := by
  intro g hg x hx
  have hgk : g ∈ Gal d2.kp := gal_anti hF hg
  apply ArtinGaloisProofs.b1_omega.mem_of_fix
  intro h hh
  obtain ⟨hk, hc, hw⟩ := (d6.hMt h).1 hh
  have hkm : g⁻¹ * h * g ∈ Gal d6.Mt := by
    refine (d6.hMt _).2 ⟨mul_mem (mul_mem (inv_mem hgk) hk) hgk, ?_, ?_⟩
    · rw [mul_assoc, d6.cocyc _ (inv_mem hgk) _ (mul_mem hk hgk), d6.cocyc h hk g hgk, hc, hw, Int.cast_one,
        one_mul, zero_add, ← d6.cocyc _ (inv_mem hgk) g hgk, inv_mul_cancel, c_one]
    · apply omega_eq_one_iff_apply_sqrt.2
      have e : h (g (ArtinGalois.Data.sq (d2.l1 : ℚ))) = g (ArtinGalois.Data.sq (d2.l1 : ℚ)) := by
        have hs := omega_eq_one_iff_apply_sqrt.1 hw
        rcases ArtinGaloisProofs.InducedHodgeTateWeightStep.apply_sqrt_eq_or_eq_neg₂ (d2.l1 : ℚ) g with e | e <;> rw [e]
        · exact hs
        · rw [map_neg, hs]
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, inv_app]
  have e2 : h * g = g * (g⁻¹ * h * g) := by group
  calc h (g x) = (h * g) x := rfl
    _ = (g * (g⁻¹ * h * g)) x := by rw [e2]
    _ = g x := by rw [AlgEquiv.mul_apply, RegularReciprocity.PadicHodgeComparison.mem_gal.1 hkm x hx]

theorem Mt_le_sup_sqrtF (d6 : I6 d5) : d6.Mt ≤ d6.M ⊔ sqrtF (d2.l1 : ℚ) := fun x hx => by
  apply ArtinGaloisProofs.b1_omega.mem_of_fix
  intro h hh
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 hh
  obtain ⟨a, b⟩ := (d6.hM h).1 h1
  exact RegularReciprocity.PadicHodgeComparison.mem_gal.1 ((d6.hMt h).2 ⟨a, b, omega_eq_one_iff_apply_sqrt.2 (ArtinGaloisProofs.InducedHodgeTateWeightStep.mem_gal_sqrtField_iff₃.1 h2)⟩) x hx

theorem finiteDimensional_K_sup_Mt (d9 : I9 d8) : FiniteDimensional ℚ (d9.K ⊔ d6.Mt : Fld) := by
  have := (ArtinGaloisProofs.b1_omega.F_facts d9).1
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have : FiniteDimensional ℚ (cyc p) := ArtinGaloisProofs.b1_omega.fd_cyc p (Fact.out : p.Prime).pos
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.fd_M d6
  have : FiniteDimensional ℚ d6.Mt := ArtinGaloisProofs.b1_omega.fd_of_le (Mt_le_sup_sqrtF d6)
  unfold I9.K Kf; infer_instance

theorem stable_K_sup_Mt (d9 : I9 d8) : ArtinGaloisProofs.b1_omega.Stab d9.F (d9.K ⊔ d6.Mt) := by
  have hQ := (ArtinGaloisProofs.b1_omega.F_facts d9).2.2.2
  have hL : ArtinGaloisProofs.b1_omega.Stab d9.F d1.L := fun g hg x hx => d1.gal g (gal_anti hQ hg) x hx
  have hF : ArtinGaloisProofs.b1_omega.Stab d9.F d9.F := fun g hg x hx => by rw [RegularReciprocity.PadicHodgeComparison.mem_gal.1 hg x hx]; exact hx
  have hK : ArtinGaloisProofs.b1_omega.Stab d9.F d9.K := by
    unfold I9.K Kf
    exact ArtinGaloisProofs.b1_omega.Stab_sup (ArtinGaloisProofs.b1_omega.Stab_sup (ArtinGaloisProofs.b1_omega.Stab_sup hL (ArtinGaloisProofs.b1_omega.Stab_k _)) hF)
      (ArtinGaloisProofs.b1_omega.Stab_cyc _ p)
  exact ArtinGaloisProofs.b1_omega.Stab_sup hK (stable_Mt d6 (ArtinGaloisProofs.b1_omega.F_facts d9).2.2.1)

end data

variable {B : ArtinGalois.Fam.Base} {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {d11 : ReflectionTowerDatum d10}

theorem onto_K (hyp : ArtinGalois.Fam.F0_join.Hyp) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) (a : ZMod B.p) :
    ∃ h ∈ Gal D.K, d6.c h = a ∧ d2.ω h = 1 := by
  obtain ⟨σ, hσ, hca, hωa⟩ := d6.onto a 1 (Or.inl rfl)
  obtain ⟨g, hg, gL, gk, gc, gM⟩ := hyp.2.2.1 B.p d1 d2 d3 d4 d5 d6 d7 d8 d9 1 (one_mem _) 1 1 (one_mem _) σ hσ
  have := finiteDimensional_K_sup_Mt (d6 := d6) d9
  obtain ⟨h, hh, e⟩ := ArtinGaloisProofs.b1_omega.surj d10.hΩ.1 (stable_K_sup_Mt d9) d10.hΩ.2.2.2.2.1 g hg
  have hFD := F_le_and_le_omega hD
  have hKsub : d9.K ≤ d9.K ⊔ d6.Mt := le_sup_left
  have Lle : d1.L ≤ d9.K := by unfold I9.K Kf; exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have kle : d2.k ≤ d9.K := by unfold I9.K Kf; exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have cle : cyc B.p ≤ d9.K := by unfold I9.K Kf; exact le_sup_right
  have hK : h ∈ Gal D.K := by
    rw [hD.2.1]
    unfold Kf
    refine ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨?_, ?_⟩,
      gal_anti hFD.2 hh⟩, ?_⟩
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (Lle hx)), gL x hx, AlgEquiv.one_apply]
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (kle hx)), gk x hx, AlgEquiv.one_apply]
    · exact RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by rw [← e x (hKsub (cle hx)), gc x hx, AlgEquiv.one_apply]
  have hσM : ∀ x ∈ d6.Mt, h x = σ x := fun x hx => by
    rw [← e x (le_sup_right (a := d9.K) hx)]; exact gM x hx
  have hk : σ⁻¹ * h ∈ Gal d6.Mt := RegularReciprocity.PadicHodgeComparison.mem_gal.2 fun x hx => by
    rw [AlgEquiv.mul_apply, hσM x hx, inv_app]
  obtain ⟨hkp, hc0, hw0⟩ := (d6.hMt _).1 hk
  have eh : h = σ * (σ⁻¹ * h) := by group
  refine ⟨h, hK, ?_, ?_⟩
  · rw [eh, d6.cocyc σ hσ _ hkp, hc0, mul_zero, add_zero, hca]
  · rw [eh]
    apply omega_eq_one_iff_apply_sqrt.2
    rw [AlgEquiv.mul_apply, omega_eq_one_iff_apply_sqrt.1 hw0, omega_eq_one_iff_apply_sqrt.1 hωa]

theorem kp_le_K_of_datumOf {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) : d2.kp ≤ D.K :=
  (ArtinGaloisProofs.b1_omega.F_facts d9).2.2.1.trans ((F_le_and_le_omega hD).1.trans D.hFK)

theorem cosets (hyp : ArtinGalois.Fam.F0_join.Hyp) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D) :
    ∃ t : Fin B.p → AbsGaloisRat, Cosets D.K (D.K ⊔ (D.F ⊔ d6.M)) t := by
  choose t ht hc hw using fun a : Fin B.p => onto_K (d6 := d6) hyp hD ((a : ℕ) : ZMod B.p)
  have : NeZero B.p := ⟨(Fact.out : B.p.Prime).ne_zero⟩
  have hkp := kp_le_K_of_datumOf hD
  refine ⟨t, ht, fun a b hab => ?_, fun g hg => ?_⟩
  · have hM := (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 hab).2).2
    have h0 := ((d6.hM _).1 hM).2
    rw [c_sub d6 (gal_anti hkp (ht a)) (gal_anti hkp (ht b)) (hw a), hc a, hc b, sub_eq_zero] at h0
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h0
    rw [Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt a.2] at this
    exact Fin.ext this.symm
  · refine ⟨⟨(d6.c g).val, ZMod.val_lt _⟩, ?_⟩
    have hK := mul_mem (inv_mem (ht ⟨(d6.c g).val, ZMod.val_lt _⟩)) hg
    refine ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨hK, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨gal_anti D.hFK hK,
      (d6.hM _).2 ⟨gal_anti hkp hK, ?_⟩⟩⟩
    rw [c_sub d6 (gal_anti hkp (ht _)) (gal_anti hkp hg) (hw _), hc, Fin.val_mk, ZMod.natCast_zmod_val, sub_self]

theorem dist_part (hB : ArtinGalois.Fam.BaseOf B d4) {D : ArtinGalois.Fam.Datum B} (hD : ArtinGalois.Fam.DatumOf d11 D)
    {t : Fin B.p → AbsGaloisRat} (hcos : Cosets D.K (D.K ⊔ (D.F ⊔ d6.M)) t)
    (τ : Qb →+* Ql B.p) (hτ : ∀ x ∈ B.E, τ x = B.jp x) :
    (Finset.univ.val.map fun a => d8.w (τ.comp (t a : Qb →+* Qb))) = stepWeights B.b B.κ := by
  have C := ctx B.p
  obtain ⟨Q, hQm, hQp, hQ⟩ := C.tr.ind τ
  have hQ' : Ind τ Q := fun x => hQ x
  have e : ∀ x ∈ d2.E, τ x = d3.j x := fun x hx => by
    rw [← hB.2.2.2.1]; exact hτ x (by rw [hB.2.2.2.2]; exact hx)
  have hs := d8.dist Q ⟨hQm, hQp⟩ (ArtinGaloisProofs.InducedHodgeTateWeightStep.places d3 ⟨hQm, hQp⟩ (Ideal.ext fun x => by
    have e1 : τ (algebraMap (NumberField.RingOfIntegers d2.E) Zb x : Qb) =
        d3.j (algebraMap (NumberField.RingOfIntegers d2.E) Zb x : Qb) := e _ (x : d2.E).2
    exact (hQ' _).trans (Iff.trans (by rw [e1]) (d3.hP _).symm))) τ hQ'
  have hkk : ∀ a, t a ∈ Gal d7.kk := fun a =>
    gal_anti ((kk_le_kF₂ hD).trans (sup_le D.hEK D.hFK)) (hcos.1 a)
  choose π hπ using fun a => d8.cos.2.2 (t a) (hkk a)
  have inj : Function.Injective π := fun a b h => by
    apply hcos.2.1 a b
    have hb : (d8.s (π a))⁻¹ * t b ∈ Gal d7.frakKCompositumM := by rw [h]; exact hπ b
    have h1 := mul_mem (inv_mem (hπ a)) hb
    rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (d8.s (π a)), mul_inv_cancel, one_mul] at h1
    have hM := (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.1 h1).2
    have hK := mul_mem (inv_mem (hcos.1 a)) (hcos.1 b)
    exact ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨hK, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_sup.2 ⟨gal_anti D.hFK hK, hM⟩⟩
  rw [hB.1, hB.2.1, ← hs]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective π ⟨inj, Finite.surjective_of_injective inj⟩),
    Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => d8.weightEqOfRestrictEq _ _ fun x hx => ?_
  show τ (t a x) = τ (d8.s (π a) x)
  rw [app_of_inv (d8.s (π a)) (t a) x (RegularReciprocity.PadicHodgeComparison.mem_gal.1 (hπ a) x hx)]

end ArtinGaloisProofs.F0K_psi
