import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KirillovVectorExistence
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.a5x_one ArtinGaloisProofs.InertMirabolicAverage ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
variable {x : LocalCorrespondence.LF} {m : ℕ}

def blkOf (t : x.G (m + 1)) : x.G m := if H : IsMirabolic₂ t then (exists_eq_mirabolicBlock_of_mirabolic H).choose else 1

theorem blkOf_spec {t : x.G (m + 1)} (H : IsMirabolic₂ t) : ∃ c : Fin m → x.K, t = MirabolicElement₂ (blkOf t) c := by
  unfold blkOf; rw [dif_pos H]; exact (exists_eq_mirabolicBlock_of_mirabolic H).choose_spec

theorem exists_whittaker_eq_inv_character_on_mirabolic (D : LocalCorrespondence.Ms x) (P0 : Subgroup (x.G (m + 1))) (ψ0 : x.G (m + 1) → ℂ)
    (hcpt : IsCompact (P0 : Set (x.G (m + 1))))
    (hO : ∃ O : Set (x.G (m + 1)), IsOpen O ∧ (P0 : Set (x.G (m + 1))) = O ∩ MirabolicSet (m + 1))
    (hψc : Continuous ψ0) (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (hU : ∀ u ∈ P0, u ∈ (UTs (m + 1) : Set (x.G (m + 1))) → ψ0 u = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue D.ψ u)
    (σ : LocalCorrespondence.Irr x (m + 1)) (hgen : σ.Generic) :
    ∃ W ∈ σ.Wh D.ψ⁻¹, ∀ p ∈ P0, W p = (ψ0 p)⁻¹ := by
  have hψ1 : ψ0 1 = 1 := psi_one hmul hn
  obtain ⟨O, hOo, hOe⟩ := hO
  have hP : ∀ p ∈ P0, p ∈ O ∧ p ∈ (MirabolicSet (m + 1) : Set (x.G (m + 1))) := fun p hp => by
    have : p ∈ (P0 : Set (x.G (m + 1))) := hp
    rw [hOe] at this; exact this
  set N : Set (x.G (m + 1)) := {q | q ∈ O ∧ ‖ψ0 q - 1‖ < 1} with hN
  have hNo : IsOpen N :=
    hOo.inter (isOpen_lt (continuous_norm.comp (hψc.sub continuous_const)) continuous_const)
  have hN1 : (1 : x.G (m + 1)) ∈ N := ⟨(hP 1 P0.one_mem).1, by simp [hψ1]⟩
  have hNm : (fun h : x.G m => MirabolicElement₂ h 0) ⁻¹' N ∈ 𝓝 (1 : x.G m) := by
    refine (continuous_Mb_zero (x := x) (m := m)).continuousAt.preimage_mem_nhds ?_
    rw [mirabolicElement_one]; exact hNo.mem_nhds hN1
  obtain ⟨L, hL⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hNm
  set l := L + 1 with hl
  have hk : ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) l, MirabolicElement₂ g 0 ∈ P0 ∧ ψ0 (MirabolicElement₂ g 0) = 1 := by
    intro g hg
    have hgL : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin m) L := SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ L) hg
    have hpow : ∀ j : ℕ, (MirabolicElement₂ g 0) ^ j ∈ O ∧ ‖ψ0 ((MirabolicElement₂ g 0) ^ j) - 1‖ < 1 := fun j => by
      have := hL (g ^ j) (pow_mem hgL j)
      rw [Set.mem_preimage, Mb_pow_zero_eq_pow] at this; exact this
    have hmem : MirabolicElement₂ g 0 ∈ P0 := by
      have : MirabolicElement₂ g 0 ∈ (P0 : Set (x.G (m + 1))) := by
        rw [hOe]; exact ⟨by simpa using (hpow 1).1, Mb_zero_mem_Pr g⟩
      exact this
    have hpw : ∀ j : ℕ, ψ0 ((MirabolicElement₂ g 0) ^ j) = (ψ0 (MirabolicElement₂ g 0)) ^ j := by
      intro j
      induction j with
      | zero => simp [hψ1]
      | succ j ih => rw [pow_succ, hmul _ (pow_mem hmem j) _ hmem, ih, pow_succ]
    refine ⟨hmem, circ_one (hn _ hmem) fun j => ?_⟩
    rw [← hpw]; exact (hpow (2 ^ j)).2
  set f : x.G m → ℂ := fun h => Phi D.ψ P0 ψ0 (MirabolicElement₂ h 0) with hf
  have hleft : ∀ h (v : x.G m), (v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) →
      f (v * h) = ((ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces.dInv D).ψ (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then v.val i j else 0) : ℂ) *
        f h := by
    intro h v hv
    simp only [hf]
    rw [← Mb_zero_mul_Mb_zero, Phi_left hmul hn hU (Mb_mem_UTs hv 0), unipotentCharacter_mirabolicBlock_zero]
    congr 1
    show ((D.ψ _ : Circle) : ℂ)⁻¹ = ((D.ψ⁻¹ _ : Circle) : ℂ)
    rw [AddChar.inv_apply', Circle.coe_inv]
  obtain ⟨T, hT1, hT2⟩ := SymplecticTransfer.cover_cosets (SymplecticTransfer.principalCongruenceSubgroupGL_open (v := x.v) (ι := Fin (m + 1)) l) hcpt
  have hdata : ∃ (ϖ : x.Kˣ) (l : ℕ) (C : Finset (x.G m)), RamanujanSelberg.Unif x.v ϖ ∧ 1 ≤ l ∧
      (∀ (X : IntegralLocalMatrix x m) (h g : x.G m), InCongruenceSubgroup₂ ϖ l X g → f (h * g) = f h) ∧
      ∀ h, f h ≠ 0 → ∃ u ∈ C, ∃ (v g : x.G m) (X : IntegralLocalMatrix x m), (v.val.BlockTriangular id ∧ ∀ i, v.val i i = 1) ∧
        InCongruenceSubgroup₂ ϖ l X g ∧ h = v * u * g := by
    refine ⟨D.ϖ, l, T.image blkOf, D.unif, by omega, ?_, ?_⟩
    · intro X h g hg
      have := hk g (mem_principalCongruenceSubgroup_of_inKm₂ D (by omega) hg)
      simp only [hf]
      rw [← Mb_zero_mul_Mb_zero, Phi_right hmul hn hU this.1, this.2, inv_one, one_mul]
    · intro h hne
      have hex : ∃ w p : x.G (m + 1), w ∈ (UTs (m + 1) : Set (x.G (m + 1))) ∧ p ∈ P0 ∧ MirabolicElement₂ h 0 = w * p := by
        by_contra hc; exact hne (Phi_zero hc)
      obtain ⟨w, p, hw, hp, e⟩ := hex
      obtain ⟨t, htT, htj⟩ := hT2 p hp
      have htP : t ∈ P0 := hT1 t htT
      have hjP : t⁻¹ * p ∈ P0 := P0.mul_mem (P0.inv_mem htP) hp
      obtain ⟨ct, ht⟩ := blkOf_spec (mir_of_mem_Pr (hP t htP).2)
      obtain ⟨b, cj, hj⟩ := exists_eq_mirabolicBlock_of_mirabolic (mir_of_mem_Pr (hP _ hjP).2)
      obtain ⟨v, cw, hwv⟩ := exists_eq_mirabolicBlock_of_mirabolic (mir_of_mem_UTs hw)
      have hv : v ∈ (UTs m : Set (x.G m)) := mem_UTs_of_Mb_mem_UTs (hwv ▸ hw)
      have key : MirabolicElement₂ h 0 = MirabolicElement₂ v cw * MirabolicElement₂ (blkOf t) ct * MirabolicElement₂ b cj := by
        rw [← hwv, ← ht, ← hj, mul_assoc, mul_inv_cancel_left, e]
      rw [mirabolicElement_mul, mirabolicElement_mul] at key
      have hvab := eq_of_Mb_eq key
      have hjc := (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (by omega : 0 < l)).1 htj
      have hb : ∀ i j, ‖(b.val - 1) i j‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ l := fun i j => by
        have := hjc i.castSucc j.castSucc
        rw [hj] at this
        simpa [Mb_val_eq_B4, Matrix.sub_apply, Matrix.one_apply, Fin.castSucc_inj] using this
      obtain ⟨X, hX⟩ := exists_inKm_of_norm_sub_one_le D l hb
      exact ⟨blkOf t, Finset.mem_image_of_mem _ htT, v, b, X, hv, hX, hvab⟩
  obtain ⟨W, hW, hWf⟩ := ArtinGaloisProofs.KirillovCellSupport.main x (ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces.dInv D) m σ hgen f hleft hdata
  have hW' : W ∈ σ.Wh D.ψ⁻¹ := hW
  refine ⟨W, hW', fun p hp => ?_⟩
  obtain ⟨h, c, rfl⟩ := exists_eq_mirabolicBlock_of_mirabolic (mir_of_mem_Pr (hP p hp).2)
  have hu : MirabolicElement₂ (1 : x.G m) c ∈ (UTs (m + 1) : Set (x.G (m + 1))) := Mb_mem_UTs one_mem_unitriangularSet c
  have e1 : W (MirabolicElement₂ h 0) = f h := by rw [← ev_d1_eq_apply_Mb W h, hWf]
  have e2 : f h = ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.superdiagonalCharacterValue D.ψ (MirabolicElement₂ (1 : x.G m) c) * (ψ0 (MirabolicElement₂ h c))⁻¹ := by
    simp only [hf]
    have : MirabolicElement₂ h 0 = (MirabolicElement₂ (1 : x.G m) c)⁻¹ * MirabolicElement₂ h c := by rw [Mb_eq_Mb_one_mul_Mb_zero h c, inv_mul_cancel_left]
    rw [this, Phi_left hmul hn hU (unitriangular_inv_mem hu), Phi_P0 hmul hn hU hp, unipotentCharacter_inv, inv_inv]
    exact hu
  rw [Mb_eq_Mb_one_mul_Mb_zero h c, left_eq D hW' _ hu, ← Mb_eq_Mb_one_mul_Mb_zero h c, e1, e2, ← mul_assoc,
    inv_mul_cancel₀ (genericCharacter_apply_ne_zero D.ψ _), one_mul]

end ArtinGaloisProofs.KirillovVectorExistence
