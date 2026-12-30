import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.KirillovNormNonzero
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one ArtinGaloisProofs.InertMirabolicAverage ArtinGaloisProofs.KirillovNormNonvanishing

theorem ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.specialVectorNormalisation_holds : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.SpecialVectorNormalisation := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.SpecialVectorNormalisation
  intro x D r' V₀ P0 ψ0 hPc σ W hW hright h1
  obtain ⟨hcpt, hO, hV0, hdec, hψc, hmul, hn, hU, hκ, hsupp⟩ := hPc
  have hmir : ∀ g : x.G (r' + 1), g ∈ (ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.MirabolicSet (r' + 1) : Set (x.G (r' + 1))) ↔ IsMirabolic₂ g := fun g => by
    constructor
    · intro hg i
      rw [hg (Fin.last r') i (by simp)]
      split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
    · intro hg i j hi
      have e : i = Fin.last r' := Fin.ext (by simp; omega)
      subst e
      rw [hg j]
      split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  have hPm : ∀ p ∈ P0, IsMirabolic₂ p := fun p hp => by
    have : p ∈ (P0 : Set (x.G (r' + 1))) := hp
    obtain ⟨O, -, hOe⟩ := hO
    rw [hOe] at this; exact (hmir p).1 this.2
  have hO' : ∃ O : Set (x.G (r' + 1)), IsOpen O ∧ (P0 : Set (x.G (r' + 1))) = O ∩ {g | IsMirabolic₂ g} := by
    obtain ⟨O, hOo, hOe⟩ := hO
    refine ⟨O, hOo, ?_⟩
    rw [hOe]; ext g; exact and_congr_right fun _ => hmir g
  have hleft := left_eq D hW
  have hG : Good D.ψ⁻¹ W := good_of_mem hW
  have hsupp' : ∀ (h : x.G r') (c : Fin r' → x.K), LocalCorrespondence.ev W (mirabolicMatrix h.val c) ≠ 0 →
      ∃ (u p : x.G (r' + 1)), (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧ p ∈ P0 ∧
        mirabolicMatrix h.val c = u.val * p.val := by
    intro h c hne
    rw [ev_mirab] at hne
    obtain ⟨u, hu, p, hp, e⟩ := hsupp W hleft hright (MirabolicElement₂ h c) (Mb_mem_Pr h c) hne
    exact ⟨u, p, hu, hp, by rw [mirab_eq, ← Mb_val_eq_B4, e, Units.val_mul]⟩
  have hnorm : ∀ p ∈ P0, Complex.normSq (W p) = Complex.normSq (W 1) := fun p hp => by
    have e := hright 1 p hp
    rw [one_mul] at e
    rw [e, Complex.normSq_mul, map_inv₀, Complex.normSq_eq_norm_sq, hn p hp]; simp
  have hkne : kirillovInnerProduct D W W ≠ 0 := kirillovInnerProduct_self_ne_zero D hG P0 hcpt hPm hO' hsupp' hnorm h1
  set a : ℂ := conj (W 1) / kirillovInnerProduct D W W with ha_def
  have ha : a ≠ 0 := div_ne_zero ((map_ne_zero _).2 h1) hkne
  refine ⟨a, ha, ?_⟩
  refine ⟨fun h c hne' => ?_, fun h c hin => ?_, ?_, ?_⟩
  · have h2 : LocalCorrespondence.ev W (mirabolicMatrix h.val c) ≠ 0 := by
      rw [ev_smul'] at hne'; exact right_ne_zero_of_mul hne'
    obtain ⟨u, p, hu, hp, he⟩ := hsupp' h c h2
    obtain ⟨u2, κ, hu2, -, hκV, -, rfl⟩ := hdec p hp
    exact ⟨u * u2, κ.val, unitUpperTriangular_mul_val hu hu2, hκV, by
      rw [he, Units.val_mul, Units.val_mul, Matrix.mul_assoc]⟩
  · have hin' : (MirabolicElement₂ h c).val ∈ V₀ := by rw [Mb_val_eq_B4, ← mirab_eq]; exact hin
    have hMb : MirabolicElement₂ h c ∈ P0 := hV0 (MirabolicElement₂ h c) hin' (Mb_mem_Pr h c)
    have e := hright 1 (MirabolicElement₂ h c) hMb
    rw [one_mul, hκ _ hMb hin', inv_one, one_mul] at e
    rw [ev_smul', ev_mirab, Pi.smul_apply, smul_eq_mul, e]
  · rw [Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha h1
  · rw [kirillovInnerProduct_smul_smul, Pi.smul_apply, smul_eq_mul]
    calc a * conj a * kirillovInnerProduct D W W = conj a * (a * kirillovInnerProduct D W W) := by ring
      _ = conj a * conj (W 1) := by rw [ha_def, div_mul_cancel₀ _ hkne]
      _ = conj (a * W 1) := by rw [map_mul]
