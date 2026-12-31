import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.F8k_wd

theorem isLocalRep_pullback {p n : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] {P : Ideal DworkFamily.St.Zb}
    {j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p} {ρ : DworkFamily.St.Rep p n} (h : DworkFamily.St.Ind j P) (r : DworkFamily.St.IsRep K ρ) :
    PadicHodge.IsRepL (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j ρ) := by
  refine ⟨((PadicHodge.trans p).op P j K h inferInstance).1, fun a ha b hb => ?_, ?_⟩
  · change ρ (DworkFamily.St.res j (a * b)) = ρ (DworkFamily.St.res j a) * ρ (DworkFamily.St.res j b)
    rw [map_mul]
    exact r.1 _ ha.2 _ hb.2
  · exact r.2.comp ((PadicHodge.trans p).inj j).2.1.continuousOn fun g hg => hg.2

theorem wp_fin {p : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p 1} (hρ : PadicHodge.IsRepL H ρ) {m : ℕ}
    (hm : 0 < m) (hf : ∀ g ∈ H, ρ g ^ m = 1) :
    LocalCoefficients.Gal.IsPotCrystallineWeilAction H (fun g => (ρ g).val 0 0) (fun g => (ρ g).val 0 0) := by
  classical
  have hdet : ∀ g, (ρ g).val 0 0 = (ρ g).val.det := fun g => (Matrix.det_fin_one _).symm
  have hmul : ∀ a ∈ H, ∀ b ∈ H, (ρ (a * b)).val 0 0 = (ρ a).val 0 0 * (ρ b).val 0 0 := fun a ha b hb => by
    rw [hdet, hdet, hdet, hρ.2.1 a ha b hb, Units.val_mul, Matrix.det_mul]
  have hpow : ∀ g ∈ H, ((ρ g).val 0 0) ^ m = 1 := fun g hg => by
    rw [hdet, ← Matrix.det_pow, ← Units.val_pow_eq_pow_val, hf g hg]
    simp
  have h1 : (ρ 1).val 0 0 = 1 := by
    have e := hmul 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    have hn : (ρ 1).val 0 0 ≠ 0 := by
      intro c
      have := hpow 1 (one_mem _)
      rw [c, zero_pow hm.ne'] at this
      exact zero_ne_one this
    exact (mul_eq_left₀ hn).1 e.symm
  let U : Subgroup (PadicHodge.Γ p) :=
    { carrier := {g | g ∈ H ∧ (ρ g).val 0 0 = 1}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hmul a ha.1 b hb.1, ha.2, hb.2, mul_one]⟩
      one_mem' := ⟨one_mem _, h1⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have e := hmul a⁻¹ (inv_mem ha.1) a ha.1
        rw [inv_mul_cancel, h1, ha.2, mul_one] at e
        exact e.symm⟩ }
  let S0 : Finset (DworkFamily.St.Ql p) := (Polynomial.nthRootsFinset m (1 : DworkFamily.St.Ql p)).erase 1
  have hc : ContinuousOn (fun g => (ρ g).val 0 0) H :=
    (show Continuous fun M : Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p) => M 0 0 from
      (continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn hρ.2.2
  have hset : (U : Set (PadicHodge.Γ p)) = (H : Set (PadicHodge.Γ p)) ∩ (fun g => (ρ g).val 0 0) ⁻¹' (↑S0 : Set (DworkFamily.St.Ql p))ᶜ := by
    ext g
    constructor
    · rintro ⟨hg, e⟩
      refine ⟨hg, ?_⟩
      simp [S0, e]
    · rintro ⟨hg, e⟩
      refine ⟨hg, ?_⟩
      by_contra c
      exact e (Finset.mem_erase.2 ⟨c, (Polynomial.mem_nthRootsFinset hm _).2 (hpow g hg)⟩)
  have hU : IsOpen (U : Set (PadicHodge.Γ p)) := by
    rw [hset]
    exact hc.isOpen_inter_preimage hρ.1 S0.finite_toSet.isClosed.isOpen_compl
  refine ⟨U, 1, hU, fun g hg => hg.1, fun g hg => ?_, fun g _ a b _ => ?_⟩
  · simp [hg.2]
  · simp

end ArtinGaloisProofs.F8k_wd
