import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.RankCasts
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Breaks
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology Matrix
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

def u00 (X : GL (Fin 1) (Ql p)) : (PadicAlgClosure p)ˣ :=
  ⟨X.val 0 0, X.inv 0 0, by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Ql p) => M 0 0) X.val_inv
    simpa [Matrix.mul_apply] using this, by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) (Ql p) => M 0 0) X.inv_val
    simpa [Matrix.mul_apply] using this⟩

theorem diagonal_rank_one_eq_self (X : GL (Fin 1) (Ql p)) : PadicHodge.dgL (fun _ : Fin 1 => fun _ : Γ p => u00 X) 1 = X := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [PadicHodge.dgL, u00]

theorem crys_congr {n : ℕ} {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {ρ ρ' : LocalGaloisMatrixFunction p n}
    (e : ∀ g ∈ H, ρ' g = ρ g) (h : IsCrystallineRep H ρ) : IsCrystallineRep H ρ' :=
  (ArtinGaloisProofs.BreakOnComponent.res1 1 o le_rfl fun g hg => by rw [e g hg]; group).1 h

theorem seed_crys (d9 : I9 d8) {P : Ideal Zb} (hP : Over p P) {j : Qb →+* Ql p} (hj : Ind j P) :
    IsCrystallineRep (localGaloisSubgroup j (d2.k ⊔ d9.F) P) (pullbackToLocalGalois j d8.r0) := by
  have hfd : FiniteDimensional ℚ (d2.k ⊔ d9.F : Fld) := by
    have := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2; infer_instance
  have o := ArtinGaloisProofs.BreakOnComponent.loc_open hfd hj
  have hψ : IsRep d7.frakKCompositumM d8.ψ := d8.hψ.1
  let χ : Fin p → Γ p → (PadicAlgClosure p)ˣ := fun a γ => u00 (d8.ψ ((d8.s a)⁻¹ * res j γ * d8.s a))
  have hkk : d7.kk ≤ d2.k ⊔ d9.F := sup_le le_sup_left ((frakKPlus_le_F d9).trans le_sup_right)
  have e1 : ∀ γ ∈ localGaloisSubgroup j (d2.k ⊔ d9.F) P, pullbackToLocalGalois j d8.r0 γ = PadicHodge.dgL χ γ := by
    intro γ hγ
    obtain ⟨hdec, hgal⟩ := Subgroup.mem_comap.1 hγ
    have hgk : res j γ ∈ Gal d7.kk := gal_anti hkk hgal
    have hd : ∀ a, (d8.s a)⁻¹ * res j γ * d8.s a ∈ Gal d7.frakKCompositumM := by
      intro a
      have hsa : d8.s a ∈ Gal d7.kk := d8.cos.1 a
      have hQ : Over p ((d8.s a)⁻¹ • P) := by
        have := hP.1
        exact ⟨smul_max' _ P, nat_smul_mem _ P p hP.2⟩
      have hdd : (d8.s a)⁻¹ * res j γ * d8.s a ∈ DecompositionGroupAt ((d8.s a)⁻¹ • P) := by
        apply dec_conj
        rw [smul_inv_smul]; exact hdec
      exact ArtinGaloisProofs.InducedRepresentationBreaks.mem_gal_compositum_of_mem_decomposition d7 hQ hdd
        ((Gal d7.kk).mul_mem ((Gal d7.kk).mul_mem ((Gal d7.kk).inv_mem hsa) hgk) hsa)
    refine Units.ext ?_
    show (IndRep d8.s d7.frakKCompositumM d8.ψ (res j γ)).val = _
    rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep_diag hψ d8.cos hgk hd]
    rfl
  refine crys_congr o (fun g hg => e1 g hg) ?_
  refine ((PadicHodge.local_admissibility_laws p).diag p _ χ o).1.2 fun a => ?_
  have hc := (d9.large.2.2.1 P hP j hj a).1
  refine crys_congr o (fun g _ => ?_) hc
  refine Units.ext (Matrix.ext fun i i' => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim i' 0]
  simp [PadicHodge.dgL, χ, u00, pullbackToLocalGalois]

end ArtinGaloisProofs.B3pre2
