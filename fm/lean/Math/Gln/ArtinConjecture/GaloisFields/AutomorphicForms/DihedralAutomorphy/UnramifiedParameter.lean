import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.EmbeddingsAndInertia
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
open DworkFamily.St
open scoped NumberField
noncomputable section
namespace ArtinGaloisProofs.DihedralAutomorphy

theorem exp_one_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsNilpotent M)
    (h : IsNilpotent.exp M = 1) : M = 0 := by
  obtain ⟨u, hu, -, e⟩ := DeRhamReciprocity.F.NilpotentExponentialRank.exp_sub_one hM
  rw [h, sub_self] at e
  exact (hu.mul_left_eq_zero).1 e.symm

theorem eq_one_of_isSemisimple_of_unipotent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hs : Module.End.IsSemisimple A.mulVecLin)
    (hn : IsNilpotent (A - 1)) : A = 1 := by
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  have hA : e A = A.mulVecLin := rfl
  have he : e (A - 1) = A.mulVecLin - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) 1 := by
    rw [map_sub, map_one, hA, map_one]
  have hss : Module.End.IsSemisimple (e (A - 1)) := by
    rw [he]; exact Module.End.isSemisimple_sub_algebraMap_iff.2 hs
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple (hn.map e) hss
  have : A - 1 = 0 := e.injective (by rw [h0, map_zero])
  exact sub_eq_zero.1 this

theorem wd_unr {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (c : x.W → ℂ)
    (h : ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w * IsNilpotent.exp (c w • V.N) = 1)
    (h0 : ∃ w, LocalCorrespondence.LF.deg w = 0 ∧ c w ≠ 0) : V.Unr := by
  have hN : ∀ a : ℂ, IsNilpotent (a • V.N) := fun a => by
    obtain ⟨k, hk⟩ := V.nil
    exact ⟨k, by rw [smul_pow, hk, smul_zero]⟩
  have key : ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w = 1 := by
    intro w hw
    have e : V.ρ w = IsNilpotent.exp (-(c w • V.N)) := by
      have := congrArg (· * IsNilpotent.exp (-(c w • V.N))) (h w hw)
      simp only [one_mul, mul_assoc, IsNilpotent.exp_mul_exp_neg_self (hN _), mul_one] at this
      exact this
    apply eq_one_of_isSemisimple_of_unipotent (V.ss w)
    rw [e]
    exact IsNilpotent.isNilpotent_exp_sub_one (by rw [← neg_smul]; exact hN _)
  obtain ⟨w0, hw0, hc0⟩ := h0
  have e1 : IsNilpotent.exp (c w0 • V.N) = 1 := by
    have := h w0 hw0
    rwa [key w0 hw0, one_mul] at this
  have e2 := exp_one_eq (hN _) e1
  have hN0 : V.N = 0 := (smul_eq_zero.1 e2).resolve_left hc0
  refine ⟨hN0, ?_⟩
  rw [eq_top_iff]
  intro v _
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
  intro w hw
  simp [key w hw]

theorem nrm_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by
  simp [LocalCorrespondence.LF.nrm]

theorem cancel_left {n : ℕ} (X : GL (Fin n) ℂ) {M : Matrix (Fin n) (Fin n) ℂ} (h : X.val = X.val * M) : M = 1 := by
  have := congrArg (fun Y => (X⁻¹).val * Y) h
  simp only [← mul_assoc, Units.inv_mul] at this
  simpa using this.symm

theorem unr_off {F : Fld} [NumberField F] {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (ρ : Rep p n)
    {v : RamanujanSelberg.Pl F} {i : Qb →+* (LocalCorrespondence.lf v).Kb} (hi : RegularReciprocity.St.Over v i) {P : Ideal Zb} (hP : P.IsMaximal)
    (hiP : ∀ z : Zb, z ∈ P ↔ ArtinGaloisProofs.F10_two.sp (i z) < 1) (hu : RegularReciprocity.St.UnrAt F P ρ)
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hW : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) : V.Unr := by
  obtain ⟨Φ, t, u, X, -, -, -, ⟨a0, ha0, ht0⟩, -, -, -, hrel⟩ := hW
  refine wd_unr V (fun w => ι (t w)) (fun w hw => ?_) ⟨a0, ha0, fun h => ht0 (by simpa using h)⟩
  obtain ⟨g, ⟨hg, hgF⟩, -⟩ := RegularReciprocity.WeilDeligneComparison₂.img_ex i hi w
  have hI : g ∈ Ine P := ArtinGaloisProofs.F10_two.mem_inertia_of_weil_deg_zero hi hP hiP hw hg
  have h1 : ρ g = 1 := hu g ⟨hI, hgF⟩
  have hg' : RegularReciprocity.St.IsWeilGroupImage i (Φ ^ (0 : ℤ) * w) g := by simpa using hg
  have e := hrel 0 w g hw hg'
  simp only [h1, zpow_zero, one_mul, Units.val_one, mul_one, nrm_zero, one_smul] at e
  rw [Matrix.map_one _ (map_zero ι) (map_one ι), one_mul] at e
  exact cancel_left X e


theorem unr_at_p {F : Fld} [NumberField F] {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (ρ : Rep p n)
    {v : RamanujanSelberg.Pl F} {i : Qb →+* (LocalCorrespondence.lf v).Kb} (hi : RegularReciprocity.St.Over v i) (hp : (p : 𝓞 F) ∈ v.asIdeal)
    (hcr : ∀ P, ArtinGalois.Data.Over p P → ∀ j : Qb →+* Ql p, Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ))
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n) (hW : RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i V 0) : V.Unr := by
  obtain ⟨-, hS⟩ := RegularReciprocity.LocalGlobal₂.locSan
  obtain ⟨-, -, -, -, hj⟩ := hS F v
  obtain ⟨j, P, hSP, hvP, hγ⟩ := hj p i hi hp
  obtain ⟨r, N, hWD, -, hfull⟩ := hW j P hSP
  obtain ⟨u, X, -, -, -, hNX, hr⟩ := hfull trivial
  have hPmax : P.IsMaximal := PadicHodge.Ind.max hSP.1
  have hpP : (p : Zb) ∈ P := by
    have h1 : (p : 𝓞 F) ∈ P.under (𝓞 F) := hvP ▸ hp
    simpa [Ideal.under, Ideal.mem_comap] using h1
  have hc := hcr P ⟨hPmax, hpP⟩ j hSP.1
  have hN0 : N = 0 := PadicHodge.Z.cris_N hWD hc
  obtain ⟨m, -, hm⟩ := AutomorphyLiftingStatement.card_pow (k := F) inferInstance hPmax (Fact.out : p.Prime) hpP
  refine ⟨?_, ?_⟩
  · rw [hN0] at hNX
    have e : X.val * V.N = 0 := by rw [← hNX]; simp
    have := congrArg (fun Y => (X⁻¹).val * Y) e
    simpa [← mul_assoc] using this
  · rw [eq_top_iff]
    intro x _
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
    intro w hw
    obtain ⟨γ, ⟨hγm, hImg, hdeg⟩, -⟩ := hγ w
    have hd : PadicHodge.Deg γ 0 0 := hdeg m 0 0 hm (by simp [hw])
    have hr1 : r γ = 1 := PadicHodge.Z.isWD_eq_one_of_sSt_of_deg_zero hWD (PadicHodge.semistable_of_crystalline hc) hγm hd
    have e := hr γ hγm w hImg
    rw [hr1, Matrix.map_one _ (map_zero ι) (map_one ι), one_mul, nrm_zero, one_smul, hw, neg_zero,
      zpow_zero, Units.val_one, mul_one] at e
    simp [cancel_left X e]
end ArtinGaloisProofs.DihedralAutomorphy
