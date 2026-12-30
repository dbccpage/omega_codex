import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterAboveP.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharacterUnramifiedAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)

theorem card_pow {k : Fld} [NumberField k] (v : RamanujanSelberg.Pl k) {p : ℕ} [hp : Fact p.Prime]
    (h : (p : 𝓞 k) ∈ v.asIdeal) : ∃ m : ℕ, Nat.card (𝓞 k ⧸ v.asIdeal) = p ^ m := by
  haveI := v.isMaximal
  letI : Field (𝓞 k ⧸ v.asIdeal) := Ideal.Quotient.field _
  haveI : Finite (𝓞 k ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  haveI : CharP (𝓞 k ⧸ v.asIdeal) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).2 (by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact h)
  letI := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 k ⧸ v.asIdeal) p
  exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem unr_of_one {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x 1) (h : ∀ u, LocalCorrespondence.LF.deg u = 0 → V.ρ u = 1) : V.Unr := by
  refine ⟨?_, ?_⟩
  · have t := Matrix.isNilpotent_trace_of_isNilpotent V.nil
    rw [Matrix.trace_fin_one, isNilpotent_iff_eq_zero] at t
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, t]; rfl
  · refine eq_top_iff.2 fun v _ => ?_
    simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    rw [h u hu]
    simp

theorem eq_one_of_tr {M : Matrix (Fin 1) (Fin 1) ℂ} (h : M.trace = 1) : M = 1 := by
  rw [Matrix.trace_fin_one] at h
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]; rfl

theorem unr_of_crys {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {χ : RamanujanSelberg.G k 1 → ℂ}
    {hχ : RamanujanSelberg.IsCuspForm χ} {ρ : Rep p 1} (hB : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, hχ⟩ ρ) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {w' : RamanujanSelberg.Pl k} {P' : LocalCorrespondence.WD (lf w') 1} (hp : (p : 𝓞 k) ∈ w'.asIdeal)
    (hP : ArtinGalois.Aut.HasFiniteLocalParameter r w' χ P')
    (hc : ∀ j P, DworkFamily.St.Ind j P → w'.asIdeal = P.under (𝓞 k) → DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j ρ)) :
    P'.Unr := by
  obtain ⟨σ, hσ, X, -, hX⟩ := hP
  obtain ⟨-, ⟨i, hi⟩, -, -, hLS⟩ := RegularReciprocity.LocalGlobal₂.locSan.2 k w'
  obtain ⟨j, P, hS, hv, hw⟩ := hLS p i hi hp
  obtain ⟨r', N, hwd, htr, -⟩ := (hB.2.2.2 a ε r hL w' σ i hσ hi).2 hp j P hS
  obtain ⟨m, hm⟩ : ∃ m, DworkFamily.St.qN k P = p ^ m := by
    rw [DworkFamily.St.qN, ← hv]; exact card_pow w' hp
  have hss := PadicHodge.semistable_of_crystalline (hc j P hS.1 hv)
  refine unr_of_one P' fun u hu => ?_
  obtain ⟨γ, ⟨hγ, him, hdeg⟩, -⟩ := hw u
  have hd : PadicHodge.Deg γ 0 0 := hdeg m 0 0 hm (by simp [hu])
  have h1 := PadicHodge.Z.isWD_eq_one_of_sSt_of_deg_zero hwd hss hγ hd
  have t := htr γ hγ u him
  rw [h1] at t
  have hV : (r _ _ σ).ρ u = 1 := eq_one_of_tr (by
    rw [LocalCorrespondence.WD.tr, LocalCorrespondence.LF.nrm, hu] at t
    simpa using t.symm)
  have := hX u
  rw [hV, Matrix.mul_one] at this
  calc P'.ρ u = P'.ρ u * X.val * X⁻¹.val := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    _ = 1 := by rw [this, ← Units.val_mul, mul_inv_cancel, Units.val_one]

end ArtinGaloisProofs.CharacterUnramifiedAtP
