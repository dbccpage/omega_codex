import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.AwayFromP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnipotentCharpolySatake
open NumberField DworkFamily.St Polynomial
open LocalCorrespondence (lf)

theorem res_spec' {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) (γ : Γ p) (x : Qb) : j (res j γ x) = γ (j x) :=
  letI := j.toAlgebra
  AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb x

theorem of_deg0 {p : ℕ} [Fact p.Prime] {F : Fld} {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P)
    {γ : Γ p} (hγ : γ ∈ localGaloisSubgroup j F P) (hD : PadicHodge.Deg γ 0 0) : res j γ ∈ WeilDeligneTheory.LocalInertiaGroup F P := by
  refine ⟨fun z => (hj _).2 ?_, hγ.2⟩
  have e : j (((res j γ • z - z : Zb)) : Qb) = γ (j z) - j z := by
    rw [show (((res j γ • z - z : Zb)) : Qb) = res j γ (z : Qb) - z from rfl, map_sub, res_spec']
  rw [e]
  simpa using hD (j z) (LocalLiftingRing.B.norm_int j z)

theorem deg_m1 {p : ℕ} [Fact p.Prime] {F : Fld} {P : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j P)
    {γ : Γ p} (hγ : γ ∈ localGaloisSubgroup j F P) {m : ℕ} (hD : PadicHodge.Deg γ 0 m) (hm : p ^ m = qN F P) :
    WeilDeligneTheory.IsDeg F P (res j γ) (-1) := by
  refine ⟨hγ.2, 0, 1, by norm_num, fun z => (hj _).2 ?_⟩
  have hq : GaloisComparison.qq F P = p ^ m := hm.symm
  rw [hq, pow_one, pow_zero, pow_one]
  have e : j ((((res j γ • z) ^ (p ^ m) - z : Zb)) : Qb) = γ (j z) ^ (p ^ m) - j z := by
    rw [show ((((res j γ • z) ^ (p ^ m) - z : Zb)) : Qb) = (res j γ (z : Qb)) ^ (p ^ m) - z by
      push_cast; rfl, map_sub, map_pow, res_spec']
  rw [e]
  simpa using hD (j z) (LocalLiftingRing.B.norm_int j z)

theorem mat_eq_one {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {M : Matrix (Fin n) (Fin n) (Ql p)}
    (Y : GL (Fin n) ℂ) (h : M.map ι * Y.val = Y.val) : M = 1 := by
  have e1 : M.map ι = 1 := by
    have := congrArg (· * Y⁻¹.val) h
    simpa [mul_assoc] using this
  exact Matrix.map_injective ι.injective (show M.map ι = (1 : Matrix (Fin n) (Fin n) (Ql p)).map ι by
    rw [e1, Matrix.map_one ι (map_zero ι) (map_one ι)])

theorem part2 {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n}
    {P : Ideal Zb} (hP : P.IsMaximal) {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} (θ : (lf v).W ≃* WeilDeligneTheory.WW F P)
    (himg : ∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w).1) (hdeg : ∀ w, WeilDeligneTheory.deg F P (θ w).1 = LocalCorrespondence.LF.deg w)
    (hind : ∀ z : Zb, z ∈ P ↔ spectralNorm (lf v).K (lf v).Kb (i z) < 1)
    {V : LocalCorrespondence.WD (lf v) n} {a : Multiset ℂ} (hU : V.Unr)
    (hroots : ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a)
    (h : RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i V 0) (j : Qb →+* Ql p) (hj : Ind j P) :
    IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧ ∃ rw, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) rw 0 ∧
      ∀ γ ∈ localGaloisSubgroup j F P, ∀ m, PadicHodge.Deg γ 0 m → p ^ m = qN F P →
        (rw γ).charpoly = ((a.map fun z => X - C z).prod).map ι.symm.toRingHom := by
  have := hP
  obtain ⟨r, N, hWD, -, hfull⟩ := h j P ⟨hj, hind⟩
  obtain ⟨u, Y, hu, hcomm, -, hNY, hrel⟩ := hfull trivial
  have hN : N = 0 := by
    rw [hU.1, mul_zero] at hNY
    have e1 : N.map ι = 0 := by simpa using congrArg (· * Y⁻¹.val) hNY
    exact Matrix.map_injective ι.injective (show N.map ι = (0 : Matrix (Fin n) (Fin n) (Ql p)).map ι by
      rw [e1, Matrix.map_zero _ (map_zero ι)])
  subst hN
  have hrel' : ∀ γ ∈ localGaloisSubgroup j F P, ∀ w, RegularReciprocity.St.IsWeilGroupImage i w (res j γ) →
      (r γ).map ι * Y.val = Y.val * (V.ρ w * (u ^ (-LocalCorrespondence.LF.deg w)).val) := fun γ hγ w hw => by
    simpa [LocalCorrespondence.LF.nrm] using hrel γ hγ w hw
  refine ⟨?_, r, hWD, fun γ hγ m hD hm => ?_⟩
  · refine ((PadicHodge.weilDeligneProperties_holds p).cris n _ _ r 0 hWD).2.2 rfl _ le_rfl hWD.1.1 fun γ hγ hD => ?_
    have hII := of_deg0 hj hγ hD
    have hW : res j γ ∈ WeilDeligneTheory.WW F P := WeilDeligneTheory.localInertiaGroup_le_weilGroup hII
    have hθ : (θ (θ.symm ⟨res j γ, hW⟩)).1 = res j γ := by simp
    have hd : LocalCorrespondence.LF.deg (θ.symm ⟨res j γ, hW⟩) = 0 := by rw [← hdeg, hθ]; exact WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup hII
    have e := hrel' γ hγ _ (hθ ▸ himg _)
    rw [hd, unr_one hU _ hd] at e
    simp only [neg_zero, zpow_zero, Units.val_one, mul_one] at e
    exact mat_eq_one ι Y e
  · have h2 : WeilDeligneTheory.IsDeg F P (res j γ) (-1) := deg_m1 hj hγ hD hm
    have hW : res j γ ∈ WeilDeligneTheory.WW F P := WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, h2⟩
    have hθ : (θ (θ.symm ⟨res j γ, hW⟩)).1 = res j γ := by simp
    have hd : LocalCorrespondence.LF.deg (θ.symm ⟨res j γ, hW⟩) = -1 := by rw [← hdeg, hθ]; exact h2.deg_eq
    have e := hrel' γ hγ _ (hθ ▸ himg _)
    rw [hd] at e
    simp only [neg_neg, zpow_one] at e
    apply charpoly_back
    rw [charpoly_of_conj Y e, charpoly_mul_unip _ _ (hcomm _).symm hu, ← charpoly_eq_prod, hroots _ hd]

end ArtinGaloisProofs.UnipotentCharpolySatake
