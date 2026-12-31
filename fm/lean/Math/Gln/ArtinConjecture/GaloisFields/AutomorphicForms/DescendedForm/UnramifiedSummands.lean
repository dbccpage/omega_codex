import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.CharacterSumParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescentsToralLevelZero
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem exists_place_notMem_of_odd (K : Fld) [NumberField K] (p b : ℕ) (hp : p = 2 * b + 1) :
    ∃ w : RamanujanSelberg.Pl K, (p : 𝓞 K) ∉ w.asIdeal := by
  have h2 : Ideal.span {(2 : 𝓞 K)} ≠ ⊤ := by
    intro h
    have e1 := congrArg Ideal.absNorm h
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_top] at e1
    have e : Algebra.norm ℤ (2 : 𝓞 K) = 2 ^ Module.finrank ℤ (𝓞 K) := by
      have := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 K) 2
      simpa using this
    rw [e] at e1
    have hd : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
    have : (2 : ℤ) ^ Module.finrank ℤ (𝓞 K) = ((2 ^ Module.finrank ℤ (𝓞 K) : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.natAbs_natCast] at e1
    have : 2 ≤ 2 ^ Module.finrank ℤ (𝓞 K) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Module.finrank ℤ (𝓞 K) := Nat.pow_le_pow_right (by norm_num) hd
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h2
  have h2M : (2 : 𝓞 K) ∈ M := hle (Ideal.mem_span_singleton_self 2)
  have hne : M ≠ ⊥ := fun e => by
    rw [e, Ideal.mem_bot] at h2M
    exact two_ne_zero h2M
  refine ⟨⟨M, hM.isPrime, hne⟩, fun hpM => ?_⟩
  have : (1 : 𝓞 K) ∈ M := by
    have e : (1 : 𝓞 K) = (p : 𝓞 K) - (b : 𝓞 K) * 2 := by rw [hp]; push_cast; ring
    rw [e]
    exact M.sub_mem hpM (M.mul_mem_left _ h2M)
  exact hM.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem in_S0 {B : Base} {D : Datum B} (hS : D.S0p) (w : RamanujanSelberg.Pl D.K) (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) :
    D.LiesAbovePlaceSet₂ D.S0 w := by
  obtain ⟨P, hPm, hPw⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over w
  have := hPm.isPrime
  have hpP : (B.p : Zb) ∈ P := by
    have : (B.p : 𝓞 D.K) ∈ P.under (𝓞 D.K) := hPw ▸ hp
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at this
    exact this
  have hpF : (B.p : 𝓞 D.F) ∈ P.under (𝓞 D.F) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hpP
  have hne : P.under (𝓞 D.F) ≠ ⊥ := fun e => by
    rw [e, Ideal.mem_bot] at hpF
    exact (Nat.cast_ne_zero.2 B.fp.out.ne_zero) hpF
  let v : RamanujanSelberg.Pl D.F := ⟨P.under (𝓞 D.F), inferInstance, hne⟩
  exact ⟨v, (hS v).2 hpF, P, hPm, hPw, rfl⟩

theorem not_in {B : Base} {D : Datum B} {Z Z' : Set (RamanujanSelberg.Pl D.F)} {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (Z \ Z') w) :
    ¬ D.LiesAbovePlaceSet₂ Z' w := by
  rintro ⟨v', hv', hov'⟩
  obtain ⟨v, hv, hov⟩ := hw
  have e1 := (ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK w v).1 hov
  have e2 := (ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK w v').1 hov'
  have : v = v' := HeightOneSpectrum.ext (e1.trans e2.symm)
  exact hv.2 (this ▸ hv')

theorem sum_one_of_unr {x : LocalCorrespondence.LF} {n : ℕ} {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U 0 V)
    (hV : V.Unr) (u : x.W) (hu : LocalCorrespondence.LF.deg u = 0) (k : Fin n) : (U k).ρ u 0 0 = 1 := by
  obtain ⟨J, hJ, h1, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  have hρ : V.ρ u = 1 := by
    have hz : ∀ z, V.ρ u *ᵥ z = z := fun z => by
      have hz : z ∈ V.inv := hV.2 ▸ Submodule.mem_top
      simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker] at hz
      have := hz u hu
      simpa [Matrix.sub_mulVec, sub_eq_zero] using this
    exact Matrix.toLin'.injective (LinearMap.ext fun z => by simp [hz z])
  have e := h1 u
  rw [hρ, one_mul] at e
  obtain ⟨v, rfl⟩ := hJ
  have hd : Matrix.diagonal (fun k => (U k).ρ u 0 0) = 1 := by
    have := congrArg (v⁻¹.val * ·) e
    simpa [← mul_assoc] using this.symm
  have := congrFun (congrFun hd k) k
  simpa using this

end ArtinGaloisProofs.DescentsToralLevelZero
