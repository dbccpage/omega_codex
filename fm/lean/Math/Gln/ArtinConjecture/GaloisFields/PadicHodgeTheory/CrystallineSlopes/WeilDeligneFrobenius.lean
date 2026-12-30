import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineSlopes.InversePeriodMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped TensorProduct Matrix
open Polynomial

noncomputable section
namespace ArtinGaloisProofs.UnramifiedSlopeZero
open PadicHodge PadicHodge.Z PadicHodge.W PadicHodge.G

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem pow_in {H' : Subgroup (Γ p)} (hH' : IsOpen (H' : Set (Γ p))) (γ : Γ p) : ∃ k, 0 < k ∧ γ ^ k ∈ H' := by
  have : Finite (Γ p ⧸ H') := Subgroup.quotient_finite_of_isOpen H' hH'
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => ((γ ^ k : Γ p) : Γ p ⧸ H'))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨m + 1, m.succ_pos, ?_⟩
  have := QuotientGroup.eq.1 e
  rwa [show i + m + 1 = i + (m + 1) by omega, pow_add, ← mul_assoc, inv_mul_cancel, one_mul] at this

theorem r_pow {H : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N}
    (h : IsWeilDeligneRepOf H ρ r N) {γ : Γ p} (hγ : γ ∈ H) {f : ℕ} (hd : Deg γ 0 f) (m : ℕ) :
    r (γ ^ (m + 1)) = r γ ^ (m + 1) := by
  have hm := (SemistableCompatibility.wd_str n H ρ r N h).2.2.1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ γ, hm _ (pow_mem hγ _) _ hγ ⟨_, _, PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd _⟩ ⟨_, _, hd⟩, ih, ← pow_succ]

theorem wd_frob {H : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    (h : IsWeilDeligneRepOf H ρ r 0) {γ : Γ p} (hγ : γ ∈ H) {f : ℕ} (hd : Deg γ 0 f) :
    ∃ (H' : Subgroup (Γ p)) (V : GL (Fin n) (TT p)) (k : ℕ), IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ 0 < k ∧
      (∀ g ∈ H', matrixPeriodAction ρ g V.val = V.val) ∧
      V.val.map (algClosureTensorMap φT)^[f * k] = V.val * (r γ ^ k).map (algebraMap _ _) := by
  have hrp := r_pow h hγ hd
  obtain ⟨-, H', Wm, hH', hle, hinv, hN, hfr⟩ := h
  obtain ⟨k, hk, hkH⟩ := pow_in hH' γ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hdk : Deg (γ ^ (m + 1)) 0 (f * (m + 1)) := by
    simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd (m + 1)
  have hF := hfr _ (hle hkH) 0 _ hdk
  rw [hinv _ hkH, hrp m] at hF
  simp only [Function.iterate_zero] at hF
  let V' := Matrix.GeneralLinearGroup.map ΨX.toRingHom Wm
  have i1 : ∀ g ∈ H', acT σX ρ g V'.val = V'.val := fun g hg =>
    (ac_Ψ g _).trans (congrArg (·.map ΨX) (hinv g hg))
  have i2 : V'.val.map (fun f => -derivative f) = 0 := by
    have := congrArg (·.map ΨX) hN
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, ΨX_N] at this
    have e : V'.val = Wm.val.map ΨX := rfl
    rw [e, Matrix.map_map]
    simpa [Function.comp_def] using this
  have i3 : V'.val.map φX^[f * (m + 1)] = V'.val * (r γ ^ (m + 1)).map (algebraMap _ _) := by
    have := congrArg (·.map ΨX) hF
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, Ψ_iter] at this
    exact this
  let V := Matrix.GeneralLinearGroup.map (Polynomial.constantCoeff (R := TT p)) V'
  have hC : V'.val = V.val.map C := Matrix.ext fun i j =>
    const_of_der _ (by simpa using congrFun (congrFun i2 i) j)
  refine ⟨H', V, m + 1, hH', hle, hk, fun g hg => ?_, ?_⟩
  · apply Matrix.map_injective C_injective
    show (matrixPeriodAction ρ g V.val).map C = V.val.map C
    rw [← acT_map_C, ← hC, i1 g hg]
  · apply Matrix.map_injective C_injective
    show (V.val.map (algClosureTensorMap φT)^[f * (m + 1)]).map C = (V.val * (r γ ^ (m + 1)).map (algebraMap _ _)).map C
    rw [Matrix.map_mul, Matrix.map_map]
    have e1 : (V.val.map ((algClosureTensorMap φT)^[f * (m + 1)])).map C = (V.val.map C).map φX^[f * (m + 1)] := by
      rw [Matrix.map_map, Matrix.map_map]
      congr 1
      funext a
      exact (φX_iter _ a).symm
    rw [Matrix.map_map] at e1
    rw [e1, ← hC, i3, hC]
    rfl

end ArtinGaloisProofs.UnramifiedSlopeZero
