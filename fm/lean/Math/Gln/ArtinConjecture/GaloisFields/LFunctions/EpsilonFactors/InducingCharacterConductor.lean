import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
set_option autoImplicit false
set_option linter.style.haveILetI false
open scoped Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.a5e_cond
open LocalCorrespondence LocalCorrespondence.LF

theorem one_lt_q (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem weilDeligne_one_monodromy_eq_zero {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x 1) : V.N = 0 := by
  obtain ⟨k, hk⟩ := V.nil
  have h : (V.N 0 0) ^ k = 0 := by
    rw [← Matrix.det_fin_one V.N, ← Matrix.det_pow, hk, Matrix.det_zero]
  ext i j
  fin_cases i; fin_cases j
  exact eq_zero_of_pow_eq_zero h

theorem irr_not_unr {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (hn : 2 ≤ n) (hI : V.Irr) : ¬ V.Unr := by
  intro hU
  have h1 := ((ArtinGaloisProofs.LocalParameterResInd.unr_iff _).1 hU).2
  have hc : ∀ a b : x.W, V.ρ a * V.ρ b = V.ρ b * V.ρ a := fun a b => by
    have hd : LocalCorrespondence.LF.deg ((b * a)⁻¹ * (a * b)) = 0 := by simp [LocalCorrespondence.LF.deg]; ring
    have := h1 _ hd
    rw [← map_mul, ← map_mul]
    calc V.ρ (a * b) = V.ρ ((b * a) * ((b * a)⁻¹ * (a * b))) := by rw [mul_inv_cancel_left]
      _ = V.ρ (b * a) := by rw [map_mul V.ρ (b * a), this, mul_one]
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hs : ∀ w, ∀ v : Fin n → ℂ, ∃ c : ℂ, V.ρ w *ᵥ v = c • v := fun w => by
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (V.ρ w).mulVecLin
    have hst : ∀ u, ∀ v ∈ Module.End.eigenspace (V.ρ w).mulVecLin c,
        V.ρ u *ᵥ v ∈ Module.End.eigenspace (V.ρ w).mulVecLin c := fun u v hv => by
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    rcases hI.2 _ hst with h | h
    · exact absurd h hc'
    · intro v
      exact ⟨c, Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)⟩
  set v0 : Fin n → ℂ := Pi.single ⟨0, by omega⟩ 1 with hv0
  rcases hI.2 (ℂ ∙ v0) (fun w v hv => by
      obtain ⟨c, hc'⟩ := hs w v
      rw [hc']
      exact Submodule.smul_mem _ _ hv) with h | h
  · have := congrFun (Submodule.span_singleton_eq_bot.1 h) ⟨0, by omega⟩
    simp [hv0] at this
  · have hm : (Pi.single ⟨1, by omega⟩ 1 : Fin n → ℂ) ∈ ℂ ∙ v0 := h ▸ Submodule.mem_top
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 hm
    have := congrFun hc' ⟨1, by omega⟩
    simp [hv0] at this

theorem ramified_of_induced_irreducible {x y : LocalCorrespondence.LF} {n : ℕ} (j : LocalCorrespondence.Ext x y) (χ : LocalCorrespondence.WD y 1) (U : LocalCorrespondence.WD x n) (hn : 2 ≤ n)
    (hd : j.deg = n) (hq : y.q = x.q ^ n) (hI : LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) U) (hU : U.Irr) :
    ArtinGalois.EllipticWhittakerLocal.IsRamifiedWeilCharacter χ := by
  by_contra h
  have hχ : χ.Unr := (ArtinGaloisProofs.LocalParameterResInd.unr_iff _).2 ⟨weilDeligne_one_monodromy_eq_zero χ, fun w hw => by
    by_contra hne
    exact h ⟨w, hw, hne⟩⟩
  exact irr_not_unr U hn hU (ArtinGaloisProofs.LocalParameterResInd.unr_ind hI (one_lt_q x) (fun _ => by rw [hd]; exact hq)
    (fun _ => by omega) (fun _ => hχ))

theorem psi_ex {x y : LocalCorrespondence.LF} (hS : LocalCorrespondence.LocalDataNonempty) (e : LocalCorrespondence.Ext x y) (he : 0 < e.deg) (D : LocalCorrespondence.Ms x) :
    ∃ D' : LocalCorrespondence.Ms y, ∀ b, D'.ψ b = D.ψ (e.tr b) := by
  letI := e.f.toAlgebra
  haveI : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  haveI : FiniteDimensional x.K y.K := Module.finite_of_finrank_pos he
  haveI : ContinuousSMul x.K y.K := continuousSMul_of_algebraMap _ _ e.cont
  let ψ' : AddChar y.K Circle := D.ψ.compAddMonoidHom (Algebra.trace x.K y.K).toAddMonoidHom
  have hc : Continuous ψ' := D.cont.comp (Algebra.trace x.K y.K).continuous_of_finiteDimensional
  have hne : ψ' ≠ 1 := by
    intro h1
    refine D.ne (DFunLike.ext _ _ fun a => ?_)
    obtain ⟨b, rfl⟩ := Algebra.trace_surjective x.K y.K a
    simpa [ψ'] using DFunLike.congr_fun h1 b
  obtain ⟨D', hD⟩ := (hS.1 y).2.1 ψ' hc hne
  exact ⟨D', fun b => by rw [hD]; rfl⟩

theorem pow_q {x y : LocalCorrespondence.LF} {n : ℕ} (hq : y.q = x.q ^ n) (e : ℕ) (s : ℂ) :
    ((x.q : ℂ) ^ (-s)) ^ (e * n) = ((y.q : ℂ) ^ (-s)) ^ e := by
  rw [hq, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, ← pow_mul, mul_comm e n]

end ArtinGaloisProofs.a5e_cond

namespace ArtinGalois.EllipticWhittakerLocal

theorem e3Cond_holds : ArtinGalois.EllipticWhittakerLocal.E3Cond := by
  intro hSC hPsi hTr hE2b hCC hEps a εf rr hL hA hS hN x y n e σ j χ ϖ hp hodd hell hdeg hq hϖ hϖ' hind ϖ' huy
  have hn : 2 ≤ n := hp.two_le
  have hir : (rr x n σ).Irr := (hL.2.2.sc x n σ (by omega)).1 (hSC x n e σ (by omega) hell)
  have hram : IsRamifiedWeilCharacter χ := ArtinGaloisProofs.a5e_cond.ramified_of_induced_irreducible j χ _ hn hdeg hq hind hir
  obtain ⟨D, hD⟩ := hPsi hS x
  obtain ⟨D', hD'⟩ := ArtinGaloisProofs.a5e_cond.psi_ex hS j (by omega) D
  have hun : UnrExt j n := ⟨hdeg, by omega, hq⟩
  obtain ⟨Φ, hΦ⟩ := (hS.1 x).2.2
  obtain ⟨Φ', hΦ'⟩ := (hS.1 y).2.2
  obtain ⟨c, hc, hce⟩ := hE2b a εf rr hL hS x D n e σ Φ hn hodd hell hD hΦ
  obtain ⟨d, hd, hde⟩ := hEps a εf rr hL hA hS x y j n D D' χ (rr x n σ) Φ Φ' hun hD hD' hΦ hΦ' hram hind
  obtain ⟨-, h1, h2⟩ := hCC a εf rr hL y D' χ Φ' ϖ' e huy (hTr x y j n D D' hun hD hD') hΦ' hram
    ⟨c / d, div_ne_zero hc hd, fun s => by
      rw [← ArtinGaloisProofs.a5e_cond.pow_q hq e s, div_mul_eq_mul_div, eq_div_iff hd, mul_comm, ← hde s, hce s]⟩
  exact ⟨h1, h2⟩

end ArtinGalois.EllipticWhittakerLocal
