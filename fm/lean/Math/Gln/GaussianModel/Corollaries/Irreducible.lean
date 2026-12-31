import Gln.GaussianModel.Corollaries.Basic
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.InvariantMean

namespace ModelCorollaries.Statement

open Matrix ComplexConjugate
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean mean_mul exists_scalar exists_rep)

variable {G : Type} {n d : ℕ}

theorem roots_of_isConj {A B : Matrix (Fin n) (Fin n) ℂ} : IsConj A B → A.charpoly.roots = B.charpoly.roots := fun ⟨P, e⟩ => by
  rw [(Units.eq_mul_inv_iff_mul_eq P).2 e.eq.symm, charpoly_mul_comm, Units.inv_mul_cancel_left]

theorem IsIrreducible.of_semiconj {ρ σ : G → Matrix (Fin n) (Fin n) ℂ} (i : IsIrreducible ρ) (P : GL (Fin n) ℂ) (e : ∀ g, SemiconjBy P.1 (ρ g) (σ g)) :
    IsIrreducible σ := ⟨i.1, fun V h => by
  have onto : Function.Surjective P.1.mulVecLin := mulVec_surjective_iff_isUnit.2 P.isUnit
  rw [← V.map_comap_eq_of_surjective onto]
  obtain k | k := i.2 (V.comap P.1.mulVecLin) fun g x m => by simpa [(e g).eq] using h g _ m
  · exact .inl (by simp [k])
  · exact .inr (by rw [k, Submodule.map_top, LinearMap.range_eq_top.2 onto])⟩

variable [Group G] [TopologicalSpace G] {ρ : Rep G n}

theorem mean_ne (pos : 0 < n) : ¬Mean (fun g => (ρ g).1.trace * conj (ρ g).1.trace) 0 := fun z => by
  have := NeZero.of_pos pos
  obtain ⟨V, mem, h⟩ := mean_mul (mat_inv ρ) (mat_inv ρ)
  obtain rfl : V = ⊥ := Submodule.finrank_eq_zero.1 (mod_cast h.unique z)
  exact one_ne_zero ((Submodule.mem_bot ℂ).1 ((mem 1).2 fun g => by simp [← map_mul]))

namespace IsIrreducible

variable (i : IsIrreducible fun g => (ρ g).1)
include i

theorem schur : Automorphic.Curve.Schur (mat ρ) := fun M k => by
  have := NeZero.of_pos i.1
  obtain ⟨c, ne⟩ := Module.End.exists_eigenvalue M.toLin'
  have top := (i.2 (Module.End.eigenspace M.toLin' c) fun g x m => by
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at m ⊢
    rw [mulVec_mulVec, show M * (ρ g).1 = (ρ g).1 * M from k g, ← mulVec_mulVec, m, mulVec_smul]).resolve_left ne
  exact ⟨c, ext_iff_mulVec.2 fun x => by
    rw [smul_mulVec, one_mulVec]; exact Module.End.mem_eigenspace_iff.1 (top.ge (Submodule.mem_top (x := x)))⟩

theorem meets {σ : G →* Matrix (Fin d) (Fin d) ℂ} (w : ∀ g, σ g⁻¹ = (σ g)ᴴ) (h : ¬Mean (fun g => (ρ g).1.trace * conj (σ g).trace) 0) :
    ∃ M : Matrix (Fin n) (Fin d) ℂ, M * Mᴴ = 1 ∧ ∀ g, (ρ g).1 * M = M * σ g := by
  have := NeZero.of_pos i.1
  obtain ⟨V, mem, a⟩ := mean_mul (mat_inv ρ) w
  obtain ⟨M, m, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V) (by rintro rfl; exact h (by simpa [mat_apply] using a))
  obtain ⟨c, e⟩ := exists_scalar (mat_inv ρ) w i.schur z ((mem M).1 m)
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, c = s * s := ⟨√(∑ j, Complex.normSq (M 0 j))⁻¹, by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.2 (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)), Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_apply, mul_assoc, Complex.mul_conj, Finset.mul_sum] using congr($e 0 0))⟩
  have k g : mat ρ g * M = M * σ g := by simpa [Matrix.mul_assoc, ← map_mul] using congr($((mem M).1 m g) * σ g)
  exact ⟨(s : ℂ) • M, by simpa [smul_smul, -Complex.coe_smul] using e, fun g => by rw [Matrix.mul_smul, Matrix.smul_mul, ← k, mat_apply]⟩

theorem iso {σ : Rep G n} (e : ∀ g, (σ g).1.trace = (ρ g).1.trace) : ∃ U, ∀ g, σ g = U * ρ g * U⁻¹ := by
  obtain ⟨M, one, h⟩ := i.meets (mat_inv σ) (by simpa only [mat_apply, e] using mean_ne i.1)
  let U : unitaryGroup (Fin n) ℂ := ⟨M, mem_unitaryGroup_iff.2 one⟩
  exact ⟨U⁻¹, fun g => by rw [inv_inv, mul_assoc, show ρ g * U = U * σ g from Subtype.ext (h g), inv_mul_cancel_left]⟩

theorem not_sum {a b f f'} (p : IsChar a f) (q : IsChar b f') (e : ∀ g, (ρ g).1.trace = f g + f' g) : a = 0 ∨ b = 0 := by
  have dim : n = a + b := by have := e 1; rw [(isChar_mat ρ).map_one, p.map_one, q.map_one] at this; exact_mod_cast this
  have zero {a f} (p : IsChar a f) (l : a < n) : Mean (fun g => (ρ g).1.trace * conj (f g)) 0 := by
    obtain ⟨σ, w, t⟩ := exists_rep p
    by_contra h
    obtain ⟨M, one, -⟩ := i.meets w (by simpa only [t] using h)
    exact l.not_ge (by simpa only [one, rank_one, Fintype.card_fin] using (rank_mul_le_left M Mᴴ).trans (rank_le_width _))
  by_contra! ne
  exact mean_ne (ρ := ρ) i.1 (by
    convert (zero p (by omega)).add (zero q (by omega)) using 1
    · ext g; rw [Pi.add_apply, ← mul_add, ← map_add, ← e]
    · simp)

end ModelCorollaries.Statement.IsIrreducible
