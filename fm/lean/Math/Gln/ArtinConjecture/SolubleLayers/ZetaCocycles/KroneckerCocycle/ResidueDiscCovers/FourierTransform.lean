import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Fourier
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] {U : Unif p K} {N : ℕ}

open FT.FourierWeights in
open scoped Symb in
theorem Tower.exists_fourier_all (T : Tower U (N + 1)) (hU : U.π = p) (z : P.Roots p) :
    ∃ 𝔉, ∀ I I' v v', Function.Bijective (Sum.elim I I') → (T.G 0 (Nat.zero_le _)).IsBase I v → (T.G N N.le_succ).IsBase I' v' →
      (∀ a : K, T.w (a • (T.mul N N.lt_succ_self).map v v') = psi z a) →
        (T.G 0 (Nat.zero_le _)).IsFourier z U (T.G N N.le_succ) I I' v v' 𝔉 := by
  by_contra! H
  obtain ⟨I, I', v, v', h, hv, hv', e, -⟩ := H 0
  obtain ⟨_, _, _, _, E, hE⟩ := pair_of (T.mul N N.lt_succ_self) T.isMult z h hv hv' one_ne_zero (by simpa only [one_smul] using e)
  obtain ⟨F, _, -, n, o, hF⟩ := exists_normal E
  obtain ⟨I, I', v, v', h, hv, hv', e, H⟩ := H F
  obtain ⟨_, _, _, _, E', hE'⟩ := pair_of (T.mul N N.lt_succ_self) T.isMult z h hv hv' one_ne_zero (by simpa only [one_smul] using e)
  obtain ⟨F', C, hC, n', -, hF'⟩ := exists_normal E'
  have i : Inter E' F := by
    have i := inter E hF
    obtain ⟨_, w, _⟩ := E
    obtain ⟨_, w', _⟩ := E'
    obtain rfl : w = w' := hE.trans hE'.symm
    exact ⟨i.W, i.shear⟩
  obtain ⟨c, hc⟩ := (inter E' hF').unique i fun α q => by rw [← norm_eq_zero, ← n', q, norm_zero]
  replace hc α : F α = c • F' α := DFunLike.ext _ _ fun a => (hc α a).trans (mul_comm _ _)
  have c1 := n (.single Symb.onePole)
  rw [hc, norm_smul, n', mul_eq_right₀ (norm_ne_zero_iff.2 (DFunLike.ne_iff.2 ⟨Symb.onePole, by simp [M.single_apply]⟩))] at c1
  exact H (E'.isFourier U rfl rfl (C := c * C) (by rwa [norm_mul, c1, one_mul]) o fun Ψ h => by rw [hc, hF' Ψ h, smul_smul])

end ArtinSoluble.C.Rec
