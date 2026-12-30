import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.PointDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.BaseChangeCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.CuspidalFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Existence
namespace ArtinSoluble.L.Purity₂.Mod
open Fam LimitFormBaseChange
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {π : ℕ → Z.Form} {f : ℕ} {O : Coef p}

theorem exists_moves : ∃ y : 𝔾 p → ℤ_[p], IsHom D.K D.pR y ∧ ∃ g ∈ D.K, eps p g = 1 ∧ y g ≠ 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c ∉ D.B.LimitFieldOfE := by
    by_contra! h
    simpa [(Subgroup.eq_top_iff' D.B.LimitFieldOfE.toSubgroup).2 h] using D.B.index_EL_eq_two
  obtain ⟨x, -, ⟨a : x ∈ D.K, b : c * x * c⁻¹ ∈ D.K⟩, n⟩ :=
    D.B.exists_ell_ne (D.K ⊓ D.K.comap (MulAut.conj c).toMonoidHom (IsTopologicalGroup.continuous_conj c)) (D.B.place_mem 1)
  obtain ⟨m, -, mx⟩ := isCompact_univ.exists_isMaxOn ⟨1, trivial⟩ D.B.continuous_ell.norm.continuousOn
  rw [isMaxOn_univ_iff] at mx
  have add {x y} (a : x ∈ D.K.toSubgroup) (b : y ∈ D.K.toSubgroup) := D.B.ell_mul (Base.Over.le_E a) (Base.Over.le_E b)
  refine ⟨fun g => ⟨D.B.ell g / D.B.ell m, (norm_div ..).trans_le (div_le_one_of_le₀ (mx g) (norm_nonneg _))⟩,
    ⟨fun _ a _ b => Subtype.ext ((congrArg (· / _) (add a b)).trans (add_div ..)), ((D.B.continuous_ell.div_const _).subtype_mk _).continuousOn,
      fun w n g i _ => Subtype.ext (div_eq_zero_iff.2 (.inl (D.B.ell_unr (fun h => n (.inl h)) i)))⟩, _, div_mem a b, by simp, fun e => n ?_⟩
  obtain e | e := div_eq_zero_iff.1 (congrArg Subtype.val e)
  · have := add (div_mem a b) b
    rw [e, div_mul_cancel, D.B.ell_conj] at this
    simpa [Base.sign, hc, self_eq_neg] using this
  · simpa [e] using mx x

end ArtinSoluble.L.Purity₂.Mod
