import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.Part02
import Gln.AbelianVarieties.ThetaFunctions.ThetaModel.Defs

open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels
open Five hiding Qb
open ThetaFieldEmbedding (Qb)
open scoped InnerProductSpace
noncomputable section
namespace ThetaUniformization

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Fld} [NumberField M] {e : Qb →+* ℂ} {ε : ℚ → Qb}

theorem IsStableSelfDualLattice.low {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)} {l : ℕ} {L : AddSubgroup (RationalVectorPair n)}
    (h : IsStableSelfDualLattice Φ l L) {a : RationalVectorPair n} (ha : a ∈ IntegralVectors₂ n) : l • a ∈ L := (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := exists_int_sy_of_mem_lattice ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change tmβ n _ _ = tmβ n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem IsStableSelfDualLattice.basis {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)} {l : ℕ} {L : AddSubgroup (RationalVectorPair n)}
    (h : IsStableSelfDualLattice Φ l L) : ∃ T : RationalVectorPair n ≃ₗ[ℚ] RationalVectorPair n,
      (∀ a b, sy (T a) (T b) = sy a b) ∧ ∀ a, T a ∈ L ↔ a ∈ IntegralVectors₂ n := by
  have hl := h.ne
  have l0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ IntegralVectors₂ n, l • a ∈ L := fun _ => h.low
  obtain ⟨κ, _, _, u, v, G, hG⟩ := thetaModel_full (β := tmβ n) (Λ := L) thetaModelForm_antisymm (fun x hx =>
    eq_zero_of_sy_basis_eq_zero (tmb n) fun i => by
      have := hx _ (m _ (tmb_mem_lattice i))
      rw [map_nsmul, thetaModelForm_antisymm] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (tmb n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ l0, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (tmb_mem_lattice i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.ind thetaModelForm_antisymm) sp
  have c := Fintype.card_congr ((tmb n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (tmb n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (tmb n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (tmb n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (tmβ n).comp T T = tmβ n := LinearMap.BilinForm.ext_basis (tmb n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.uu]
      simp [tmβ, tmb, sy]
    · rw [t1, t2, G.uv]
      simp [tmβ, tmb, sy, Pi.single_apply, eq_comm]
    · rw [t2, t1, thetaModelForm_antisymm, G.uv]
      simp [tmβ, tmb, sy, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.vv]
      simp [tmβ, tmb, sy])
  replace k : ∀ a b, sy (T a) (T b) = sy a b := fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => mem_La_iff_repr_int.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [tmb_repr, Sum.elim_inl, ← (sy_tmb a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (sy_tmb a i).2] at hz
      exact ⟨-z, by rw [tmb_repr, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (tmb n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := mem_La_iff_repr_int.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end ThetaUniformization

end
