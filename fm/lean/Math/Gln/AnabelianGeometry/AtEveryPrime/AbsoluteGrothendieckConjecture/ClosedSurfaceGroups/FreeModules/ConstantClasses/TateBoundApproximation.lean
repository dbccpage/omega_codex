import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.TateBoundApproximation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.BaseOverPoint

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Tf
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup MvPolynomial Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M}

theorem mem_constants_iff_mem_gauss_constants_atEveryPrime (s : SrcAtEveryPrime z) (x : s.G.CC) : x ∈ s.S.C ↔ x ∈ s.G.C' := by
  rw [s.O.memIffMemRangeEmbedding, s.G.memIffMemRangeEmbedding, s.embeddingEq]

theorem smul_mem_gauss_constants_atEveryPrime (s : SrcAtEveryPrime z) (σ : s.Γ) {x : s.G.CC} (hx : x ∈ s.G.C') : σ • x ∈ s.G.C' := by
  obtain ⟨a, rfl⟩ := (s.G.memIffMemRangeEmbedding x).1 hx
  rw [← s.embeddingEq, s.O.io_equiv, s.embeddingEq]
  exact (s.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩

theorem ck_mem_gauss_constants_atEveryPrime (s : SrcAtEveryPrime z) (σ : s.Γ) : s.ck σ ∈ s.G.C' := (s.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩

theorem norm_ck_eq_one₂_atEveryPrime (s : SrcAtEveryPrime z) (σ : s.Γ) : ‖s.ck σ‖ = 1 := by
  unfold SrcAtEveryPrime.ck
  rw [s.G.io_norm]
  exact (AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe _).trans (PadicInt.norm_units _)

def restrictActionRingHomAtEveryPrime (s : SrcAtEveryPrime z) (σ : s.Γ) : s.G.C' →+* s.G.C' :=
  ((MulSemiringAction.toRingHom s.Γ s.G.CC σ).comp s.G.C'.subtype).codRestrict s.G.C'
    fun x => smul_mem_gauss_constants_atEveryPrime s σ x.2

theorem eval_map_eq_smul_eval_of_fixed_atEveryPrime (s : SrcAtEveryPrime z) (σ : s.Γ) (v : Fin (M.d + 1 + M.e) → s.G.CC)
    (hv : ∀ k, σ • v k = v k) (P : MvPolynomial (Fin (M.d + 1 + M.e)) s.G.C') :
    eval₂ s.G.C'.subtype v (map (restrictActionRingHomAtEveryPrime s σ) P) = σ • eval₂ s.G.C'.subtype v P := by
  rw [eval₂_map]
  have h1 : s.G.C'.subtype.comp (restrictActionRingHomAtEveryPrime s σ) =
      (MulSemiringAction.toRingHom s.Γ s.G.CC σ).comp s.G.C'.subtype := RingHom.ext fun x => rfl
  have h2 : (MulSemiringAction.toRingHom s.Γ s.G.CC σ) ∘ v = v := funext fun k => hv k
  rw [h1]
  conv_lhs => rw [← h2]
  rw [← eval₂_comp_left]
  rfl

theorem eval_mem_gauss_constants_atEveryPrime (s : SrcAtEveryPrime z) (v : Fin (M.d + 1 + M.e) → s.G.CC) (hv : ∀ k, v k ∈ s.G.C')
    (P : MvPolynomial (Fin (M.d + 1 + M.e)) s.G.C') : eval₂ s.G.C'.subtype v P ∈ s.G.C' := by
  rw [eval₂_eq']
  exact sum_mem fun u _ => mul_mem (P.coeff u).2 (prod_mem fun j _ => pow_mem (hv j) _)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Tf

end
