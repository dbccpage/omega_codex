import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TrivialCharacterBasis.LatticeLinearForms

namespace AbsoluteGrothendieck.WeightTowerSplitting.Cons
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.WeightTowerSplitting.Ext MvPowerSeries Matrix Module
open AbsoluteGrothendieck.L0 (dZ form)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p}

local notation "LA" => padicIntMvPowerSeries p A.h

theorem co_map (ζ : Fin A.h → ℂ_[p]) (hζ : Tor p ζ) {κ : Type} [Fintype κ] [DecidableEq κ] (N : Matrix κ κ LA) :
    ev p ζ N.det = (Matrix.of fun i j => ev p ζ (N i j)).det := by
  rw [← torsionEvalHom_apply hζ, RingHom.map_det]
  congr 1
  ext i j
  exact torsionEvalHom_apply hζ _

theorem Jz_one_eq_span : A.SpanOfValuesAt 1 = Submodule.span ℂ_[p] (co_v A '' A.J) := by
  unfold ChainFormData.SpanOfValuesAt
  congr 1
  ext v
  exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h.symm⟩⟩

theorem co_m (hA : A.Ok) {e : Fin A.h → A.P} (he : ∀ l, A.d (e l) = X l) {g : LA} {m0 : Fin A.h → A.P}
    (hg : constantCoeff g ≠ 0) (hJ : ∀ l, m0 l ∈ A.J) (hm : g • A.ρ = ∑ l, (X l : LA) • m0 l) :
    ∃ (q : ℕ) (m : Fin q → A.P) (c : Fin q → LA), (∀ j, m j ∈ A.J) ∧ LinearIndependent ℂ_[p] (co_v A ∘ m) ∧
      Submodule.span ℂ_[p] (Set.range (co_v A ∘ m)) = A.SpanOfValuesAt 1 ∧ g • A.ρ = ∑ j, c j • m j := by
  obtain ⟨n, m1, h1, h2, h3⟩ := co_ext (co_v A) m0 (linearIndependent_value_of_smul_rho_eq_sum hA he hg hm) A.J
  have hmJ : ∀ x, Sum.elim m0 m1 x ∈ A.J := by
    rintro (x | x)
    exacts [hJ x, h1 x]
  refine ⟨A.h + n, Sum.elim m0 m1 ∘ finSumFinEquiv.symm, Sum.elim (fun l => X l) 0 ∘ finSumFinEquiv.symm,
    fun j => hmJ _, h2.comp _ finSumFinEquiv.symm.injective, ?_, ?_⟩
  · rw [← Function.comp_assoc, finSumFinEquiv.symm.surjective.range_comp, Jz_one_eq_span]
    exact le_antisymm (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, hmJ x, rfl⟩))
      (Submodule.span_le.2 h3)
  · rw [hm, ← finSumFinEquiv.sum_comp]
    simp [Fintype.sum_sum_type]

theorem co_perp (hA : A.Ok) {q : ℕ} {m : Fin q → A.P} (hli : LinearIndependent ℂ_[p] (co_v A ∘ m))
    (hsp : Submodule.span ℂ_[p] (Set.range (co_v A ∘ m)) = A.SpanOfValuesAt 1) :
    A.orthogonalComplementAt 1 = Submodule.span ℂ_[p] (co_v A '' {w | ∀ j, A.b w (m j) = 0}) := by
  have hb : ∀ v, v ∈ A.orthogonalComplementAt 1 ↔ ∀ j, A.bz 1 v (co_v A (m j)) = 0 := by
    intro v
    rw [mem_orthogonalComplementAt, inv_one, ← hsp]
    refine ⟨fun h j => h _ (Submodule.subset_span ⟨j, rfl⟩), fun h w hw => ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw
    simp only [ChainFormData.bz] at h ⊢
    simp [sum_dotProduct, h]
  apply le_antisymm
  · intro v hv
    let E : LA →+* ℂ_[p] := torsionEvalHom ap_tor_one
    have hE : ∀ f, E f = ev p 1 f := torsionEvalHom_apply _
    let C : Matrix (Fin q) (Fin A.R) LA := Matrix.of fun j => (fun r => inv p A.h (m j r)) ᵥ* A.B
    have hC : ∀ j, (fun r => E (C j r)) = co_v A (m j) ᵥ* A.B.map (ev p 1) := by
      intro j
      funext r
      simp only [C, Matrix.of_apply, vecMul, dotProduct, map_sum, map_mul]
      simp only [hE, ap_ev_inv ap_tor_one, inv_one, co_v, Matrix.map_apply]
    have h1 := co_ker E C (by
      rw [funext hC]
      exact hli.map' (A.B.map (ev p 1)).vecMulLinear (LinearMap.ker_eq_bot.2
        (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (co_B_unit hA))))) v (by
      funext j
      show (fun r => E (C j r)) ⬝ᵥ v = 0
      rw [hC, ← dotProduct_mulVec]
      exact (hb v).1 hv j)
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w, fun j => ?_, funext fun r => (hE _).symm⟩
    have := congrFun hw j
    rw [ChainFormData.b, dotProduct_mulVec]
    exact this
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    refine (hb _).2 fun j => ?_
    have := ap_ev_b A ap_tor_one w (m j)
    rw [hw j, inv_one, ← torsionEvalHom_apply ap_tor_one, map_zero] at this
    exact this.symm

end
end AbsoluteGrothendieck.WeightTowerSplitting.Cons
