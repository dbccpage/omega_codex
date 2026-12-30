import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.M
open Matrix Module AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology
theorem card_le_of_isotropic {k I l : Type} [Field k] [Fintype I] [Fintype l] [DecidableEq l] (a : Matrix I (l ⊕ l) k) (li : LinearIndependent k a.row) (c : ∀ i j, a i ᵥ* J _ _ ⬝ᵥ a j = 0) : Fintype.card I ≤ Fintype.card l := by
  have := rank_add_rank_le_card_of_mul_eq_zero (A := a * J _ k) (B := aᵀ) (by ext i j; exact c i j)
  have e : a * J l k * -J l k = a := (Matrix.mul_assoc a _ _).trans (by rw [Matrix.mul_neg, J_squared, neg_neg, Matrix.mul_one])
  have b : a.rank ≤ (a * J l k).rank := (congrArg Matrix.rank e).symm.trans_le (rank_mul_le_left _ _)
  rw [rank_transpose, Fintype.card_sum] at this
  have : a.rank + a.rank ≤ _ := Nat.le_trans (Nat.add_le_add_right b _) this
  have := LinearIndependent.rank_matrix (M := a) li
  omega
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {W : GermWeightData p G} (X : Fd p W)
theorem continuous_padicInt_to_padicComplex₆ : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
theorem injective_padicInt_to_padicComplex₂ : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem exists_trivial_point (h : ℕ) : ∃ ev : Pt p h, IsPointOfLevel ev 0 ∧ ∀ a, ev (th p a) = 1 := (existsUnique_point_of_character (n := 0) 1 (one_pow _)).exists
theorem ringAction_eq_one_of_mem_ker {e : G} (h : e ∈ X.g.ker) : X.σ e = 1 := by
  have a := fun a => (X.ok.2.2.2.2.1 a).2.2 e
  have := IR.continuous_eval_mvPowerSeries_ext (e := (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) (e' := .id _) (a 0).1 continuous_id fun i => by
    have := (a (Pi.single i 1)).2
    rw [show X.g e = 1 from h, LinearEquiv.coe_one, id, groupElement_single_eq_one_add_X, map_add, map_one] at this
    exact add_left_cancel this
  exact RingEquiv.ext fun f => DFunLike.congr_fun this f
theorem exists_level_of_finite_order_character {ψ : X.U.Q →* ℂ_[p]} (c : ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p X.U.Q) (k : X.τ.ker ≤ ψ.ker) : ∃ n : ℕ, ∀ y, (∀ i, (p : ℤ_[p]) ^ n ∣ (X.τ y).toAdd i) → ψ y = 1 := by
  obtain ⟨n, hn⟩ := X.U.pro ⟨ψ.ker, c {1}⟩
  refine ⟨n, fun y hy => ?_⟩
  choose a ha using hy
  obtain ⟨z, hz⟩ := X.ok.2.2.1 (ofAdd a)
  have m : z ^ p ^ n ∈ ψ.ker := hn ▸ ψ.ker.pow_index_mem z
  refine (Subgroup.mul_mem_cancel_right _ (inv_mem m)).1 (k ?_)
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hz, mul_inv_eq_one]
  exact toAdd.injective (funext fun i => by simp [ha])
variable [IsTopologicalGroup G] (fk : ConeFrameCocycles)
include fk
theorem ni_of_genus_lt (h : X.U.g < X.h) : X.LayerChainCondition := by
  refine ⟨by have := X.U.sf.1; omega, by_contra fun c => ?_⟩
  push Not at c
  obtain ⟨ev, l, o⟩ := exists_trivial_point (p := p) X.h
  obtain ⟨f1, f2⟩ := (fk p G W X).2.2.2.1 ev ⟨0, l⟩
  have li : LinearIndependent ℂ_[p] X.a := Fintype.linearIndependent_iff.2 fun ξ e i => by
    have := ((f2 0).1 (dotProduct_zero _)).unique (y₁ := fun y => ∑ i, ξ i * zC p ((X.τ y).toAdd i)) (y₂ := 0) ⟨IR.mem_Zc_iff_continuous_cocycle.2 ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_padicInt_to_padicComplex₆.comp ((continuous_apply i).comp (continuous_toAdd.comp X.ok.2.1))), fun u v => by
      simp [(X.ok.2.2.2.1 u).1, o, mul_add, Finset.sum_add_distrib]⟩, funext fun l => by simpa [Fd.a] using congrFun e l⟩ ⟨zero_mem _, rfl⟩
    obtain ⟨y, hy⟩ := X.ok.2.2.1 (ofAdd (Pi.single i 1))
    simpa [hy, Pi.single_apply, apply_ite (zC p)] using congrFun this y
  simpa using (card_le_of_isotropic X.a li c).not_gt (by simpa using h)
theorem exists_point_cocycle_action : ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p X.U.Q, X.τ.ker ≤ ψ.ker → ψ ≠ 1 → ∃ ev : Pt p X.h, Tq ev ∧ (∀ y, ψ y = ev (th p (X.τ y).toAdd)) ∧ ev ∘ X.ρ ≠ 0 ∧ ev ∘ X.d ≠ 0 ∧ (∀ w, ev ∘ X.d ⬝ᵥ w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.x = w) ∧
    (∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.x = 0 → c = 0) ∧ (fun u => ψ u - 1) ∘ X.x = ev ∘ X.ρ ∧ ∀ e ∈ X.g.ker, ψ ∘ X.α e = ψ ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.α e⁻¹ ∘ X.x = (X.J e).1.map ev *ᵥ (c ∘ X.x) := fun ψ c k h1 => by
  obtain ⟨-, f2, -, f4, -⟩ := fk p G W X
  obtain ⟨-, -, -, o4, -, -, hρ, hd, o9, -⟩ := X.ok
  obtain ⟨ev, ⟨n, l⟩, rfl⟩ := (f2 ψ).1 (exists_level_of_finite_order_character X c k)
  obtain ⟨a, b⟩ := f4 ev ⟨n, l⟩
  have r : ev ∘ X.ρ ≠ 0 := fun e => h1 (MonoidHom.ext fun y => by simpa [(o4 y).1] using (a.2 e).2 _)
  have u : ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp X.χ), c ∘ X.x = 0 → c = 0 := fun c m e => ((b 0).1 (dotProduct_zero _)).unique ⟨m, e⟩ ⟨zero_mem _, rfl⟩
  refine ⟨ev, ⟨n, l⟩, fun y => congrArg ev (o4 y).1, r, fun e => r ?_, fun w => ⟨fun h => ((b w).1 h).exists, fun ⟨c, m, e⟩ => (b w).2 ⟨c, ⟨m, e⟩, fun c' h => sub_eq_zero.1 (u _ (sub_mem h.1 m) (by rw [Pi.sub_comp, h.2, e, sub_self]))⟩⟩, u,
    funext fun i => by simp [hρ], fun e m => ⟨funext fun y => congrArg ev (by rw [(o4 _).1, (o4 y).2, show X.g e = 1 from m, (o4 y).1]; rfl), fun c z => (o9 e).2 _ ev l.1 c (by rw [ringAction_eq_one_of_mem_ker X m]; exact z)⟩⟩
  have : X.ρ = -(X.d ᵥ* J _ _) := by rw [hd, vecMul_vecMul, J_squared, vecMul_neg, vecMul_one, neg_neg]
  ext i
  rw [this]
  simp [RingHom.map_vecMul, e]
omit fk [IsTopologicalGroup G] in
theorem mem_bc_of_comp_mem_span_singleton : ∀ (ψ : X.U.Q →* ℂ_[p]) (v : _ → ℂ_[p]), ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _ → (∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.x = 0 → c = 0) → (fun u => ψ u - 1) ∘ X.x = v → ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ X.x ∈ ℂ_[p] ∙ v → c ∈ TwistedCoboundaries ψ := fun ψ v k u e c m h => by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
  exact Submodule.mem_span_singleton.2 ⟨t, sub_eq_zero.1 (u _ (sub_mem (Submodule.smul_mem _ _ (IR.character_sub_one_mem_Zc k.continuous)) m) (by rw [Pi.sub_comp, Pi.smul_comp, e, ht, sub_self]))⟩
theorem subquotientEnd_conj {N : Subgroup G} (nn : N.Normal) (hN : N ≤ X.g.ker) (g) (e) (m : e ∈ N) : K.en X.ρ X.d ((X.J g).1 * (X.J e).1.map (X.σ g) * (X.J g)⁻¹.1) = K.en X.ρ X.d (X.J (g * e * g⁻¹)).1 := by
  have f5 := (fk p G W X).2.2.2.2
  have o9 := X.ok.2.2.2.2.2.2.2.2.1
  have s : ∀ e ∈ N, X.σ e = 1 := fun e m => ringAction_eq_one_of_mem_ker X (hN m)
  have ke : ∀ e w, X.d ⬝ᵥ w = 0 → X.d ⬝ᵥ (X.J e).1 *ᵥ (X.σ e ∘ w) = 0 := fun e w h => dotProduct_mulVec_eq_zero_of_ke (σ := (X.σ e : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) (o9 e).1 h
  refine subquotientEnd_congr fun w h => ?_
  · skip
    have a := (f5 g g⁻¹ w h).2
    have b := (f5 (g * e) g⁻¹ w h).2
    have c := (f5 g e _ (ke g⁻¹ w h)).2
    rw [mul_inv_cancel, map_one] at a
    rw [c, s _ (nn.conj_mem e m g), s e m] at b
    replace a : w = _ := (f5 1 1 w h).1.symm.trans a
    refine Eq.trans ?_ b.symm
    conv_lhs => rw [a]
    rw [mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one, ← mulVec_mulVec]
    congr 1; ext1 i
    exact (RingHom.map_mulVec (X.σ g : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h) _ _ i).symm
end
end ProPGrothendieck.MonodromyTensorLemmas.M
