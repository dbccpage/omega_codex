import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
open Function Matrix Multiplicative

variable {p : ℕ} [Fact p.Prime]

theorem exists_homology (Y : ProPGrothendieck.SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) : ∃ τ : Y.Q →* Multiplicative (Fin (2 * Y.g) → ℤ_[p]),
    Continuous τ ∧ Surjective τ ∧ ∀ {A : Type} [CommMonoid A] (f : Y.Q →* A),
      IsClosed (f.ker : Set Y.Q) → τ.ker ≤ f.ker := by
  obtain ⟨l, dual, onto, -, -, kernel⟩ := ProPGrothendieck.SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p Y.Q _ _ _ (fun N isOpen _ => Y.pro ⟨N, isOpen⟩) Y.sf
  have e : Fin (2 * Y.g) ≃ Fin Y.g ⊕ Fin Y.g := (finCongr (two_mul _)).trans finSumFinEquiv.symm
  refine ⟨.mk' (fun y => ofAdd fun i => (l (e i) y).toAdd) fun y z => funext fun i => (l (e i)).map_mul y z,
    continuous_pi fun i => (dual (e i)).1, fun v => ?_, fun f closed y hy => ?_⟩
  · obtain ⟨y, hy⟩ := onto (v.toAdd ∘ e.symm)
    exact ⟨y, funext fun i => (hy (e i)).trans (congrArg v.toAdd (e.symm_apply_apply i))⟩
  · rw [← f.ker_toHomUnits] at closed ⊢
    exact kernel _ closed (by simp [-MonoidHom.ker_toHomUnits]) y (.inl (e.surjective.forall.2 (congrFun hy)))

theorem exists_dotProduct_eq {P : Type} [Group P] [TopologicalSpace P] [CompactSpace P] {h : ℕ}
    {τ : P →* Multiplicative (Fin h → ℤ_[p])} (cont : Continuous τ) (onto : Surjective τ)
    {l : P →* Multiplicative ℤ_[p]} (hl : Continuous l) (le : τ.ker ≤ l.ker) :
    ∃ ξ, ∀ y, (l y).toAdd = ξ ⬝ᵥ (τ y).toAdd := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin h → ℤ_[p]) →+ ℤ_[p], ∀ y, F (τ y).toAdd = (l y).toAdd :=
    ⟨AddMonoidHom.toMultiplicative.symm (τ.liftOfSurjective onto ⟨l, le⟩),
      fun y => congrArg toAdd (τ.liftOfRightInverse_comp_apply _ _ ⟨l, le⟩ y)⟩
  replace cont : Continuous fun y => (τ y).toAdd := cont
  have : Continuous F := (cont.isClosedMap.isQuotientMap cont onto).continuous_iff.2 (hl.congr fun y => (hF y).symm)
  refine ⟨fun i => F (Pi.single i 1), fun y => (hF y).symm.trans ?_⟩
  refine (DenseRange.piMap fun _ => PadicInt.denseRange_natCast).induction_on (τ y).toAdd
    (isClosed_eq this (continuous_const.dotProduct continuous_id)) fun n => ?_
  conv_lhs => rw [pi_eq_sum_univ' (Pi.map _ n)]
  simp only [map_sum, Pi.map_apply, Nat.cast_smul_eq_nsmul, map_nsmul, dotProduct]
  simp only [nsmul_eq_mul, mul_comm]

theorem exists_magnusMatrices : ProPGrothendieck.BigImage₂.ExistsFrameOfWholeDiscAtEveryPrime := by
  intro p _ Y G _ _ _ α cont weights genus
  obtain ⟨τ, hτ, onto, universal⟩ := exists_homology Y
  have kills {l : Y.Q →* Multiplicative ℤ_[p]} (hl : Continuous l) : τ.ker ≤ l.ker :=
    universal l (isClosed_eq (X := ℤ_[p]) hl continuous_const)
  have kernel : ↑τ.ker = ProPGrothendieck.BigImage₂.KernelOfAllForms p Y.Q := Set.ext fun y => ⟨fun hy l hl => kills hl hy, fun hy => funext fun i =>
    hy ((Pi.evalAddMonoidHom _ i).toMultiplicative.comp τ) ((continuous_apply i).comp hτ)⟩
  obtain ⟨W, hW⟩ := ProPGrothendieck.MonodromyTensorLemmas.M.exists_weight_grading_eq_germs cont weights
  obtain ⟨χ, g, σ, x, ρ, d, J, u, ok, -⟩ := ProPGrothendieck.MonodromyTensorLemmas.D.framesExist_holds_atEveryPrime p _ G W Y α τ (by omega) cont hτ onto
    (fun e y hy => kernel.ge fun l hl =>
      kills (l := l.comp (α e).toMonoidHom) (hl.comp (cont.comp (.prodMk_right e))) hy)
    fun O l y hl => hW ▸ ⟨ProPGrothendieck.MonodromyTensorLemmas.M.mem_weight_germs_of_additiveOn O hl y 1 (by simp), ProPGrothendieck.MonodromyTensorLemmas.M.mem_weight_germs_of_additiveOn O hl y (-1) (by simp)⟩
  refine ⟨W, τ, χ, g, σ, x, ρ, d, J, u, ok, _, rfl, kernel,
    fun ψ hψ => universal ψ (IsLocallyConstant.isClosed_fiber hψ 1), fun N => forall₂_congr fun e _ => ?_,
    fun l hl => exists_dotProduct_eq hτ onto hl (kills hl)⟩
  rw [← kernel, MonoidHom.mem_ker, LinearEquiv.ext_iff, (toAdd.surjective.comp onto).forall]
  exact forall_congr' fun y => τ.eq_iff.symm.trans (Eq.congr_left ((ok.2.2.2.1 y).2 e))

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
