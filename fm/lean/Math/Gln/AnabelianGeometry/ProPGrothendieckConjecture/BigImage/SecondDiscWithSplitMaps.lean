import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.DiscFrameStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part09

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Module AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M Multiplicative
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open ProPGrothendieck.MonodromyTensorLemmas.K (SelectionMatrix₃ WedgeMatrix₂ cj)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Kronecker
theorem existsSecondDiscWithSplitMaps_holds : ExistsSecondDiscWithSplitMaps := by
  intro p _ G _ _ _ W X B nB sB st
  obtain ⟨l, L, sL, rfl⟩ : ∃ (l : ℕ) (L : (Fin X.h → ℤ_[p]) →ₗ[ℤ_[p]] Fin l → ℤ_[p]), Function.Surjective L ∧ L.ker = B := ⟨_, P.saturatedLatticeQuotients_holds p X.h B sB⟩
  obtain ⟨ε⟩ : Nonempty (((Fin X.h → ℤ_[p]) × (Fin l → ℤ_[p])) ≃ₗ[ℤ_[p]] Fin (X.h + l) → ℤ_[p]) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp)
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sL)
  have q e a : L (X.g e (s (L a))) = L (X.g e a) := sub_eq_zero.1 (by rw [← map_sub, ← map_sub]; exact st e _ (by simp [show L (s _) = _ from LinearMap.congr_fun hs _]))
  obtain ⟨g, hg⟩ : ∃ g : G →* (Fin (X.h + l) → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin (X.h + l) → ℤ_[p], ∀ e a b, g e (ε (a, L b)) = ε (X.g e a, L (X.g e b)) := ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv _ _).toMonoidHom.comp
    (MonoidHom.toHomUnits ⟨⟨fun e => ε.conj (.prodMap (X.g e) (L ∘ₗ X.g e ∘ₗ s)), LinearMap.ext (ε.surjective.forall.2 fun z => by simp [show L (s _) = _ from LinearMap.congr_fun hs _])⟩, fun a b => LinearMap.ext (ε.surjective.forall.2 fun z => by simp [q])⟩),
    fun e a b => show ε.conj _ _ = _ by simp [q]⟩
  obtain ⟨σ, cσ, r⟩ : ∃ σ : G →* RingAut (padicIntMvPowerSeries p (X.h + l)), (∀ e, Continuous (σ e)) ∧ ∀ e a, σ e (th p a) = th p (g e a) := ⟨.mk' (pushforwardRingEquiv <| g ·) fun a b => RingEquiv.ext (RingHom.congr_fun
    (AbsoluteGrothendieck.SurfaceGroupFreeCover.up_ext p (pushforwardRingEquiv (g (a * b))).toRingHom (pushforwardRingEquiv (g a) * pushforwardRingEquiv (g b)).toRingHom (continuous_pushforwardRingEquiv _) ((continuous_pushforwardRingEquiv _).comp (continuous_pushforwardRingEquiv _)) fun c => by simp [pushforwardRingEquiv_groupElement])), fun _ => continuous_pushforwardRingEquiv _, fun _ => pushforwardRingEquiv_groupElement _⟩
  let M (b : Bool) := ε.toLinearMap ∘ₗ LinearMap.id.prod (L ∘ₗ bif b then .id else 0)
  have pu {h h'} (L : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] Fin h' → ℤ_[p]) : ∃ π : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h', Continuous π ∧ ∀ a, π (th p a) = th p (L a) := let ⟨π, o⟩ := exists_continuous_algHom_th L; ⟨π, o⟩
  choose π cπ hπ using fun b => pu (M b)
  obtain ⟨π', c', h'⟩ := pu (.fst _ _ _ ∘ₗ ε.symm.toLinearMap)
  have w (N : _ →ₗ[ℤ_[p]] ℤ_[p]) a : (fun e => zC p (N (X.g e a))) ∈ W.C 1 := by
    convert sum_mem (t := .univ) fun j _ => (W.C 1).smul_mem (zC p (N fun i => if j = i then 1 else 0)) ((X.ad a).2.1 j) using 2 with e
    rw [N.pi_apply_eq_sum_univ, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (map_mul ..).trans (mul_comm ..)
  obtain ⟨o, lo, ho⟩ := exists_trivial_point (p := p) (X.h + l)
  obtain ⟨⟨D, hD⟩, jt⟩ := jet_statement_holds p (X.h + l)
  obtain ⟨a, n⟩ := not_forall.1 (_root_.mt Submodule.eq_top_iff'.2 nB)
  obtain ⟨ev, f, u⟩ := (jt D (LinearMap.snd _ _ _ ∘ₗ ε.symm.toLinearMap).ker o hD (fun a h => by simpa [(Fact.out : p.Prime).ne_zero] using h) ⟨0, lo⟩).1 {M true a} (by simpa [M] using n)
  have a0 : IsWeightOneDiscAction W g σ := fun z => by
    obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective z
    obtain ⟨b, rfl⟩ := sL b
    obtain ⟨N, N', e⟩ : ∃ N N' : (Fin X.h → ℤ_[p]) →ₗ[ℤ_[p]] Fin (X.h + l) → ℤ_[p], ∀ x y, ε (x, L y) = N x + N' y := ⟨ε.toLinearMap ∘ₗ .inl _ _ _, ε.toLinearMap ∘ₗ .inr _ _ _ ∘ₗ L, fun x y => (congrArg ε (by simp)).trans (map_add ε (x, 0) (0, L y))⟩
    have t : (g · (ε (a, L b))) = fun x => N (X.g x a) + N' (X.g x b) := funext fun x => (hg x a b).trans (e _ _)
    have c1 := (N.continuous_on_pi.comp (X.ad a).1).add (N'.continuous_on_pi.comp (X.ad b).1)
    refine ⟨by rw [t]; exact c1, fun i => ?_, fun x => ⟨cσ x, r x _⟩⟩
    have := (W.C 1).add_mem (w (LinearMap.proj i ∘ₗ N) a) (w (LinearMap.proj i ∘ₗ N') b)
    simp only [hg, e (X.g _ a), Pi.add_apply, map_add]
    exact this
  have a1 b : π'.comp (π b) = .id _ := AbsoluteGrothendieck.SurfaceGroupFreeCover.up_ext p _ _ (c'.comp (cπ b)) continuous_id fun c => by rw [RingHom.comp_apply, hπ, h']; simp [M]
  have a2 b e : (π b).comp (X.σ e).toRingHom = (σ e).toRingHom.comp (π b) := AbsoluteGrothendieck.SurfaceGroupFreeCover.up_ext p _ _ ((cπ b).comp ((X.ad 0).2.2 e).1) ((cσ e).comp (cπ b)) fun c => by
    simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe, ((X.ad c).2.2 e).2, hπ, r]
    congr 1
    cases b; exacts [by simpa [M] using (hg e c 0).symm, by simpa [M] using (hg e c c).symm]
  have a3 : IsSecondDiscWithSplitMaps X g σ π := ⟨a0, fun b => ⟨cπ b, fun x y o => by simpa only [← RingHom.comp_apply, a1, RingHom.id_apply] using congrArg π' o, fun e => RingHom.congr_fun (a2 b e), M b, .fst _ _ _ ∘ₗ ε.symm.toLinearMap, by ext; simp [M], hπ b⟩⟩
  refine ⟨_, g, σ, π, a3, fun b m => ?_, ev, f.1, ⟨f.1.choose_spec.1.comp (cπ _), fun c => ?_⟩, fun z => u (M true a) (by simp) ?_⟩
  · rw [hπ, hπ]; congr 1; simpa [M] using m
  · rw [RingHom.comp_apply, hπ, f.2 (M false c) (by simp [M]), ho, one_pow]
  simpa only [RingHom.comp_apply, hπ, pow_zero, pow_one] using z.2 a
end ProPGrothendieck.BigImage₂
