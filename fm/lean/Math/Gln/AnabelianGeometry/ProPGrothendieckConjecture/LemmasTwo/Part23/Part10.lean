import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.WeightOneOccurs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]
theorem hf_span (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (f : Q →* Multiplicative ℂ_[p]) (c : Continuous f) : (fun u => toAdd (f u)) ∈ Submodule.span ℂ_[p]
    {ψ : Q → ℂ_[p] | ∃ l : Q →ₜ* Multiplicative ℤ_[p], ψ = fun u => zC p (toAdd (l u))} := by
  classical
  choose l l1 l2 l3 using fun i => CuspidalExtension.exists_padic_character_trivial_on_cusps S (Pi.single i 1) 0
  choose m m1 m2 m3 using fun i => CuspidalExtension.exists_padic_character_trivial_on_cusps S 0 (Pi.single i 1)
  have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  choose d d1 using fun i : Fin n => (CuspidalExtension.surfaceUniversalProperty_holds p _ _ Q S (Multiplicative ℤ_[p]) (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 1 1 (Fin.cons (ofAdd (-1)) (Pi.mulSingle i (ofAdd 1))) (by
    simp [CuspidalExtension.rel, List.prod_ofFn])).exists
  have z := (isometry_zC (p := p)).continuous
  have s0 : toAdd (f (S.c 0 (ofAdd 1))) = -∑ i : Fin n, toAdd (f (S.c i.succ (ofAdd 1))) := by
    have := congrArg toAdd (hf_sum S f)
    rw [toAdd_prod, toAdd_one, Fin.sum_univ_succ] at this
    exact eq_neg_of_add_eq_zero_left this
  let f' : Q →* Multiplicative ℂ_[p] := .mk' (fun u => ofAdd (∑ i, (toAdd (f (S.a i)) * zC p (toAdd (l i u)) + toAdd (f (S.b i)) * zC p (toAdd (m i u))) +
      ∑ i, toAdd (f (S.c i.succ (ofAdd 1))) * zC p (toAdd (d i u)))) fun u v => by
    rw [← ofAdd_add, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by simp only [map_mul, toAdd_mul, map_add]; ring)
      (Finset.sum_congr rfl fun _ _ => by simp only [map_mul, toAdd_mul, map_add]; ring))
  have e : f = f' := continuous_hom_ext_of_topological_generators S.dense f f' c (continuous_ofAdd.comp (by fun_prop)) (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp [f', l1, m1, (d1 _).1, Pi.single_apply, apply_ite]
    · simp [f', l2, m2, (d1 _).2.1, Pi.single_apply, apply_ite]
    · refine toAdd.injective ?_
      induction i using Fin.cases with
      | zero => simp [f', l3, m3, (d1 _).2.2, s0]
      | succ i => simp [f', l3, m3, (d1 _).2.2, Pi.mulSingle_apply, apply_ite])
  have e' : (fun u => toAdd (f u)) = ∑ i, (toAdd (f (S.a i)) • (fun u => zC p (toAdd (l i u))) + toAdd (f (S.b i)) • fun u => zC p (toAdd (m i u))) +
      ∑ i, toAdd (f (S.c i.succ (ofAdd 1))) • fun u => zC p (toAdd (d i u)) := by
    funext u
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    exact congrArg toAdd (DFunLike.congr_fun e u)
  rw [e']
  exact add_mem (Submodule.sum_mem _ fun i _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
theorem hf_of : SecondStepRelation := by
  intro p _ g n Q _ _ _ S σ u t l m _ hσ hl hm hc
  let D : (Q → ℂ_[p]) →ₗ[ℂ_[p]] (Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
    MarkedSurfaceGroups.rvB (σ ∘ S.a) (σ ∘ S.b) - zC p u • (MarkedSurfaceGroups.rvB S.a S.b - MarkedSurfaceGroups.rvB t fun i => S.c i (ofAdd 1))
  have a1 := MarkedSurfaceGroups.mem_span_padic_characters_killing_cusps S (.mk' (fun q => ofAdd (m q)) fun a b => congrArg ofAdd (hm.2.2 a trivial b trivial)) (continuous_ofAdd.comp hm.1) fun i => congrArg ofAdd (hc i)
  have a2 := hf_span S (.mk' (fun q => ofAdd (l q)) fun a b => congrArg ofAdd (hl.2.2 a trivial b trivial)) (continuous_ofAdd.comp hl.1)
  have key : D m l = 0 := (Submodule.span_le (p := LinearMap.ker (D m))).2 (fun y hy => (Submodule.span_le (p := LinearMap.ker (D.flip y))).2 (fun x hx => by
    obtain ⟨m₀, k₀, rfl⟩ := hx
    obtain ⟨l₀, rfl⟩ := hy
    simpa [D, MarkedSurfaceGroups.handle_bilinForm_eq_sum, sub_eq_zero, k₀] using congrArg (zC p) (hf_key S σ u t l₀ m₀ hσ fun i => k₀ i _)) a1) a2
  simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, MarkedSurfaceGroups.handle_bilinForm_eq_sum, smul_eq_mul, Function.comp, hc, zero_mul, sub_zero] at key
  exact sub_eq_zero.1 key
end ProPGrothendieck.MotivicMarkedExtensions.W
