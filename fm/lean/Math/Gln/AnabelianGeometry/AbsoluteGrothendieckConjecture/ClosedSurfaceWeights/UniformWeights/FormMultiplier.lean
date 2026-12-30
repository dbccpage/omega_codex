import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G : Type} [Group G]

theorem heisenberg_map_prod_commutator {g : ℕ} (gen : Fin g × Fin 2 → G) {k : ℕ} (Θ : G →* heisenbergZModPow₂ p k)
    (M M' : G → ℤ_[p]) (hA : ∀ u, (Θ u).a = PadicInt.toZModPow k (M u))
    (hB : ∀ u, (Θ u).b = PadicInt.toZModPow k (M' u)) :
    (Θ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen)).c = PadicInt.toZModPow k
      (∑ i, (M (gen (i, 0)) * M' (gen (i, 1)) - M (gen (i, 1)) * M' (gen (i, 0)))) := by
  have hc : ∀ u v : G, Θ (u * v * u⁻¹ * v⁻¹) =
      ⟨0, 0, PadicInt.toZModPow k (M u * M' v - M v * M' u)⟩ := by
    intro u v
    simp only [map_mul, map_inv, heisenbergZModPow_commutator, hA, hB, map_sub]
  have e1 : AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen =
      (List.ofFn fun i => gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹).prod := by
    rw [AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x, List.ofFn_eq_map]
  have e2 : (⇑Θ ∘ fun i => gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹) =
      fun i => (⟨0, 0, PadicInt.toZModPow k
        (M (gen (i, 0)) * M' (gen (i, 1)) - M (gen (i, 1)) * M' (gen (i, 0)))⟩ : heisenbergZModPow₂ p k) := by
    funext i
    exact hc _ _
  rw [e1, map_list_prod, List.map_ofFn, e2, heisenbergZModPow_prod_central, map_sum]

theorem u0_h2_hsPow {k : ℕ} (c0 : ZMod (p ^ k)) (n : ℕ) :
    (⟨0, 0, c0⟩ : heisenbergZModPow₂ p k) ^ n = ⟨0, 0, (n : ZMod (p ^ k)) * c0⟩ := by
  induction n with
  | zero => rw [pow_zero]; ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp <;> ring

theorem locallyConstant_padicInt_ext_nat {X : Type} (f f' : ℤ_[p] → X) (hf : IsLocallyConstant f)
    (hf' : IsLocallyConstant f') (h : ∀ n : ℕ, f n = f' n) : f = f' := by
  funext t
  have hU : IsOpen (f ⁻¹' {f t} ∩ f' ⁻¹' {f' t}) :=
    (hf.isOpen_fiber _).inter (hf'.isOpen_fiber _)
  obtain ⟨n, hn⟩ := (PadicInt.denseRange_natCast (p := p)).exists_mem_open hU
    ⟨t, Set.mem_singleton _, Set.mem_singleton _⟩
  have h1 : f n = f t := hn.1
  have h2 : f' n = f' t := hn.2
  rw [← h1, ← h2, h n]

theorem heisenberg_map_padic_power [TopologicalSpace G] {k : ℕ} (Θ : G →* heisenbergZModPow₂ p k) (hΘ : IsLocallyConstant Θ)
    (e : Multiplicative ℤ_[p] →* G) (he : Continuous e) (c0 : ZMod (p ^ k))
    (hx : Θ (e (Multiplicative.ofAdd 1)) = ⟨0, 0, c0⟩) (t : ℤ_[p]) :
    Θ (e (Multiplicative.ofAdd t)) = ⟨0, 0, PadicInt.toZModPow k t * c0⟩ := by
  have h := locallyConstant_padicInt_ext_nat p (fun t => Θ (e (Multiplicative.ofAdd t)))
    (fun t => (⟨0, 0, PadicInt.toZModPow k t * c0⟩ : heisenbergZModPow₂ p k))
    (hΘ.comp_continuous (he.comp continuous_ofAdd))
    ((isLocallyConstant_toZModPow₄ p k).comp (fun z => (⟨0, 0, z * c0⟩ : heisenbergZModPow₂ p k))) (fun n => by
      have e1 : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
        rw [← ofAdd_nsmul, nsmul_one]
      simp only [e1, map_pow, hx, u0_h2_hsPow, map_natCast])
  exact congrFun h t

theorem u0_h2_kill [TopologicalSpace G] [IsTopologicalGroup G] {k : ℕ} (Θ : G →* heisenbergZModPow₂ p k)
    (hΘ : IsLocallyConstant Θ) (R : Subgroup G) (hR : ∀ r ∈ R, (Θ r).a = 0 ∧ (Θ r).b = 0) :
    ∀ z ∈ (⁅R, R⁆ : Subgroup G).topologicalClosure, Θ z = 1 := by
  have hK : IsClosed ((Θ.ker : Subgroup G) : Set G) := by
    refine Subgroup.isClosed_of_isOpen _ ?_
    rw [MonoidHom.coe_ker]
    exact hΘ.isOpen_fiber 1
  have hle : ⁅R, R⁆ ≤ Θ.ker := by
    rw [Subgroup.commutator_le]
    intro r1 h1 r2 h2
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp only [map_mul, map_inv, heisenbergZModPow_commutator, (hR r1 h1).1, (hR r1 h1).2, (hR r2 h2).1,
      (hR r2 h2).2]
    ext <;> simp
  intro z hz
  exact (Subgroup.topologicalClosure_minimal _ hle hK) hz
end

theorem intersection_form_action_eq_cyclotomic_mul {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph]
    [IsTopologicalGroup Ph] {g : ℕ} {gen : Fin g × Fin 2 → Ph} {pr : Ph →* F}
    {ρt : H0 →* MulAut Ph} {e : Multiplicative ℤ_[p] →* Ph} (hL : IsSpecialLift p ρ Ph g gen pr ρt e)
    (σ : H0) {l l' : F → ℤ_[p]} (hl : IsHom p (⊤ : Subgroup F) l)
    (hl' : IsHom p (⊤ : Subgroup F) l') :
    om p (fun i => (⟨pr (gen (i, 0)), Subgroup.mem_top _⟩ : (⊤ : Subgroup F)))
        (fun i => (⟨pr (gen (i, 1)), Subgroup.mem_top _⟩ : (⊤ : Subgroup F)))
        (fun x => l (ρ σ x)) (fun x => l' (ρ σ x)) =
      ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) *
        om p (fun i => (⟨pr (gen (i, 0)), Subgroup.mem_top _⟩ : (⊤ : Subgroup F)))
          (fun i => (⟨pr (gen (i, 1)), Subgroup.mem_top _⟩ : (⊤ : Subgroup F))) l l' := by
  obtain ⟨_, hF, hprc, _, _, hker, _, hcomp, hec, he1, hLift⟩ := hL
  have hlc : Continuous l := by simpa using hl.1
  have hlc' : Continuous l' := by simpa using hl'.1
  have hl0 : l 1 = 0 := isHom_map_one₂ p hl
  have hl0' : l' 1 = 0 := isHom_map_one₂ p hl'
  have hLh : IsHom p (⊤ : Subgroup Ph) (fun v => l (pr v)) :=
    ⟨(hlc.comp hprc).continuousOn, fun x _ y _ => by
      simp only [map_mul]; exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)⟩
  have hLh' : IsHom p (⊤ : Subgroup Ph) (fun v => l' (pr v)) :=
    ⟨(hlc'.comp hprc).continuousOn, fun x _ y _ => by
      simp only [map_mul]; exact hl'.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)⟩
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  obtain ⟨t, ⟨htl, hte⟩, -⟩ := hF (heisenbergZModPow₂ p k) (Hs_pgroup p k) (fun j =>
    ⟨PadicInt.toZModPow k (l (pr (AbsoluteGrothendieck.SenOperatorDepthTwo.surfaceBasisTop gen j))),
      PadicInt.toZModPow k (l' (pr (AbsoluteGrothendieck.SenOperatorDepthTwo.surfaceBasisTop gen j))), 0⟩)
  have hG := gen_of_free p hF
  have hA : ∀ v : (⊤ : Subgroup Ph), (t v).a = PadicInt.toZModPow k (l (pr v)) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := (heisenbergZModPowFst p k).comp t) (by exact htl.comp (heisenbergZModPowFst p k))
      (red_lc p hLh k) (fun j => by
        rw [homReductionModPow_apply, MonoidHom.comp_apply, hte j]; rfl)
    intro v
    have h1 := DFunLike.congr_fun this v
    rw [homReductionModPow_apply, MonoidHom.comp_apply] at h1
    exact Multiplicative.ofAdd.injective h1
  have hB : ∀ v : (⊤ : Subgroup Ph), (t v).b = PadicInt.toZModPow k (l' (pr v)) := by
    have := zmodHom_ext_of_isAbelianPPowerBasis p hG (t := (heisenbergZModPowSnd p k).comp t) (by exact htl.comp (heisenbergZModPowSnd p k))
      (red_lc p hLh' k) (fun j => by
        rw [homReductionModPow_apply, MonoidHom.comp_apply, hte j]; rfl)
    intro v
    have h1 := DFunLike.congr_fun this v
    rw [homReductionModPow_apply, MonoidHom.comp_apply] at h1
    exact Multiplicative.ofAdd.injective h1
  let ι0 : Ph →* (⊤ : Subgroup Ph) :=
    { toFun := fun v => ⟨v, Subgroup.mem_top v⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let Θ : Ph →* heisenbergZModPow₂ p k := t.comp ι0
  have hΘl : IsLocallyConstant Θ := htl.comp_continuous (continuous_id.subtype_mk _)
  have hΘA : ∀ v, (Θ v).a = PadicInt.toZModPow k (l (pr v)) := fun v => hA _
  have hΘB : ∀ v, (Θ v).b = PadicInt.toZModPow k (l' (pr v)) := fun v => hB _
  have hX := heisenberg_map_prod_commutator p gen Θ (fun v => l (pr v)) (fun v => l' (pr v)) hΘA hΘB
  have hX' := heisenberg_map_prod_commutator p gen (Θ.comp (ρt σ).toMonoidHom) (fun v => l (ρ σ (pr v)))
    (fun v => l' (ρ σ (pr v)))
    (fun v => by
      show (Θ (ρt σ v)).a = _
      rw [hΘA, hcomp σ v])
    (fun v => by
      show (Θ (ρt σ v)).b = _
      rw [hΘB, hcomp σ v])
  have hR : ∀ r ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen, (Θ r).a = 0 ∧ (Θ r).b = 0 := fun r hr => by
    have h1 : pr r = 1 := (hker r).2 hr
    rw [hΘA, hΘB, h1, hl0, hl0', map_zero]
    exact ⟨rfl, rfl⟩
  have hkill := u0_h2_kill p Θ hΘl _ hR
  have hxR : AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hΘx : Θ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) = ⟨0, 0, (Θ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen)).c⟩ := by
    ext
    · exact (hR _ hxR).1
    · exact (hR _ hxR).2
    · rfl
  have hE := heisenberg_map_padic_power p Θ hΘl e hec _ (by rw [he1]; exact hΘx) (AbsoluteGrothendieck.SenDataFromTilt.Stmt.inertiaCyclotomicCharVal p σ)
  have hk0 := (hLift σ).2
  have hsplit : ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) = (ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) *
      (e (Multiplicative.ofAdd (AbsoluteGrothendieck.SenDataFromTilt.Stmt.inertiaCyclotomicCharVal p σ)))⁻¹) *
        e (Multiplicative.ofAdd (AbsoluteGrothendieck.SenDataFromTilt.Stmt.inertiaCyclotomicCharVal p σ)) := by group
  have hc1 : (Θ (ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen))).c =
      PadicInt.toZModPow k (AbsoluteGrothendieck.SenDataFromTilt.Stmt.inertiaCyclotomicCharVal p σ) * (Θ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen)).c := by
    rw [hsplit, map_mul, hkill _ hk0, one_mul, hE]
  calc _ = (Θ (ρt σ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen))).c := hX'.symm
    _ = PadicInt.toZModPow k (AbsoluteGrothendieck.SenDataFromTilt.Stmt.inertiaCyclotomicCharVal p σ) * (Θ (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen)).c := hc1
    _ = _ := by rw [hX, ← map_mul]; rfl

theorem u0_h2_h2g : openSubgroupFormScaledByCyclotomic p := by
  intro H0 F _ _ _ _ _ _ ρ hGal Ph _ _ _ _ _ _ g gen pr ρt e hL W hW g' a' b' hS'
  classical
  have hc : ∀ σ : H0, Continuous (ρ σ) := fun σ =>
    hGal.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  have hSF := hL.2.2.2.2.1
  obtain ⟨g0, a, b, hSab, y, hy0, hyF⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_good_all p (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p))
    (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.surfaceIndexPStep_holds p) hGal.2.2.1 hSF W hW
  obtain ⟨H1, hH1o, hH1H0, hH1K, -⟩ := hGal.2.2.2.2.2 W hW
  obtain ⟨l0, m0, hl0, hm0, h01⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hSF
  obtain ⟨u, hu⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p F W g0 g' a b a' b' hSab hS'.2.1
  refine ⟨H1, hH1o, hH1H0, hH1K, fun σ hσ l l' hl hl' => ?_⟩
  have hkeep : ∀ x : W, ρ σ (x : F) ∈ W := fun x => (hH1K σ hσ x).2 x.2
  let f : W →* W := MonoidHom.codRestrict ((ρ σ).toMonoidHom.comp W.subtype) W (fun x => hkeep x)
  have hrelf : (List.ofFn fun i => f (a i) * f (b i) * (f (a i))⁻¹ * (f (b i))⁻¹).prod = 1 := by
    have h1 := congrArg f hSab.2.1
    rw [map_one, map_list_prod, List.map_ofFn] at h1
    have e : (⇑f ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) =
        fun i => f (a i) * f (b i) * (f (a i))⁻¹ * (f (b i))⁻¹ := by
      funext i
      simp only [Function.comp_apply, map_mul, map_inv]
    rw [e] at h1
    exact h1
  obtain ⟨z, hz⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_proportional p F W g0 g0 a b (fun i => f (a i)) (fun i => f (b i))
    hSab hrelf
  have hcompW : ∀ {m : F → ℤ_[p]}, IsHom p W m → IsHom p W (fun x => m (ρ σ x)) := by
    intro m hm
    refine ⟨hm.1.comp (hc σ).continuousOn (fun x hx => (hH1K σ hσ x).2 hx), fun x hx y hy => ?_⟩
    simp only [map_mul]
    exact hm.2 _ ((hH1K σ hσ x).2 hx) _ ((hH1K σ hσ y).2 hy)
  have hzom : ∀ m m', IsHom p W m → IsHom p W m' →
      om p a b (fun x => m (ρ σ x)) (fun x => m' (ρ σ x)) = z * om p a b m m' :=
    fun m m' hm hm' => hz m m' hm hm'
  have hzχ : z = ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) := by
    have e1 := hzom l0 m0 (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_restrict p hl0) (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_restrict p hm0)
    rw [hyF _ _ (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_comp p (hc σ) hl0) (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_hom_comp p (hc σ) hm0),
      intersection_form_action_eq_cyclotomic_mul p ρ hL σ hl0 hm0, hyF _ _ hl0 hm0, h01] at e1
    have e2 : z * y = ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) * y := by
      linear_combination -e1
    exact mul_right_cancel₀ hy0 e2
  rw [hu _ _ (hcompW hl) (hcompW hl'), hzom l l' hl hl', hu l l' hl hl', hzχ]
  ring

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
