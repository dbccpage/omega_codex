import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.FreeProPEndomorphisms

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Topology
open scoped commutatorElement
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] {g : ℕ}
  (gen : Fin g × Fin 2 → Ph)

theorem h_Rn : (surfaceRelatorClosure gen).Normal := by
  unfold surfaceRelatorClosure
  exact Subgroup.is_normal_topologicalClosure _

theorem h_Rc : IsClosed (surfaceRelatorClosure gen : Set Ph) := Subgroup.isClosed_topologicalClosure _

theorem commutatorProduct_mem_relationSubgroup : w21_x gen ∈ surfaceRelatorClosure gen :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _))

theorem padicPow_commutatorProduct_mem_relationSubgroup (e : Multiplicative ℤ_[p] →* Ph) (hec : Continuous e)
    (he1 : e (Multiplicative.ofAdd 1) = w21_x gen) (t : Multiplicative ℤ_[p]) :
    e t ∈ surfaceRelatorClosure gen := by
  have key : ∀ z : ℤ_[p], e (Multiplicative.ofAdd z) ∈ surfaceRelatorClosure gen := by
    intro z
    refine (PadicInt.denseRange_natCast (p := p)).induction_on
      (p := fun z => e (Multiplicative.ofAdd z) ∈ surfaceRelatorClosure gen) z ?_ ?_
    · exact (h_Rc gen).preimage (hec.comp continuous_ofAdd)
    · intro n
      have e1 : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
        rw [← ofAdd_nsmul, nsmul_one]
      rw [e1, map_pow, he1]
      exact (surfaceRelatorClosure gen).pow_mem (commutatorProduct_mem_relationSubgroup gen) n
  exact key (Multiplicative.toAdd t)

theorem relation_eq_padic_pow_mod_commutator [CompactSpace Ph] [T2Space Ph] (e : Multiplicative ℤ_[p] →* Ph)
    (hec : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = w21_x gen) :
    ∀ y ∈ surfaceRelatorClosure gen, ∃ t : Multiplicative ℤ_[p],
      y * (e t)⁻¹ ∈ (⁅surfaceRelatorClosure gen, (⊤ : Subgroup Ph)⁆ : Subgroup Ph).topologicalClosure := by
  have := h_Rn gen
  set D : Subgroup Ph := (⁅surfaceRelatorClosure gen, (⊤ : Subgroup Ph)⁆ : Subgroup Ph).topologicalClosure with hD
  have hDn : D.Normal := Subgroup.is_normal_topologicalClosure _
  have hDc : IsClosed (D : Set Ph) := Subgroup.isClosed_topologicalClosure _
  let K : Subgroup Ph :=
    { carrier := {y | ∃ t : Multiplicative ℤ_[p], y * (e t)⁻¹ ∈ D}
      one_mem' := ⟨1, by simp [D.one_mem]⟩
      mul_mem' := by
        rintro y y' ⟨t, ht⟩ ⟨t', ht'⟩
        refine ⟨t * t', ?_⟩
        have e1 : y * y' * (e (t * t'))⁻¹ = y * (y' * (e t')⁻¹) * y⁻¹ * (y * (e t)⁻¹) := by
          rw [map_mul]; group
        rw [e1]
        exact D.mul_mem (hDn.conj_mem _ ht' y) ht
      inv_mem' := by
        rintro y ⟨t, ht⟩
        refine ⟨t⁻¹, ?_⟩
        have e1 : y⁻¹ * (e t⁻¹)⁻¹ = y⁻¹ * (y * (e t)⁻¹)⁻¹ * y⁻¹⁻¹ := by
          rw [map_inv]; group
        rw [e1]
        exact hDn.conj_mem _ (D.inv_mem ht) y⁻¹ }
  have hKn : K.Normal := by
    constructor
    rintro y ⟨t, ht⟩ h
    refine ⟨t, ?_⟩
    have e1 : h * y * h⁻¹ * (e t)⁻¹ = h * (y * (e t)⁻¹) * h⁻¹ * ⁅e t, h⁆⁻¹ := by
      rw [commutatorElement_def]; group
    rw [e1]
    refine D.mul_mem (hDn.conj_mem _ ht h) (D.inv_mem ?_)
    exact Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (padicPow_commutatorProduct_mem_relationSubgroup p gen e hec he1 t) (Subgroup.mem_top h))
  have hKc : IsClosed (K : Set Ph) := by
    have hK : (K : Set Ph) = (fun q : Ph × Multiplicative ℤ_[p] => q.1 * e q.2) ''
        ((D : Set Ph) ×ˢ Set.univ) := by
      ext y
      constructor
      · rintro ⟨t, ht⟩
        exact ⟨(y * (e t)⁻¹, t), ⟨ht, Set.mem_univ _⟩, by simp⟩
      · rintro ⟨⟨d, t⟩, ⟨hd, -⟩, rfl⟩
        exact ⟨t, by simpa using hd⟩
    rw [hK]
    exact ((hDc.isCompact.prod isCompact_univ).image
      (continuous_fst.mul (hec.comp continuous_snd))).isClosed
  have hx : w21_x gen ∈ K := ⟨Multiplicative.ofAdd 1, by rw [he1, mul_inv_cancel]; exact D.one_mem⟩
  have h1 : Subgroup.normalClosure {w21_x gen} ≤ K :=
    Subgroup.normalClosure_le_normal (by simpa using hx)
  exact fun y hy => Subgroup.topologicalClosure_minimal _ h1 hKc hy

theorem h_kill {k : ℕ} (Θ : Ph →* heisenbergZModPow₂ p k) (hΘ : IsLocallyConstant Θ) (R : Subgroup Ph)
    (hR : ∀ r ∈ R, (Θ r).a = 0 ∧ (Θ r).b = 0) :
    ∀ z ∈ (⁅R, (⊤ : Subgroup Ph)⁆ : Subgroup Ph).topologicalClosure, Θ z = 1 := by
  have hK : IsClosed ((Θ.ker : Subgroup Ph) : Set Ph) := by
    refine Subgroup.isClosed_of_isOpen _ ?_
    rw [MonoidHom.coe_ker]
    exact hΘ.isOpen_fiber 1
  have hle : ⁅R, (⊤ : Subgroup Ph)⁆ ≤ Θ.ker := by
    rw [Subgroup.commutator_le]
    intro r1 h1 r2 _
    rw [MonoidHom.mem_ker, commutatorElement_def]
    simp only [map_mul, map_inv, heisenbergZModPow_commutator, (hR r1 h1).1, (hR r1 h1).2]
    ext <;> simp
  intro z hz
  exact (Subgroup.topologicalClosure_minimal _ hle hK) hz
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] {g : ℕ}
  (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F)

theorem h_theta (hF : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen))
    (hprc : Continuous pr) {l l' : F → ℤ_[p]} (hl : IsHom p (⊤ : Subgroup F) l)
    (hl' : IsHom p (⊤ : Subgroup F) l') (k : ℕ) :
    ∃ Θ : Ph →* heisenbergZModPow₂ p k, IsLocallyConstant Θ ∧
      (∀ v, (Θ v).a = PadicInt.toZModPow k (l (pr v))) ∧
      ∀ v, (Θ v).b = PadicInt.toZModPow k (l' (pr v)) := by
  have hlc : Continuous l := by simpa using hl.1
  have hlc' : Continuous l' := by simpa using hl'.1
  have hLh : IsHom p (⊤ : Subgroup Ph) (fun v => l (pr v)) :=
    ⟨(hlc.comp hprc).continuousOn, fun x _ y _ => by
      simp only [map_mul]; exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)⟩
  have hLh' : IsHom p (⊤ : Subgroup Ph) (fun v => l' (pr v)) :=
    ⟨(hlc'.comp hprc).continuousOn, fun x _ y _ => by
      simp only [map_mul]; exact hl'.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)⟩
  obtain ⟨t, ⟨htl, hte⟩, -⟩ := hF (heisenbergZModPow₂ p k) (Hs_pgroup p k) (fun j =>
    ⟨PadicInt.toZModPow k (l (pr (surfaceBasisTop gen j))),
      PadicInt.toZModPow k (l' (pr (surfaceBasisTop gen j))), 0⟩)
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
  exact ⟨t.comp ι0, htl.comp_continuous (continuous_id.subtype_mk _), fun v => hA _, fun v => hB _⟩

theorem h_chi {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (e : Multiplicative ℤ_[p] →* Ph) (a b : Fin g → (⊤ : Subgroup F)) (hS : SurfSys p ⊤ g a b)
    (hpa : ∀ i, pr (gen (i, 0)) = a i) (hpb : ∀ i, pr (gen (i, 1)) = b i)
    (hF : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen)) (hprc : Continuous pr)
    (hker : ∀ v : Ph, pr v = 1 ↔ v ∈ surfaceRelatorClosure gen) (hec : Continuous e)
    (he1 : e (Multiplicative.ofAdd 1) = w21_x gen) (hchi : ActsOnFormByCyclotomicChar p ρ a b) (σ : H0)
    (u0 : Fin g × Fin 2 → Ph) (hu0 : ∀ s, pr (u0 s) = ρ σ (pr (gen s)))
    (t : Multiplicative ℤ_[p])
    (ht : w21_x u0 * (e t)⁻¹ ∈ (⁅surfaceRelatorClosure gen, (⊤ : Subgroup Ph)⁆ : Subgroup Ph).topologicalClosure) :
    Multiplicative.toAdd t = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) := by
  obtain ⟨l0, m0, hl0, hm0, h01⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  obtain ⟨Θ, hΘl, hΘA, hΘB⟩ := h_theta p gen pr hF hprc hl0 hm0 k
  have hX := heisenberg_map_prod_commutator p gen Θ (fun v => l0 (pr v)) (fun v => m0 (pr v)) hΘA hΘB
  have hX' := heisenberg_map_prod_commutator p u0 Θ (fun v => l0 (pr v)) (fun v => m0 (pr v)) hΘA hΘB
  have hR : ∀ r ∈ surfaceRelatorClosure gen, (Θ r).a = 0 ∧ (Θ r).b = 0 := fun r hr => by
    have h1 : pr r = 1 := (hker r).2 hr
    rw [hΘA, hΘB, h1, isHom_map_one₂ p hl0, isHom_map_one₂ p hm0, map_zero]
    exact ⟨rfl, rfl⟩
  have hkill := h_kill p Θ hΘl _ hR
  have hΘx : Θ (w21_x gen) = ⟨0, 0, (Θ (w21_x gen)).c⟩ := by
    ext
    · exact (hR _ (commutatorProduct_mem_relationSubgroup gen)).1
    · exact (hR _ (commutatorProduct_mem_relationSubgroup gen)).2
    · rfl
  have hE := heisenberg_map_padic_power p Θ hΘl e hec _ (by rw [he1]; exact hΘx) (Multiplicative.toAdd t)
  have hs1 : (∑ i, (l0 (pr (gen (i, 0))) * m0 (pr (gen (i, 1))) -
      l0 (pr (gen (i, 1))) * m0 (pr (gen (i, 0))))) = 1 := by
    rw [← h01, om]
    simp only [hpa, hpb]
  have hs2 : (∑ i, (l0 (pr (u0 (i, 0))) * m0 (pr (u0 (i, 1))) -
      l0 (pr (u0 (i, 1))) * m0 (pr (u0 (i, 0))))) = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) := by
    have h2 := hchi σ l0 m0 hl0 hm0
    rw [h01, mul_one, om] at h2
    rw [← show cyclotomicCharPadicInt₃ p σ = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) from rfl, ← h2]
    simp only [hu0, hpa, hpb]
  have hsplit : w21_x u0 = (w21_x u0 * (e t)⁻¹) * e (Multiplicative.ofAdd (Multiplicative.toAdd t)) := by
    rw [ofAdd_toAdd]; group
  have hc1 : (Θ (w21_x u0)).c = PadicInt.toZModPow k (Multiplicative.toAdd t) * (Θ (w21_x gen)).c := by
    rw [hsplit, map_mul, hkill _ ht, one_mul, hE]
  rw [hX', hX] at hc1
  rw [hs1, hs2, map_one, mul_one] at hc1
  exact hc1.symm
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
  [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ}

theorem exists_lift_relator_pow_cyclotomic (hFill : LiftChangeFillsCommutator p) {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
    (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F) (e : Multiplicative ℤ_[p] →* Ph)
    (a b : Fin g → (⊤ : Subgroup F)) (hS : SurfSys p ⊤ g a b)
    (hpa : ∀ i, pr (gen (i, 0)) = a i) (hpb : ∀ i, pr (gen (i, 1)) = b i) (hP : ProP p Ph)
    (hF : FreeSys p (⊤ : Subgroup Ph) (g * 2) (surfaceBasisTop gen)) (hprc : Continuous pr)
    (hprs : Function.Surjective pr) (hker : ∀ v : Ph, pr v = 1 ↔ v ∈ surfaceRelatorClosure gen)
    (hact : isJointlyContinuousAction p H0 F ρ) (hec : Continuous e)
    (he1 : e (Multiplicative.ofAdd 1) = w21_x gen) (hchi : ActsOnFormByCyclotomicChar p ρ a b) :
    ∀ σ : H0, ∃ u : Fin g × Fin 2 → Ph, (∀ s, pr (u s) = ρ σ (pr (gen s))) ∧
      w21_x u * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))⁻¹ ∈
        (⁅surfaceRelatorClosure gen, surfaceRelatorClosure gen⁆ : Subgroup Ph).topologicalClosure := by
  intro σ
  have hU := universal_property_of_freeSys p gen hF
  have hρc : Continuous (ρ σ) := hact.comp (continuous_const.prodMk continuous_id)
  have hPF : ProP p F := by
    intro N hN hNn
    obtain ⟨n, hn⟩ := hP (N.comap pr) (hN.preimage hprc) (hNn.comap pr)
    exact ⟨n, by rw [← hn, Subgroup.index_comap_of_surjective N hprs]⟩
  choose u0 hu0 using fun s => hprs (ρ σ (pr (gen s)))
  have hx0R : w21_x u0 ∈ surfaceRelatorClosure gen := by
    rw [← hker, map_commutator_product]
    have h1 : (fun s => pr (u0 s)) = fun s => ((ρ σ).toMonoidHom.comp pr) (gen s) :=
      funext fun s => hu0 s
    rw [h1, ← map_commutator_product]
    show ρ σ (pr (w21_x gen)) = 1
    rw [(hker _).2 (commutatorProduct_mem_relationSubgroup gen), map_one]
  obtain ⟨t, ht⟩ := relation_eq_padic_pow_mod_commutator p gen e hec he1 _ hx0R
  have htχ := h_chi p gen pr ρ e a b hS hpa hpb hF hprc hker hec he1 hchi σ u0 hu0 t ht
  have ht' : t = Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) := by rw [← htχ]; rfl
  rw [ht'] at ht
  have hcomp : ∀ v, pr (endOfBasisImages p gen hP hU u0 v) = ρ σ (pr v) := by
    have h1 := dbl_uniq p gen 1 hU (map_one _) F hPF (pr.comp (endOfBasisImages p gen hP hU u0))
      ((ρ σ).toMonoidHom.comp pr) (hprc.comp (endOfBasisImages_cont p gen hP hU u0)) (hρc.comp hprc)
      (fun s => by
        rw [MonoidHom.comp_apply, endOfBasisImages_gen, hu0]; rfl)
    exact fun v => DFunLike.congr_fun h1 v
  have hfin : Finite (Multiplicative (ZMod p)) := Nat.finite_of_card_ne_zero (by
    rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.card_multiplicative_zmod]; exact (Fact.out : p.Prime).ne_zero)
  have hpg : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1) (by rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.card_multiplicative_zmod, pow_one])
  have hgen : ∀ τ : Ph →* Multiplicative (ZMod p), IsLocallyConstant τ →
      (∀ i, τ (u0 i) = 1) → τ = 1 := by
    intro τ hτ h1
    have h2 : τ.comp (endOfBasisImages p gen hP hU u0) = 1 :=
      (hU (Multiplicative (ZMod p)) hpg (fun _ => 1) (map_one _)).unique
        ⟨hτ.comp_continuous (endOfBasisImages_cont p gen hP hU u0), fun s => by
          rw [MonoidHom.comp_apply, endOfBasisImages_gen, h1]⟩
        ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
    refine MonoidHom.ext fun v => ?_
    obtain ⟨v', hv'⟩ := hprs ((ρ σ).symm (pr v))
    have h3 : pr ((endOfBasisImages p gen hP hU u0 v')⁻¹ * v) = 1 := by
      rw [map_mul, map_inv, hcomp, hv', MulEquiv.apply_symm_apply, inv_mul_cancel]
    have h4 := zmod_hom_eq_one_of_mem_relatorSubgroup p gen τ hτ _ ((hker _).1 h3)
    have h5 : τ (endOfBasisImages p gen hP hU u0 v') = 1 := DFunLike.congr_fun h2 v'
    rw [map_mul, map_inv, h5, inv_one, one_mul] at h4
    exact h4
  have hw : e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * (w21_x u0)⁻¹ ∈
      (⁅surfaceRelatorClosure gen, (⊤ : Subgroup Ph)⁆ : Subgroup Ph).topologicalClosure := by
    have h1 := Subgroup.inv_mem _ ht
    rwa [mul_inv_rev, inv_inv] at h1
  obtain ⟨r, hrR, hr⟩ := hFill Ph g u0 (surfaceRelatorClosure gen) hP (h_Rn gen) (h_Rc gen) hgen _ hw
  refine ⟨fun i => r i * u0 i, fun s => ?_, ?_⟩
  · rw [map_mul, (hker _).2 (hrR s), one_mul, hu0]
  · rwa [inv_mul_cancel_right] at hr
end
end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
