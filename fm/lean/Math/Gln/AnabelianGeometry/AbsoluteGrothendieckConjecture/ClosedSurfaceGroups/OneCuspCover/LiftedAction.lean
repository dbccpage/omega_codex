import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.CommutatorEquation

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble AbsoluteGrothendieck.InertiaProjectiveLifting
  AbsoluteGrothendieck.InertiaProjectiveLifting.Lift Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem proP_inj {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (f : K →* G) (hf : Continuous f) (hi : Function.Injective f) (hP : ProP p G) :
    ProP p K := by
  intro N hN hNn
  obtain ⟨W, hWo, hW⟩ := (hf.isClosedEmbedding hi).isInducing.isOpen_iff.1 hN
  have h1 : (1 : G) ∈ W := by
    have : (1 : K) ∈ f ⁻¹' W := by rw [hW]; exact N.one_mem
    simpa using this
  obtain ⟨M, hMo, hMn, hMW⟩ := exists_open_normal_subset_of_mem_nhds _ (hWo.mem_nhds h1)
  obtain ⟨-, hpg⟩ := proP_quotient_finite_and_isPGroup p hP M hMo
  have hfin : Finite (K ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have hpk : IsPGroup p (K ⧸ N) := by
    intro y
    induction y using QuotientGroup.induction_on with
    | H k =>
      obtain ⟨j, hj⟩ := hpg ((f k : G) : G ⧸ M)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← map_pow] at hj
      have hk : k ^ p ^ j ∈ f ⁻¹' W := hMW hj
      rw [hW] at hk
      exact ⟨j, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hpk
  exact ⟨n, hn⟩

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph)
  (pr : Ph →* F) (e : Multiplicative ℤ_[p] →* Ph) (hpre : SurfaceFreeCoverData p ρ gen pr e)

include hpre in
theorem exists_lift_commutator_product_eq_pow (hPF : ProP p F) (σ : H0) : ∃ u : Fin g × Fin 2 → Ph, (∀ s, pr (u s) = ρ σ (pr (gen s))) ∧
    w21_x u = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
  obtain ⟨u, hu, hx⟩ := hpre.onto σ
  have hU := universal_property_of_freeSys p gen hpre.free
  have hs := endOfBasisImages_surjective_of_lift₂ p ρ gen pr e hpre hPF σ u hu
  have hfin := finite_multiplicative_zmod p
  have hn := a_R_normal gen
  have hTn : ((⁅(⊤ : Subgroup Ph), (⊤ : Subgroup Ph)⁆ : Subgroup Ph).topologicalClosure).Normal :=
    Subgroup.is_normal_topologicalClosure _
  obtain ⟨r, hr, hr2⟩ := exists_commutator_product_solution p hpre.proP u (surfaceRelatorClosure gen) hn (Subgroup.isClosed_topologicalClosure _)
    (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
      (Subgroup.le_topologicalClosure _ (Subgroup.list_prod_mem _ fun y hy => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))))
      (Subgroup.isClosed_topologicalClosure _))
    (zmod_hom_eq_one_of_mem_relatorSubgroup p gen) (fun τ hτ h1 => by
      have h2 : τ.comp (endOfBasisImages p gen hpre.proP hU u) = 1 :=
        (hU (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod p) (fun _ => 1) (map_one _)).unique
          ⟨hτ.comp_continuous (endOfBasisImages_cont p gen hpre.proP hU u), fun s => by
            rw [MonoidHom.comp_apply, endOfBasisImages_gen, h1]⟩
          ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
      refine MonoidHom.ext fun v => ?_
      obtain ⟨v', rfl⟩ := hs v
      exact DFunLike.congr_fun h2 v') _
    (Subgroup.topologicalClosure_mono (Subgroup.commutator_mono le_rfl le_top) (Subgroup.inv_mem _ hx))
  refine ⟨fun i => r i * u i, fun s => ?_, ?_⟩
  · rw [map_mul, (hpre.ker _).2 (hr s), one_mul, hu]
  · rw [hr2, mul_inv_rev, inv_inv, inv_mul_cancel_right]

include hpre in
theorem map_padic_pow_eq_padic_pow_mul (α : Ph →* Ph) (hα : Continuous α) (u : ℤ_[p])
    (h : α (w21_x gen) = e (Multiplicative.ofAdd u)) (t : ℤ_[p]) :
    α (e (Multiplicative.ofAdd t)) = e (Multiplicative.ofAdd (u * t)) := by
  have := mul_inv_mem_of_oneParameter_agree_at_one p (⊥ : Subgroup Ph) inferInstance (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
    (fun t => α (e (Multiplicative.ofAdd t))) (fun t => e (Multiplicative.ofAdd (u * t)))
    (hα.comp (hpre.ec.comp continuous_ofAdd))
    (hpre.ec.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))
    (fun s t => by rw [ofAdd_add, map_mul, map_mul])
    (fun s t => by rw [mul_add, ofAdd_add, map_mul]) (by simp only [mul_one]; rw [hpre.e1, h]; simp) t
  exact mul_inv_eq_one.1 (Subgroup.mem_bot.1 this)

def cyclotomicPowerPairSubgroup : Subgroup (compatiblePairGroup p ρ gen pr e hpre) where
  carrier := {q | q.1.2 (w21_x gen) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (q.1.1 : padicInertiaSubgroup p)))}
  mul_mem' := fun {q q'} h h' => by
    have hchi : inertiaCyclotomicCharVal p ((q * q').1.1 : padicInertiaSubgroup p) =
        inertiaCyclotomicCharVal p (q.1.1 : padicInertiaSubgroup p) * inertiaCyclotomicCharVal p (q'.1.1 : padicInertiaSubgroup p) := by
      show ((inertiaCyclotomicChar p ((q.1.1 : padicInertiaSubgroup p) * (q'.1.1 : padicInertiaSubgroup p)) : ℤ_[p]ˣ) : ℤ_[p]) = _
      rw [map_mul, Units.val_mul]
    show q.1.2 (q'.1.2 (w21_x gen)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p ((q * q').1.1 : padicInertiaSubgroup p)))
    rw [hchi, h']
    exact map_padic_pow_eq_padic_pow_mul p ρ gen pr e hpre q.1.2.toMonoidHom q.2.1 _ h _
  one_mem' := by
    have : inertiaCyclotomicCharVal p ((1 : compatiblePairGroup p ρ gen pr e hpre).1.1 : padicInertiaSubgroup p) = 1 := by simp
    show w21_x gen = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p ((1 : compatiblePairGroup p ρ gen pr e hpre).1.1 : padicInertiaSubgroup p)))
    rw [this, hpre.e1]
  inv_mem' := fun {q} h => by
    have hu : inertiaCyclotomicCharVal p (q.1.1 : padicInertiaSubgroup p) * inertiaCyclotomicCharVal p ((q⁻¹).1.1 : padicInertiaSubgroup p) = 1 := by
      show ((inertiaCyclotomicChar p (q.1.1 : padicInertiaSubgroup p) : ℤ_[p]ˣ) : ℤ_[p]) *
        ((inertiaCyclotomicChar p ((q.1.1 : padicInertiaSubgroup p)⁻¹) : ℤ_[p]ˣ) : ℤ_[p]) = 1
      rw [map_inv, Units.mul_inv]
    have hl := map_padic_pow_eq_padic_pow_mul p ρ gen pr e hpre q.1.2.toMonoidHom q.2.1 _ h (inertiaCyclotomicCharVal p ((q⁻¹).1.1 : padicInertiaSubgroup p))
    rw [hu, hpre.e1] at hl
    show (q.1.2⁻¹ : MulAut Ph) (w21_x gen) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p ((q⁻¹).1.1 : padicInertiaSubgroup p)))
    rw [← hl]
    exact MulAut.inv_apply_self _ _ _

theorem compatiblePair_commutator_product (q : compatiblePairGroup p ρ gen pr e hpre) :
    q.1.2 (w21_x gen) = w21_x (compatiblePairCoords p ρ gen pr e hpre q).2 :=
  map_commutator_product q.1.2.toMonoidHom gen

theorem isClosed_cyclotomicPowerPairSubgroup : IsClosed (cyclotomicPowerPairSubgroup p ρ gen pr e hpre : Set (compatiblePairGroup p ρ gen pr e hpre)) := by
  have hio := continuous_compatiblePairCoords p ρ gen pr e hpre
  show IsClosed {q : compatiblePairGroup p ρ gen pr e hpre |
    q.1.2 (w21_x gen) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (q.1.1 : padicInertiaSubgroup p)))}
  simp only [compatiblePair_commutator_product]
  exact isClosed_eq (continuous_commutatorProduct _ fun i => (continuous_apply i).comp (continuous_snd.comp hio))
    (hpre.ec.comp (continuous_ofAdd.comp ((inertiaCyclotomicChar_cont (p := p)).comp
      (continuous_subtype_val.comp (continuous_compatiblePairProj p ρ gen pr e hpre)))))
end
end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
