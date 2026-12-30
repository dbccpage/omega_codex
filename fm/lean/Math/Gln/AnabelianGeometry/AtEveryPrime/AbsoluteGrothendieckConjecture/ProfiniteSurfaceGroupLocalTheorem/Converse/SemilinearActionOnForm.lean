import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Converse.SemilinearActionOnForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_semilinear_automorphism_atEveryPrime (hp : 2 ≤ p) {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ}
    {a0 b0 : Fin g → (⊤ : Subgroup F)} (hab : SurfSys p ⊤ g a0 b0) {π : GaM M →* F}
    (hπ : Grp p (∅ : Finset (Place (Qb p) M)) π) {ε : ℕ → Qb p} (hε : Eps p ε) (σ : padicAbsGaloisGroup p) (a : RingAut M)
    (κ : MulAut F) (T : AlgebraicClosure M ≃+* AlgebraicClosure M)
    (ha : ∀ s : Qb p, a (algebraMap (Qb p) M s) = algebraMap (Qb p) M (σ s))
    (hT : ∀ z : M, T (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a z))
    (hT2 : ∀ γ γ' : GaM M, (∀ z : AlgebraicClosure M, γ' (T z) = T (γ z)) → π γ' = κ (π γ))
    {l l' : F → ℤ_[p]} (hl : IsHom p ⊤ l) (hl' : IsHom p ⊤ l') :
    AbsoluteGrothendieck.SecondMomentModules.om p a0 b0 (fun z : F => l (κ z)) (fun z : F => l' (κ z)) =
      ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) * AbsoluteGrothendieck.SecondMomentModules.om p a0 b0 l l' := by
  classical
  have hc := hπ.1
  have hsu := hπ.2.1
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨cT, hcT, hcT'⟩ := exists_continuous_hom_intertwining a T hT
  have hr : ∀ γ, π (cT γ) = κ (π γ) := fun γ => hT2 γ _ (hcT' γ)
  obtain ⟨r, hrc, hr'⟩ := as_lift π (π.comp cT) hc hsu (hc.comp hcT) fun γ h => by
    rw [MonoidHom.comp_apply, hr, h, map_one]
  have hrr : ∀ y, r y = κ y := fun y => by
    obtain ⟨γ, rfl⟩ := hsu y
    rw [hr', MonoidHom.comp_apply, hr]
  choose pl hpl using exists_place_map_ringAut (k := Qb p) a fun c => ⟨σ.symm c, by rw [ha]; simp⟩
  have hpi : Function.Injective pl := fun W W' e => Subtype.ext (ValuationSubring.ext _ _ fun z => by
    rw [hpl W, hpl W', e])
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := M)
  obtain ⟨V⟩ : Nonempty (Place (Qb p) M) := inferInstance
  let S : Finset (Place (Qb p) M) := {V, pl V}
  obtain ⟨E, _, _, _, _, _, _, π', hπ'⟩ := (curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) S).2.1
  let b : Fin S.card → Place (Qb p) M := fun j => (S.equivFin.symm j : Place (Qb p) M)
  choose γ0 hγ0 using fun j : Fin S.card => as_nu (Ω := AlgebraicClosure M) (curveGroupExists_holds p) (inertia_image_finite_pGroup_holds p) hε (b j)
  have hcu : IsCuspGeneratorFamily p ε S π' b (fun c => π' (γ0 c)) := by
    refine ⟨fun c c' h => S.equivFin.symm.injective (Subtype.ext h), fun V => ⟨fun hV => ?_, ?_⟩,
      fun c => ⟨γ0 c, hγ0 c, IsConj.refl _⟩⟩
    · exact ⟨S.equivFin ⟨V, hV⟩, by simp [b]⟩
    · rintro ⟨c, rfl⟩
      exact (S.equivFin.symm c).2
  obtain ⟨c0, hc0⟩ := (hcu.2.1 V).1 (by simp [S])
  obtain ⟨c1, hc1⟩ := (hcu.2.1 (pl V)).1 (by simp [S])
  obtain ⟨-, α, β, x, hx, hpre, -⟩ := curveGroupMarkedType_holds_atEveryPrime p hp M (AlgebraicClosure M) E π' S ε _ b _ hπ' hε hcu
  have hcx := cusps_of_isConj hcu hx
  obtain ⟨q, hq, hqπ, hq1, hq2⟩ := capping_quotient_holds p (Qb p) M (AlgebraicClosure M) F E π π' ∅ S ε _ b x hπ hπ'
    (Finset.empty_subset _) hε hcx
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hsu y
    exact ⟨π' δ, hqπ δ⟩
  have hF := pre_of_quotient_by_punctures q hq hqs hpre (fun c => hq1 c (by simp)) fun P _ _ t hP ht h => hq2 P t hP ht fun c _ => h c
  obtain ⟨α, rfl⟩ : ∃ α' : _ → GaM M, (fun i => π' (α' i)) = α := by
    choose f hf using fun i => hπ'.2.1 (α i)
    exact ⟨f, funext hf⟩
  obtain ⟨β, rfl⟩ : ∃ β' : _ → GaM M, (fun i => π' (β' i)) = β := by
    choose f hf using fun i => hπ'.2.1 (β i)
    exact ⟨f, funext hf⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  obtain ⟨φ, hφ, ka, kb, hI, ν, hν, hφν⟩ := exists_heisenberg_map_ramified_at_point hπ' hε hcx hpre c1 k (isHom_comp_continuous q hq hl) (isHom_comp_continuous q hq hl')
    (fun c => by rw [hq1 c (by simp), isHom_map_one₂ p hl]) (fun c => by rw [hq1 c (by simp), isHom_map_one₂ p hl'])
  have hv := heisenberg_value_at_ramified_point hπ' hcx hpre.1 c0 (φ.comp cT) (hφ.comp_continuous hcT)
    (fun W O δ hW hδ => hI (pl W) _ _ (by rw [hc1]; exact fun e => hW ((hpi e).trans hc0.symm))
      (inertia_transport_comap a T hT (hpl W) hδ (hcT' δ))) _
    (fun γ hγ => eq_of_isConj_central (by
      have := isConj_pow_cyclotomicChar hε σ a T ha hT (V := b c0) (V' := b c1) (by rw [hc0, hc1]; exact hpl V) hγ hν (hcT' γ) φ hφ
        (3 * k) (by
          rw [Nat.card_congr (heisenbergZModPowEquiv p k), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
          exact dvd_of_eq (by ring))
      rwa [hφν, ProcyclicUniformWeights.UniformWeights₂.u0_h2_hsPow, ZMod.natCast_val, PadicInt.cast_toZModPow k (3 * k) (by omega)] at this))
  simp only [MonoidHom.comp_apply, ka, kb, hqπ, hr] at hv
  have h1 := toZModPow_form_eq_zero_of_change_system hF (pre_of_surfSys hab).1 (isHom_comp_continuous r hrc hl) (isHom_comp_continuous r hrc hl')
    (SecondMomentModules.weightEnd_isHom_smul p ⊤ (-((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])) l hl) hl' k (by
      simp only [hrr, hqπ, Pi.smul_apply, smul_eq_mul, map_sum, map_add, map_sub, map_mul, map_neg,
        Finset.sum_add_distrib] at hv ⊢
      rw [← hv, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring)
  rw [← sub_eq_zero, ← map_sub, ← h1]
  congr 1
  simp only [SecondMomentModules.om, hrr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem secondHomology_condition_of_complete_curve_atEveryPrime (hp : 2 ≤ p) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g g' : ℕ}
    {a0 b0 : Fin g → (⊤ : Subgroup π.ker)} (hπ : Continuous π) (hab : SurfSys p ⊤ g a0 b0) (hX : cC p g' Γ E π) :
    H2E p π a0 b0 := by
  intro e l l' hl hl'
  have : CompactSpace π.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hπ : IsClosed (π.ker : Set E)).isCompact
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, -, -, hS, q4, q5, hk, q7, q8, -, q10, q11, -, hε, -⟩ := hX
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => ((hS V).1 hV).elim fun c _ => c.elim0
  have : IsAlgClosure (CrossedProductExtension.Fx ρ) (AlgebraicClosure M) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := M) _⟩
  let T : AlgebraicClosure M ≃+* AlgebraicClosure M := IsAlgClosure.equivOfEquiv _ _ (Φ e : CrossedProductExtension.Fx ρ ≃+* CrossedProductExtension.Fx ρ)
  have hT0 : ∀ z : CrossedProductExtension.Fx ρ, T z = (Φ e z : CrossedProductExtension.Fx ρ) := fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ _ z
  refine form_semilinear_automorphism_atEveryPrime hp hab ⟨q4, q5, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ ∅ γ)⟩ hε (π e : padicAbsGaloisGroup p) (a (π e))
    (MulAut.conjNormal e) T (q7 _).1 (fun z => (hT0 (algebraMap M _ z)).trans (congrArg Subtype.val (q11 e z)))
    (fun γ γ' hT' => ?_) hl hl'
  refine Subtype.ext (q8 ?_)
  rw [MulAut.conjNormal_apply, map_mul, map_mul, eq_comm, map_inv, mul_inv_eq_iff_eq_mul]
  refine RingEquiv.ext fun z => Subtype.ext ?_
  show ((Φ e (Φ (π.ker.subtype (ρ γ)) z) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) =
    (Φ (π.ker.subtype (ρ γ')) (Φ e z) : CrossedProductExtension.Fx ρ)
  rw [q10, ← hT0, ← hT0, q10, hT']

end

end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Cv
