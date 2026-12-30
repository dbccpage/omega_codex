import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.FormModuloPrimePower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isHom_comp_continuous {E F : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F] (q : E →* F)
    (hq : Continuous q) {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : IsHom p ⊤ fun z => l (q z) :=
  ⟨((show Continuous l by simpa using hl.1).comp hq).continuousOn, fun x _ y _ => by
    show l (q (x * y)) = _
    rw [map_mul, hl.2 _ trivial _ trivial]⟩

variable (p) in
theorem unramifiedSurfaceGroup_h2 : H2_Cut p := by
  classical
  intro hp G1 F _ _ _ _ _ _ ρ1 g a0 b0 hab hX σ l l' hl hl'
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, rfl, -, hS, hc, hsu, hk, -, hσ, hε, -⟩ := hX
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => by
    obtain ⟨c, -⟩ := (hS V).1 hV
    exact c.elim0
  have hπ : Grp p ∅ π := ⟨hc, hsu, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ ∅ γ)⟩
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨ha, -, T, hT, hT2⟩ := hσ σ
  obtain ⟨cT, hcT, hcT'⟩ := exists_continuous_hom_intertwining (a σ) T hT
  have hr : ∀ γ, π (cT γ) = ρ1 σ (π γ) := fun γ => hT2 γ _ (hcT' γ)
  obtain ⟨r, hrc, hr'⟩ := as_lift π (π.comp cT) hc hsu (hc.comp hcT) fun γ h => by
    rw [MonoidHom.comp_apply, hr, h, map_one]
  have hrr : ∀ y, r y = ρ1 σ y := fun y => by
    obtain ⟨γ, rfl⟩ := hsu y
    rw [hr', MonoidHom.comp_apply, hr]
  choose pl hpl using exists_place_map_ringAut (k := Qb p) (a σ) fun c => ⟨(σ : padicAbsGaloisGroup p).symm c, by rw [ha]; simp⟩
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
  obtain ⟨-, α, β, x, hx, hpre, -⟩ := curveGroupMarkedType_holds p hp M (AlgebraicClosure M) E π' S ε _ b _ hπ' hε hcu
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
      (inertia_transport_comap (a σ) T hT (hpl W) hδ (hcT' δ))) _
    (fun γ hγ => eq_of_isConj_central (by
      have := isConj_pow_cyclotomicChar hε σ (a σ) T ha hT (V := b c0) (V' := b c1) (by rw [hc0, hc1]; exact hpl V) hγ hν (hcT' γ) φ hφ
        (3 * k) (by
          rw [Nat.card_congr (heisenbergZModPowEquiv p k), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
          exact dvd_of_eq (by ring))
      rwa [hφν, ProcyclicUniformWeights.UniformWeights₂.u0_h2_hsPow, ZMod.natCast_val, PadicInt.cast_toZModPow k (3 * k) (by omega)] at this))
  simp only [MonoidHom.comp_apply, ka, kb, hqπ, hr] at hv
  have h1 := toZModPow_form_eq_zero_of_change_system hF (pre_of_surfSys hab).1 (isHom_comp_continuous r hrc hl) (isHom_comp_continuous r hrc hl')
    (SecondMomentModules.weightEnd_isHom_smul p ⊤ (-((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) l hl) hl' k (by
      simp only [hrr, hqπ, Pi.smul_apply, smul_eq_mul, map_sum, map_add, map_sub, map_mul, map_neg,
        Finset.sum_add_distrib] at hv ⊢
      rw [← hv, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring)
  rw [← sub_eq_zero, ← map_sub, ← h1]
  congr 1
  simp only [SecondMomentModules.om, hrr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (p) in
theorem localTheoremConverse_holds₅ : LocalTheoremConverse p := localTheoremConverse_of_H2 p (unramifiedSurfaceGroup_h2 p)
variable (p) in
theorem existsCompleteCurveInstance_holds : ExistsCompleteCurveInstance p := existsCompleteCurveInstance_of_H2 p (unramifiedSurfaceGroup_h2 p)

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Cv
