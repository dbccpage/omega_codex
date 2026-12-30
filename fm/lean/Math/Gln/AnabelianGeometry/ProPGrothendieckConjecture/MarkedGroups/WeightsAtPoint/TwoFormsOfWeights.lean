import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.NormaliserConditions

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
section
variable {p : ℕ} [Fact p.Prime] {K Ω Q E : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra (Qb p) Ω]
  {F : IntermediateField K Ω} {R : Subalgebra K Ω} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (π : E →* (Ω ≃ₐ[F] Ω)) (r : E → padicAbsGaloisGroup p)
  (hc : ∀ c : ℚ_[p], algebraMap K Ω (algebraMap _ _ c) = algebraMap (Qb p) Ω (algebraMap _ _ c)) (pe : ∀ e c, π e (algebraMap (Qb p) Ω c) = algebraMap _ Ω (r e c))
include pe
omit [TopologicalSpace E] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] in
theorem cyclotomicCharacter_eq_padicCyclotomicChar (e : E) : cyclotomicCharacter Ω p (π e).toRingEquiv = padicCyclotomicChar (r e) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) Ω).injective
  exact CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) Ω) (r e).toRingEquiv _ fun c => (pe e c).symm
include hc
omit [TopologicalSpace E] [IsAlgClosed Ω] in
theorem mem_geometric_galois_iff_restrict_eq_one (e : E) : π e ∈ ProPGrothendieck.Ge F ↔ r e = 1 := by
  obtain ⟨ε, cc⟩ := exists_equiv_algebraicClosure hc
  rw [ProPGrothendieck.Ge, mem_fixingSubgroup_iff]
  refine ⟨fun k => AlgEquiv.ext fun a => (algebraMap (Qb p) Ω).injective ((pe e a).symm.trans (k _ (cc a ▸ mem_algebraicClosure_iff.1 (ε a).2))), fun k x l => ?_⟩
  obtain ⟨a, u⟩ := ε.surjective ⟨x, mem_algebraicClosure_iff.2 l⟩
  obtain rfl : algebraMap _ _ a = x := (cc a).symm.trans (congrArg Subtype.val u)
  exact (pe e a).trans (by rw [k]; rfl)
theorem Wq_iff_Wg [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] (j : Q →* E) (κ : E → Q → Q) (hi : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹)
    (I : Ideal (integralClosure R Ω)) (B : Set E) (de : ∀ e, e ∈ B ↔ StabilisesPoint I (π e)) : HasHodgeTateWeightsZeroOne p j π I ↔ HasWeightsZeroOneAlong p κ r B := by
  obtain ⟨ε, cc⟩ := exists_equiv_algebraicClosure hc
  have cs : ∀ y, algebraMap (Qb p) Ω (ε.symm y) = y := fun y => by rw [← cc, ε.apply_symm_apply]
  have ch := cyclotomicCharacter_eq_padicCyclotomicChar π r pe
  have cy : ∀ e a, (ε (r e a) : Ω) = π e (ε a) := fun e a => by rw [cc, cc, pe]
  have hn : ∀ (c : algebraicClosure K Ω) a, c = algebraMap (Qb p) Ω a → spectralNorm K _ c = ‖a‖ := fun c a k => by
    obtain rfl : c = ε a := Subtype.ext (k.trans (cc a).symm)
    rw [← SurfaceGroupOuterActions.C.norm_eq_spectralNorm_of_embedding ε.symm.toRingHom (fun x => ε.symm_apply_eq.2 (Subtype.ext ((hc x).trans (cc _).symm)))]; simp
  let A := MulSemiringAction.toRingAut (padicAbsGaloisGroup p) ℂ_[p]
  have A1 : ∀ s (a : Qb p), A s a = (s a : Qb p) := padicAbsGalois_smul_coe
  have A2 : ∀ s a, A s (algebraMap ℚ_[p] _ a) = algebraMap ℚ_[p] _ a := padicAbsGalois_smul_algebraMap
  have A3 : ∀ s, Continuous (A s) := galoisExtendCompletion_continuous
  have A4 : ∀ s t x, A s (A t x) = A (s * t) x := fun s t x => by rw [map_mul]; rfl
  have A5 : ∀ s x, s • x = A s x := fun _ _ => rfl
  constructor
  · rintro ⟨ι, hι, H⟩ O l hl
    obtain ⟨s, hs⟩ := exists_galois_eq_of_norm_eq (ι.comp (ε).toRingHom) fun a => (hι _).trans (hn _ a (cc a))
    replace hs : ∀ a, ι (ε a) = (s a : Qb p) := hs
    have := H O (MonoidHom.mk' (fun u => .ofAdd (A s (l u).toAdd)) fun u v => by rw [← ofAdd_add, ← map_add, map_mul, toAdd_mul])
      (continuous_ofAdd.comp ((A3 s).comp (continuous_toAdd.comp hl)))
    rw [show (fun u => (l u).toAdd) = fun u => A s⁻¹ (A s (l u).toAdd) from funext fun u => by rw [A4]; simp]
    refine Submodule.span_induction (p := fun ψ _ => (fun u => A s⁻¹ (ψ u)) ∈ Submodule.span ℂ_[p] _) ?_ ?_ ?_ ?_ this
    · rintro ψ ⟨c, a, w, T, hw, k⟩
      refine Submodule.subset_span ⟨(A3 _).comp c, fun u v => by simp only [a, map_add], w, hw, ?_⟩
      filter_upwards [T.mem_nhds_one] with x hT hx u v huv
      have := k x hT ((de x).1 hx) (A (s * r x * s⁻¹)) (Isometry.of_dist_eq (dist_padicAbsGalois_smul _))
        (fun a b h => by
          obtain ⟨a, rfl⟩ := (ε).surjective a
          obtain rfl : b = _ := Subtype.ext (h.trans (cy x a).symm)
          rw [hs, hs, A1]; simp) u v (by rw [huv, hκ])
      rw [this, ch, map_mul, map_pow, A2, A5, A4, A4]
      simp only [mul_assoc, inv_mul_cancel_left]; rfl
    · simp only [Pi.zero_apply, map_zero]; exact zero_mem _
    · intro f g _ _ a b
      simp only [Pi.add_apply, map_add]; exact add_mem a b
    · intro a f _ b
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]; exact Submodule.smul_mem _ (A s⁻¹ a) b
  · intro H
    refine ⟨(algebraMap (Qb p) ℂ_[p]).comp (ε).symm.toRingHom, fun c => (PadicComplex.norm_extends _ _).trans (hn c _ (cs c).symm).symm, fun O φ c => ?_⟩
    refine Submodule.span_mono ?_ (H O φ c)
    rintro m ⟨h1, h2, w, hw, hU⟩
    obtain ⟨V, a, b, c⟩ := mem_nhds_iff.1 hU
    obtain ⟨U, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
    refine ⟨h1, h2, w, U.toOpenSubgroup, hw, fun x hx k σ hσ hh u v huv => ?_⟩
    have : ⇑σ = (r x • ·) := UniformSpace.Completion.ext hσ.continuous (galoisExtendCompletion_continuous _) fun a => by
      have := hh _ _ (cy x a)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] at this
      exact this.symm.trans (padicAbsGalois_smul_coe _ a).symm
    rw [this, ch]
    exact a (hV hx) ((de x).2 k) u v (hi (huv.trans (hκ x u).symm))
end
end ProPGrothendieck.MarkedSurfaceGroups
