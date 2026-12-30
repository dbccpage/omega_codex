import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Normalizer.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FamiliesOfCurves.ConstantField

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open Cardinal in
theorem nonempty_padicAlgCl_ringEquiv_complex (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) := IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)) (Cardinal.eq.1 (mk_complex ▸ le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum)) (continuum_le_cardinal_of_module ℚ_[p] _)))
theorem exists_algEquiv_adjoin_of_fixed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A : Set Ω} (s : Ω ≃+* Ω) (a : ∀ c, s (algebraMap K Ω c) = algebraMap K Ω c) (b : ∀ z ∈ A, s z = z) :
    ∃ t : Ω ≃ₐ[adjoin K A] Ω, ⇑t = s :=
  ⟨.ofRingEquiv (f := s) fun x => (adjoin_le_iff (T := (RingHom.eqLocusField (s : Ω →+* Ω) (.id Ω)).toIntermediateField a)).2 b x.2, rfl⟩
theorem complexBaseSingleLayerCriterion_of₂ (og : OneLayerGivesAllLayers) (f4 : ProPGrothendieck.IR.F4) (ca : ProPGrothendieck.IR.AlgClosedBaseCase) (dt : LargeEigenvaluesLargeMultiplier) (ia : FiniteGeometricInfiniteFrobenius) (f0 : F0) : ComplexBaseSingleLayerCriterion := by
  rintro p _ k _ _ _ hp hc Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro
  classical
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨K, _, sK, -, -, tK⟩ := f0_fld p hc hT
  replace f4 := f4 p hp k K sK Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro
  refine ⟨fun ⟨⟨S, ak⟩, g1⟩ => ?_, fun h => ?_⟩
  swap
  · obtain ⟨S, ak⟩ := ca p k hp hc Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro h.1
    exact ⟨⟨S, fun s σ u v => (ak s σ u v).imp fun c w => ⟨w.1, w.2.2⟩⟩, f0_one hs ((f4.2 h.1).2 h.2)⟩
  have res : ∀ s : Ω ≃+* Ω, (∀ z ∈ T, s (algebraMap k Ω z) = algebraMap k Ω z) → ∃ σ : k ≃+* k, ∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z) := fun s h =>
    exists_restrict_to_algebraicClosure K s fun z o => RingHom.eqOn_field_closure (f := (s : Ω →+* Ω).comp (algebraMap k Ω)) (g := algebraMap k Ω) h (tK o)
  have ar : FixingSetKeepsAction j π T := ⟨S, fun s u v => (res s v).elim fun σ w => ak s σ u w⟩
  obtain ⟨fi, inf⟩ := ia p k T hp hc hT Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ar g1
  suffices gl : IrreducibleOnCofinalLayers p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} from ⟨f0 p k T hp hc hT Ω Q E _ A _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ar gl fi, f4.1 gl⟩
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  rw [show {c : Q → Q | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹} = cs κ.range from Set.ext fun c =>
    ⟨fun ⟨e, b⟩ => ⟨_, ⟨e, rfl⟩, funext fun y => ij ((hκ e y).trans (b y).symm)⟩, by rintro ⟨_, ⟨e, rfl⟩, rfl⟩; exact ⟨e, hκ e⟩⟩] at g1 ⊢
  obtain ⟨-, o2⟩ := og p Y E κ (OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj ij hκ) (by rintro _ ⟨q, rfl⟩; exact ⟨_, kj q⟩)
  obtain ⟨s, sB, sT, n⟩ := inf (A ∪ S)
  obtain ⟨σ, hσ⟩ := res s sT
  obtain ⟨c, c1, c3⟩ := ak s σ (fun z o => sB z (Finset.mem_union_right _ o)) hσ
  obtain ⟨ι⟩ := nonempty_padicAlgCl_ringEquiv_complex p
  obtain ⟨u, c2, -⟩ := (dt p Y c ι.toRingHom c1).1
  replace n := n c u ⟨c1, c3⟩ c2
  replace c3 : ∀ e, ∃ e', (∀ z, π e' (s z) = s (π e z)) ∧ c * κ e * c⁻¹ = κ e' := fun e => (c3 e).imp fun e' h => ⟨h.1, MulEquiv.ext fun y => ij (by
    simpa [hκ] using h.2 (c.symm y) _ (hκ e _))⟩
  refine o2 c (fun h => ⟨?_, fun ⟨e, w⟩ => ?_⟩) u c1 n c2 g1
  · rintro ⟨e, rfl⟩
    exact (c3 e).imp fun _ h => h.2.symm
  · obtain ⟨t, ht⟩ := exists_algEquiv_adjoin_of_fixed (K := k) (A := A) (s.trans ((π e).toRingEquiv.trans s.symm)) (fun x => s.symm_apply_eq.2 (by
      change π e (s _) = _
      rw [hσ]
      exact (π e).commutes (algebraMap k _ (σ x)))) fun z o => s.symm_apply_eq.2 (by
        change π e (s _) = _
        rw [sB z (Finset.mem_union_left _ o)]
        exact (π e).commutes ⟨z, subset_adjoin _ _ o⟩)
    obtain ⟨d, rfl⟩ := ho t
    obtain ⟨e', u, v⟩ := c3 d
    obtain ⟨q, r⟩ := hk.le (show e * e'⁻¹ ∈ π.ker by
      simp [show π e = π e' from AlgEquiv.ext fun z => by
        obtain ⟨z, rfl⟩ := s.surjective z
        rw [u, ht]; exact (s.apply_symm_apply _).symm])
    refine ⟨j (c⁻¹ q) * d, (MulAut.conj c).injective (Eq.trans ?_ w)⟩
    rw [← inv_mul_cancel_right e e', ← r, map_mul, map_mul, map_mul, kj, kj, ← v]
    exact congrArg (· * _) (MulEquiv.ext fun y => by simp)
end ProPGrothendieck.IR.SingleIrreducibleLayer
