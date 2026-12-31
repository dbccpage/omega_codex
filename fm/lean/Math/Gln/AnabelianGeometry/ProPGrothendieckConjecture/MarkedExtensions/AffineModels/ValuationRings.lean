import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open ProPGrothendieck.MeasureValuedCocycles Polynomial IsLocalRing
open scoped Pointwise

theorem exists_smul_lifting_residue_automorphism {A B G k : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Field k]
    [MulSemiringAction G B] [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B]
    [ContinuousSMul G B] [Algebra.IsInvariant A B G] (φ : B →+* k) (hφ : Function.Surjective φ)
    (σ : k ≃+* k) (hσ : ∀ a, σ (φ (algebraMap A B a)) = φ (algebraMap A B a)) :
    ∃ g : G, ∀ b, φ (g • b) = σ (φ b) := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let e := RingHom.quotientKerEquivOfSurjective hφ
  have he : ∀ b, e (Ideal.Quotient.mk _ b) = φ b := fun b => rfl
  let τ : (B ⧸ RingHom.ker φ) ≃ₐ[A ⧸ (RingHom.ker φ).under A] B ⧸ RingHom.ker φ :=
    AlgEquiv.ofRingEquiv (f := e.trans (σ.trans e.symm)) (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      apply e.injective
      change e (e.symm (σ (φ (algebraMap A B a)))) = φ (algebraMap A B a)
      rw [e.apply_symm_apply, hσ])
  obtain ⟨h, hh⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G)
    ((RingHom.ker φ).under A) (RingHom.ker φ) τ
  refine ⟨h.1, fun b => ?_⟩
  have := congrArg e (DFunLike.congr_fun hh (Ideal.Quotient.mk _ b))
  change φ (h.1 • b) = e (e.symm (σ (φ b))) at this
  rwa [e.apply_symm_apply] at this

theorem continuous_of_stabilizer_mem_nhds_one {G K k : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field K] [Field k]
    [Algebra K k] (r : G →* k ≃ₐ[K] k) (h : ∀ z, {g | r g z = z} ∈ nhds (1 : G)) : Continuous r := by
  refine continuous_of_continuousAt_one r fun N hN => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨E, hE, hN⟩ := hN
  let b := Module.finBasis K E
  refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.iInter_mem.2 fun i => h (b i)) fun g hg => hN ?_)
  have : (r g).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => Set.mem_iInter.1 hg i
  exact (E.mem_fixingSubgroup_iff _).2 fun x hx => LinearMap.congr_fun this ⟨x, hx⟩

section
variable {Ω k : Type} [Field Ω] [Field k] (R : ValuationSubring Ω) (π : R →+* k)

theorem valuationSubring_exists_root_of_monic [IsAlgClosed Ω] (f : R[X]) (hf : f.Monic) (h : f.natDegree ≠ 0) : ∃ y, f.eval y = 0 := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f (by
    rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast h)
  obtain ⟨x, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := Ω)).1 ⟨f, hf, hy⟩
  exact ⟨x, (IsFractionRing.injective R Ω) (by rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hy, map_zero])⟩

theorem exists_root_lift_of_monic [IsAlgClosed Ω] (z : k) (n : ℕ) (f : R[X]) (hf : f.Monic) (hn : f.natDegree = n)
    (hz : f.eval₂ π z = 0) : ∃ y, f.eval y = 0 ∧ π y = z := by
  induction n generalizing f with
  | zero =>
    rw [hf.natDegree_eq_zero.1 hn] at hz
    simp at hz
  | succ n ih =>
    obtain ⟨y, hy⟩ := valuationSubring_exists_root_of_monic R f hf (by omega)
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hy
    have hg := (monic_X_sub_C y).of_mul_monic_left hf
    rw [(monic_X_sub_C y).natDegree_mul hg, natDegree_X_sub_C] at hn
    rw [eval₂_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · refine ⟨y, hy, ?_⟩
      rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hz
      exact hz.symm
    · obtain ⟨x, hx, e⟩ := ih g hg (by omega) hz
      exact ⟨x, by rw [eval_mul, hx, mul_zero], e⟩

theorem exists_root_of_unity_lift [IsAlgClosed Ω] (z : k) (n : ℕ) (hn : n ≠ 0) (hz : z ^ n = 1) : ∃ y, y ^ n = 1 ∧ π y = z := by
  obtain ⟨y, hy, e⟩ := exists_root_lift_of_monic R π z _ (X ^ n - C 1) (monic_X_pow_sub_C _ hn) rfl (by simp [eval₂_sub, hz])
  exact ⟨y, by simpa [sub_eq_zero] using hy, e⟩

theorem isAlgClosed_residue_of_surjective [IsAlgClosed Ω] (hs : Function.Surjective π) : IsAlgClosed k :=
  IsAlgClosed.of_exists_root k fun p hp hi => by
    obtain ⟨q, rfl, hd, hq⟩ := lifts_and_natDegree_eq_and_monic
      ((mem_lifts p).2 (map_surjective π hs p)) hp
    obtain ⟨y, hy⟩ := valuationSubring_exists_root_of_monic R q hq (hd ▸ hi.natDegree_pos.ne')
    exact ⟨π y, by rw [eval_map, eval₂_at_apply, hy, map_zero]⟩

theorem exists_inv_mem_map_eq_inv (hk : ∀ y, π y = 0 ↔ R.valuation y < 1) (y : R) (h : π y ≠ 0) :
    ∃ h' : (y : Ω)⁻¹ ∈ R, π ⟨_, h'⟩ = (π y)⁻¹ := by
  have := mt (hk y).2 h
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, not_or, not_not] at this
  refine ⟨this.2, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← map_mul, ← map_one π]
  exact congrArg π (Subtype.ext (inv_mul_cancel₀ this.1))

def compositePlace₂ (hk : ∀ y, π y = 0 ↔ R.valuation y < 1) (A : ValuationSubring k) : ValuationSubring Ω where
  toSubring := (A.toSubring.comap π).map R.subtype
  mem_or_inv_mem' x := by
    have key : ∀ y : R, y.1 ∈ (A.toSubring.comap π).map R.subtype ∨
        y.1⁻¹ ∈ (A.toSubring.comap π).map R.subtype := fun y => by
      by_cases h : π y ∈ A
      · exact Or.inl ⟨y, h, rfl⟩
      · obtain ⟨h', e⟩ := exists_inv_mem_map_eq_inv R π hk y fun e => h (e ▸ zero_mem A)
        exact Or.inr ⟨⟨_, h'⟩, show π _ ∈ A from e ▸ (A.mem_or_inv_mem _).resolve_left h, rfl⟩
    rcases R.mem_or_inv_mem x with h | h
    · exact key ⟨x, h⟩
    · simpa using (key ⟨_, h⟩).symm

theorem compositePlace_valuation_lt_one (hk : ∀ y, π y = 0 ↔ R.valuation y < 1) (A : ValuationSubring k) (w : R)
    (h : A.valuation (π w) < 1) : (compositePlace₂ R π hk A).valuation w < 1 := by
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, or_iff_not_imp_left]
  rintro h0 ⟨u, hu, e⟩
  have e1 : u * w = 1 := Subtype.ext (by
    change R.subtype u * w = 1
    rw [e, inv_mul_cancel₀ h0])
  have e2 : π u * π w = 1 := by rw [← map_mul, e1, map_one]
  have := congrArg A.valuation e2
  rw [map_mul, map_one] at this
  exact (lt_of_le_of_lt (mul_le_of_le_one_left' ((A.valuation_le_one_iff _).2 hu)) h).ne this

variable (L : Type) [Field L] [Algebra L Ω]
def baseResidueField₂ (hk : ∀ y, π y = 0 ↔ R.valuation y < 1) : Subfield k where
  toSubring := ((algebraMap L Ω).range.comap R.subtype).map π
  inv_mem' := by
    rintro _ ⟨y, ⟨a, ha⟩, rfl⟩
    by_cases h : π y = 0
    · rw [h, inv_zero]; exact zero_mem (((algebraMap L Ω).range.comap R.subtype).map π)
    · obtain ⟨h', e⟩ := exists_inv_mem_map_eq_inv R π hk y h
      exact ⟨⟨_, h'⟩, ⟨a⁻¹, by rw [map_inv₀, ha]; rfl⟩, e⟩

theorem cy_residue_eq_cy [CharZero L] [IsAlgClosed Ω] [IsAlgClosed k] (K : Type) [Field K] [Algebra K k]
    (s : Ω ≃ₐ[L] Ω) (t : k ≃ₐ[K] k) (h : ∀ y z : R, z = s y → π z = t (π y)) (p : ℕ) [Fact p.Prime]
    (hK : (p : K) ≠ 0) : cy p K k t = cy p L Ω s := by
  have hp : p.Prime := Fact.out
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : NeZero (p : Ω) := ⟨by exact_mod_cast hp.ne_zero⟩
  have : NeZero (p : k) := ⟨by
    rw [← map_natCast (algebraMap K k)]; exact (_root_.map_ne_zero _).2 hK⟩
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ n)
  obtain ⟨y, hy, rfl⟩ := exists_root_of_unity_lift R π ζ _ (NeZero.ne _) hζ.pow_eq_one
  have h1 := cyclotomicCharacter.spec p (n := n) t.toRingEquiv _ hζ.pow_eq_one
  have h2 := cyclotomicCharacter.spec p (n := n) s.toRingEquiv (y : Ω) (congrArg Subtype.val hy)
  have h3 := h y (y ^ _) h2.symm
  rw [map_pow] at h3
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h1.symm.trans h3.symm))
end

section
variable {L Ω k : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field k] (R : ValuationSubring Ω)
  (π : R →+* k) (hk : ∀ y, π y = 0 ↔ R.valuation y < 1) (hs : Function.Surjective π)

include hs in
theorem isAlgebraic_baseResidueField_and_exists_lift : Algebra.IsAlgebraic (baseResidueField₂ R π L hk) k ∧ ∀ σ : k ≃ₐ[baseResidueField₂ R π L hk] k, ∃ g : Ω ≃ₐ[L] Ω,
    SurfaceActionWeightCriterion.PreservesValuationSubring₃ g R ∧ ∀ z, ∃ y w : R, w = g y ∧ π y = z ∧ π w = σ z := by
  set A := R.comap (algebraMap L Ω) with hA
  have hV : R.comap (algebraMap L Ω) = A := rfl
  have : IsInvariantSubring (Ω ≃ₐ[L] Ω) (FinitelyGeneratedFields.cjB Ω A) := ⟨fun g _ hx => FinitelyGeneratedFields.map_mem_iInf_valuationSubring_over g hx⟩
  let _ : TopologicalSpace (FinitelyGeneratedFields.cjB Ω A) := ⊥
  have : DiscreteTopology (FinitelyGeneratedFields.cjB Ω A) := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[L] Ω) (FinitelyGeneratedFields.cjB Ω A) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := L) (x : Ω)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  let F := FixedPoints.subring (FinitelyGeneratedFields.cjB Ω A) (Ω ≃ₐ[L] Ω)
  have : Algebra.IsInvariant F (FinitelyGeneratedFields.cjB Ω A) (Ω ≃ₐ[L] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  let j : FinitelyGeneratedFields.cjB Ω A →+* R :=
    Subring.inclusion (S := FinitelyGeneratedFields.cjB Ω A) (T := R.toSubring) fun _ hx => FinitelyGeneratedFields.mem_iInf_valuationSubring_over_iff.1 hx R hV
  let φ := π.comp j
  have hF : ∀ a : F, φ (algebraMap F _ a) ∈ baseResidueField₂ R π L hk := fun ⟨b, hb⟩ =>
    ⟨j b, (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (b : Ω)).2
      fun g => congrArg Subtype.val (hb g), rfl⟩
  have hi : ∀ b, IsIntegral (baseResidueField₂ R π L hk) (φ b) := fun b =>
    ((Algebra.IsInvariant.isIntegral_of_profinite (A := F) (G := Ω ≃ₐ[L] Ω)).isIntegral b).map_of_comp_eq
      ((φ.comp (algebraMap F _)).codRestrict (baseResidueField₂ R π L hk) hF) φ rfl
  let S : Subalgebra (baseResidueField₂ R π L hk) k := ⟨φ.range.toSubsemiring, by
    rintro ⟨_, y, ⟨a, ha⟩, rfl⟩
    refine ⟨⟨y, FinitelyGeneratedFields.mem_iInf_valuationSubring_over_iff.2 fun U hU => ?_⟩, rfl⟩
    have e : algebraMap L Ω a = y := ha
    rw [← e, ← ValuationSubring.mem_comap, hU, hA, ValuationSubring.mem_comap, e]
    exact y.2⟩
  have hφ : Function.Surjective φ := fun z => by
    obtain ⟨y, rfl⟩ := hs z
    obtain ⟨s, h0, h1, h2⟩ := FinitelyGeneratedFields.exists_denom_mul_mem_iInf_valuationSubring_over (A := A) R y y.2
    have h3 : φ ⟨s, h0⟩ ≠ 0 := mt (hk _).1 h1
    obtain ⟨u, hu⟩ := S.inv_mem_of_algebraic (x := ⟨φ ⟨s, h0⟩, _, rfl⟩) (hi _).isAlgebraic
    refine ⟨u * ⟨_, h2⟩, ?_⟩
    have e : φ ⟨_, h2⟩ = φ ⟨s, h0⟩ * π y := map_mul π (j ⟨s, h0⟩) y
    rw [map_mul, hu, e, inv_mul_cancel_left₀ h3]
  refine ⟨⟨fun z => (hφ z).elim fun b e => e ▸ (hi b).isAlgebraic⟩, fun σ => ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_lifting_residue_automorphism (A := F) (G := Ω ≃ₐ[L] Ω) φ hφ σ.toRingEquiv fun a => σ.commutes ⟨_, hF a⟩
  have key : ∀ b ∈ FinitelyGeneratedFields.cjB Ω A, R.valuation (g b) < 1 ↔ R.valuation b < 1 := fun b hb =>
    (hk (j (g • ⟨b, hb⟩))).symm.trans (((hg ⟨b, hb⟩).congr_left.trans (map_eq_zero_iff _
      σ.toRingEquiv.injective)).trans (hk (j ⟨b, hb⟩)))
  refine ⟨g, fun x => ⟨fun hx => ?_, FinitelyGeneratedFields.map_mem_valuationSubring_of_valuation_lt_one_imp R R hV g (fun b hb => (key b hb).1) x⟩, fun z => ?_⟩
  · have := FinitelyGeneratedFields.map_mem_valuationSubring_of_valuation_lt_one_imp R R hV g.symm
      (fun b hb h => by simpa using (key _ (FinitelyGeneratedFields.map_mem_iInf_valuationSubring_over g.symm hb)).2 h) _ hx
    simpa using this
  · obtain ⟨b, rfl⟩ := hφ z
    exact ⟨j b, j (g • b), rfl, rfl, hg b⟩

omit [IsGalois L Ω] in
theorem mem_decompositionSubgroup_iff₂ (s : Ω ≃ₐ[L] Ω) : s ∈ R.decompositionSubgroup L ↔ SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R := by
  rw [← inv_mem_iff, MulAction.mem_stabilizer_iff, SetLike.ext_iff]
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  rfl

theorem profinite_decompositionSubgroup : Pf (R.decompositionSubgroup L) := by
  let _ : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[L] Ω) Ω :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => stabilizer_isOpen_of_isIntegral (K := L) x
  have h : IsClosed (R.decompositionSubgroup L : Set (Ω ≃ₐ[L] Ω)) := by
    have e : (R.decompositionSubgroup L : Set (Ω ≃ₐ[L] Ω)) =
        ⋂ z, (fun s : Ω ≃ₐ[L] Ω => s • z) ⁻¹' {w | w ∈ R ↔ z ∈ R} := by
      ext s; rw [Set.mem_iInter]; exact mem_decompositionSubgroup_iff₂ R s
    rw [e]
    exact isClosed_iInter fun z => (isClosed_discrete _).preimage (continuous_id.smul continuous_const)
  have := isCompact_iff_compactSpace.1 h.isCompact
  exact {}
end

theorem decompositionGroupResidueField_holds : DecompositionGroupResidueField := fun L Ω _ _ _ _ _ R => by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  have : IsGalois L Ω := {}
  have hs : Function.Surjective (residue R) := residue_surjective
  have hk : ∀ y, residue R y = 0 ↔ R.valuation y < 1 := fun y =>
    (residue_eq_zero_iff y).trans (R.valuation_lt_one_iff y)
  let K := baseResidueField₂ R (residue R) L hk
  let D := R.decompositionSubgroup L
  have := isAlgClosed_residue_of_surjective R _ hs
  obtain ⟨h1, h2⟩ := isAlgebraic_baseResidueField_and_exists_lift (L := L) R _ hk hs
  have := profinite_decompositionSubgroup (L := L) R
  have : SMulCommClass D K (ResidueField R) := ⟨by
    rintro d ⟨_, y, ⟨a, ha⟩, rfl⟩ z
    have e : d • y = y := Subtype.ext (by
      have e : algebraMap L Ω a = y := ha
      change d.1 y = y
      rw [← e, AlgEquiv.commutes])
    change d • (residue R y * z) = residue R y * d • z
    rw [smul_mul', ← ResidueField.residue_smul, e]⟩
  let r := MulSemiringAction.toAlgAut D K (ResidueField R)
  have hr : ∀ (d : D) (y z : R), z = d.1 y → residue R z = r d (residue R y) := fun d y z e => by
    rw [show z = d • y from Subtype.ext e]
    exact ResidueField.residue_smul _ d y
  have hc : Continuous r := continuous_of_stabilizer_mem_nhds_one r fun z => by
    obtain ⟨y, rfl⟩ := hs z
    exact Filter.mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := L) (y : Ω)).preimage
      continuous_subtype_val).mem_nhds (one_smul (Ω ≃ₐ[L] Ω) (y : Ω))) fun d hd => (hr d y y hd.symm).symm
  refine ⟨K, ResidueField R, D, inferInstance, inferInstance, inferInstance, ⟨inferInstance, h1⟩, inferInstance,
    inferInstance, inferInstance, residue R, ⟨D.subtype, continuous_subtype_val⟩, ⟨r, hc⟩, hs, hk,
    fun z => ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩,
    fun s => Iff.trans ⟨fun ⟨d, e⟩ => e ▸ d.2, fun h => ⟨⟨s, h⟩, rfl⟩⟩ (mem_decompositionSubgroup_iff₂ R s), fun σ => ?_, hr,
    fun p _ hp d => cy_residue_eq_cy R _ L K d.1 (r d) (hr d) p hp, fun z hz => ?_,
    fun A => ⟨compositePlace₂ R _ hk A, fun y => ⟨fun ⟨u, hu, e⟩ => (Subtype.ext e : u = y) ▸ hu, fun h => ⟨y, h, rfl⟩⟩, ?_⟩⟩
  · obtain ⟨g, hg, h⟩ := h2 σ
    refine ⟨⟨g, (mem_decompositionSubgroup_iff₂ R g).2 hg⟩, AlgEquiv.ext fun z => ?_⟩
    obtain ⟨y, w, e, rfl, e'⟩ := h z
    exact (hr _ y w e).symm.trans e'
  · obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hz
    obtain ⟨y, hy, e'⟩ := exists_root_of_unity_lift R (residue R) z n hn.ne' e
    exact ⟨y, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hy⟩, e'⟩
  · rintro d hd _ ⟨y, hy, rfl⟩
    refine compositePlace_valuation_lt_one R _ hk A (d • y - y) ?_
    rw [map_sub, hr d y (d • y) rfl]
    exact hd _ hy

theorem exists_surjective_trivial_place_complex : ∃ (Ω₀ : Type) (_ : Field Ω₀) (π : (⊤ : ValuationSubring ℂ) →+* Ω₀), Function.Surjective π :=
  haveI : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  have ⟨_, Ω₀, _, _, _, _, _, _, _, _, π, _, _, h, _⟩ := decompositionGroupResidueField_holds ℝ ℂ ⊤
  ⟨Ω₀, _, π, h⟩

end ProPGrothendieck.MarkedExtensions₂.M
