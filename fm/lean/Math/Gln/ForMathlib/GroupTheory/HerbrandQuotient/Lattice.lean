import Gln.ForMathlib.GroupTheory.HerbrandQuotient.Basic

noncomputable section
namespace HerbrandQuotient
open Filter Topology NumberField GroupIndex
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem pow_apply_mem_of_stable {L : Submodule ℤ V} {s : Module.End ℝ V} (h : ∀ x ∈ L, s x ∈ L) (i : ℕ) :
    ∀ x ∈ L, (s ^ i) x ∈ L :=
  fun x hx => (Module.End.pow_apply s i x).symm ▸ Set.MapsTo.iterate h i hx

theorem sum_pow_mul_mul_pow_comm {R : Type} [Ring R] {s T : R} {n : ℕ} (hs : s ^ n = 1) :
    (∑ i ∈ Finset.range n, s ^ i * T * s ^ (n - i)) * s
      = s * ∑ i ∈ Finset.range n, s ^ i * T * s ^ (n - i) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  let G : ℕ → R := fun i => s ^ i * T * s ^ (n + 1 - i)
  have l : ∀ i ∈ Finset.range n, s ^ i * T * s ^ (n - i) * s = G i := fun i hi => by
    rw [mul_assoc, ← pow_succ, ← Nat.sub_add_comm (Finset.mem_range.1 hi).le]
  have r : ∀ i ∈ Finset.range n, s * (s ^ i * T * s ^ (n - i)) = G (i + 1) := fun i _ => by
    simp only [G, Nat.add_sub_add_right]
    rw [pow_succ' s i]
    noncomm_ring
  rw [Finset.sum_congr rfl l, Finset.sum_congr rfl r]
  have e : G n = G 0 := by
    simp [G, hs, pow_succ]
  have := (Finset.sum_range_succ G n).symm.trans (Finset.sum_range_succ' G n)
  rw [e] at this
  exact add_right_cancel this

theorem exists_equivariant_injective_of_lattice (n : ℕ) (hn : 0 < n) (s : Module.End ℝ V) (hs : s ^ n = 1) (L1 L2 : Submodule ℤ V)
    [DiscreteTopology L1] [DiscreteTopology L2] [IsZLattice ℝ L1] [IsZLattice ℝ L2]
    (h1 : ∀ x ∈ L1, s x ∈ L1) (h2 : ∀ x ∈ L2, s x ∈ L2) :
    ∃ (U : Module.End ℝ V) (m : ℕ), m ≠ 0 ∧ Function.Injective U ∧ (∀ x, U (s x) = s (U x)) ∧
      (∀ x ∈ L1, U x ∈ L2) ∧ ∀ y ∈ L2, ∃ x ∈ L1, U x = m • y := by
  let β := Module.Free.chooseBasis ℤ L1
  let b := β.ofZLatticeBasis ℝ L1
  let e := (Module.Free.chooseBasis ℤ L2).ofZLatticeBasis ℝ L2
  let Ψ : Module.End ℝ V →ₗ[ℝ] Module.End ℝ V :=
    ∑ i ∈ Finset.range n, LinearMap.mulLeft ℝ (s ^ i) ∘ₗ LinearMap.mulRight ℝ (s ^ (n - i))
  have hΨ : ∀ T, Ψ T = ∑ i ∈ Finset.range n, s ^ i * T * s ^ (n - i) := fun T => by
    simp [Ψ, LinearMap.sum_apply, mul_assoc]
  let Φ : (Module.Free.ChooseBasisIndex ℤ L1 → V) →ₗ[ℝ] (V →L[ℝ] V) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Ψ ∘ₗ (b.constr ℝ).toLinearMap
  let w : ℕ → Module.Free.ChooseBasisIndex ℤ L1 → V := fun k i => (ZSpan.floor e ((k : ℝ) • b i) : V)
  have hw : ∀ k i, w k i ∈ L2 := fun k i => by
    exact (Module.Basis.ofZLatticeBasis_span ℝ L2 (Module.Free.chooseBasis ℤ L2)).le
      (ZSpan.floor e ((k : ℝ) • b i)).2
  have hlim : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • w k) atTop (𝓝 ⇑b) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero' (g := fun k : ℕ => (k : ℝ)⁻¹ * ∑ j, ‖e j‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · refine (eventually_ne_atTop 0).mono fun k hk => ?_
      have e1 : ((k : ℝ)⁻¹ • w k) i - b i = -((k : ℝ)⁻¹ • ZSpan.fract e ((k : ℝ) • b i)) := by
        simp [w, ZSpan.fract_apply, smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 hk : (k : ℝ) ≠ 0)]
      rw [e1, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (ZSpan.norm_fract_le e _) (by positivity)
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∑ j, ‖e j‖)
  have hb : (Φ ⇑b).det ≠ 0 := by
    have h1 : b.constr ℝ ⇑b = (1 : Module.End ℝ V) := b.ext fun i => by simp
    have h2 : Ψ 1 = (n : ℝ) • (1 : Module.End ℝ V) := by
      rw [hΨ, Finset.sum_congr rfl fun i hi => by
        rw [mul_one, ← pow_add, Nat.add_sub_cancel' (Finset.mem_range.1 hi).le, hs],
        Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    change LinearMap.det (Ψ (b.constr ℝ ⇑b)) ≠ 0
    rw [h1, h2, LinearMap.det_smul, map_one, mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')
  have hc : Continuous fun v => (Φ v).det :=
    ContinuousLinearMap.continuous_det.comp Φ.continuous_of_finiteDimensional
  obtain ⟨k, hk, hk0⟩ := (((hc.tendsto _).comp hlim).eventually_ne hb |>.and (eventually_ne_atTop 0)).exists
  let U : Module.End ℝ V := Ψ (b.constr ℝ (w k))
  have hU : LinearMap.det U ≠ 0 := by
    change LinearMap.det (Ψ (b.constr ℝ ((k : ℝ)⁻¹ • w k))) ≠ 0 at hk
    rw [map_smul, map_smul, LinearMap.det_smul] at hk
    exact right_ne_zero_of_mul hk
  have hinj : Function.Injective U := by
    rw [← LinearMap.ker_eq_bot]
    by_contra h
    exact hU (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
  have hT : ∀ x ∈ L1, b.constr ℝ (w k) x ∈ L2 := by
    intro x hx
    have : x ∈ Submodule.span ℤ (Set.range b) := by rw [Module.Basis.ofZLatticeBasis_span]; exact hx
    refine Submodule.span_le (p := L2.comap ((b.constr ℝ (w k)).restrictScalars ℤ)) |>.2 ?_ this
    rintro _ ⟨i, rfl⟩
    simpa using hw k i
  have hmem : ∀ x ∈ L1, U x ∈ L2 := fun x hx => by
    change Ψ (b.constr ℝ (w k)) x ∈ L2
    rw [hΨ, LinearMap.sum_apply]
    exact sum_mem fun i _ => pow_apply_mem_of_stable h2 _ _ (hT _ (pow_apply_mem_of_stable h1 _ _ hx))
  let N := L1.map (U.restrictScalars ℤ)
  have hle : N ≤ L2 := Submodule.map_le_iff_le_comap.2 hmem
  have hfin : Finite (L2 ⧸ N.comap L2.subtype) := by
    rw [Submodule.finiteQuotient_iff, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
      ← (Submodule.equivMapOfInjective (U.restrictScalars ℤ) hinj L1).finrank_eq,
      ZLattice.rank ℝ L1, ZLattice.rank ℝ L2]
  refine ⟨U, (N.comap L2.subtype).toAddSubgroup.index, ?_, hinj, fun x => ?_, hmem, fun y hy => ?_⟩
  · exact Nat.card_ne_zero.2 ⟨⟨Submodule.Quotient.mk 0⟩, hfin⟩
  · have := sum_pow_mul_mul_pow_comm (T := b.constr ℝ (w k)) hs
    rw [← hΨ] at this
    exact LinearMap.congr_fun this x
  · exact AddSubgroup.nsmul_index_mem (N.comap L2.subtype).toAddSubgroup ⟨y, hy⟩

theorem finite_ker_and_discrete_range {A V : Type} [CommGroup A] [NormedAddCommGroup V] (f : A →* Multiplicative V)
    (h : {x : A | ‖Multiplicative.toAdd (f x)‖ ≤ 1}.Finite) :
    Finite f.ker ∧ DiscreteTopology f.range := by
  refine ⟨?_, ?_⟩
  · refine Set.Finite.to_subtype (h.subset fun x hx => ?_)
    have hx' : f x = 1 := hx
    simp [hx']
  · refine discreteTopology_of_isOpen_singleton_one ?_
    refine isOpen_singleton_of_finite_mem_nhds 1
      (s := {y : f.range | ‖Multiplicative.toAdd (y : Multiplicative V)‖ ≤ 1}) ?_ ?_
    · have hc : Continuous fun y : f.range => ‖Multiplicative.toAdd (y : Multiplicative V)‖ :=
        continuous_norm.comp (continuous_toAdd.comp continuous_subtype_val)
      refine Filter.mem_of_superset ((isOpen_Iio.preimage hc).mem_nhds (?_ : ‖Multiplicative.toAdd ((1 : f.range) : Multiplicative V)‖ < 1)) ?_
      · simp
      · intro y hy
        exact le_of_lt (α := ℝ) (Set.mem_Iio.1 hy)
    · refine (h.image f.rangeRestrict).subset ?_
      rintro ⟨y, x, rfl⟩ hy
      exact ⟨x, hy, rfl⟩

def rangeSubmodule {A : Type} [CommGroup A] (f : A →* Multiplicative V) : Submodule ℤ V :=
  AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup' f.range)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem mem_rangeSubmodule {A : Type} [CommGroup A] {f : A →* Multiplicative V} {v : V} :
    v ∈ rangeSubmodule f ↔ ∃ x, Multiplicative.toAdd (f x) = v := Iff.rfl

theorem cardH_mul_of_lattice {A B : Type} [CommGroup A] [CommGroup B] [Group.FG B] (n : ℕ)
    (a : A →* A) (b : B →* B) (ha : HasPeriod a n) (hb : HasPeriod b n) (s : V →ₗ[ℝ] V) (hs : s ^ n = 1)
    (f : A →* Multiplicative V) (g : B →* Multiplicative V) (hfk : Finite f.ker) (hgk : Finite g.ker)
    (hf : ∀ x, Multiplicative.toAdd (f (a x)) = s (Multiplicative.toAdd (f x)))
    (hg : ∀ x, Multiplicative.toAdd (g (b x)) = s (Multiplicative.toAdd (g x)))
    (hfd : DiscreteTopology f.range) (hgd : DiscreteTopology g.range)
    (hfs : Submodule.span ℝ (Set.range fun x => Multiplicative.toAdd (f x)) = ⊤)
    (hgs : Submodule.span ℝ (Set.range fun x => Multiplicative.toAdd (g x)) = ⊤) :
    cardH0 a n * cardH1 b n = cardH1 a n * cardH0 b n := by
  have : DiscreteTopology (rangeSubmodule f) := hfd
  have : DiscreteTopology (rangeSubmodule g) := hgd
  have : IsZLattice ℝ (rangeSubmodule f) := ⟨hfs⟩
  have : IsZLattice ℝ (rangeSubmodule g) := ⟨hgs⟩
  obtain ⟨U, m, hm, hinj, hcomm, hmem, norms_le_uniformBound⟩ := exists_equivariant_injective_of_lattice n ha.1 s hs (rangeSubmodule f) (rangeSubmodule g)
    (by rintro _ ⟨x, rfl⟩; exact ⟨a x, hf x⟩) (by rintro _ ⟨x, rfl⟩; exact ⟨b x, hg x⟩)
  let sM : Multiplicative V →* Multiplicative V := s.toAddMonoidHom.toMultiplicative
  have hgc : ∀ x, g (b x) = sM (g x) := fun x => Multiplicative.toAdd.injective (hg x)
  have hR : ∀ x ∈ g.range, sM x ∈ g.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨b x, hgc x⟩
  let r := restrictStable sM g.range hR
  have hgr : ∀ x, g.rangeRestrict (b x) = r (g.rangeRestrict x) := fun x => Subtype.ext (hgc x)
  have hrp : HasPeriod r n := hb.of_surjective g.rangeRestrict_surjective hgr
  have : Group.FG g.range := Group.fg_of_surjective g.rangeRestrict_surjective
  let ψ : A →* g.range := MonoidHom.codRestrict (U.toAddMonoidHom.toMultiplicative.comp f) g.range
    fun x => hmem _ ⟨x, rfl⟩
  have e1 := cardH_mul_of_finite_ker_of_index_ne_zero n a r ha hrp ψ ?_ ?_ (fun x => Subtype.ext (Multiplicative.toAdd.injective
    ((congrArg U (hf x)).trans (hcomm _))))
  · have e2 := cardH_mul_of_finite_ker_of_index_ne_zero n b r hb hrp g.rangeRestrict (by rwa [MonoidHom.ker_rangeRestrict])
      (by rw [MonoidHom.range_eq_top.2 g.rangeRestrict_surjective, Subgroup.index_top]; exact one_ne_zero) hgr
    obtain ⟨nr0, nr1⟩ := cardH0_ne_zero_and_cardH1_ne_zero r n hrp
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero nr0 nr1)) ?_
    linear_combination (cardH0 r n * cardH1 b n) * e1 - (cardH0 r n * cardH1 a n) * e2
  · have : ψ.ker = f.ker := by
      ext x
      simp only [ψ, MonoidHom.mem_ker, Subtype.ext_iff]
      exact ⟨fun h => Multiplicative.toAdd.injective (hinj (h.trans U.map_zero.symm)),
        fun h => (congrArg (fun z => Multiplicative.ofAdd (U (Multiplicative.toAdd z))) h).trans (congrArg _ U.map_zero)⟩
    rwa [this]
  · rw [← Subgroup.relIndex_top_right]
    refine relIndex_ne_zero_of_pow_mem hm fun y _ => ?_
    obtain ⟨x, ⟨x', hx'⟩, hx⟩ := norms_le_uniformBound (Multiplicative.toAdd (y : Multiplicative V)) y.2
    exact ⟨x', Subtype.ext (Multiplicative.toAdd.injective ((congrArg U (congrArg Multiplicative.toAdd hx')).trans hx))⟩

end HerbrandQuotient
