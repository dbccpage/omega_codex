import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped Pointwise

theorem exists_compatible_primitiveRoots₂ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : ∃ ε : ℕ → k, (∀ m, m ≠ 0 → IsPrimitiveRoot (ε m) m) ∧ ∀ m n, m * n ≠ 0 → ε (m * n) ^ n = ε m := by
  let A := algebraicClosure ℚ ℂ
  have : Algebra.IsAlgebraic ℚ A := by
    convert algebraicClosure.isAlgebraic ℚ ℂ
  let φ : A →ₐ[ℚ] k := IsAlgClosed.lift
  have hm : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I / m) ∈ A := by
    intro m
    rcases eq_or_ne m 0 with rfl | h
    · simp
    · exact mem_algebraicClosure_iff'.2 (((Complex.isPrimitiveRoot_exp m h).isIntegral (Nat.pos_of_ne_zero h)).tower_top)
  refine ⟨fun m => φ ⟨_, hm m⟩, fun m h => ?_, fun m n h => ?_⟩
  · refine IsPrimitiveRoot.map_of_injective (f := φ) ?_ φ.toRingHom.injective
    exact IsPrimitiveRoot.of_map_of_injective (f := A.val) (Complex.isPrimitiveRoot_exp m h) A.val.toRingHom.injective
  · rw [← map_pow]
    congr 1
    apply Subtype.ext
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero_iff.1 h).2
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero_iff.1 h).1
    simp only [SubmonoidClass.mk_pow]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp

theorem exists_compatible_primitiveRoots_extending (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (p : ℕ) (hp : p.Prime) (ζ : ℕ → k) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) :
    ∃ ε : ℕ → k, (∀ m, m ≠ 0 → IsPrimitiveRoot (ε m) m) ∧ (∀ m n, m * n ≠ 0 → ε (m * n) ^ n = ε m) ∧ ∀ a, ε (p ^ a) = ζ a := by
  obtain ⟨η, h1, h2⟩ := exists_compatible_primitiveRoots₂ k
  have hz : ∀ b a, ζ (a + b) ^ p ^ b = ζ a := by
    intro b
    induction b with
    | zero => simp
    | succ b ih => intro a; rw [pow_succ', pow_mul, ← add_assoc, (hζ _).2, ih]
  have co : ∀ m, m ≠ 0 → (ordCompl[p] m).Coprime (p ^ m.factorization p) := fun m h => ((Nat.coprime_ordCompl hp h).symm).pow_right _
  have ne : ∀ m, m ≠ 0 → ordCompl[p] m ≠ 0 := fun m h => (Nat.ordCompl_pos p h).ne'
  have ex : ∀ m, ∃ z : k, m ≠ 0 → z ^ ordCompl[p] m = ζ (m.factorization p) ∧ z ^ p ^ m.factorization p = η (ordCompl[p] m) := by
    intro m
    rcases eq_or_ne m 0 with rfl | h
    · exact ⟨1, fun h => absurd rfl h⟩
    have := (pow_eq_pow_iff_of_coprime (a := ζ (m.factorization p)) (b := η (ordCompl[p] m)) (co m h).symm).1 (by rw [(hζ _).1.pow_eq_one, (h1 _ (ne m h)).pow_eq_one])
    obtain ⟨z, ha, hb⟩ := this
    exact ⟨z, fun _ => ⟨ha.symm, hb.symm⟩⟩
  choose ε hε using ex
  have pr : ∀ m, m ≠ 0 → IsPrimitiveRoot (ε m) m := by
    intro m h
    obtain ⟨ha, hb⟩ := hε m h
    refine ⟨?_, fun l hl => ?_⟩
    · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p, pow_mul, Nat.ordProj_mul_ordCompl_eq_self m p]
      rw [hb, (h1 _ (ne m h)).pow_eq_one]
    · rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
      refine (co m h).symm.mul_dvd_of_dvd_of_dvd ((hζ _).1.dvd_of_pow_eq_one _ ?_) ((h1 _ (ne m h)).dvd_of_pow_eq_one _ ?_)
      · rw [← ha, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
      · rw [← hb, ← pow_mul, mul_comm, pow_mul, hl, one_pow]
  refine ⟨ε, pr, fun m n h => ?_, fun a => ?_⟩
  · obtain ⟨hm, hn⟩ := mul_ne_zero_iff.1 h
    obtain ⟨ha, hb⟩ := hε _ h
    obtain ⟨hc, hd⟩ := hε _ hm
    rw [Nat.ordCompl_mul] at ha hb
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply] at ha hb
    have e0 : ε m ≠ 0 := (pr m hm).ne_zero hm
    have en : n = p ^ n.factorization p * ordCompl[p] n := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    have nn := mul_ne_zero (ne m hm) (ne n hn)
    have cm := co m hm
    generalize ordCompl[p] n = n' at *
    generalize ordCompl[p] m = m' at *
    generalize n.factorization p = b at *
    generalize m.factorization p = a at *
    generalize ε (m * n) = z at *
    have : z ^ n / ε m = 1 := by
      refine (pow_eq_one_iff_of_coprime cm).1 ⟨?_, ?_⟩
      · rw [div_pow, hc, ← hz b a, ← ha, en, div_eq_one_iff_eq (by rw [ha, hz, ← hc]; exact pow_ne_zero _ e0)]
        simp only [← pow_mul]; congr 1; ring
      · rw [div_pow, hd, ← h2 m' n' nn, ← hb, en, div_eq_one_iff_eq (by rw [hb, h2 _ _ nn, ← hd]; exact pow_ne_zero _ e0)]
        simp only [← pow_mul]; congr 1; ring
    exact (div_eq_one_iff_eq e0).1 this
  · have := (hε (p ^ a) (pow_ne_zero _ hp.ne_zero)).1
    simpa [hp.factorization_pow, Nat.div_self (pow_pos hp.pos a)] using this

theorem eq_one_of_pow_eq_one_of_valuation_sub_one_lt₄ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {n : ℕ} (hn : V.valuation (n : Ω) = 1) {x : Ω} (hx : x ^ n = 1) (h : V.valuation (x - 1) < 1) : x = 1 := by
  by_contra hne
  have h0 : ∑ i ∈ Finset.range n, x ^ i = 0 := by
    have := mul_geom_sum x n
    rw [hx, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have h1 : V.valuation x = 1 := by
    have := V.valuation.map_one_add_of_lt h
    simpa using this
  have h2 : ∀ i, V.valuation (x ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show x ^ (i + 1) - 1 = x * (x ^ i - 1) + (x - 1) by ring]
      exact V.valuation.map_add_lt (by rw [map_mul, h1, one_mul]; exact ih) h
  have h3 : V.valuation (∑ i ∈ Finset.range n, (x ^ i - 1)) < 1 := V.valuation.map_sum_lt one_ne_zero fun i _ => h2 i
  rw [Finset.sum_sub_distrib, h0] at h3
  simp [hn] at h3

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_inertia_generator₂ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (M : IntermediateField (Qb p) X.Ω) (t : X.Ω) (ht : Transcendental (Qb p) t) (hM : t ∈ M) (n : ℕ) (hg : IsFunctionFieldOfGenus (Qb p) M n) (P : X.ValuationRings) (hP : IsPlaceTrivialOnConstants ℚ_[p] P) :
    IsGalois M X.Ω ∧ ∃ ν : X.Ω ≃ₐ[M] X.Ω, (∀ σ : X.Ω ≃ₐ[M] X.Ω, σ ∈ closure (Subgroup.zpowers ν : Set (X.Ω ≃ₐ[M] X.Ω)) ↔ ∀ z, z ∈ P ↔ σ z ∈ P) ∧
      ∀ u m r, IsUniformiserIn X M P u → r ^ p ^ m = u → ν r = X.c (X.ζ m) * r := by
  obtain ⟨i1, i2, i3, -⟩ := hg
  have hp : p.Prime := Fact.out
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) X.Ω).injective
  have alg : Algebra.IsAlgebraic M X.Ω := by
    have h1 := trdeg_add_eq (Qb p) M (A := X.Ω)
    rw [X.dim] at h1
    have : Algebra.Transcendental (Qb p) M := ⟨⟨⟨t, hM⟩, fun h => ht (h.algHom M.val)⟩⟩
    have h2 : 0 < Algebra.trdeg (Qb p) M := trdeg_pos _ _
    rw [← trdeg_eq_zero_iff]
    by_contra h3
    have h4 := add_le_add (Cardinal.one_le_iff_ne_zero.2 h2.ne') (Cardinal.one_le_iff_ne_zero.2 h3)
    rw [h1] at h4
    norm_num at h4
  have : IsAlgClosure M X.Ω := ⟨inferInstance, alg⟩
  have cP : ∀ c : Qb p, algebraMap _ X.Ω c ∈ P := fun c => hP.2 _ ((Algebra.IsAlgebraic.isAlgebraic c).algHom (IsScalarTower.toAlgHom ℚ_[p] (Qb p) X.Ω))
  have c1 : ∀ c : Qb p, c ≠ 0 → P.valuation (algebraMap _ X.Ω c) = 1 := fun c hc => by
    have a1 := (P.valuation_le_one_iff _).2 (cP c)
    have a2 := (P.valuation_le_one_iff _).2 (cP c⁻¹)
    rw [map_inv₀, map_inv₀] at a2
    have a0 : P.valuation (algebraMap _ X.Ω c) ≠ 0 := by simpa using hc
    exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 a0)).1 a2)
  let V : Place (Qb p) M := ⟨P.comap (algebraMap M X.Ω), fun c => cP c, fun h => hP.1 (by
    have hm : ∀ a : M, algebraMap M X.Ω a ∈ P := fun a => by
      have : a ∈ P.comap (algebraMap M X.Ω) := by rw [h]; trivial
      exact this
    refine eq_top_iff.2 fun z _ => ?_
    let : Algebra M P := ((algebraMap M X.Ω).codRestrict P hm).toAlgebra
    have : IsScalarTower M P X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := M) z).tower_top (A := P))
    exact y.2)⟩
  obtain ⟨w, hw⟩ := exists_isUnif_thm V
  obtain ⟨ε, e1, e2, e3⟩ := exists_compatible_primitiveRoots_extending (Qb p) p hp X.ζ X.ep
  have gal : IsGalois M X.Ω := inferInstance
  obtain ⟨ν, n1, n2⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.stab (k := Qb p) (F := M) X.Ω {m | m ≠ 0} ε P V w (fun E _ _ d hd => ne_zero_of_dvd_ne_zero Module.finrank_pos.ne' hd) e1 (fun m n _ h => e2 m n h) rfl hw
  refine ⟨gal, ν, n1, fun u m r hu hr => ?_⟩
  have eqv : (V.1.valuation).IsEquiv (P.valuation.comap (algebraMap M X.Ω)) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    rfl
  have w1 : P.valuation (algebraMap M X.Ω w) < 1 := eqv.lt_one_iff_lt_one.1 hw.2.1
  have hv : P.valuation u = P.valuation (algebraMap M X.Ω w) :=
    le_antisymm ((eqv ⟨u, hu.1⟩ w).1 (hw.2.2 _ (eqv.lt_one_iff_lt_one.2 hu.2.1))) (hu.2.2 _ w.2 w1)
  have u0 : u ≠ 0 := by
    rintro rfl
    exact hw.1 (by simpa using hv.symm)
  have r0 : r ≠ 0 := by
    rintro rfl
    exact u0 (by rw [← hr, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have z0 : X.ζ m ≠ 0 := (X.ep m).1.ne_zero (pow_ne_zero _ hp.ne_zero)
  have z1 : algebraMap _ X.Ω (X.ζ m) ≠ 0 := by simpa using z0
  have h5 := n2 r (p ^ m) (by rw [← map_pow, hr, hv])
  rw [e3] at h5
  have h6 : ν r / r / algebraMap _ X.Ω (X.ζ m) = 1 := by
    refine eq_one_of_pow_eq_one_of_valuation_sub_one_lt₄ P (n := p ^ m) ?_ ?_ ?_
    · rw [← map_natCast (algebraMap (Qb p) X.Ω)]
      exact c1 _ (by exact_mod_cast pow_ne_zero _ hp.ne_zero)
    · rw [div_pow, div_pow, ← map_pow, ← map_pow, hr, (X.ep m).1.pow_eq_one, map_one, div_one, show ν u = u from ν.commutes ⟨u, hu.1⟩, div_self u0]
    · rw [← div_self z1, ← sub_div, map_div₀, c1 _ z0, div_one]
      exact h5
  rw [div_eq_one_iff_eq z1, div_eq_iff r0] at h6
  exact h6

theorem ine : InertiaAtMarkedPoint := by
  intro p _ Q _ _ _ _ _ g S b _
  obtain ⟨hP, yc, -, -, hy⟩ := S.marking₂ b
  obtain ⟨gal, ν, n1, n2⟩ := exists_inertia_generator₂ p S.X (S.M (S.vx b)) S.t S.tr (S.curveCondition _).1 _ (S.curveCondition _).2 (S.P b) hP.1
  have : IsScalarTower ℚ_[p] (S.M (S.vx b)) S.X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have fx : ∀ σ : S.X.Ω ≃ₐ[S.M (S.vx b)] S.X.Ω, σ.restrictScalars ℚ_[p] ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)) := fun σ =>
    (mem_fixingSubgroup_iff _).2 fun z hz => σ.commutes ⟨z, hz⟩
  have st : ∀ s : S.X.Au, s • S.P b = S.P b ↔ ∀ z, z ∈ S.P b ↔ s z ∈ S.P b := by
    intro s
    constructor
    · intro h z
      conv_rhs => rw [← h]
      exact (ValuationSubring.smul_mem_pointwise_smul_iff (g := s)).symm
    · intro h
      ext z
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, h]
      exact iff_of_eq (congrArg (· ∈ S.P b) (s.apply_symm_apply z))
  let R : (S.X.Ω ≃ₐ[S.M (S.vx b)] S.X.Ω) →* Q := MonoidHom.mk' (fun σ => S.π (S.vx b) (σ.restrictScalars ℚ_[p])) fun σ τ => S.mul _ _ (fx σ) _ (fx τ)
  have Rc : Continuous R := by
    refine continuous_of_continuousAt_one R fun U hU => ?_
    rw [map_one] at hU
    obtain ⟨W, hW, oW, h1⟩ := mem_nhds_iff.1 hU
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oW h1
    obtain ⟨T, hT, hπ⟩ := S.con (S.vx b) N.toOpenSubgroup
    have : ∀ᶠ σ : S.X.Ω ≃ₐ[S.M (S.vx b)] S.X.Ω in nhds 1, ∀ z ∈ T, σ z = z :=
      (Filter.eventually_all_finite hT).2 fun z _ => (stabilizer_isOpen_of_isIntegral (K := S.M (S.vx b)) z).mem_nhds (Subgroup.one_mem _)
    refine this.mono fun σ h => hW (hN (hπ _ ((mem_fixingSubgroup_iff _).2 ?_)))
    rintro z (hz | hz)
    · exact h z hz
    · exact σ.commutes ⟨z, hz⟩
  have cg : IsCanonicalInertiaGenerator S.X (S.M (S.vx b)) (S.P b) (ν.restrictScalars ℚ_[p]) := ⟨fx ν, (st _).2 ((n1 ν).1 (subset_closure (Subgroup.mem_zpowers ν))), n2⟩
  refine ⟨⟨_, cg⟩, fun q => ?_⟩
  have e1 : R '' closure (Subgroup.zpowers ν : Set _) = closure (Subgroup.zpowers (R ν) : Set Q) := by
    rw [← Rc.isClosedMap.closure_image_eq_of_continuous Rc, ← Subgroup.coe_map, MonoidHom.map_zpowers]
  have dn : closure (Subgroup.zpowers (Multiplicative.ofAdd (S.u (S.vx b) : ℤ_[p])) : Set (Multiplicative ℤ_[p])) = Set.univ := by
    have hs : Function.Surjective fun a : ℤ_[p] => Multiplicative.ofAdd (a * S.u (S.vx b)) := fun a => ⟨a.toAdd * ((S.u (S.vx b))⁻¹ : ℤ_[p]ˣ), by simp⟩
    have := hs.denseRange.comp PadicInt.denseRange_intCast (continuous_ofAdd.comp (continuous_id.mul continuous_const))
    refine (this.mono ?_).closure_eq
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp [← ofAdd_zsmul]⟩
  have e2 : Set.range (S.y b) = closure (Subgroup.zpowers (R ν) : Set Q) := by
    rw [← Set.image_univ, ← dn, ← yc.isClosedMap.closure_image_eq_of_continuous yc, ← Subgroup.coe_map, MonoidHom.map_zpowers, ← hy _ cg]
    rfl
  change _ ↔ q ∈ Set.range (S.y b)
  rw [e2, ← e1]
  constructor
  · rintro ⟨s, hs, h, rfl⟩
    exact ⟨AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun z => (mem_fixingSubgroup_iff _).1 hs z z.2, (n1 _).2 ((st s).1 h), rfl⟩
  · rintro ⟨σ, h, rfl⟩
    exact ⟨_, fx σ, (st _).2 ((n1 σ).1 h), rfl⟩
end ProPGrothendieck.NodalCurveReduction
