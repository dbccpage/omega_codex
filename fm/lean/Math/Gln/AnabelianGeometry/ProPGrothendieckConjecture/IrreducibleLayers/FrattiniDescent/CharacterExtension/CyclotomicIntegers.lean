import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.PowerSeriesRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.IntegerRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries MvPowerSeries.WithPiTopology IntermediateField
theorem t2_gcd {R K : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K] (J : Set K) {a u : K} (a1 : a ∈ J) (a0 : a ≠ 0) (u0 : u ≠ 0)
    (h : ∀ a ∈ J, u * a ∈ (algebraMap R K).range) : ∃ w : K, w ≠ 0 ∧ ∀ v, (∀ a ∈ J, v * a ∈ (algebraMap R K).range) ↔ v * w ∈ (algebraMap R K).range := by
  let := UniqueFactorizationMonoid.toGCDMonoid R
  have inj := IsFractionRing.injective R K
  let S := {γ : R | γ ≠ 0 ∧ ∀ v, (∀ a ∈ J, v * a ∈ (algebraMap R K).range) → v / u * algebraMap R K γ ∈ (algebraMap R K).range}
  have g : ∀ (v : K) (x y : R), v * algebraMap R K x ∈ (algebraMap R K).range → v * algebraMap R K y ∈ (algebraMap R K).range → v * algebraMap R K (gcd x y) ∈ (algebraMap R K).range := by
    intro v x y
    obtain ⟨n, m, m0, rfl⟩ := IsFractionRing.div_surjective R v
    have m1 := (map_ne_zero_iff _ inj).2 (nonZeroDivisors.ne_zero m0)
    have k : ∀ x, algebraMap R K n / algebraMap R K m * algebraMap R K x ∈ (algebraMap R K).range ↔ m ∣ n * x := fun x => exists_congr fun c => by
      rw [div_mul_eq_mul_div, eq_div_iff m1, ← map_mul, ← map_mul, inj.eq_iff, eq_comm, mul_comm c]
    simp only [k]
    exact fun s t => (dvd_gcd s t).trans (gcd_mul_left' n x y).dvd
  have m : ∀ a ∈ J, ∀ x, algebraMap R K x = u * a → ∀ v, (∀ a ∈ J, v * a ∈ (algebraMap R K).range) → v / u * algebraMap R K x ∈ (algebraMap R K).range := fun a o x e v k => by
    rw [e, ← mul_assoc, div_mul_cancel₀ _ u0]; exact k a o
  obtain ⟨x, e⟩ := h a a1
  obtain ⟨γ, ⟨g0, g1⟩, mn⟩ := wellFounded_dvdNotUnit.has_min S ⟨x, fun z => mul_ne_zero u0 a0 (by rw [← e, z, map_zero]), m a a1 x e⟩
  refine ⟨algebraMap R K γ / u, div_ne_zero ((map_ne_zero_iff _ inj).2 g0) u0, fun v => ⟨fun k => by convert g1 v k using 1; ring, fun k b o => ?_⟩⟩
  obtain ⟨y, e⟩ := h b o
  obtain ⟨z, rfl⟩ : γ ∣ y := (by_contra fun n => mn (gcd γ y) ⟨gcd_ne_zero_of_left g0, fun v k => g _ _ _ (g1 v k) (m b o y e v k)⟩ (dvdNotUnit_of_dvd_of_not_dvd (gcd_dvd_left _ _) n)).trans (gcd_dvd_right _ _)
  convert mul_mem k ⟨z, rfl⟩ using 1
  rw [mul_assoc, div_mul_eq_mul_div, ← map_mul, e, mul_div_cancel_left₀ _ u0]
variable {p : ℕ} [Fact p.Prime] {I : Type}
theorem t2_fix {Q H : Type} [Group Q] [Group H] [Finite H] [Nontrivial H] [MulAction Q H] (h : IsPGroup p H) (o : ∀ q : Q, q • (1 : H) = 1) (k : ∀ q : Q, ∃ n, ∀ z : H, q ^ p ^ n • z = z) :
    ∃ z : H, z ≠ 1 ∧ ∀ q : Q, q • z = z := by
  have : IsPGroup p (MulAction.toPermHom Q H).range := by
    rintro ⟨_, q, rfl⟩
    exact (k q).imp fun n e => Subtype.ext ((map_pow _ q _).symm.trans (Equiv.ext e))
  obtain ⟨z, a, b⟩ := this.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := H) (h.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne') (a := 1) (by rintro ⟨_, q, rfl⟩; exact o q)
  exact ⟨z, b.symm, fun q => a ⟨_, q, rfl⟩⟩
theorem t2_dec {μ : Type} [CommGroup μ] [Fintype μ] (z : I → μ) (t : MvPowerSeries I ℤ_[p]) : ∃ f : μ → MvPowerSeries I ℤ_[p], ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (e e' : MvPowerSeries I ℤ_[p] →+* R) (j : μ →* R), Continuous e → Continuous e' → (∀ i, e' (1 + X i) = j (z i) * e (1 + X i)) → e' t = ∑ ω, j ω * e (f ω) := by
  classical
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := Pi.compactSpace
  induction t using tt_ind with
  | c =>
    convert isClosedMap_fst_of_compactSpace {x : _ × (μ → MvPowerSeries I ℤ_[p]) | ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
      (e e' : MvPowerSeries I ℤ_[p] →+* R) (j : μ →* R), Continuous e → Continuous e' → (∀ i, e' (1 + X i) = j (z i) * e (1 + X i)) → e' x.1 = ∑ ω, j ω * e (x.2 ω)} ?_ using 1
    · exact Set.ext fun t => ⟨fun ⟨f, h⟩ => ⟨(t, f), h, rfl⟩, fun ⟨x, h, e⟩ => ⟨x.2, e ▸ h⟩⟩
    simp only [Set.ofPred_forall]
    iterate 11 refine isClosed_iInter fun _ => ?_
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 a => exact ⟨Pi.single 1 (C a), fun R _ _ _ _ e e' j c c' _ => by
      simpa [Pi.single_apply, apply_ite e] using congrFun (PadicInt.denseRange_intCast.equalizer (c'.comp continuous_C) (c.comp continuous_C) (funext fun n => by simp)) a⟩
  | h1 s t a b =>
    obtain ⟨f, a⟩ := a
    obtain ⟨g, b⟩ := b
    exact ⟨f + g, fun R _ _ _ _ e e' j c c' h => by simp [a R e e' j c c' h, b R e e' j c c' h, mul_add, Finset.sum_add_distrib]⟩
  | h2 s i a =>
    obtain ⟨f, a⟩ := a
    refine ⟨fun ω => f ((z i)⁻¹ * ω) * (1 + X i) - f ω, fun R _ _ _ _ e e' j c c' h => ?_⟩
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp (Equiv.mulLeft (z i)), show s * X i = s * (1 + X i) - s by ring, map_sub, map_mul, h, a R e e' j c c' h, Finset.sum_mul]
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul]
    exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ => by ring)
theorem mvPowerSeries_continuous_ringHom_ext₂ {A R : Type} [CommRing A] [TopologicalSpace A] [CommRing R] [TopologicalSpace R] [T2Space R] {e e' : MvPowerSeries I A →+* R} (c : Continuous e) (c' : Continuous e')
    (a : ∀ r, e (C r) = e' (C r)) (h : ∀ i, e (X i) = e' (X i)) : e = e' :=
  have b : e.comp MvPolynomial.coeToMvPowerSeries.ringHom = e'.comp MvPolynomial.coeToMvPowerSeries.ringHom := MvPolynomial.ringHom_ext (fun r => by simpa using a r) fun i => by simpa using h i
  DFunLike.coe_injective (denseRange_toMvPowerSeries.equalizer c c' (funext (DFunLike.congr_fun b)))
theorem t2_ev [Finite I] {A B : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormedCommRing B] (n : ∀ x : A, ‖x‖ ≤ 1) (i : B →+* A) (c : Continuous i) (a : I → MvPowerSeries I A)
    (ha : ∀ k, ‖constantCoeff (a k)‖ < 1) : ∃ ev : MvPowerSeries I B →+* MvPowerSeries I A, Continuous ev ∧ (∀ r, ev (C r) = C (i r)) ∧ ∀ k, ev (X k) = a k := by
  have := isLinearTopology_of_norm_le_one n
  have he : HasEval a := ⟨fun k => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ha k)), by simp [Filter.cofinite_eq_bot]⟩
  have c' : Continuous ((C : A →+* MvPowerSeries I A).comp i) := continuous_C.comp c
  exact ⟨eval₂Hom c' he, coe_eval₂Hom c' he ▸ continuous_eval₂ c' he, fun r => by rw [coe_eval₂Hom, eval₂_C]; rfl, fun k => by rw [coe_eval₂Hom, eval₂_X]⟩
variable (p) in
theorem t2_ring : ∃ (A : Type) (_ : NormedCommRing A) (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A) (_ : IsAdicComplete (IsLocalRing.maximalIdeal A) A)
    (i : ℤ_[p] →+* A) (e : A →+* ℂ_[p]) (j : rootsOfUnity p ℂ_[p] →* A), (∀ x, ‖e x‖ = ‖x‖ ∧ ‖x‖ ≤ 1) ∧ (∀ x, e (i x) = zC p x) ∧ (∀ ω, e (j ω) = ω.1.1) ∧ ∀ (a : A) n, a ^ p ^ n = 1 → a ^ p = 1 := by
  have pp : p.Prime := Fact.out
  have : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have it : IsIntegral ℚ_[p] ζ := .of_pow pp.pos (hζ.pow_eq_one ▸ isIntegral_one)
  have := adjoin.finiteDimensional it
  let _ : NormedAlgebra ℚ_[p] ℚ_[p]⟮ζ⟯ := ⟨fun r x => norm_smul_le r x.1⟩
  obtain ⟨-, ⟨O, hO⟩, k⟩ := MarkedLine.powerDivisibleElementsFinite_holds p ℚ_[p]⟮ζ⟯
  have : CompleteSpace ℚ_[p]⟮ζ⟯ := FiniteDimensional.complete ℚ_[p] _
  have m : ∀ ω : rootsOfUnity p ℂ_[p], ω.1.1 ∈ ℚ_[p]⟮ζ⟯ := fun ω => let ⟨n, _, e⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).1 ω.2); e ▸ pow_mem (mem_adjoin_simple_self _ _) n
  have cl : IsClosed (O : Set ℚ_[p]⟮ζ⟯) := by rw [show (O : Set ℚ_[p]⟮ζ⟯) = {c | ‖c‖ ≤ 1} from Set.ext hO]; exact isClosed_le continuous_norm continuous_const
  refine ⟨O.toSubring, inferInstance, inferInstance, cl.isComplete.completeSpace_coe, inferInstance, (k O hO).1, (k O hO).2.1,
    ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom).codRestrict _ fun x => (hO _).2 ((norm_algebraMap' _ x.1).trans_le x.2), (algebraMap _ ℂ_[p]).comp O.subtype,
    ⟨⟨fun ω => ⟨⟨_, m ω⟩, (hO _).2 ((pow_eq_one_iff_of_nonneg (norm_nonneg ω.1.1) pp.ne_zero).1 (by rw [← norm_pow, (mem_rootsOfUnity' _ _).1 ω.2, norm_one])).le⟩, rfl⟩, fun _ _ => rfl⟩,
    fun x => ⟨rfl, (hO _).1 x.2⟩, fun _ => rfl, fun _ => rfl, fun a n h => Subtype.ext ?_⟩
  obtain ⟨l, -, e⟩ := (Nat.dvd_prime_pow pp).1 (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h : a.1 ^ p ^ n = 1))
  refine orderOf_dvd_iff_pow_eq_one.1 (e ▸ ?_)
  obtain _ | _ | l := l
  · simp
  · simp
  have d := minpoly.natDegree_le (A := ℚ_[p]) a.1
  have h1 : IsPrimitiveRoot a.1 (p ^ (l + 1 + 1)) := e ▸ IsPrimitiveRoot.orderOf a.1
  have h2 : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
  rw [← h1.minpoly_eq_cyclotomic_of_irreducible (AbsoluteGenusZero.N.s1_irr p _), adjoin.finrank it, ← h2.minpoly_eq_cyclotomic_of_irreducible (AbsoluteGenusZero.N.s1_irr p 0),
    Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ pp, Nat.totient_prime_pow_succ pp] at d
  exact absurd (Nat.le_of_mul_le_mul_right d (Nat.sub_pos_of_lt pp.one_lt)) (Nat.pow_lt_pow_right pp.one_lt l.succ_pos).not_ge
end ProPGrothendieck.IR
