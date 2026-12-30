import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.CoverExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueHomomorphism

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open scoped Pointwise
theorem valuation_sub_lt_one_of_mem_adjoin {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] {O : ValuationSubring K} {R : ValuationSubring L} {x : L} (G : LiesOverGaussPoint O x R) (τ : RingAut L) (σ : K → K)
    (hτ : ∀ a, τ (algebraMap K L a) = algebraMap K L (σ a)) (hσ : ∀ a ∈ O, O.valuation (σ a - a) < 1) (tx : τ x = x) : ∀ z ∈ K⟮x⟯, z ∈ R → R.valuation (τ z - z) < 1 := by
  have cT : ∀ a ∈ O, algebraMap K L a ∈ residueFixedSubring R τ := fun a ha =>
    ⟨(R.valuation_le_one_iff _).2 ((G.1 a).2 ha), by rw [hτ, ← map_sub]; exact (gaussPoint_valuation_algebraMap_lt_one_iff₂ G _).2 (hσ a ha)⟩
  have xT : x ∈ residueFixedSubring R τ := ⟨(gauss_valuation_gen_eq_one G).le, by simp [tx]⟩
  have nf : ∀ f : K[X], ∃ c, ∃ w ∈ residueFixedSubring R τ, R.valuation w = 1 ∧ aeval x f = algebraMap K L c * w := fun f => by
    have hf : f.Splits := IsAlgClosed.splits _
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨a, 1, one_mem _, map_one _, by simp⟩
      · by_cases ha : a ∈ O
        · exact ⟨1, x + algebraMap K L a, add_mem xT (cT a ha), by simpa using G.2 _ (O.neg_mem _ ha), by simp⟩
        · have a0 : algebraMap K L a ≠ 0 := fun e => ha (by rw [(map_eq_zero _).1 e]; exact O.zero_mem)
          refine ⟨a, 1 + algebraMap K L a⁻¹ * x, add_mem (one_mem _) (mul_mem (cT _ ((O.mem_or_inv_mem a).resolve_left ha)) xT), R.valuation.map_one_add_of_lt ?_, by simp [mul_add, a0, add_comm]⟩
          rw [map_mul, gauss_valuation_gen_eq_one G, mul_one, gaussPoint_valuation_algebraMap_lt_one_iff₂ G, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, inv_inv]
          exact .inr ha
    | one => exact ⟨1, 1, one_mem _, map_one _, by simp⟩
    | mul f g _ _ a b =>
      obtain ⟨c, v, a1, a2, a3⟩ := a
      obtain ⟨d, w, b1, b2, b3⟩ := b
      exact ⟨c * d, v * w, mul_mem a1 b1, by rw [map_mul, a2, b2, one_mul], by rw [map_mul, map_mul, a3, b3]; ring⟩
  intro z hz zR
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K z).1 hz
  obtain ⟨c, v, u1, u2, u3⟩ := nf r
  obtain ⟨d, w, w1, w2, w3⟩ := nf s
  rw [u3, w3, mul_div_mul_comm, ← map_div₀, div_eq_mul_inv v] at zR ⊢
  have : c / d ∈ O := by
    rw [← G.1, ← R.valuation_le_one_iff]
    simpa only [map_mul, map_inv₀, u2, w2, inv_one, mul_one] using (R.valuation_le_one_iff _).2 zR
  exact (mul_mem (cT _ this) (mul_mem u1 (inv_mem_residueFixedSubring w1 w2))).2
theorem apply_mem_valuationSubring_iff_of_sub_lt_one {L : Type} [Field L] {R : ValuationSubring L} (τ : RingAut L) {z : L} (h : z ∈ R → R.valuation (τ z - z) < 1) (h' : z⁻¹ ∈ R → R.valuation (τ z⁻¹ - z⁻¹) < 1) : τ z ∈ R ↔ z ∈ R := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => by simpa using add_mem ((R.valuation_le_one_iff _).1 (h m).le) m⟩
  have a : R.valuation z⁻¹ < 1 := valuation_lt_one_iff_eq_zero_or_inv_notMem₂.2 (.inr (by rwa [inv_inv]))
  have b := R.valuation.map_add_lt (h' ((R.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at b
  exact b.elim (fun c => n (c ▸ zero_mem _)) fun c => c m
theorem exists_galois_valuation_sub_lt_one {M L : Type} [Field M] [Field L] [Algebra M L] [IsGalois M L] (R : ValuationSubring L) (st : ∀ g : L ≃ₐ[M] L, PreservesValuationSubring₃ g R) (τ : RingAut L)
    (hi : ∀ a : M, algebraMap M L a ∈ R → R.valuation (τ (algebraMap M L a) - algebraMap M L a) < 1) : ∃ g : L ≃ₐ[M] L, ∀ z ∈ R, R.valuation (τ (g z) - z) < 1 := by
  obtain ⟨t, ht⟩ := SenTheoryCharts.exists_smul_valuationSubring_eq (M := M) R (R.comap τ.toRingHom) fun a => (apply_mem_valuationSubring_iff_of_sub_lt_one τ (hi a) (by rw [← map_inv₀]; exact hi _)).symm
  have kp : PreservesValuationSubring₃ τ R := fun z => by
    change z ∈ R.comap τ.toRingHom ↔ _
    rw [← ht, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact st t⁻¹ z
  have : IsInvariantSubring (L ≃ₐ[M] L) R.toSubring := ⟨fun g _ hx => (st g _).2 hx⟩
  let _ : TopologicalSpace R.toSubring := ⊥
  have : DiscreteTopology R.toSubring := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[M] L) R.toSubring := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := M) (x : L)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  have : Algebra.IsInvariant (FixedPoints.subring R.toSubring (L ≃ₐ[M] L)) R.toSubring (L ≃ₐ[M] L) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  let P : Ideal R.toSubring := IsLocalRing.maximalIdeal R
  have : P.IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  let r : R.toSubring ≃+* R.toSubring := ⟨τ.toEquiv.subtypeEquiv fun z => (kp z).symm, fun a b => Subtype.ext (map_mul τ a.1 b.1), fun a b => Subtype.ext (map_add τ a.1 b.1)⟩
  obtain ⟨g, hg⟩ := SenTheoryCharts.exists_smul_sub_mem_prime_of_ringEquiv (A := FixedPoints.subring R.toSubring (L ≃ₐ[M] L)) (G := L ≃ₐ[M] L) P r (by
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (b : L)).2 fun g => congrArg Subtype.val (hb g)
    refine (R.valuation_lt_one_iff _).2 ?_
    have := hi a (ha ▸ b.2)
    rw [ha] at this
    exact this)
  exact ⟨g, fun z m => (R.valuation_lt_one_iff _).1 (hg ⟨z, m⟩)⟩
theorem inertiaLiftsToCentraliser_of (g0 : G0) (lf : LF) : InertiaLiftsToCentraliser := by
  intro p _ k Q _ _ _ _ _ _ S T x u P hp hk ln O s un sx _ hi
  obtain ⟨⟨R, gs⟩, hc⟩ := g0 p k Q S T x u P hp hk ln O un
  obtain ⟨τ, κ, ov, -⟩ := ((lf p k Q S T x u P hp hk ln).1 s sx).1
  have := tower_isGalois_fixedField_top T
  have on (g : T.KK ≃ₐ[fx k T.af ⊤] T.KK) : ∃ q, ∀ z, T.af q z = g z := by
    obtain ⟨q, -, hq⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (g : RingAut T.KK) fun z h => g.commutes ⟨z, (tower_mem_fixedField_iff T _ z).2 h⟩
    exact ⟨q, fun z => by rw [hq]; rfl⟩
  have tu := ov.2.2 u (by simp)
  obtain ⟨g, t1⟩ := exists_galois_valuation_sub_lt_one (M := fx k T.af ⊤) R (fun g z => by obtain ⟨q, e⟩ := on g; rw [← e]; exact (hc R q gs).1 z) τ
    fun a => valuation_sub_lt_one_of_mem_adjoin gs τ s ov.1 hi tu a.1 (ln.2.2.2.1.ge a.2)
  obtain ⟨q, hq⟩ := on g
  simp only [← hq] at t1
  obtain ⟨t, e⟩ : ∃ t : RingAut T.KK, ∀ z, t z = τ (T.af q z) := ⟨τ * T.af q, fun _ => rfl⟩
  simp only [← e] at t1
  refine ⟨t, fun a => by rw [e, T.lin.1, ov.1], fun d z => ?_, fun z h => ?_⟩
  · have c : ∀ z, T.af (κ (q * d * q⁻¹)) (t z) = t (T.af d z) := fun z => by
      rw [e, e, ← ov.2.1, ← RingAut.mul_apply (T.af (q * d * q⁻¹)), ← map_mul, ← RingAut.mul_apply (T.af q), ← map_mul, inv_mul_cancel_right]
    have hd := (hc R d gs).1
    refine (c z).symm.trans (congrArg (T.af · _) (inv_mul_eq_one.1 ((hc R _ gs).2 fun w n => ?_)).symm)
    obtain ⟨z, rfl⟩ := t.surjective w
    have zm := (apply_mem_valuationSubring_iff_of_sub_lt_one t (t1 z) (t1 _)).1 n
    rw [← valuation_map_lt_one_iff_of_kp hd, map_sub, ← RingAut.mul_apply, ← map_mul, MulAut.one_apply, mul_inv_cancel_left, c, ← sub_sub_sub_cancel_right _ _ (T.af d z), ← map_sub]
    exact R.valuation.map_sub_lt (t1 _ ((hd z).2 zm)) ((valuation_map_lt_one_iff_of_kp hd).2 (t1 z zm))
  · rw [Finset.mem_singleton.1 h, e, (tower_mem_fixedField_top_iff T u).1 (ln.2.2.2.1.le (mem_adjoin_simple_self k u)), tu]
end ProPGrothendieck.FourPuncturedLine.G
