import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.AdditiveCharacters
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.PureTraceBound
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution PeriodicOrbitPlancherel PureTraceBound Function Finset
theorem artinSchreierTwist_three_of_points : Pts → F3 := by
  intro hP ka kb _ _ _ l _ A _ _ _ R f ψ io hB h hf hR hψ
  obtain ⟨-, p2, p3⟩ := hP ka kb l A hB h.2.1
  obtain ⟨_, _, -⟩ := hB
  have := IsAlgClosure.isAlgClosed ka (K := kb)
  have td : Algebra.trdeg ka A = (1 : ℕ) := by
    have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
    have h1 := trdeg_add_eq ka A (A := FractionRing A)
    rw [trdeg_eq_zero (A := FractionRing A), add_zero, DerivationTranscendenceDegreeOne.trdeg_one hf.1] at h1
    simpa using h1
  obtain ⟨c, hc⟩ := p2 1 td
  obtain ⟨M, hM⟩ := fib (kb := kb) hf h.2.1
  let φ : (A →ₐ[ka] kb) → A →ₐ[ka] kb := fun z => (fr ka kb).comp z
  have pa : ∀ z x, φ z x = z x ^ Nat.card ka := fun z x => fr_ap _
  have iφ : Injective φ := fun z z' e => AlgHom.ext fun x => (fr ka kb).injective (DFunLike.congr_fun e x)
  have pq : ∀ n z, z ∈ RationalPointsOfBasicOpen ka kb (1 : A) n ↔ IsPeriodicPt φ n z := fun n z => by
    have : ∀ n x, φ^[n] z x = z x ^ Nat.card ka ^ n := fun n x => by
      induction n with
      | zero => simp
      | succ n ih => rw [iterate_succ_apply', pa, ih, ← pow_mul, pow_succ]
    exact ⟨fun a => AlgHom.ext fun x => (this n x).trans (a.2 x), fun a => ⟨by simp, fun x => (this n x).symm.trans (DFunLike.congr_fun a x)⟩⟩
  have pφ : ∀ n z, φ z ∈ RationalPointsOfBasicOpen ka kb (1 : A) n ↔ z ∈ RationalPointsOfBasicOpen ka kb (1 : A) n := fun n z => by
    rw [pq, pq]
    exact ⟨fun a => iφ ((iterate_succ_apply' φ n z).symm.trans a), IsPeriodicPt.apply⟩
  have tφ : ∀ n, ∀ z ∈ RationalPointsOfBasicOpen ka kb (1 : A) n, R.tr n (φ z) = R.tr n z := fun n z hz => by
    obtain ⟨⟨g, hg⟩, e⟩ := p3 1 n h z hz
    have : Frb (φ z) n g := by
      obtain ⟨ph, a, b⟩ := hg
      exact ⟨(fr ka kb).toRingHom.comp ph, fun x => congrArg (fr ka kb) (a x), fun x y e => (congrArg (fr ka kb) (b x y e)).trans (map_pow _ _ _)⟩
    rw [LadicGaloisSystem.tr, LadicGaloisSystem.tr, (e g R hg hR.2.2.1).2, ((p3 1 n h _ ((pφ n z).2 hz)).2 g R this hR.2.2.1).2]
  have ev : ∀ e, ∀ z ∈ RationalPointsOfBasicOpen ka kb (1 : A) e, ∀ m, 1 ≤ m → R.tr (e * m) z = psm (R.ev e z) m := fun e z hz m hm => by
    obtain ⟨⟨g, hg⟩, k⟩ := p3 1 e h z hz
    have hg' := frobenius_element_pow₂ hg m
    rw [LadicGaloisSystem.tr, psm, ((p3 1 _ h z ⟨hz.1, rational_point_of_frobenius hg'⟩).2 _ R hg' hR.2.2.1).2, (k g R hg hR.2.2.1).2, ← inv_pow, map_pow,
      Units.val_pow_eq_pow_val, CharpolyRootsOfBlocks.roots_pow _ m hm]
  have hZ : ∀ z ∈ (hM 0).1.toFinset, φ z ∈ (hM 0).1.toFinset := fun z hz => by
    rw [Set.Finite.mem_toFinset] at *
    exact (congrArg (fr ka kb) hz).trans (map_zero _)
  obtain ⟨T, t1, t2⟩ := orb (M := LadicAlgebraicClosure₂ l) iφ _ hZ
  have pe := fun z hz => per iφ hZ (t1 (x := z) hz)
  choose! X x1 x2 using fun z hz => exists_multiset_powerSum_scaled_roots io (Nat.card ka) (pe z hz) _ (bd (hR.2.2.2 io) (pe z hz) z).1
  refine ⟨c * (M * (R.d * R.d)), ∑ z ∈ T, X z, fun b hb => ?_, fun n hn => ?_⟩
  · obtain ⟨z, hz, hb⟩ := Multiset.mem_sum.1 hb
    exact x1 z hz b hb
  obtain ⟨fi, cd⟩ := hc n hn
  obtain ⟨k, _, χ, k1, k2, k3, k4⟩ := lev ψ hψ hn
  let y : (A →ₐ[ka] kb) → k := fun z => if h : z f ∈ k then ⟨_, h⟩ else 0
  have hy : ∀ z ∈ fi.toFinset, (y z : kb) = z f := fun z hz => by simp only [y, dif_pos ((k1 _).2 ((fi.mem_toFinset.1 hz).2 f))]
  have eF : ∀ t : k, TraceFourierTransform ka R f ψ n t = ∑ z ∈ fi.toFinset, R.tr n z * χ (t * y z) := fun t => by
    rw [TraceFourierTransform, finsum_mem_eq_finite_toFinset_sum _ fi]
    exact sum_congr rfl fun z hz => by rw [k4, ← hy z hz]; rfl
  have sm : ∀ {N : Type} [AddCommMonoid N] (g : kb → N), ∑ᶠ (t : kb) (_ : t ^ Nat.card ka ^ n = t), g t = ∑ t : k, g t := fun g => by
    simp only [← k1]
    rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · refine (finsum_mem_eq_of_bijOn φ ((fi.injOn_iff_bijOn_of_mapsTo fun z => (pφ n z).2).1 iφ.injOn) fun z hz => ?_).symm
    rw [tφ n z hz, pa, ← mul_pow, TraceDualBasis₂.shift (by rw [mul_pow, ht, hz.2])]
  · have := plancherel_addChar_sum_sq_le (io.toMonoidHom.compAddChar χ) (fun e => k3 (AddChar.ext _ _ fun t => io.injective (by simpa using DFunLike.congr_fun e t))) fi.toFinset
      (fun z => io (R.tr n z)) y R.d M (fun z _ => (bd (hR.2.2.2 io) hn z).2) fun z => (hM (y z)).2 _ fun w hw => by
        simp only [mem_filter] at hw; rw [hw.2, hy w hw.1]
    rw [sm]
    simp only [eF, map_sum, map_mul]
    refine this.trans ?_
    rw [← Set.ncard_eq_toFinset_card _ fi, k2]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cd) (by positivity)).trans_eq ?_
    push_cast; ring
  · have e : psm (∑ z ∈ T, X z) n = ∑ z ∈ T, psm (X z) n := map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ n))) X T
    have := t2 (fun z => if z ∈ RationalPointsOfBasicOpen ka kb (1 : A) n then R.tr n z else 0) fun z => by
      simp only [pφ]
      split_ifs with a
      exacts [tφ n z a, rfl]
    rw [sm, e, sum_congr rfl (g := fun z => (Nat.card ka : LadicAlgebraicClosure₂ l) ^ n * minimalPeriod φ z • if z ∈ RationalPointsOfBasicOpen ka kb (1 : A) n then R.tr n z else 0) fun z hz => ?_, ← mul_sum, ← this]
    · simp only [eF]
      rw [sum_comm, ← sum_filter, mul_sum]
      simp only [← mul_sum univ, AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one k3), k2, Nat.cast_ite, Nat.cast_zero, Nat.cast_pow, mul_ite, mul_zero]
      rw [← sum_filter]
      refine sum_congr (Finset.ext fun z => ?_) fun z _ => mul_comm _ _
      rw [mem_filter, mem_filter, ← fi.mem_toFinset, (hM 0).1.mem_toFinset, and_comm]
      refine and_congr_left fun hz => ?_
      rw [Set.mem_setOf_eq, ← hy z hz]; simp
    · rw [x2 z hz]
      simp only [pq, isPeriodicPt_iff_minimalPeriod_dvd]
      split_ifs with a
      · obtain ⟨m, rfl⟩ := a
        rw [ev _ z ((pq _ z).2 (isPeriodicPt_minimalPeriod φ z)) m (Nat.pos_of_mul_pos_left hn), Nat.mul_div_cancel_left _ (pe z hz)]
      · rfl
end PadicSections.G.PurityGeneralLinear
