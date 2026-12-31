import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.PlacesAndPoints.Frobenius
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution FunctionFieldLanglands.SpecializationOpenStabilizer CentredValuation FrobeniusValuationCriterion
section
variable {ka kb A : Type} [Field ka] [Field kb] [Algebra ka kb] [CommRing A] [IsDomain A] [Algebra ka A] {z : A →ₐ[ka] kb} {n : ℕ} {g : FractionFieldGaloisGroup A}
theorem rational_point_of_frobenius (h : Frb z n g) : LocalSystemEquidistribution.Rat n z := fun x => by
  obtain ⟨ph, h1, h2⟩ := h
  rw [← h1]; exact (h2 _ _ (galois_apply_algebraMap g x)).symm
theorem frobenius_element_pow₂ (h : Frb z n g) (m : ℕ) : Frb z (n * m) (g ^ m) := by
  obtain ⟨ph, h1, h2⟩ := h
  refine ⟨ph, h1, ?_⟩
  induction m with
  | zero => intro x y e; obtain rfl : x = y := Subtype.ext e; simp
  | succ m ih =>
    intro x y e
    rw [ih ((g.restrictScalars A).mapIntegralClosure x) y (by rw [← e, pow_succ]; rfl), h2 x _ rfl, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
end
theorem placesAndPoints_of_points : Pts → PadicSections.G.PurityGeneralLinear.PlacesAndPointsDictionary := by
  intro hP ka kb _ _ _ l _ A _ _ _ K _ _ _ _ _ a hB h hK
  obtain ⟨-, p2, p3⟩ := hP ka kb l A hB h.2.1
  obtain ⟨_, _, -⟩ := hB
  obtain ⟨E, i, hE, hi⟩ := grp K A
  obtain ⟨t, ht⟩ := tr A hK
  obtain ⟨V0, hV0⟩ := pole ht
  have bs := (FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.2.2.1
  obtain ⟨S, hS⟩ : ∃ S : Finset (P ka K), ∀ V, V ∉ S ↔ Gd a V.1 := ⟨(finite_places_not_centred_off_zero_locus hK h).toFinset, fun V => by rw [Set.Finite.mem_toFinset]; exact not_not⟩
  have nz : ∀ {V : P ka K} {z : A →ₐ[ka] kb}, V ∉ S → Rel z V.1 → z a ≠ 0 := fun v r n => ((r a).1 n).ne ((hS _).1 v).2
  have pt : ∀ V ∉ S, ∃ z : A →ₐ[ka] kb, Rel z V.1 := fun V v => Set.nonempty_of_ncard_ne_zero (s := {z | Rel z V.1}) (by
    rw [(cnt kb hK h V ((hS V).1 v)).1]; exact Nat.ne_of_gt (bs V).1)
  have : Nonempty (P ka K) := ⟨V0⟩
  choose! pl q1 q2 using fun z : A →ₐ[ka] kb => ex (z := z) hK h
  replace q1 := fun z hz => (hS _).2 (q1 z hz)
  refine ⟨S, i, ⟨V0, by_contra fun n => hV0 (((hS _).1 n).1 t)⟩, hS, ?_, fun R σ e => ?_⟩
  · obtain ⟨p, hp⟩ := CharP.exists ka
    obtain ⟨γ, hγ⟩ := FunctionFieldLFunctionRoots.exists_galois_frobenius_on_constSet p (CharP.char_is_prime ka p) ka K hK
    obtain ⟨g, rfl⟩ := i.surjective γ
    refine ⟨g, fun x hx => E.injective ?_⟩
    rw [← hi, pow_one, map_pow]
    exact hγ _ (per (IsIntegral.of_pow hx.orderOf_pos (by rw [← map_pow, pow_orderOf_eq_one, map_one]; exact isIntegral_one)))
  have un : R.Unr kb ka a ↔ ∀ V ∉ S, σ.Unr V := by
    refine ⟨fun u V v s hs γ hγ => ?_, fun u z hz g hg => ?_⟩
    · obtain ⟨g, rfl⟩ := i.surjective γ
      obtain ⟨z, r⟩ := pt V v
      rw [e]
      exact u z (nz v r) g ((frb hK h hE ((hS V).1 v) r (hi g) 0).2 ⟨s, hs, hγ.1, by simpa using hγ.2⟩)
    · obtain ⟨s, hs, a1, a2⟩ := (frb hK h hE ((hS _).1 (q1 z hz)) (q2 z hz) (hi g) 0).1 hg
      rw [← e]
      exact u _ (q1 z hz) s hs _ ⟨a1, by simpa using a2⟩
  refine ⟨un, fun C hC => ?_⟩
  have u := un.2 fun V v => (hC V v).1
  have rt := fun V v => (cnt kb hK h V ((hS V).1 v)).2
  have ev : ∀ V ∉ S, ∀ z : A →ₐ[ka] kb, Rel z V.1 → ∀ m, 1 ≤ m → R.ev (V.deg * m) z = (C V).map (· ^ m) := fun V v z r m hm => by
    obtain ⟨g, hg⟩ := (p3 a _ h z ⟨nz v r, (rt V v z r _).2 dvd_rfl⟩).1
    obtain ⟨s, hs, a1, a2⟩ := (frb hK h hE ((hS V).1 v) r (hi g) _).1 hg
    have hg' := frobenius_element_pow₂ hg m
    rw [((p3 a _ h z ⟨nz v r, rational_point_of_frobenius hg'⟩).2 _ R hg' u).2, ← (hC V v).2 s hs (i g) ⟨a1, fun y hy => ((congrArg (fun W : ValuationSubring K => Nat.card (IsLocalRing.ResidueField W)) hs).trans (bs V).2).symm ▸ a2 y hy⟩, ← inv_pow, map_pow,
      Units.val_pow_eq_pow_val, CharpolyRootsOfBlocks.roots_pow _ m hm, ← e, map_inv i]
  refine ⟨fun io => ⟨fun pu V v x hx => ?_, fun pu n hn z hz x hx => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨z, r⟩ := pt V v
    have := pu (V.deg * 1) (by simpa using (bs V).1) z (nz v r) x (by rw [ev V v z r 1 le_rfl]; simpa using hx)
    rw [zero_mul, Real.rpow_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · obtain ⟨g, hg⟩ : ∃ g, Frb z n g := by_contra fun c => by simp [LadicGaloisSystem.ev, dif_neg c] at hx
    obtain ⟨m, rfl⟩ := (rt _ (q1 z hz) z (q2 z hz) n).1 (rational_point_of_frobenius hg)
    rw [ev _ (q1 z hz) z (q2 z hz) m (Nat.pos_of_mul_pos_left hn)] at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    simp [pu _ (q1 z hz) y hy]
  have td : Algebra.trdeg ka A = (1 : ℕ) := by
    have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
    have h1 := trdeg_add_eq ka A (A := K)
    rw [trdeg_eq_zero (A := K), add_zero, DerivationTranscendenceDegreeOne.trdeg_one hK] at h1
    simpa using h1
  obtain ⟨c, hc⟩ := p2 1 td
  have fi : (RationalPointsOfBasicOpen ka kb a n).Finite := (hc n hn).1.subset fun z hz => ⟨by simp, hz.2⟩
  have k1 : ∀ V ∉ S, V.deg ∣ n → ∀ z, (z ∈ fi.toFinset ∧ pl z = V ↔ Rel z V.1) := fun V v d z => by
    rw [fi.mem_toFinset]
    exact ⟨fun ⟨x, y⟩ => y ▸ q2 z x.1, fun r => ⟨⟨nz v r, (rt V v z r n).2 d⟩, Subtype.ext (uq hK h ((hS _).1 (q1 z (nz v r))) ((hS _).1 v) (q2 z (nz v r)) r)⟩⟩
  have k2 : ∀ V, V ∈ fi.toFinset.image pl ↔ V ∉ S ∧ V.deg ∣ n := fun V => by
    rw [Finset.mem_image]
    refine ⟨?_, fun ⟨v, d⟩ => (pt V v).imp fun z => (k1 V v d z).2⟩
    rintro ⟨z, hz, rfl⟩
    rw [fi.mem_toFinset] at hz
    exact ⟨q1 z hz.1, (rt _ (q1 z hz.1) z (q2 z hz.1) n).1 hz.2⟩
  have k3 : ∀ V : P ka K, (V.1 ∉ B2.sS S ∧ V.deg ∣ n) = (V ∈ fi.toFinset.image pl) := fun V => by
    rw [k2]; congr 2
    exact propext ⟨fun ⟨W, x, y⟩ => (Subtype.ext y : W = V) ▸ x, fun x => ⟨V, x, rfl⟩⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ fi, ← Finset.sum_fiberwise_of_maps_to fun z hz => Finset.mem_image_of_mem pl hz, Sat.sn]
  simp only [k3]
  rw [finsum_mem_finset_eq_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  obtain ⟨v, m, rfl⟩ := (k2 V).1 hV
  rw [Finset.sum_congr rfl (g := fun _ => psm (C V) m) fun z hz => by
    rw [LadicGaloisSystem.tr, ev V v z ((k1 V v ⟨m, rfl⟩ z).1 (Finset.mem_filter.1 hz)) m (Nat.pos_of_mul_pos_left hn), psm],
    Finset.sum_const, nsmul_eq_mul, Nat.mul_div_cancel_left _ (bs V).1, ← Set.ncard_coe_finset]
  congr 2
  refine (cnt kb hK h V ((hS V).1 v)).1.symm.trans (congrArg _ (Set.ext fun z => ?_))
  rw [Finset.mem_coe, Finset.mem_filter]; exact (k1 V v ⟨m, rfl⟩ z).symm
end PadicSections.G.PurityGeneralLinear
