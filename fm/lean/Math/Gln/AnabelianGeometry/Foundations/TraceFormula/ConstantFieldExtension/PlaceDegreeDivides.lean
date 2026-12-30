import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.PowerFixedElements
import Gln.AnabelianGeometry.Foundations.Curves.DegreeOneDivisor.DegreeLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.PlaceBelow
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
variable {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {X : Ce ka K}
open DegreeCharacterDensity AutomorphismDegreeMod ResiduePowerAction

omit [Fact C.p.Prime] in
theorem card_extended_constantField (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) : Nat.card X.kb = C.p ^ (C.f * X.n) := by
  have := hX.1
  have : Module.Finite ka X.kb := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ka), hX.2.2.2.1, h.2.1, pow_mul]

omit [Fact C.p.Prime] in
theorem const_pow_char_pow_eq_self (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) (a : X.kb) : a ^ C.p ^ (C.f * X.n) = a := by
  have := hX.1
  have := Fintype.ofFinite X.kb
  rw [← card_extended_constantField h hX, Nat.card_eq_fintype_card, FiniteField.pow_card]

omit [Fact C.p.Prime] in
theorem two_le_prime_pow_mul (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) : 2 ≤ C.p ^ (C.f * X.n) := by
  have := hX.1
  rw [← card_extended_constantField h hX]; exact Finite.one_lt_card

theorem constantEmbedding_injective₂ (ι) : Function.Injective (cv X ι) :=
  (ι : X.L →+* Cl K).injective.comp (algebraMap X.kb X.L).injective

theorem cv_pow₃ (ι) (a : X.kb) (m : ℕ) : cv X ι (a ^ m) = cv X ι a ^ m := by simp [cv]

omit [Fact C.p.Prime] in
theorem range_cv_eq_fx (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) (ι) : Set.range (cv X ι) = {a | Fx C X.n a} := by
  have h1 := two_le_prime_pow_mul h hX
  have hs : {x : Cl K | Fx C X.n x} ⊆ ((Polynomial.X ^ C.p ^ (C.f * X.n) - Polynomial.X : (Cl K)[X]).roots.toFinset : Set (Cl K)) := fun x hx => by
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ h1), IsRoot, eval_sub, eval_pow, eval_X]
    exact sub_eq_zero.2 hx
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ ((Finset.finite_toSet _).subset hs)
  · rintro _ ⟨a, rfl⟩
    show _ = _
    rw [← cv_pow₃, const_pow_char_pow_eq_self h hX]
  · rw [Set.ncard_range_of_injective (constantEmbedding_injective₂ ι), card_extended_constantField h hX]
    refine (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (FiniteField.X_pow_card_sub_X_natDegree_eq _ h1).le)

variable (C) in
def HasCoordinateValuesAt (V : P X.kb X.L) (a : Fin C.m → X.kb) : Prop := ∀ i, V.1.valuation (algebraMap K X.L (C.t i) - algebraMap X.kb X.L (a i)) < 1

omit [Fact C.p.Prime] in
theorem cv_mem_kSet (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) (ι) (a : X.kb) : cv X ι a ∈ kSet (K := K) C.p :=
  ⟨C.f * X.n, Nat.pos_of_ne_zero fun e => by have := two_le_prime_pow_mul h hX; rw [e] at this; simp at this, by rw [← cv_pow₃, const_pow_char_pow_eq_self h hX]⟩

omit [Fact C.p.Prime] in
theorem point_iff_hasCoordinateValuesAt (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) (ι) (V : P X.kb X.L) (a) : IsPlaceOfPoint C X ι V (fun i => cv X ι (a i)) ↔ HasCoordinateValuesAt C V a := by
  have e : ∀ s : ValuationSubring (Cl K), s.comap (ι : X.L →+* Cl K) = V.1 → ∀ i, (s.valuation (algebraMap K (Cl K) (C.t i) - cv X ι (a i)) < 1 ↔
      V.1.valuation (algebraMap K X.L (C.t i) - algebraMap X.kb X.L (a i)) < 1) := fun s hs i => by
    rw [← hs, comap_valuation_lt_one_iff_map]; simp [cv]
  refine ⟨fun ⟨s, h1, h2⟩ i => (e s h2 i).1 (h1.2 i).2, fun q => ?_⟩
  obtain ⟨s, hs⟩ := exists_valuationSubring_comap_eq₆ (ι : X.L →+* Cl K) V.1
  refine ⟨s, ⟨fun t => V.2.2 ?_, fun i => ⟨cv_mem_kSet h hX ι _, (e s hs i).2 (q i)⟩⟩, hs⟩
  rw [← hs, t]; rfl

omit [Fact C.p.Prime] in
theorem place_eq_of_pt (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) (ι) {V W : P X.kb X.L} {z} (a : IsPlaceOfPoint C X ι V z) (b : IsPlaceOfPoint C X ι W z) : V = W := by
  obtain ⟨s, a, a'⟩ := a
  obtain ⟨s', b, b'⟩ := b
  obtain ⟨g, hg, rfl⟩ := h.2.2.2.2.2.2 s s' z a b
  have h1 : ∀ a : X.L, g (ι a) = ι a := fun a => by
    have ha : a ∈ Algebra.adjoin K (Set.range (algebraMap X.kb X.L)) := hX.2.2.2.2.2.2 ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨c, rfl⟩ := hx; exact hg.2 _ (cv_mem_kSet h hX ι c)
    | algebraMap c => rw [AlgHom.commutes, AlgEquiv.commutes]
    | add x y _ _ a b => rw [map_add, map_add, a, b]
    | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
  refine Subtype.ext ?_
  rw [← a', ← b']
  ext y
  show ι y ∈ s ↔ g.symm (ι y) ∈ s
  rw [g.symm_apply_eq.2 (h1 y).symm]

omit [Fact C.p.Prime] in
theorem hasCoordinateValuesAt_unique (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) {V : P X.kb X.L} {a a'} (q : HasCoordinateValuesAt C V a) (q' : HasCoordinateValuesAt C V a') : a = a' := by
  funext i
  have := FunctionFieldLFunctionRoots.eq_zero_of_pow_fixed_of_valuation_lt_one V.1 (two_le_prime_pow_mul h hX) (u := algebraMap X.kb X.L (a' i - a i)) (by rw [← map_pow, const_pow_char_pow_eq_self h hX]) (by
    have := V.1.valuation.map_sub_lt (q i) (q' i)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this)
  exact (sub_eq_zero.1 ((map_eq_zero _).1 this)).symm

omit [Fact C.p.Prime] in
theorem hasCoordinateValuesAt_pl_iterate_iff (hE : E0) (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) (b : ℕ) (V : P X.kb X.L) (a) :
    HasCoordinateValuesAt C ((pl X)^[b] V) a ↔ HasCoordinateValuesAt C V fun i => a i ^ C.p ^ (C.f * b) := by
  induction b generalizing V with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih]
    refine forall_congr' fun i => ?_
    rw [((hE ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).2, comap_valuation_lt_one_iff_map, map_sub]
    simp only [RingHom.coe_coe, AlgEquiv.commutes, hX.2.2.2.2.2.1, h.2.1]
    rw [← map_pow, ← pow_mul, ← pow_add, mul_add, mul_one]

theorem ov_pl_iterate_iff (hE : E0) (hX : X.IsValidConstantExtension) (b : ℕ) (V : P X.kb X.L) (x) : liesOverPlace₄ X x ((pl X)^[b] V) ↔ liesOverPlace₄ X x V := by
  induction b generalizing V with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih, liesOverPlace₄, liesOverPlace₄, ((hE ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).2]
    refine Eq.congr_left ?_
    ext y; simp

theorem comap_comap_eq_below (ι : X.L →ₐ[K] Cl K) (s : ValuationSubring (Cl K)) : (s.comap (ι : X.L →+* Cl K)).comap (algebraMap K X.L) = below s := by
  ext y; simp [below]

theorem dvd_of_forall_pow_pow_eq_self {F : Type} [Field F] {q d n : ℕ} (hq : 2 ≤ q) (hF : Nat.card F = q ^ d) (h : ∀ y : F, y ^ q ^ n = y) : d ∣ n := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; positivity)
  have := Fintype.ofFinite F
  have h1 : q ^ d - 1 ∣ q ^ n - 1 := by
    rw [← hF, Nat.card_eq_fintype_card, ← FiniteField.forall_pow_eq_one_iff]
    intro x
    have e : x ^ (q ^ n - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (by positivity)), one_mul]; exact Units.ext (by simpa using h x)
    exact mul_right_cancel e
  have h2 := Nat.pow_sub_one_gcd_pow_sub_one q d n
  rw [Nat.gcd_eq_left h1] at h2
  have h3 : q ^ d = q ^ d.gcd n := by
    have : 0 < q ^ d := by positivity
    have : 0 < q ^ d.gcd n := by positivity
    omega
  rw [Nat.pow_right_injective hq h3]; exact Nat.gcd_dvd_right _ _

theorem deg_dvd_of_hasCoordinateValuesAt (h : IsAdmissibleCurveCoordinates C ka S) (hX : X.IsValidConstantExtension) {V : P X.kb X.L} {a x} (q : HasCoordinateValuesAt C V a) (hx : liesOverPlace₄ X x V) (hS : x.1 ∉ S) : x.deg ∣ X.n := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have : CharP X.L C.p := charP_of_injective_algebraMap (algebraMap K X.L).injective _
  have := h.2.2.1
  have h2 := two_le_prime_pow_mul h hX
  obtain ⟨h3, h4⟩ := h.2.2.2.2.2.1 _ hS
  have k1 : ∀ b ∈ Algebra.adjoin ka (Set.range C.t), b ∈ x.1 ∧ x.1.valuation (b ^ C.p ^ (C.f * X.n) - b) < 1 := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine ⟨h3 i, ?_⟩
      have e := V.1.valuation.map_sub_lt (x := (algebraMap K X.L (C.t i) - algebraMap X.kb X.L (a i)) ^ C.p ^ (C.f * X.n))
        (by rw [map_pow]; exact pow_lt_one₀ zero_le (q i) (by omega)) (q i)
      rw [sub_pow_char_pow, ← map_pow (algebraMap X.kb X.L), const_pow_char_pow_eq_self h hX, sub_sub_sub_cancel_right] at e
      rw [← hx, comap_valuation_lt_one_iff_map, map_sub, map_pow]; exact e
    | algebraMap c =>
      refine ⟨x.2.1 c, ?_⟩
      have e : c ^ C.p ^ (C.f * X.n) = c := (algebraMap ka X.kb).injective (by rw [map_pow, const_pow_char_pow_eq_self h hX])
      rw [← map_pow, e]; simp
    | add y z _ _ a b =>
      refine ⟨add_mem a.1 b.1, ?_⟩
      rw [add_pow_char_pow, add_sub_add_comm]; exact x.1.valuation.map_add_lt a.2 b.2
    | mul y z _ _ a b =>
      refine ⟨mul_mem a.1 b.1, ?_⟩
      rw [show (y * z) ^ C.p ^ (C.f * X.n) - y * z = y ^ C.p ^ (C.f * X.n) * (z ^ C.p ^ (C.f * X.n) - z) + z * (y ^ C.p ^ (C.f * X.n) - y) by ring]
      refine x.1.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
      · exact (mul_le_of_le_one_left' ((x.1.valuation_le_one_iff _).2 (pow_mem a.1 _))).trans_lt b.2
      · exact (mul_le_of_le_one_left' ((x.1.valuation_le_one_iff _).2 b.1)).trans_lt a.2
  have k0 : ∀ y : x.1, IsLocalRing.residue x.1 y = 0 ↔ x.1.valuation y < 1 := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, x.1.valuation_lt_one_iff]
  have k2 : ∀ b : x.1, b.1 ∈ Algebra.adjoin ka (Set.range C.t) → IsLocalRing.residue x.1 b ^ C.p ^ (C.f * X.n) = IsLocalRing.residue x.1 b := fun b hb => by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, k0]; exact (k1 b hb).2
  refine dvd_of_forall_pow_pow_eq_self (q := C.p ^ C.f) (h.2.1 ▸ Finite.one_lt_card) ((card_residueField_place h x).trans (pow_mul _ _ _)) fun y => ?_
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨b, hb, c, hc, e1, e2⟩ := h4 y.1 y.2
  have e3 : y * ⟨c, (k1 c hc).1⟩ = ⟨b, (k1 b hb).1⟩ := Subtype.ext e2
  have e4 := k2 ⟨b, (k1 b hb).1⟩ hb
  rw [← e3, map_mul, mul_pow, k2 ⟨c, _⟩ hc] at e4
  rw [← pow_mul]
  exact mul_right_cancel₀ (fun e => ((k0 _).1 e).ne e1) e4

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
