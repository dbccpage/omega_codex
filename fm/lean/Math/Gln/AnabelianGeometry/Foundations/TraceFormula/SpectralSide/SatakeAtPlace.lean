import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Closure
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.DegreeCharacter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.ResidueFieldCard
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.Powers
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
open DegreeCharacterDensity AutomorphismDegreeMod ResiduePowerAction

theorem exists_place_below_eq (h : IsAdmissibleCurveCoordinates C ka S) {s : ValuationSubring (Cl K)} (hs : s ≠ ⊤) : ∃ V : P ka K, below s = V.1 := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := h.2.2.1
  refine ⟨⟨below s, FunctionFieldLFunctionRoots.algebraMap_finiteField_mem_valuationSubring₃ h.1 _, fun e => ?_⟩, rfl⟩
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj s ⊤ e
  exact FrobeniusConjugation₂.act_ne_top g s hs hg

omit [Fact C.p.Prime] in
theorem below_eq_of_ov (h : IsAdmissibleCurveCoordinates C ka S) {s s' z} (a : ValuationLiesOverPoint C s z) (b : ValuationLiesOverPoint C s' z) : below s = below s' := by
  obtain ⟨g, -, rfl⟩ := h.2.2.2.2.2.2 s s' z a b
  rw [FrobeniusConjugation₂.below_act]

omit [Fact C.p.Prime] in
theorem sat_av_eq_psm (h : IsAdmissibleCurveCoordinates C ka S) (A : Sat ka K Om) (n : ℕ) {s z} (a : ValuationLiesOverPoint C s z) {V : P ka K} (hV : below s = V.1) : A.av C n z = psm (A V) (n / V.deg) := by
  have ex : ∃ V : P ka K, ∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1 := ⟨V, s, a, hV⟩
  obtain ⟨s', b, c⟩ := ex.choose_spec
  rw [Sat.av, dif_pos ex, show ex.choose = V from Subtype.ext (c.symm.trans ((below_eq_of_ov h b a).trans hV))]

theorem exists_finset_places_mem_iff (h : S.Finite) : ∃ T : Finset (P ka K), ∀ x, x ∈ T ↔ x.1 ∈ S :=
  ⟨(h.preimage (f := fun x : P ka K => x.1) Subtype.val_injective.injOn).toFinset, by simp⟩

theorem finite_rationalChartPoints (h : IsAdmissibleCurveCoordinates C ka S) {n : ℕ} (hn : 1 ≤ n) : (RationalChartPoints C S n).Finite := by
  have h1 : 1 < C.p ^ (C.f * n) := Nat.one_lt_pow (Nat.mul_pos (chr h).2.2 hn).ne' h.1.one_lt
  have : {x : Cl K | Fx C n x}.Finite := ((X ^ C.p ^ (C.f * n) - X : (Cl K)[X]).roots.toFinset.finite_toSet).subset fun x hx => by
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ h1), IsRoot, eval_sub, eval_pow, eval_X]
    exact sub_eq_zero.2 hx
  exact (Set.Finite.pi' fun _ => this).subset fun z hz => hz.2

omit [Fact C.p.Prime] in
theorem card_residueField_place (h : IsAdmissibleCurveCoordinates C ka S) (V : P ka K) : Nat.card (IsLocalRing.ResidueField V.1) = C.p ^ (C.f * V.deg) := by
  have := h.2.2.1
  rw [pow_mul, ← h.2.1]; exact ((FunctionFieldLFunctionRoots.base_holds ka K h.2.2.2.1).2.2.2.2.2.2.1 V).2

omit [Fact C.p.Prime] in
theorem one_le_place_deg₃ (h : IsAdmissibleCurveCoordinates C ka S) (V : P ka K) : 1 ≤ V.deg := by
  have := h.2.2.1
  exact ((FunctionFieldLFunctionRoots.base_holds ka K h.2.2.2.1).2.2.2.2.2.2.1 V).1

theorem exists_rationalChartPoint_over (h : IsAdmissibleCurveCoordinates C ka S) {n : ℕ} (hn : 1 ≤ n) {w : ValuationSubring (Cl K)} {V : P ka K} (hw : below w = V.1) (hS : V.1 ∉ S) (hd : V.deg ∣ n) : ∃ z ∈ RationalChartPoints C S n, ValuationLiesOverPoint C w z := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := charP_cl (K := K) C.p
  obtain ⟨e, rfl⟩ := hd
  have h2 : ∀ i, w.valuation (algebraMap K (Cl K) (C.t i) ^ C.p ^ (C.f * (V.deg * e)) - algebraMap K _ (C.t i)) < 1 := fun i => by
    have ht := (h.2.2.2.2.2.1 _ hS).1 i
    rw [← map_pow, ← map_sub, ← comap_valuation_lt_one_iff_map]
    change (below w).valuation _ < 1
    have hc := card_residueField_place h V
    have : Finite (IsLocalRing.ResidueField V.1) := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ h.1.ne_zero)
    have := Fintype.ofFinite (IsLocalRing.ResidueField V.1)
    rw [hw, lt_iff V.1 (pow_mem ht _) ht, res_pow, ← mul_assoc, pow_mul, ← hc, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  choose z z1 z2 using fun i => FamCut.exists_const_congr_of_pow_sub_self_lt_one (p := C.p) w (Nat.mul_pos hf hn) (h2 i)
  have ho : ValuationLiesOverPoint C w z := ⟨by rintro rfl; exact V.2.2 hw.symm, fun i => ⟨z1 i, z2 i⟩⟩
  refine ⟨z, ⟨⟨w, ho, hw ▸ hS⟩, fun i => ?_⟩, ho⟩
  obtain ⟨M, hM, hz⟩ := z1 i
  refine sub_eq_zero.1 (eq_of_val_lt C.p hM (by rw [sub_pow_char_pow, pow_right_comm, hz]) w ?_)
  set t := algebraMap K (Cl K) (C.t i)
  rw [show z i ^ C.p ^ (C.f * (V.deg * e)) - z i = (t - z i) - (t - z i) ^ C.p ^ (C.f * (V.deg * e)) + (t ^ C.p ^ (C.f * (V.deg * e)) - t) by rw [sub_pow_char_pow]; ring]
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (z2 i) (by rw [map_pow]; exact pow_lt_one₀ zero_le (z2 i) (pow_ne_zero _ h.1.ne_zero))) (h2 i)

theorem ncard_rationalChartPoints_over_place (hE : E0) (hP : PointsAreDegreeOnePlaces) (h : IsAdmissibleCurveCoordinates C ka S) {n : ℕ} (hn : 1 ≤ n) (V : P ka K) :
    (∀ z ∈ RationalChartPoints C S n, ∀ s, ValuationLiesOverPoint C s z → below s = V.1 → V.deg ∣ n) ∧ (V.1 ∉ S → V.deg ∣ n → {z ∈ RationalChartPoints C S n | ∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1}.ncard = V.deg) := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have := charP_cl (K := K) C.p
  obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) h.2.2.2.2.1
  obtain ⟨-, p1, p2⟩ := hP ka K C S T h hT
  obtain ⟨X, hX, rfl, ⟨ι⟩⟩ := p1 n hn
  obtain ⟨p3, p4⟩ := p2 X ι hX
  have cm : ∀ s : ValuationSubring (Cl K), (s.comap (ι : X.L →+* Cl K)).comap (algebraMap K X.L) = below s := fun s => by
    ext a; simp [below]
  have o : ∀ {z W s}, IsPlaceOfPoint C X ι W z → ValuationLiesOverPoint C s z → below s = V.1 → liesOverPlace₄ X V W := fun ⟨s', a, b⟩ c d => by
    rw [liesOverPlace₄, ← b, cm, below_eq_of_ov h a c, d]
  choose W hW hU using fun z hz => (p4 z hz).1
  refine ⟨fun z hz s a b => ((p4 z hz).2 _ V (hW z hz) (o (hW z hz) a b)).2.2.1, fun hS hd => ?_⟩
  rw [← Nat.gcd_eq_right hd, ← ((hE ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 V).1]
  refine Set.ncard_congr (fun z hz => W z hz.1) (fun z ⟨hz, s, a, b⟩ => o (hW z hz) a b) (fun z z' hz hz' e => funext fun i => ?_) fun W' hW' => ?_
  · obtain ⟨s, a, b⟩ := hW z hz.1
    obtain ⟨s', a', b'⟩ := hW z' hz'.1
    obtain ⟨c, hc⟩ : z' i ∈ Set.range (cv X ι) := p3 ▸ hz'.1.2 i
    have e1 : (ι : X.L →+* Cl K) (algebraMap K X.L (C.t i) - algebraMap _ _ c) = algebraMap K _ (C.t i) - z' i := by simp [← hc, cv]
    have e2 := (a'.2 i).2
    rw [← e1, ← comap_valuation_lt_one_iff_map, b', ← e, ← b, comap_valuation_lt_one_iff_map, e1] at e2
    refine sub_eq_zero.1 (eq_of_val_lt C.p (Nat.mul_pos hf hn) (by rw [sub_pow_char_pow, hz.1.2 i, hz'.1.2 i]) s ?_)
    rw [← sub_sub_sub_cancel_left _ _ (algebraMap K (Cl K) (C.t i))]
    exact Valuation.map_sub_lt _ e2 (a.2 i).2
  · obtain ⟨s, hs⟩ := exists_valuationSubring_comap_eq₆ (ι : X.L →+* Cl K) W'.1
    have b : below s = V.1 := by rw [← cm, hs]; exact hW'
    obtain ⟨z, hz, a⟩ := exists_rationalChartPoint_over h hn b hS hd
    exact ⟨z, ⟨hz, s, a, b⟩, (hU z hz W' ⟨s, a, hs⟩).symm⟩

theorem finsum_points_eq_finsum_places (hE : E0) (hP : PointsAreDegreeOnePlaces) (h : IsAdmissibleCurveCoordinates C ka S) {n : ℕ} (hn : 1 ≤ n) (F : ClosureCoordinateTuple C → Om) (f : P ka K → Om)
    (hF : ∀ z ∈ RationalChartPoints C S n, ∀ s V, ValuationLiesOverPoint C s z → below s = V.1 → F z = f V) : ∑ᶠ z ∈ RationalChartPoints C S n, F z = ∑ᶠ (V : P ka K) (_ : V.1 ∉ S ∧ V.deg ∣ n), V.deg * f V := by
  obtain ⟨T, hT⟩ := exists_finset_places_mem_iff (ka := ka) h.2.2.2.2.1
  have : Nonempty (P ka K) := ⟨(hP ka K C S T h hT).1.choose⟩
  have ex : ∀ z ∈ RationalChartPoints C S n, ∃ V : P ka K, ∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1 := fun z ⟨⟨s, a, _⟩, _⟩ => (exists_place_below_eq h a.1).imp fun V b => ⟨s, a, b⟩
  choose! pl hpl using ex
  have u : ∀ z ∈ RationalChartPoints C S n, ∀ V : P ka K, pl z = V ↔ ∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1 := fun z hz V => ⟨fun e => e ▸ hpl z hz, fun ⟨s, a, b⟩ => by
    obtain ⟨s', a', b'⟩ := hpl z hz
    exact Subtype.ext (b'.symm.trans ((below_eq_of_ov h a' a).trans b))⟩
  have fi := finite_rationalChartPoints h hn
  have c : ∀ V : P ka K, V.1 ∉ S ∧ V.deg ∣ n → (fi.toFinset.filter fun z => pl z = V).card = V.deg := fun V hV => by
    rw [← (ncard_rationalChartPoints_over_place hE hP h hn V).2 hV.1 hV.2, ← Set.ncard_coe_finset]
    congr 1; ext z
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact and_congr_right fun hz => u z hz V
  have im : ∀ V : P ka K, V.1 ∉ S ∧ V.deg ∣ n ↔ V ∈ fi.toFinset.image pl := fun V => ⟨fun hV => by
      obtain ⟨z, hz⟩ := Finset.card_pos.1 ((c V hV).symm ▸ one_le_place_deg₃ h V)
      exact Finset.mem_image.2 ⟨z, Finset.mem_filter.1 hz⟩, fun hV => by
      obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hV
      rw [Set.Finite.mem_toFinset] at hz
      obtain ⟨s, a, b⟩ := (u z hz V).1 e
      exact ⟨b ▸ off h hz a, (ncard_rationalChartPoints_over_place hE hP h hn V).1 z hz s a b⟩⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ fi, finsum_cond_eq_sum_of_cond_iff _ (t := fi.toFinset.image pl) fun {V} _ => im V,
    ← Finset.sum_fiberwise_of_maps_to (g := pl) fun z hz => Finset.mem_image_of_mem pl hz]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [← c V ((im V).2 hV), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hz
  obtain ⟨s, a, b⟩ := (u z hz.1 V).1 hz.2
  exact hF z hz.1 s V a b

theorem exists_frobenius_satake_eq_charpoly_roots {l : ℕ} [Fact l.Prime] (h : IsAdmissibleCurveCoordinates C ka S) (R : Sys C l S) (hc : R.c = 1) {s : ValuationSubring (Cl K)} {V : P ka K} (hV : below s = V.1) :
    ∃ g : ConstantExtensionFixingSubgroup C R.c, Fr C.p g.1 s (C.f * V.deg) ∧ R.sat ka V = (R.ρ g⁻¹).val.charpoly.roots := by
  have hr := card_residueField_place h V
  have hp := Nat.mul_pos (chr h).2.2 (one_le_place_deg₃ h V)
  have fr : ∀ g s, below s = V.1 → (FrobAt g s ↔ Fr C.p g s (C.f * V.deg)) := fun g s e => by
    have e' : Nat.card (IsLocalRing.ResidueField (below s)) = C.p ^ (C.f * V.deg) := by rw [e, hr]
    rw [FrobAt, Fr, e']; exact ⟨fun a => ⟨hp, a⟩, fun a => a.2⟩
  have mem : ∀ g s, Fr C.p g s (C.f * V.deg) → g ∈ ConstantExtensionFixingSubgroup C R.c := fun g s a => (fr_mem h R.hc a).2 (by rw [hc, mul_one]; exact dvd_mul_right _ _)
  have : Finite (IsLocalRing.ResidueField (below s)) := Nat.finite_of_card_ne_zero (by rw [hV, hr]; exact pow_ne_zero _ h.1.ne_zero)
  obtain ⟨g₀, hg₀⟩ := exists_frobenius_algClosure_pow_card s 1
  rw [pow_one] at hg₀
  have ex : ∃ g : ConstantExtensionFixingSubgroup C R.c, ∃ s, below s = V.1 ∧ FrobAt (g : GK K) s := ⟨⟨g₀, mem _ _ ((fr _ _ hV).1 hg₀)⟩, s, hV, hg₀⟩
  rw [Sys.sat, dif_pos ex]
  obtain ⟨s', a, b⟩ := ex.choose_spec
  generalize ex.choose = g' at b
  obtain ⟨σ, rfl⟩ := InfinitelyManyPlacesLemmas.conj s' s (a.trans hV.symm)
  have hσ : σ ∈ ConstantExtensionFixingSubgroup C R.c := by
    obtain ⟨i1, i2, hf⟩ := chr h
    have := h.2.2.1
    have := Fintype.ofFinite ka
    refine mem_gc.2 fun x hx => ?_
    rw [hc, mul_one, ← h.2.1, Nat.card_eq_fintype_card] at hx
    have hx' : x ∈ ((X ^ Fintype.card ka - X : ka[X]).map (algebraMap ka (Cl K))).roots := by
      rw [mem_roots (Polynomial.map_ne_zero (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card))]; simp [hx]
    rw [(splits_iff_card_roots.2 (by rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]; rfl)).roots_map] at hx'
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx'
    exact σ.commutes (algebraMap ka K c)
  let τ : ConstantExtensionFixingSubgroup C R.c := ⟨σ, hσ⟩
  refine ⟨τ * g' * τ⁻¹, fr_conj σ _ _ ((fr _ _ a).1 b), ?_⟩
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc, map_mul, map_mul, map_inv _ τ, Units.val_mul, Units.val_mul,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
