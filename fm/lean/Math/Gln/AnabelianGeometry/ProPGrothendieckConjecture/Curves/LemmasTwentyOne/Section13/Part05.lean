import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open IntermediateField ProPGrothendieck.CurveTowers.F Polynomial ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
theorem exists_quadratic_root_of_henselianRing {S : Type} [CommRing S] [Nontrivial S] (I : Ideal S) [HenselianRing S I] (B G a : S) (h : a ^ 2 - B * a + G ∈ I) (u : IsUnit (2 * a - B)) : ∃ z, z ^ 2 - B * z + G = 0 ∧ z - a ∈ I := by
  obtain ⟨z, e, m⟩ := HenselianRing.is_henselian (I := I) (X ^ 2 - C B * X + C G) (by monicity!) a (by simpa using h) (.map _ (by simpa [one_add_one_eq_two] using u))
  exact ⟨z, by simpa using e, m⟩
theorem exists_eq_add_pow_mul_of_mem_closure_insert {S : Type} [CommRing S] (P : Subring S) {y w q g : S} (mw : w ∈ P) (mq : q ∈ P) (mg : g ∈ Subring.closure (insert y (P : Set S))) (e : y = q + w * g) (n : ℕ) :
    ∀ z ∈ Subring.closure (insert y (P : Set S)), ∃ q ∈ P, ∃ g ∈ Subring.closure (insert y (P : Set S)), z = q + w ^ n * g := by
  have l : P ≤ Subring.closure (insert y (P : Set S)) := fun _ m => Subring.subset_closure (.inr m)
  have k : ∀ z ∈ Subring.closure (insert y (P : Set S)), ∃ q ∈ P, ∃ g ∈ Subring.closure (insert y (P : Set S)), z = q + w * g := fun z m => by
    induction m using Subring.closure_induction with
    | mem x h => exact h.elim (fun h => ⟨q, mq, g, mg, h.trans e⟩) fun h => ⟨x, h, 0, zero_mem _, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨q, a1, g, a2, rfl⟩ := a
      obtain ⟨q', b1, g', b2, rfl⟩ := b
      exact ⟨_, add_mem a1 b1, _, add_mem a2 b2, by ring⟩
    | neg _ _ a =>
      obtain ⟨q, a1, g, a2, rfl⟩ := a
      exact ⟨_, neg_mem a1, _, neg_mem a2, by ring⟩
    | mul _ _ _ m a b =>
      obtain ⟨q, a1, g, a2, rfl⟩ := a
      obtain ⟨q', b1, g', b2, rfl⟩ := b
      exact ⟨_, mul_mem a1 b1, _, add_mem (mul_mem (l a1) b2) (mul_mem a2 m), by ring⟩
  induction n with
  | zero => exact fun z m => ⟨0, zero_mem _, z, m, by simp⟩
  | succ n ih =>
    intro z m
    obtain ⟨q, a1, g, a2, rfl⟩ := ih z m
    obtain ⟨q', b1, g', b2, rfl⟩ := k g a2
    exact ⟨_, add_mem a1 (mul_mem (pow_mem mw n) b1), g', b2, by ring⟩
theorem isNonarchimedean_toAbsoluteValue_qb : IsNonarchimedean (NormedField.toAbsoluteValue (Qb p)) := IsUltrametricDist.norm_add_le_max
theorem mem_range_powerSeries_map_iff_coeff_mem {k : Type} [CommRing k] (R : Subring k) (f : k⟦X⟧) : f ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, PowerSeries.coeff n f ∈ R :=
  ⟨fun ⟨g, e⟩ n => by simp [← e], fun h => ⟨.mk fun n => ⟨_, h n⟩, by ext; simp⟩⟩
def intermediateFieldIntegers (K : IntermediateField ℚ_[p] (Qb p)) : Subring (Qb p) := K.toSubring ⊓ integralElementsSubring₂ isNonarchimedean_toAbsoluteValue_qb
theorem mem_range_map_intermediateFieldIntegers_sup {f g : (Qb p)⟦X⟧} {K K'} (a : ∀ n, PowerSeries.coeff n f ∈ intermediateFieldIntegers K) (b : ∀ n, PowerSeries.coeff n g ∈ intermediateFieldIntegers K') :
    f ∈ (PowerSeries.map (intermediateFieldIntegers (K ⊔ K')).subtype).range ∧ g ∈ (PowerSeries.map (intermediateFieldIntegers (K ⊔ K')).subtype).range :=
  ⟨(mem_range_powerSeries_map_iff_coeff_mem _ _).2 fun n => ⟨(le_sup_left : K ≤ _) (a n).1, (a n).2⟩, (mem_range_powerSeries_map_iff_coeff_mem _ _).2 fun n => ⟨(le_sup_right : K' ≤ _) (b n).1, (b n).2⟩⟩
variable (p) in
def integralSeriesOverFiniteExtensions₂ : Subring (Qb p)⟦X⟧ where
  carrier := {f | ∃ K : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K ∧ ∀ n, PowerSeries.coeff n f ∈ intermediateFieldIntegers K}
  mul_mem' := fun ⟨K, _, a⟩ ⟨K', _, b⟩ => ⟨K ⊔ K', inferInstance, (mem_range_powerSeries_map_iff_coeff_mem _ _).1 (mul_mem (mem_range_map_intermediateFieldIntegers_sup a b).1 (mem_range_map_intermediateFieldIntegers_sup a b).2)⟩
  add_mem' := fun ⟨K, _, a⟩ ⟨K', _, b⟩ => ⟨K ⊔ K', inferInstance, (mem_range_powerSeries_map_iff_coeff_mem _ _).1 (add_mem (mem_range_map_intermediateFieldIntegers_sup a b).1 (mem_range_map_intermediateFieldIntegers_sup a b).2)⟩
  one_mem' := ⟨⊥, inferInstance, (mem_range_powerSeries_map_iff_coeff_mem _ _).1 (one_mem _)⟩
  zero_mem' := ⟨⊥, inferInstance, (mem_range_powerSeries_map_iff_coeff_mem _ _).1 (zero_mem _)⟩
  neg_mem' := fun ⟨K, h, a⟩ => ⟨K, h, (mem_range_powerSeries_map_iff_coeff_mem _ _).1 (neg_mem ((mem_range_powerSeries_map_iff_coeff_mem _ _).2 a))⟩
theorem norm_mul_lt_one_of_lt_one_of_le_one {a b : Qb p} (h : ‖a‖ < 1) (k : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h k
theorem norm_pow_le_one_qb {a : Qb p} (h : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := (integralElementsSubring₂ isNonarchimedean_toAbsoluteValue_qb).pow_mem h n
theorem norm_one_add_eq_one_of_lt_one₂ {a : Qb p} (h : ‖a‖ < 1) : ‖1 + a‖ = 1 := (abv_eq_of_abv_sub_lt₂ isNonarchimedean_toAbsoluteValue_qb (a := 1 + a) (b := 1) (by simpa using! h)).trans (map_one _)
theorem exists_integralSeries_quadratic_fixed_point {β γ ω : Qb p} (b : ‖β‖ < 1) (c : ‖γ‖ < 1) (o : ‖ω‖ ≤ 1) : ∃ η ∈ integralSeriesOverFiniteExtensions₂ p, η = (.X + .C ω) ^ 2 * (1 + β • η + γ • η ^ 2) := by
  obtain ⟨r, r1, e⟩ : ∃ r : Qb p, ‖r‖ < 1 ∧ r ^ 2 - (1 - β * ω ^ 2) * r + γ * ω ^ 4 = 0 := by
    obtain ⟨r, e⟩ := exists_quadratic_eq_zero (a := (1 : Qb p)) (b := -(1 - β * ω ^ 2)) (c := γ * ω ^ 4) one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
    by_cases h : ‖r‖ < 1
    · exact ⟨r, h, by linear_combination e⟩
    refine ⟨1 - β * ω ^ 2 - r, (le_mul_of_one_le_left (norm_nonneg _) (not_lt.1 h)).trans_lt ?_, by linear_combination e⟩
    rw [← norm_mul, show r * (1 - β * ω ^ 2 - r) = γ * ω ^ 4 by linear_combination -e]
    exact norm_mul_lt_one_of_lt_one_of_le_one c (norm_pow_le_one_qb o 4)
  let K := adjoin ℚ_[p] ({β, γ, ω, r} : Set (Qb p))
  have fd : FiniteDimensional ℚ_[p] K := finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have un : ∀ a : intermediateFieldIntegers K, ‖a.1 - 1‖ < 1 → IsUnit a := fun a h => by
    have n : ‖a.1‖ = 1 := by simpa using norm_one_add_eq_one_of_lt_one₂ h
    exact .of_mul_eq_one ⟨a.1⁻¹, K.inv_mem a.2.1, ((norm_inv _).trans (by rw [n, inv_one])).le⟩ (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (n ▸ one_ne_zero))))
  have bo := norm_mul_lt_one_of_lt_one_of_le_one b (norm_pow_le_one_qb o 2)
  have mβ : β ∈ intermediateFieldIntegers K := ⟨subset_adjoin _ _ (by simp), b.le⟩
  have mγ : γ ∈ intermediateFieldIntegers K := ⟨subset_adjoin _ _ (by simp), c.le⟩
  have mω : ω ∈ intermediateFieldIntegers K := ⟨subset_adjoin _ _ (by simp), o⟩
  have mr : r ∈ intermediateFieldIntegers K := ⟨subset_adjoin _ _ (by simp), r1.le⟩
  clear_value K
  lift β to intermediateFieldIntegers K using mβ
  lift γ to intermediateFieldIntegers K using mγ
  lift ω to intermediateFieldIntegers K using mω
  lift r to intermediateFieldIntegers K using mr
  replace e : r ^ 2 - (1 - β * ω ^ 2) * r + γ * ω ^ 4 = 0 := Subtype.ext e
  obtain ⟨z, z1, z2⟩ := exists_quadratic_root_of_henselianRing (Ideal.span {(.X : (intermediateFieldIntegers K)⟦X⟧)}) (1 - .C β * (.X + .C ω) ^ 2) (.C γ * (.X + .C ω) ^ 4) (.C (1 - β * ω ^ 2 - r))
    (Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 (by simp; linear_combination e))) (PowerSeries.isUnit_iff_constantCoeff.2 (un _ (by
      convert abv_sub_lt_of_lt_of_lt isNonarchimedean_toAbsoluteValue_qb (abv_sub_lt_of_lt_of_lt isNonarchimedean_toAbsoluteValue_qb (a := -(β.1 * ω.1 ^ 2)) ((norm_neg _).trans_lt bo) r1) r1 using 1
      refine congrArg norm ?_
      simp [map_ofNat]
      erw [show ((2 : intermediateFieldIntegers K) : Qb p) = 2 from rfl]
      ring)))
  obtain ⟨y, zy⟩ := (PowerSeries.isUnit_iff_constantCoeff.2 (un (PowerSeries.constantCoeff z) (by
    have := PowerSeries.X_dvd_iff.1 (Ideal.mem_span_singleton.1 z2)
    rw [map_sub, sub_eq_zero] at this
    convert abv_sub_lt_of_lt_of_lt isNonarchimedean_toAbsoluteValue_qb (a := -(β.1 * ω.1 ^ 2)) ((norm_neg _).trans_lt bo) r1 using 1
    refine congrArg norm ?_
    simp [this]
    ring))).exists_right_inv
  have q : (.X + .C ω) ^ 2 * y = (.X + .C ω) ^ 2 * (1 + .C β * ((.X + .C ω) ^ 2 * y) + .C γ * ((.X + .C ω) ^ 2 * y) ^ 2) := by
    generalize PowerSeries.X + PowerSeries.C ω = S at *
    linear_combination (-S ^ 2 * y ^ 2) * z1 + S ^ 2 * (z * y + 1 - (1 - .C β * S ^ 2) * y) * zy
  generalize (PowerSeries.X + PowerSeries.C ω) ^ 2 * y = η at q
  refine ⟨PowerSeries.map (intermediateFieldIntegers K).subtype η, ⟨K, fd, (mem_range_powerSeries_map_iff_coeff_mem _ _).1 ⟨_, rfl⟩⟩, ?_⟩
  simpa [PowerSeries.smul_eq_C_mul] using congrArg (PowerSeries.map (intermediateFieldIntegers K).subtype) q
theorem isGreatest_coeff_abv_aeval {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {v : AbsoluteValue F ℝ} {w : AbsoluteValue k ℝ} (nw : IsNonarchimedean w) (vc : ∀ c, v (algebraMap _ F c) = w c) {s : F}
    (h : ∀ c, v (s - algebraMap _ F c) = max 1 (w c)) (q : k[X]) : IsGreatest (Set.range fun n => w (q.coeff n)) (v (aeval s q)) := by
  have : v (aeval s q) = q.gaussNorm w 1 := by
    have := IsAlgClosed.splits q
    induction this using Submonoid.closure_induction with
    | mem x m =>
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := m
      · rw [aeval_C, vc, gaussNorm_C]
      · have e := h (-a)
        rw [map_neg, sub_neg_eq_add, w.map_neg] at e
        rw [map_add, aeval_X, aeval_C, e]
        refine le_antisymm (max_le ?_ ?_) ((isNonarchimedean_gaussNorm _ nw zero_le_one _ _).trans ?_)
        · exact le_of_eq_of_le (by rw [coeff_add, coeff_X_one, coeff_C_succ, add_zero, one_pow, mul_one]; exact w.map_one.symm) (le_gaussNorm w (X + C a) zero_le_one 1)
        · exact le_of_eq_of_le (by rw [coeff_add, coeff_X_zero, coeff_C_zero, zero_add, one_pow, mul_one]) (le_gaussNorm w (X + C a) zero_le_one 0)
        · rw [gaussNorm_C, ← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_pow, mul_one]
    | one => rw [map_one, map_one, ← C_1, gaussNorm_C, map_one]
    | mul _ _ _ _ a b => rw [map_mul, map_mul, gaussNorm_mul nw one_pos, a, b]
  rw [this]
  obtain ⟨i, e⟩ := q.exists_eq_gaussNorm w 1
  refine ⟨⟨i, by rw [e, one_pow, mul_one]⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  simpa using le_gaussNorm w q zero_le_one n
theorem aux_of_circleCoordinateCondition (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {s : F} (h : CircleCoordinateCondition (p := p) v s) (q : (Qb p)[X]) : IsGreatest (Set.range fun n => ‖q.coeff n‖) (v (aeval s q)) := isGreatest_coeff_abv_aeval isNonarchimedean_toAbsoluteValue_qb vc h q
theorem gs_integral_series_property {X : F} (h : CircleCoordinateCondition (p := p) v X) {ω : Qb p} (o : ‖ω‖ ≤ 1) : CircleCoordinateCondition (p := p) v (X - algebraMap _ F ω) := fun c => by
  have k : ∀ a b : Qb p, ‖a‖ ≤ 1 → max 1 ‖a + b‖ ≤ max 1 ‖b‖ := fun a b l => max_le le_sup_left ((isNonarchimedean_toAbsoluteValue_qb a b).trans (max_le_max l le_rfl))
  rw [sub_sub, ← map_add, h]
  exact le_antisymm (k _ _ o) (by simpa using k (-ω) (ω + c) (by simpa using o))
theorem exists_expansion_on_disc (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {s Y : F} {π β γ ω : Qb p} (h : CircleCoordinateCondition (p := p) v s) (y : v Y ≤ 1) (w : ‖π‖ < 1) (b : ‖β‖ ≤ 1) (c : ‖γ‖ ≤ 1) (o : ‖ω‖ ≤ 1)
    (e : Y = (s + algebraMap _ F ω) ^ 2 * (1 + (π * β) • Y + (π * γ) • Y ^ 2)) : ∃ A, T.B.HasIsometricExpansion v (adjoin (Qb p) {s, Y}) A s ∧ Y ∈ A := by
  obtain ⟨η, mη, eη⟩ := exists_integralSeries_quadratic_fixed_point (norm_mul_lt_one_of_lt_one_of_le_one w b) (norm_mul_lt_one_of_lt_one_of_le_one w c) o
  let j := algebraMap (Qb p) (F × (Qb p)⟦X⟧)
  let P := Subring.closure (insert (s, PowerSeries.X) (j '' {c | ‖c‖ ≤ 1}))
  have pc : ∀ {c}, ‖c‖ ≤ 1 → j c ∈ P := fun l => Subring.subset_closure (.inr ⟨_, l, rfl⟩)
  have ps : (s, PowerSeries.X) ∈ P := Subring.subset_closure (.inl rfl)
  have P1 : P ≤ ((aeval s).toRingHom.prod coeToPowerSeries.ringHom).range := Subring.closure_le.2 (by
    rintro _ (rfl | ⟨c, -, rfl⟩)
    · exact ⟨X, by simp⟩
    · exact ⟨C c, by ext1 <;> simp [j]⟩)
  have P2 : P ≤ (integralElementsSubring₂ na ⊓ (adjoin (Qb p) {s, Y}).toSubring).prod (integralSeriesOverFiniteExtensions₂ p) := Subring.closure_le.2 (by
    rintro _ (rfl | ⟨c, l, rfl⟩)
    · exact ⟨⟨by simpa using! (h 0).le, subset_adjoin _ _ (.inl rfl)⟩, ⊥, inferInstance, (mem_range_powerSeries_map_iff_coeff_mem _ _).1 ⟨.X, by simp⟩⟩
    · exact ⟨⟨(vc c).trans_le l, IntermediateField.algebraMap_mem _ c⟩, ℚ_[p]⟮c⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c), (mem_range_powerSeries_map_iff_coeff_mem _ _).1 ⟨.C ⟨c, mem_adjoin_simple_self _ c, l⟩, by simp [j]⟩⟩)
  clear_value P
  have it := exists_eq_add_pow_mul_of_mem_closure_insert P (y := (Y, η)) (pc w.le) (pow_mem (add_mem ps (pc o)) 2) (g := ((s, PowerSeries.X) + j ω) ^ 2 * (j β * (Y, η) + j γ * (Y, η) ^ 2))
  have B1 : P ≤ Subring.closure (insert (Y, η) P) := fun _ m => Subring.subset_closure (.inr m)
  have B2 : (Y, η) ∈ Subring.closure (insert (Y, η) (P : Set _)) := Subring.subset_closure (.inl rfl)
  have B3 : Subring.closure (insert (Y, η) P) ≤ (integralElementsSubring₂ na ⊓ (adjoin (Qb p) {s, Y}).toSubring).prod (integralSeriesOverFiniteExtensions₂ p) := Subring.closure_le.2 (Set.insert_subset ⟨⟨y, subset_adjoin _ _ (.inr rfl)⟩, mη⟩ P2)
  generalize Subring.closure (insert (Y, η) (P : Set _)) = B at *
  replace it := it (mul_mem (B1 (pow_mem (add_mem ps (pc o)) 2)) (add_mem (mul_mem (B1 (pc b)) B2) (mul_mem (B1 (pc c)) (pow_mem B2 2)))) (by
    simp only [Algebra.smul_def, map_mul] at e eη
    ext1
    · simp [j]; linear_combination e
    · simp [j] at eη ⊢; linear_combination eη)
  have ap : ∀ z ∈ B, ∀ ε > 0, ∃ q : (Qb p)[X], v (z.1 - aeval s q) < ε ∧ ∀ n, ‖PowerSeries.coeff n z.2 - q.coeff n‖ < ε := fun z m ε e0 => by
    obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one e0 w
    obtain ⟨_, a, g, mg, rfl⟩ := it n z m
    obtain ⟨q, rfl⟩ := P1 a
    obtain ⟨⟨g1, -⟩, K, -, g2⟩ := B3 mg
    rw [← map_pow, ← Algebra.smul_def]
    refine ⟨q, lt_of_le_of_lt ?_ l, fun i => lt_of_le_of_lt ?_ l⟩
    · simpa [abv_smul_eq_norm_mul vc] using mul_le_of_le_one_right (pow_nonneg (norm_nonneg π) n) g1
    · simpa using! mul_le_of_le_one_right (pow_nonneg (norm_nonneg π) n) (g2 i).2
  have ub : ∀ z ∈ B, ∀ n, ‖PowerSeries.coeff n z.2‖ ≤ v z.1 := fun z m n => not_lt.1 fun l => by
    obtain ⟨q, a, b⟩ := ap z m _ ((v.nonneg _).trans_lt l)
    have := ((aux_of_circleCoordinateCondition vc h q).2 ⟨n, rfl⟩).trans_lt (by simpa using abv_sub_lt_of_lt_of_lt na l a)
    exact (abv_add_lt_of_lt_of_lt isNonarchimedean_toAbsoluteValue_qb (b n) this).ne (by rw [sub_add_cancel]; rfl)
  have gr : ∀ z ∈ B, IsGreatest (Set.range fun n => ‖PowerSeries.coeff n z.2‖) (v z.1) := fun z m => ⟨by
    by_contra! N
    have l : ∀ n, ‖PowerSeries.coeff n z.2‖ < v z.1 := fun n => (ub z m n).lt_of_ne fun e => N ⟨n, e⟩
    obtain ⟨q, a, b⟩ := ap z m _ ((norm_nonneg _).trans_lt (l 0))
    obtain ⟨n, e⟩ := (aux_of_circleCoordinateCondition vc h q).1
    simpa using abv_add_lt_of_lt_of_lt na a (e.symm.trans_lt (by simpa using! abv_sub_lt_of_lt_of_lt isNonarchimedean_toAbsoluteValue_qb (l n) (b n))), by rintro _ ⟨n, rfl⟩; exact ub z m n⟩
  let f := (RingHom.fst _ _).comp B.subtype
  have fi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z e => Subtype.ext (Prod.ext e (PowerSeries.ext fun n =>
    norm_le_zero_iff.1 ((ub z z.2 n).trans_eq ((congrArg v e).trans v.map_zero))))
  let E := RingEquiv.ofBijective f.rangeRestrict ⟨fun _ _ e => fi (congrArg Subtype.val e), f.rangeRestrict_surjective⟩
  have ac : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ f.range := fun c l => ⟨⟨_, B1 (pc l)⟩, rfl⟩
  refine ⟨f.range, ⟨by rintro _ ⟨z, rfl⟩; exact (B3 z.2).1.2, ac, fun a m => ?_, ⟨⟨_, B1 ps⟩, rfl⟩, ((RingHom.snd _ _).comp B.subtype).comp E.symm.toRingHom,
    congrArg (fun z : B => z.1.2) (E.symm_apply_apply ⟨_, B1 ps⟩), fun a => ?_⟩, ⟨_, B2⟩, rfl⟩
  · have : (adjoin (Qb p) {s, Y}).toSubfield ≤ Subfield.closure f.range := Subfield.closure_le.2 (by
      rintro _ (⟨c, rfl⟩ | rfl | rfl)
      · obtain l | l := le_total ‖c‖ 1
        · exact Subfield.subset_closure (ac c l)
        · simpa using inv_mem (Subfield.subset_closure (ac c⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l)))
      · exact Subfield.subset_closure ⟨⟨_, B1 ps⟩, rfl⟩
      · exact Subfield.subset_closure ⟨⟨_, B2⟩, rfl⟩)
    obtain ⟨x, mx, z, mz, rfl⟩ := Subfield.mem_closure_iff.1 (this m)
    rw [Subring.closure_eq] at mx mz
    by_cases z0 : z = 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp [z0]⟩
    · exact ⟨z, mz, z0, by rwa [div_mul_cancel₀ _ z0]⟩
  obtain ⟨z, rfl⟩ := E.surjective a
  rw [show (((RingHom.snd _ _).comp B.subtype).comp E.symm.toRingHom) (E z) = z.1.2 from congrArg (fun z : B => z.1.2) (E.symm_apply_apply z)]
  obtain ⟨⟨z1, -⟩, K, fd, z2⟩ := B3 z.2
  refine ⟨fun c e => ?_, gr z z.2, ?_⟩
  · rw [fi (a₁ := z) (a₂ := ⟨_, B1 (pc ((vc c).symm.trans_le ((congrArg v e).symm.trans_le z1)))⟩) e]
    simp [j]
  · have l : adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n z.1.2) ≤ K := adjoin_le_iff.2 (by rintro _ ⟨n, rfl⟩; exact (z2 n).1)
    exact .of_injective (inclusion l).toLinearMap (inclusion_injective l)
end ProPGrothendieck.CurveTowers.U.M
