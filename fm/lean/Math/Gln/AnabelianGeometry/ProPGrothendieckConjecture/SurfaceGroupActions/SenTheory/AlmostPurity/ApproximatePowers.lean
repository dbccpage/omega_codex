import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Representatives
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Main

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {N : Type} [Field N] (w : Valuation N NNReal) (p : ℕ) [Fact p.Prime]
theorem exists_addValuation_eq_neg_logb : ∃ v : AddValuation N (WithTop ℝ), (∀ x y, v x ≤ v y ↔ w y ≤ w x) ∧ ∀ x, x ≠ 0 → v x = (-Real.logb p (w x) : ℝ) := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let f : N → WithTop ℝ := fun z => if z = 0 then ⊤ else (-Real.logb p (w z) : ℝ)
  have pos : ∀ x, x ≠ 0 → (0 : ℝ) < w x := fun x hx => by exact_mod_cast (w.pos_iff).2 hx
  have h : ∀ x y, f x ≤ f y ↔ w y ≤ w x := fun x y => by
    by_cases hy : y = 0
    · simp [f, hy]
    by_cases hx : x = 0
    · simp [f, hx, hy]
    simp only [f, hx, hy, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    rw [Real.logb_le_logb hp (pos _ hy) (pos _ hx), NNReal.coe_le_coe]
  refine ⟨AddValuation.of f (by simp [f]) (by simp [f]) (fun a b => ?_) fun a b => ?_, h, fun x hx => if_neg hx⟩
  · rw [min_le_iff, h, h]; exact le_max_iff.1 (w.map_add a b)
  · by_cases ha : a = 0
    · simp [f, ha]
    by_cases hb : b = 0
    · simp [f, hb]
    simp only [f, ha, hb, mul_ne_zero ha hb, if_false, map_mul, NNReal.coe_mul]
    rw [Real.logb_mul (pos _ ha).ne' (pos _ hb).ne', neg_add, WithTop.coe_add]
theorem norm_prime_Qb_eq_inv : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p]
theorem nnnorm_prime_lt_one₂ : ‖(p : Qb p)‖₊ < 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← NNReal.coe_lt_coe, coe_nnnorm, norm_prime_Qb_eq_inv]; exact inv_lt_one_of_one_lt₀ hp
theorem exists_neg_logb_norm_eq_rat (q : ℚ) : ∃ a : Qb p, a ≠ 0 ∧ -Real.logb p ‖a‖ = q := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((p : Qb p) ^ q.num) q.den_pos
  refine ⟨a, fun h => ?_, ?_⟩
  · rw [h, zero_pow q.den_ne_zero] at ha; exact zpow_ne_zero _ p0 ha.symm
  have h := congrArg (fun x : Qb p => Real.logb p ‖x‖) ha
  simp only [norm_pow, norm_zpow, norm_prime_Qb_eq_inv, Real.logb, Real.log_pow, Real.log_zpow, Real.log_inv] at h
  have l := (Real.log_pos hp).ne'
  have d : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  rw [Rat.cast_def, Real.logb]
  field_simp at h ⊢
  linarith
theorem frobenius_valuation_add_pow_sub_pow_sub_pow_le (x y : N) : w ((x + y) ^ p - x ^ p - y ^ p) ≤ max (w x) (w y) ^ p * w p := by
  wlog h : w y ≤ w x
  · rw [max_comm, add_comm, sub_right_comm]; exact this w p y x (le_of_not_ge h)
  have hp := (Fact.out : p.Prime)
  by_cases hx : x = 0
  · simp [hx, hp.ne_zero]
  have x0 : 0 < w x := w.pos_iff.2 hx
  have m : y / x ∈ w.integer := by
    show w (y / x) ≤ 1
    rw [map_div₀]; exact div_le_one_of_le₀ h zero_le
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : w.integer) ⟨_, m⟩
  have e : (1 + y / x) ^ p = 1 ^ p + (y / x) ^ p + p * 1 * (y / x) * (r : N) := by simpa using congrArg w.integer.subtype hr
  have e2 : (x + y) ^ p - x ^ p - y ^ p = x ^ p * p * (y / x * r) := by
    have a : x + y = x * (1 + y / x) := by field_simp
    have b : y ^ p = x ^ p * (y / x) ^ p := by rw [← mul_pow, mul_div_cancel₀ _ hx]
    rw [a, mul_pow, e, b]; ring
  rw [e2, map_mul, map_mul, map_pow, max_eq_left h]
  exact mul_le_of_le_one_right zero_le (mul_mem m r.2 : w _ ≤ 1)
def isApproxPthPower₂ (F : Set N) (f : N) : Prop := (∃ a : Qb p, w f = ‖a‖₊) ∧ ∃ y ∈ F, w (f - y ^ p) ≤ w f * ‖(p : Qb p)‖₊
variable {w p}
theorem valuation_eq_of_sub_le_mul_norm_prime {f g : N} (h : w (f - g) ≤ w f * ‖(p : Qb p)‖₊) : w g = w f := by
  by_cases hf : f = 0
  · simpa [hf] using h
  exact w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact h.trans_lt (mul_lt_of_lt_one_right (w.pos_iff.2 hf) (nnnorm_prime_lt_one₂ p)))
theorem isApproxPthPower_mul₂ {F : Subfield N} {f g : N} (a : isApproxPthPower₂ w p F f) (b : isApproxPthPower₂ w p F g) : isApproxPthPower₂ w p F (f * g) := by
  obtain ⟨⟨a, ha⟩, y, hy, h⟩ := a
  obtain ⟨⟨b, hb⟩, z, hz, k⟩ := b
  refine ⟨⟨a * b, by rw [map_mul, ha, hb, nnnorm_mul]⟩, y * z, F.mul_mem hy hz, ?_⟩
  rw [show f * g - (y * z) ^ p = (f - y ^ p) * g + y ^ p * (g - z ^ p) by ring]
  refine w.map_add_le ?_ ?_
  · rw [map_mul, map_mul, mul_right_comm]; gcongr
  · rw [map_mul, map_mul, valuation_eq_of_sub_le_mul_norm_prime h, mul_assoc]; gcongr
theorem isApproxPthPower_inv {F : Subfield N} {f : N} (a : isApproxPthPower₂ w p F f) : isApproxPthPower₂ w p F f⁻¹ := by
  by_cases hf : f = 0
  · simpa [hf] using a
  obtain ⟨⟨a, ha⟩, y, hy, h⟩ := a
  refine ⟨⟨a⁻¹, by rw [map_inv₀, ha, nnnorm_inv]⟩, y⁻¹, F.inv_mem hy, ?_⟩
  have e := valuation_eq_of_sub_le_mul_norm_prime h
  have f0 : w f ≠ 0 := w.ne_zero_iff.2 hf
  have y0 : y ^ p ≠ 0 := w.ne_zero_iff.1 (e ▸ f0)
  rw [inv_pow, inv_sub_inv hf y0, map_div₀, map_mul, e, w.map_sub_swap, map_inv₀]
  calc _ ≤ w f * ‖(p : Qb p)‖₊ / (w f * w f) := by gcongr
    _ = _ := by field_simp
end
theorem isApproxPthPower_of_mem_tower {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X) (ku : KummerTowerGroup) (hp : p ≠ 2) {w} (hw : c.LiesOverEnd w) (F : IntermediateField ℚ_[p] X.Ω) (hF : F = adjoin ℚ_[p] (Set.range c.τ ∪ X.ConstantField₃)) :
    ∀ f ∈ F, isApproxPthPower₂ w p F.toSubfield f := by
  have pp := (Fact.out : p.Prime)
  have hc : ∀ a, X.c a ∈ F := fun a => hF ▸ subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have ht : ∀ a, c.τ a ∈ F := fun a => hF ▸ subset_adjoin _ _ (.inl ⟨a, rfl⟩)
  have g1 : ∀ a, isApproxPthPower₂ w p F.toSubfield (X.c a) := fun a => by
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a pp.pos
    exact ⟨⟨_, hw.1 _⟩, X.c b, hc b, by simp⟩
  have g2 : ∀ m a, isApproxPthPower₂ w p F.toSubfield (c.τ m + X.c a) := fun m a => by
    obtain ⟨c', h1, -, -, -, -, h2⟩ := (ku p X hp c).2.2.2 m
    obtain ⟨-, b, -, -, h⟩ : c'.LiesOverEnd w := h2 ▸ hw
    rw [h1, zero_add] at h
    have h0 : w (c.τ m) = ‖b‖₊ := by simpa using h 0
    have ha : w (c.τ m + X.c a) = max ‖b‖₊ ‖a‖₊ := by simpa using h (-a)
    obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a pp.pos
    refine ⟨by rw [ha]; exact (max_choice _ _).elim (fun e => ⟨_, e⟩) fun e => ⟨_, e⟩, c.τ (m + 1) + X.c α, add_mem (ht _) (hc _), ?_⟩
    have := frobenius_valuation_add_pow_sub_pow_sub_pow_le w p (c.τ (m + 1)) (X.c α)
    rw [sub_sub, w.map_sub_swap, c.rt, ← map_pow, (pow_left_mono p).map_max] at this
    simp only [← map_pow, c.rt] at this
    rwa [h0, hw.1, ← map_natCast X.c, hw.1, ← ha] at this
  have g3 : ∀ m (r : (Qb p)[X]), isApproxPthPower₂ w p F.toSubfield (aeval (c.τ m) r) := fun m r => by
    refine Submonoid.closure_induction (motive := fun r _ => isApproxPthPower₂ w p F.toSubfield (aeval (c.τ m) r)) ?_ ?_ ?_ (IsAlgClosed.splits r)
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · rw [aeval_C]; exact g1 a
      · rw [map_add, aeval_C, aeval_X]; exact g2 m a
    · simpa using g1 1
    · intro x y _ _ h k; rw [map_mul]; exact isApproxPthPower_mul₂ h k
  have mono : Monotone fun m => (Qb p)⟮c.τ m⟯ := monotone_nat_of_le_succ fun m =>
    adjoin_simple_le_iff.2 (c.rt m ▸ pow_mem (mem_adjoin_simple_self _ _) _)
  intro f hf
  rw [hF, ← mem_adjoin_Qb_iff_mem_adjoin_union_Cs] at hf
  obtain ⟨m, hm⟩ : ∃ m, f ∈ (Qb p)⟮c.τ m⟯ := by
    induction hf using adjoin_induction with
    | mem x hx => obtain ⟨m, rfl⟩ := hx; exact ⟨m, mem_adjoin_simple_self _ _⟩
    | algebraMap x => exact ⟨0, IntermediateField.algebraMap_mem _ _⟩
    | add x y _ _ h k => obtain ⟨m, h⟩ := h; obtain ⟨n, k⟩ := k; exact ⟨max m n, add_mem (mono (le_max_left _ _) h) (mono (le_max_right _ _) k)⟩
    | inv x _ h => exact h.imp fun _ => inv_mem
    | mul x y _ _ h k => obtain ⟨m, h⟩ := h; obtain ⟨n, k⟩ := k; exact ⟨max m n, mul_mem (mono (le_max_left _ _) h) (mono (le_max_right _ _) k)⟩
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hm
  rw [div_eq_mul_inv]; exact isApproxPthPower_mul₂ (g3 m r) (isApproxPthPower_inv (g3 m s))
open AbsoluteGrothendieck.GaussFields.AlmostPurity₂ in
theorem exists_inertia_separating_sum (gaa : GAa) {p : ℕ} [Fact p.Prime] {F N : Type} [Field F] [Field N] [CharZero N] [Algebra F N] [FiniteDimensional F N] [IsGalois F N] (w : Valuation N NNReal)
    (k : Qb p →+* N) (hk : ∀ a, k a ∈ Set.range (algebraMap F N)) (hw : ∀ a, w (k a) = ‖a‖₊) (hP : ∀ f : F, isApproxPthPower₂ w p (Set.range (algebraMap F N)) (algebraMap F N f)) {M : NNReal} (hM : 1 < M) :
    ∃ (n : ℕ) (a b : Fin n → N), (∀ i, w (a i) ≤ M ∧ w (b i) ≤ 1) ∧ ∀ s : N ≃ₐ[F] N, (∀ y, w y ≤ 1 → w (s y - y) < 1) → (s = 1 → ∑ i, a i * s (b i) = 1) ∧ (s ≠ 1 → ∑ i, a i * s (b i) = 0) := by
  have pp := (Fact.out : p.Prime)
  have hp : (1 : ℝ) < p := by exact_mod_cast pp.one_lt
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  obtain ⟨v, h1, h2⟩ := exists_addValuation_eq_neg_logb w p
  have h3 : ∀ x y, v x = v y ↔ w x = w y := fun x y => by rw [le_antisymm_iff, h1, h1, le_antisymm_iff, and_comm]
  have h0 : ∀ x, 0 ≤ v x ↔ w x ≤ 1 := fun x => by rw [← v.map_one, h1, map_one]
  have wp : w p = ‖(p : Qb p)‖₊ := by rw [← map_natCast k, hw]
  have vp : v p = (1 : ℝ) := by rw [h2 _ (Nat.cast_ne_zero.2 pp.ne_zero), wp, coe_nnnorm, norm_prime_Qb_eq_inv, Real.logb_inv, Real.logb_self_eq_one hp, neg_neg]
  let D : Subgroup (N ≃ₐ[F] N) := { carrier := {s | ∀ y, w (s y) = w y}, one_mem' := fun _ => rfl
                                    mul_mem' := fun {s t} a b y => (a (t y)).trans (b y)
                                    inv_mem' := fun {s} a y => (a _).symm.trans (congrArg w (s.apply_symm_apply y)) }
  let K : Subfield N := (fixedField D).toSubfield
  have : IsGalois K N := inferInstanceAs (IsGalois (fixedField D) N)
  have : FiniteDimensional K N := inferInstanceAs (FiniteDimensional (fixedField D) N)
  have hFK : ∀ x ∈ Set.range (algebraMap F N), x ∈ K := by rintro _ ⟨f, rfl⟩; exact (fixedField D).algebraMap_mem f
  have hK : ∀ x ∈ K, x ≠ 0 → isApproxPthPower₂ w p K x := fun x hx x0 => by
    obtain ⟨u, hu⟩ := hk (p : Qb p)⁻¹
    obtain ⟨f, hf⟩ := gaa F N w x ⟨u, by rw [hu, hw, nnnorm_inv]; exact (one_lt_inv₀ (nnnorm_pos.2 p0)).2 (nnnorm_prime_lt_one₂ p)⟩ (fun s hs => hx ⟨s, hs⟩) (w x * ‖(p : Qb p)‖₊)
      (mul_pos (w.pos_iff.2 x0) (nnnorm_pos.2 p0))
    obtain ⟨a, y, hy, h⟩ := hP f
    rw [valuation_eq_of_sub_le_mul_norm_prime hf.le] at a h
    refine ⟨a, y, hFK y hy, ?_⟩
    rw [← sub_add_sub_cancel x (algebraMap F N f)]
    exact w.map_add_le hf.le h
  refine And.elim (fun P' Q => ?_) <| almostPurity_holds N p v k.fieldRange K ⟨?_, ?_, fun q => ?_, vp⟩ ?_ (fun s z => ?_) ⟨fun x hx x0 => ?_, 1, one_pos, fun x hx h => ?_⟩
  · have M0 : (1 : ℝ) < M := by exact_mod_cast hM
    obtain ⟨c, -, hc, n, a, b, hab, h⟩ := Q _ (Real.logb_pos hp M0)
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have wc : (0 : ℝ) < w c := by exact_mod_cast w.pos_iff.2 c0
    rw [h2 c c0, WithTop.coe_lt_coe, ← Real.logb_inv, Real.logb_lt_logb_iff hp (inv_pos.2 wc) (one_pos.trans M0)] at hc
    refine ⟨n, fun i => c⁻¹ * a i, b, fun i => ⟨?_, (h0 _).1 (hab i).2⟩, fun s hs => ?_⟩
    · rw [map_mul, map_inv₀]
      exact (mul_le_of_le_one_right zero_le ((h0 _).1 (hab i).1)).trans (by exact_mod_cast hc.le)
    have sD : s ∈ D := fun y => by
      by_cases y0 : y = 0
      · simp [y0]
      obtain ⟨_, ⟨a, rfl⟩, e⟩ := P'.1 y trivial y0
      rw [h3] at e
      obtain ⟨u, hu⟩ := hk a
      have a0 : w y ≠ 0 := w.ne_zero_iff.2 y0
      have e1 : w (y / k a) = 1 := by rw [map_div₀, e, div_self a0]
      have := w.map_eq_of_sub_lt ((hs _ e1.le).trans_eq e1.symm)
      rwa [e1, map_div₀, ← hu, s.commutes, hu, map_div₀, e, div_eq_one_iff_eq a0] at this
    let t : N ≃ₐ[K] N := { s.toRingEquiv with commutes' := fun x => x.2 ⟨s, sD⟩ }
    have e : ∑ i, c⁻¹ * a i * s (b i) = c⁻¹ * ∑ i, a i * t (b i) := by simp only [Finset.mul_sum, mul_assoc]; rfl
    have e' : t = 1 ↔ s = 1 := by rw [AlgEquiv.ext_iff, AlgEquiv.ext_iff]; rfl
    rw [e, h t trivial]
    exact ⟨fun m => by rw [if_pos (e'.2 m), inv_mul_cancel₀ c0], fun m => by rw [if_neg (mt e'.1 m), mul_zero]⟩
  · rintro _ ⟨a, rfl⟩ n hn
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hn
    exact ⟨k b, ⟨b, rfl⟩, (map_pow _ _ _).symm⟩
  · have : NeZero (p : Qb p) := ⟨p0⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
    exact ⟨k z, ⟨z, rfl⟩, hz.map_of_injective k.injective⟩
  · obtain ⟨a, a0, ha⟩ := exists_neg_logb_norm_eq_rat p q
    exact ⟨k a, ⟨a, rfl⟩, by rw [h2 _ ((map_ne_zero k).2 a0), hw, coe_nnnorm, ha]⟩
  · rintro _ ⟨a, rfl⟩; exact hFK _ (hk a)
  · let t : N ≃ₐ[F] N := { s.toRingEquiv with commutes' := fun x => s.commutes ⟨_, hFK _ ⟨x, rfl⟩⟩ }
    have : t ∈ D := by
      rw [← fixingSubgroup_fixedField D, IntermediateField.mem_fixingSubgroup_iff]
      exact fun x hx => s.commutes ⟨x, hx⟩
    exact (h3 _ _).2 (this z)
  · obtain ⟨⟨a, ha⟩, -⟩ := hK x hx x0
    exact ⟨k a, ⟨a, rfl⟩, by rw [h3, hw, ha]⟩
  · by_cases x0 : x = 0
    · exact ⟨0, K.zero_mem, by simp, by simp [x0, pp.ne_zero]⟩
    obtain ⟨-, y, hy, e⟩ := hK x hx x0
    rw [h0] at h
    refine ⟨y, hy, (h0 _).2 ?_, ?_⟩
    · rwa [← valuation_eq_of_sub_le_mul_norm_prime e, map_pow, pow_le_one_iff_of_nonneg zero_le pp.ne_zero] at h
    · rw [← vp, h1, wp]; exact e.trans (mul_le_of_le_one_left zero_le h)
theorem geometricTowerGroupStatement_of_kummerTowerGroup : PlaceValuesAndConjugacy → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → GAa → GeometricTowerGroupStatement := by
  intro ev ku _ _ gaa p _ X hp c w hw I S M hI hS hM
  have := charZero_ambientField (X := X)
  obtain ⟨F, hF⟩ : ∃ F, F = adjoin ℚ_[p] (Set.range c.τ ∪ X.ConstantField₃) := ⟨_, rfl⟩
  have hc : ∀ a, X.c a ∈ F := fun a => hF ▸ subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have ht : c.τ 0 ∈ F := hF ▸ subset_adjoin _ _ (.inl ⟨0, rfl⟩)
  have hg : X.PointwiseFixingSubgroup F = c.GeometricTowerGroup := hF ▸ Fx_adjoin_eq _
  have le : c.GeometricTowerGroup ≤ c.G := (tower_Hg_le_H c).trans (tower_H_le_G c)
  have := finiteDimensional_adjoin_of_finite ev hp c.tr ht hS.1
  have := isGalois_adjoin_of_Fx_stable ev hp c.tr ht fun s hs => hS.2 s (le (hg ▸ hs))
  obtain ⟨n, a, b, hab, h⟩ := exists_inertia_separating_sum (p := p) (F := F) (N := adjoin F S) gaa (w.comap (adjoin F S).val.toRingHom)
    ((algebraMap F _).comp (X.c.codRestrict F hc)) (fun a => ⟨_, rfl⟩) hw.1 (fun f => by
      obtain ⟨h, y, hy, e⟩ := isApproxPthPower_of_mem_tower c ku hp hw F hF f f.2
      exact ⟨h, _, ⟨⟨y, hy⟩, rfl⟩, e⟩) hM
  have IF : ∀ s ∈ I, s ∈ X.PointwiseFixingSubgroup F := fun s hs => hg ▸ ((hI s).1 hs).1
  have := finiteIndex_Fx_subgroupOf ev hp c.tr (J := I) (fun s hs => le ((hI s).1 hs).1) hS.1
  have fx : ∀ s ∈ I, s ∈ X.PointwiseFixingSubgroup S ↔ ∀ y : adjoin F S, s y = y := fun s hs => by
    rw [mem_pointwiseFixer_iff]
    exact (mem_fixingSubgroup_adjoin_iff S ((galEquivFixingSubgroup F).symm ⟨s, IF s hs⟩)).symm
  have e := eq_sum_mul_trc_of_dual_pair (H := I) (N := X.PointwiseFixingSubgroup S) (x := (1 : X.Ω)) (a := fun i => (b i : X.Ω)) (b := fun i => (a i : X.Ω)) (fun s hs => by
    let t := ((galEquivFixingSubgroup F).symm ⟨s, IF s hs⟩).restrictNormal (adjoin F S)
    have e : ∀ y, (t y : X.Ω) = s y := fun y => AlgEquiv.restrictNormal_commutes _ _ y
    have e1 : s ∈ X.PointwiseFixingSubgroup S ↔ t = 1 := by
      rw [fx s hs, AlgEquiv.ext_iff]
      exact forall_congr' fun y => by rw [← e, Subtype.ext_iff]; rfl
    have e2 : ∑ i, (a i : X.Ω) * s • (b i : X.Ω) = (adjoin F S).val (∑ i, a i * t (b i)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; exact congrArg _ (e _).symm
    obtain ⟨u, v⟩ := h t fun y hy => by
      have := ((hI s).1 hs).2 y hy
      rw [← e] at this; exact this
    rw [e2, e1]
    exact ⟨fun m => by rw [u m, map_one], fun m => by rw [v m, map_zero]⟩) fun s _ => smul_one s
  simp only [mul_one] at e
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ w (a i * trc I (X.PointwiseFixingSubgroup S) (b i : X.Ω)) := by
    by_contra! hh
    have := w.map_sum_lt one_ne_zero (s := Finset.univ) fun i _ => hh i
    rw [← e, map_one] at this
    exact lt_irrefl _ this
  have fb : ∀ s ∈ I ⊓ X.PointwiseFixingSubgroup S, s • (b i : X.Ω) = b i := fun s hs => (fx s hs.1).1 hs.2 _
  generalize hy : trc I (X.PointwiseFixingSubgroup S) (b i : X.Ω) = y at hi
  have y0 : y ≠ 0 := by rintro rfl; simp at hi
  have fy : ∀ s ∈ I, s • y⁻¹ = y⁻¹ := fun s hs => by rw [smul_inv'', ← hy, smul_trc_eq_of_mem fb hs]
  refine ⟨y⁻¹ * b i, ⟨fun s hs => by rw [smul_mul', fy s hs.1, fb s hs], ?_⟩, ?_⟩
  · exact (trc_mul_left_of_fixed fy).trans (by rw [hy, inv_mul_cancel₀ y0])
  · rw [map_mul] at hi ⊢
    rw [map_inv₀]
    refine (mul_le_of_le_one_right zero_le (hab i).2).trans (le_trans ?_ (hab i).1)
    exact (inv_le_iff_one_le_mul₀ (w.pos_iff.2 y0)).2 hi
end ProPGrothendieck.SenTheoryCharts
