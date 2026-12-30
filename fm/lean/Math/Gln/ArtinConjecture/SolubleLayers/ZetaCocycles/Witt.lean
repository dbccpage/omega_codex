import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryExistence

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology Ultra IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

theorem isAlgClosed_of_roots {k : Type} [Field k] [CharP k p] (i : ∀ x : k, ∃ n > 0, x ^ p ^ n = x)
    (s : ∀ n, ¬ p ∣ n → (Polynomial.X ^ n - 1 : Polynomial k).Splits) : IsAlgClosed k := by
  let _ := ZMod.algebra k p
  have : Algebra.IsAlgebraic (ZMod p) k := ⟨fun x => (i x).elim fun n h =>
    ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) h.1.ne' hp.1.one_lt, by simp [h.2]⟩⟩
  refine .of_ringEquiv _ _ (RingEquiv.ofBijective (algebraMap k (AlgebraicClosure k)) ⟨RingHom.injective _, fun x => ?_⟩).symm
  rcases eq_or_ne x 0 with rfl | h
  · exact ⟨0, map_zero _⟩
  let E := IntermediateField.adjoin (ZMod p) {x}
  have := IntermediateField.adjoin.finiteDimensional (isIntegral_trans (R := ZMod p) x (Algebra.IsIntegral.isIntegral (R := k) x))
  have := @Fintype.ofFinite E (Module.finite_of_finite (ZMod p))
  have e : x ^ (Fintype.card E - 1) = 1 := congrArg Subtype.val
    (FiniteField.pow_card_sub_one_eq_one (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : E) (Subtype.coe_ne_coe.1 h))
  have nd : ¬ p ∣ Fintype.card E - 1 := by
    rw [← CharP.cast_eq_zero_iff E p, Nat.cast_pred Fintype.card_pos, FiniteField.cast_card_eq_zero]; simp
  exact (s _ nd).mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card) 1) (by simp [e])

namespace WittSubring

theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem isClosed : IsClosed (WittSubring p : Set ℂ_[p]) := Subring.isClosed_topologicalClosure _

instance : CompleteSpace (WittSubring p) := isClosed.completeSpace_coe

theorem norm_le_of_dvd {a b : WittSubring p} (h : a ∣ b) : ‖b.1‖ ≤ ‖a.1‖ := by
  obtain ⟨c, rfl⟩ := h
  exact (norm_mul a.1 c.1).trans_le (mul_le_of_le_one_right (norm_nonneg _) (wittSubring_le_integers c.2))

theorem not_isUnit {a : WittSubring p} (h : ‖a.1‖ < 1) : ¬ IsUnit a := fun u => h.not_ge (by simpa using norm_le_of_dvd (u.dvd (a := 1)))

theorem periodic₀ (x : WittSubring p) (h : x.1 ∈ Subring.closure {z : ℂ_[p] | ∃ n : ℕ, ¬ p ∣ n ∧ z ^ n = 1}) :
    ∃ n > 0, ∀ k, (p : WittSubring p) ∣ x - x ^ p ^ (n * k) := by
  have := CharP.quotient (WittSubring p) p (not_isUnit norm_p)
  let q := Ideal.Quotient.mk (Ideal.span {(p : WittSubring p)})
  suffices q x ∈ Function.periodicPts (frobenius _ p) from this.imp fun n h => ⟨h.1, fun k =>
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (by rw [map_pow, ← iterate_frobenius]; exact (h.2 |>.mul_const k).eq.symm))⟩
  obtain ⟨x, m⟩ := x
  have le : Subring.closure {z : ℂ_[p] | ∃ n : ℕ, ¬ p ∣ n ∧ z ^ n = 1} ≤ WittSubring p := Subring.le_topologicalClosure _
  dsimp only at h
  induction h using Subring.closure_induction with
  | mem x h =>
    obtain ⟨n, d, e⟩ := h
    refine ⟨n.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at d)), ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_frobenius, ← map_pow]
    exact congrArg q (Subtype.ext ((pow_eq_pow_of_modEq (Nat.ModEq.pow_totient (hp.1.coprime_iff_not_dvd.2 d)) e).trans (pow_one x)))
  | zero => exact ⟨1, one_pos, map_zero (frobenius _ p)⟩
  | one => exact ⟨1, one_pos, map_one (frobenius _ p)⟩
  | neg x hx i => exact (i (le hx)).imp fun n h => ⟨h.1, (iterate_map_neg _ _ (q ⟨x, le hx⟩)).trans (congrArg (-·) h.2)⟩
  | add x y hx hy i j =>
    obtain ⟨a, ha, i⟩ := i (le hx); obtain ⟨b, hb, j⟩ := j (le hy)
    exact ⟨a * b, mul_pos ha hb, (iterate_map_add _ _ (q ⟨x, le hx⟩) (q ⟨y, le hy⟩)).trans
      (congrArg₂ (· + ·) (i.mul_const b) (j.const_mul a))⟩
  | mul x y hx hy i j =>
    obtain ⟨a, ha, i⟩ := i (le hx); obtain ⟨b, hb, j⟩ := j (le hy)
    exact ⟨a * b, mul_pos ha hb, (iterate_map_mul _ _ (q ⟨x, le hx⟩) (q ⟨y, le hy⟩)).trans
      (congrArg₂ (· * ·) (i.mul_const b) (j.const_mul a))⟩

theorem dvd_iff {x : WittSubring p} : (p : WittSubring p) ∣ x ↔ ‖x.1‖ < 1 := by
  have ne : (p : ℂ_[p]) ≠ 0 := NeZero.ne _
  have c : IsClosed {x : ℂ_[p] | x / p ∈ WittSubring p} := isClosed.preimage (continuous_id.div_const _)
  refine ⟨fun h => (norm_le_of_dvd h).trans_lt norm_p, fun h => ⟨⟨x / p, ?_⟩, Subtype.ext (mul_div_cancel₀ _ ne).symm⟩⟩
  refine c.closure_subset_iff.2 ?_ (Metric.isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 h, x.2⟩)
  rintro y ⟨a, b⟩
  obtain ⟨n, hn, d⟩ := periodic₀ ⟨y, Subring.le_topologicalClosure _ b⟩ b
  have t := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.1 a)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_pow hn.ne' hp.1.one_lt))).const_sub y
  rw [sub_zero] at t
  refine c.mem_of_tendsto t (.of_forall fun k => (d k).elim fun z e => ?_)
  have e : y - y ^ p ^ (n * k) = p * z := congrArg Subtype.val e
  simp [← pow_mul, e, ne]

theorem periodic (x : WittSubring p) : ∃ n > 0, (p : WittSubring p) ∣ x - x ^ p ^ n := by
  obtain ⟨y, b, h⟩ := Metric.mem_closure_iff.1 x.2 1 one_pos
  lift y to WittSubring p using Subring.le_topologicalClosure _ b
  have d : (p : WittSubring p) ∣ x - y := dvd_iff.2 (by rwa [dist_eq_norm] at h)
  exact (periodic₀ y b).imp fun n k => ⟨k.1, by simpa using (d.add (k.2 1)).sub (d.trans (sub_dvd_pow_sub_pow x y (p ^ n)))⟩

theorem isUnit {x : WittSubring p} (h : ¬ (p : WittSubring p) ∣ x) : IsUnit x := by
  obtain ⟨n, hn, d⟩ := periodic x
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_pow hn.ne' hp.1.one_lt)
  rw [dvd_iff] at h
  rw [e, pow_succ' x (m + 1), ← mul_one_sub, dvd_iff, Subring.coe_mul, norm_mul, le_antisymm (wittSubring_le_integers x.2) (not_lt.1 h), one_mul] at d
  simpa using isUnit_one_sub_of_norm_lt_one (x := 1 - x ^ (m + 1)) d

theorem irreducible : Irreducible (p : WittSubring p) := ⟨not_isUnit norm_p, fun a b e => or_iff_not_imp_right.2 fun n => isUnit fun ⟨c, k⟩ =>
  n (isUnit_iff_exists_inv'.2 ⟨c, mul_left_cancel₀ (NeZero.ne (p : WittSubring p)) (by rw [← mul_assoc, ← k, ← e, mul_one])⟩)⟩

instance : IsDiscreteValuationRing (WittSubring p) := .ofHasUnitMulPowIrreducibleFactorization ⟨p, irreducible, fun {x} h => by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (show x.1 ≠ 0 by simpa)) (norm_p (p := p))
  have : FiniteMultiplicity (p : WittSubring p) x := ⟨n, fun d => hn.not_ge (by simpa using norm_le_of_dvd ((pow_dvd_pow _ n.le_succ).trans d))⟩
  obtain ⟨c, e, k⟩ := this.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, (isUnit k).unit, e.symm⟩⟩

theorem residue_p : (p : ResidueField (WittSubring p)) = 0 := (residue_eq_zero_iff (p : WittSubring p)).2 irreducible.1

instance : CharP (ResidueField (WittSubring p)) p := (CharP.charP_iff_prime_eq_zero hp.1).2 residue_p

instance : IsAlgClosed (ResidueField (WittSubring p)) := by
  refine isAlgClosed_of_roots (p := p) (residue_surjective.forall.2 fun x => (periodic x).imp fun n h => ⟨h.1, ?_⟩) fun n d => ?_
  · symm; simpa [sub_eq_zero] using map_dvd (residue _) h.2
  have : NeZero n := ⟨by rintro rfl; simp at d⟩
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] n
  lift ζ to WittSubring p using Subring.le_topologicalClosure _ (Subring.subset_closure ⟨n, d, h.pow_eq_one⟩)
  have : (Polynomial.X ^ n - 1 : Polynomial (WittSubring p)).Splits := by
    rw [Polynomial.X_pow_sub_one_eq_prod (NeZero.pos n) (IsPrimitiveRoot.coe_submonoidClass_iff.1 h)]
    exact .prod fun _ _ => .X_sub_C _
  simpa using this.map (residue _)

theorem exists_field : ∃ F : Subfield ℂ_[p], IsClosed (F : Set ℂ_[p]) ∧ WittSubring p ≤ F.toSubring ∧ ∀ z ∈ F, ‖z‖ ≤ 1 → z ∈ WittSubring p := by
  let F := Subfield.closure (WittSubring p : Set ℂ_[p])
  have le : WittSubring p ≤ F.toSubring := Subfield.subset_closure
  have k : ∀ z ∈ F, ‖z‖ ≤ 1 → z ∈ WittSubring p := fun z hz h => by
    rw [Subfield.mem_closure_iff, Subring.closure_eq] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    by_cases e : a / b = 0
    · simp [e]
    obtain ⟨a0, b0⟩ := div_ne_zero_iff.1 e
    obtain ⟨c, e⟩ : (⟨b, hb⟩ : WittSubring p) ∣ ⟨a, ha⟩ := (ValuationRing.dvd_total _ _).elim id fun ⟨c, e⟩ => e ▸ (isUnit (x := c) fun d => by
      rw [norm_div, div_le_one (norm_pos_iff.2 b0), show b = a * c from congrArg Subtype.val e, norm_mul] at h
      exact h.not_gt (mul_lt_of_lt_one_right (norm_pos_iff.2 a0) (dvd_iff.1 d))).mul_right_dvd.2 dvd_rfl
    simp [show a = b * c from congrArg Subtype.val e, b0]
  refine ⟨F, isClosed_of_closure_subset fun z hz => ?_, le, k⟩
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.1 hz 1 one_pos
  have : z - y ∈ closure (Metric.ball 0 1 ∩ (F : Set ℂ_[p])) := Metric.isOpen_ball.inter_closure
    ⟨by simpa [dist_eq_norm] using d, F.topologicalClosure.sub_mem hz (subset_closure hy)⟩
  simpa using F.add_mem (le (isClosed.closure_subset_iff.2 (fun x h => k x h.2 (mem_ball_zero_iff.1 h.1).le) this)) hy

end WittSubring

theorem exists_witt (R : Type) [CommRing R] [IsLocalRing R] [c : IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    (h : maximalIdeal R = .span {(p : R)}) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k p) (_ : IsAlgClosed k) (f : WittVector p k →+* R), Function.Surjective f := by
  have u : Fact ¬ IsUnit (p : R) := ⟨h.ge (Ideal.mem_span_singleton_self _)⟩
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp.1).2 ((residue_eq_zero_iff (p : R)).2 u.1)
  rw [h] at c
  have e : ResidueField R ≃+* ModP R p := Ideal.quotEquivOfEq h
  have : PerfectRing (ModP R p) p := ⟨by
    convert (e.symm.trans ((frobeniusEquiv _ p).trans e)).bijective; simp [frobenius_def]⟩
  have f : ResidueField R ≃+* PreTilt R p := e.trans (PerfectionMap.id p (ModP R p)).equiv
  exact ⟨ResidueField R, inferInstance, inferInstance, inferInstance, (WittVector.fontaineTheta R p).comp (WittVector.map f.toRingHom),
    (surjective_fontaineTheta (surjective_frobenius _ p)).comp (WittVector.map_surjective _ f.surjective)⟩

theorem isPrimitiveRoot_ζ (z : P.Roots p) (n) : IsPrimitiveRoot (z.ζ n) (p ^ n) := by
  suffices ∀ l, z.ζ n ^ l = 1 ↔ p ^ n ∣ l from ⟨(this _).2 dvd_rfl, fun l => (this l).1⟩
  intro l
  rw [P.Roots.ζ, ← Units.val_pow_eq_pow_val, Units.val_eq_one, ← map_pow, ← ofAdd_nsmul, z.ker, ← Int.natCast_dvd_natCast, Nat.cast_pow,
    ← Padic.norm_int_le_pow_iff_dvd, ← div_le_one (b := (p : ℝ) ^ (-n : ℤ)) (zpow_pos (Nat.cast_pos.2 hp.1.pos) _)]
  simp

theorem exists_roots (ζ : ℕ → ℂ_[p]) (h : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (s : ∀ n, ζ (n + 1) ^ p = ζ n) :
    ∃ z : P.Roots p, ∀ n, (z.ζ n : ℂ_[p]) = ζ n := by
  obtain ⟨z⟩ := P.Roots.nonempty (p := p)
  let f (x : ℚ_[p]) := algebraMap (PadicAlgCl p) ℂ_[p] (z.e (.ofAdd x))
  have cf : Continuous f := (continuous_algebraMap _ _).comp (Units.continuous_val.comp (z.e.continuous.comp continuous_ofAdd))
  have pw : ∀ x (n : ℕ), f x ^ n = f (n * x) := fun x n => by
    simp only [f, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
  have c : ∀ n, IsClosed {a : ℤ_[p] | f (a / p ^ n) = ζ n} := fun n =>
    isClosed_eq (cf.comp (continuous_subtype_val.div_const _)) continuous_const
  have ne : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {a : ℤ_[p] | f (a / p ^ n) = ζ n})
    (fun n a (e : _ = _) => by rw [Set.mem_setOf, ← s, ← e, pw]; exact congrArg f (by field_simp; ring))
    (fun n => by
      obtain ⟨i, -, e⟩ := ((isPrimitiveRoot_ζ z n).map_of_injective (algebraMap _ ℂ_[p]).injective).eq_pow_of_pow_eq_one (h n).1
      exact ⟨i, Eq.trans (congrArg f (by simp [div_eq_mul_inv])) ((pw _ i).symm.trans e)⟩) (c 0).isCompact c
  simp only [Set.mem_iInter, Set.mem_setOf] at ha
  have u : ‖a‖ = 1 := a.2.eq_of_not_lt fun lt => by
    obtain ⟨b, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd a).1 lt
    exact (h 1).ne_one (by simpa using hp.1.one_lt) (by simp [← ha 1, f, ne, (z.ker _).2 b.2])
  refine ⟨⟨z.e.comp ⟨(AddMonoidHom.mulLeft (a : ℚ_[p])).toMultiplicative, continuous_const_mul (a : ℚ_[p])⟩,
    fun x => (z.ker (a * x)).trans (by simp [u])⟩, fun n => Eq.trans (congrArg f (?_ : (a : ℚ_[p]) * _ = _)) (ha n)⟩
  simp [div_eq_mul_inv]

theorem exists_closure {K R : Type} [NormedField K] [CompleteSpace K] [IsAlgClosed K] [CharZero K] [IsUltrametricDist K] [CommRing R]
    (h : ‖(p : K)‖ < 1) (f : R →+* K) : ∃ (C : Subfield K) (j : R →+* C), CompleteSpace C ∧ IsAlgClosed C ∧ (∀ a, j a = f a) ∧
      Dense {c : C | IsAlgebraic j.range c} := by
  let A : Subfield K := { (Subalgebra.algebraicClosure f.range K).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv h }
  have : IsAlgClosed A := .of_exists_root _ fun P m i => by
    obtain ⟨x, e⟩ := IsAlgClosed.exists_eval₂_eq_zero A.subtype P (Polynomial.degree_pos_of_irreducible i).ne'
    have : IsIntegral (Subalgebra.algebraicClosure f.range K) x := ⟨P, m, e⟩
    lift x to A using this.trans_isAlgebraic f.range
    exact ⟨x, Subtype.ext ((Polynomial.eval₂_at_apply A.subtype x).symm.trans e)⟩
  let C := A.topologicalClosure
  have c : CompleteSpace C := A.isClosed_topologicalClosure.completeSpace_coe
  let i : A →+* C := Subfield.inclusion A.le_topologicalClosure
  have d : DenseRange i := (denseRange_inclusion_iff A.le_topologicalClosure).2 subset_rfl
  let j : R →+* C := f.codRestrict C fun a => A.le_topologicalClosure (isAlgebraic_algebraMap (A := K) (f.rangeRestrict a))
  refine ⟨C, j, c, ?_, fun _ => rfl, d.mono ?_⟩
  · let _ := i.toAlgebra
    let _ : NontriviallyNormedField C := .ofNormNeOne ⟨p, NeZero.ne _, h.ne⟩
    have : IsUltrametricDist C := ⟨fun a b c => dist_triangle_max a.1 b.1 c.1⟩
    exact IsAlgClosed.of_denseRange (K := A) (L := C) d
  · rintro _ ⟨x, rfl⟩
    exact IsAlgebraic.of_ringHom_of_comp_eq (a := i x) (C.subtype.restrict j.range f.range fun _ ⟨a, e⟩ => ⟨a, congrArg Subtype.val e⟩)
      C.subtype x.2 (by rintro ⟨_, a, rfl⟩; exact ⟨⟨_, a, rfl⟩, rfl⟩) Subtype.val_injective rfl

theorem nonempty_coeffs (B : Base p) : Nonempty (Coeffs B) := by
  obtain ⟨k, _, _, _, θ, hθ⟩ := exists_witt (p := p) (UltraRing (WittSubring p))
    (by rw [(UltraRing.irreducible (WittSubring.irreducible (p := p))).maximalIdeal_eq, map_natCast])
  obtain ⟨x, hx, -⟩ := UltraRing.exists_toUltra (fun _ => (WittSubring p).subtype) (WittSubring.norm_p (p := p)) (fun _ a => wittSubring_le_integers a.2)
    fun _ a ha => WittSubring.norm_le_of_dvd (of_not_not (mt WittSubring.isUnit ha))
  obtain ⟨C, j, _, _, ej, d⟩ := exists_closure (norm_p_lt_one' (p := p)) (x.comp θ)
  have rj : ∀ z, (∃ a, (j a).1 = z) ↔ ∃ c : ℕ → WittSubring p, HasLim (fun m => (c m : ℂ_[p])) z := fun z => by
    simp only [ej]
    exact (hθ.exists (p := (x · = z))).symm.trans (UltraRing.mk_surjective.exists.trans
      (exists_congr fun c => ⟨fun e => e ▸ hx c, (hx c).unique⟩))
  let i := (algebraMap ℂ_[p] (Ultra ℂ_[p])).comp (algebraMap (PadicAlgCl p) _)
  have zp : ∀ a : ℤ_[p], i (algebraMap ℚ_[p] _ a) ∈ C := fun a =>
    ((rj (i (algebraMap ℚ_[p] _ a))).2 ⟨fun _ => ⟨_, algebraMap_mem_wittSubring a⟩, HasLim.const _⟩).elim fun b e => e ▸ (j b).2
  let q := (i.comp (algebraMap ℚ_[p] _)).codRestrict C fun a => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) a
    rw [map_div₀]; exact div_mem (zp a) (zp b)
  have mem : ∀ a, i a ∈ C := fun a => by
    obtain ⟨P, ne, e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a
    obtain ⟨c, e⟩ := (IsAlgClosed.splits (P.map q)).mem_range_of_isRoot (Polynomial.map_ne_zero ne) (i := C.subtype) (x := i a) <| by
      rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
      exact (P.hom_eval₂ (algebraMap ℚ_[p] _) i a).symm.trans ((congrArg i e).trans i.map_zero)
    exact e ▸ c.2
  let _ : NormedAlgebra (PadicAlgCl p) C :=
    { toAlgebra := (i.codRestrict C mem).toAlgebra
      norm_smul_le := fun a c => ((norm_mul (i a) c.1).trans (congrArg (· * _) ((norm_const _).trans (norm_algebraMap' ℂ_[p] a)))).le }
  obtain ⟨z, hz⟩ := exists_roots (fun n => B.ι (Complex.exp (2 * Real.pi * Complex.I / p ^ n)))
    (fun n => by simpa using (Complex.isPrimitiveRoot_exp (p ^ n) (NeZero.ne _)).map_of_injective B.ι.injective) fun n => by
      have : (p : ℂ) ≠ 0 := NeZero.ne _
      rw [← map_pow, ← Complex.exp_nat_mul]; congr 2; field_simp; ring
  obtain ⟨bd, rfl, e⟩ := P.Boundary.exists z k j
    (fun a => ((rj _).1 ⟨a, rfl⟩).elim fun c h => h.norm_le (.of_forall fun m => wittSubring_le_integers (c m).2)) d
  exact ⟨⟨C, bd, C.subtype, fun _ => rfl, fun _ => rfl, fun z => Iff.trans
    (by simpa only [RingHom.mem_range, exists_exists_eq_and, Subfield.subtype_apply] using
      iff_of_eq (congrArg (fun S : Subring C => ∃ c ∈ S, c.1 = z) e)) (rj z), hz⟩⟩

end ArtinSoluble.Z
