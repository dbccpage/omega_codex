import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Topology Ultra
variable {F : Type} [NormedField F] {R : Subring F} {π : F}

variable (R π) in
structure IsClosedDiscreteValuationRing : Prop where
  mem : π ∈ R
  ne : π ≠ 0
  lt : ‖π‖ < 1
  le : ∀ x ∈ R, ‖x‖ ≤ 1
  closed : IsClosed (R : Set F)
  alt : ∀ x ∈ R, ∃ y ∈ R, x = π * y ∨ x * y = 1

namespace IsClosedDiscreteValuationRing
section
variable (h : IsClosedDiscreteValuationRing R π) {a b : R}
include h
theorem norm_dvd : a ∣ b → ‖b.1‖ ≤ ‖a.1‖ := by rintro ⟨c, rfl⟩; exact (norm_mul_le_of_le (le_refl ‖a.1‖) (h.le _ c.2)).trans (mul_one _).le
theorem nonunit (l : ‖a.1‖ < 1) : ¬ IsUnit a := fun u => l.not_ge (by simpa using h.norm_dvd (b := 1) u.dvd)
theorem unit (n : ¬ ⟨π, h.mem⟩ ∣ a) : IsUnit a :=
  let ⟨y, m, e⟩ := h.alt _ a.2; isUnit_iff_exists_inv.2 ⟨⟨y, m⟩, Subtype.ext (e.resolve_left fun e => n ⟨⟨y, m⟩, Subtype.ext e⟩)⟩
theorem irr : Irreducible (⟨π, h.mem⟩ : R) := ⟨h.nonunit h.lt, fun _ _ e => (not_and_or.1 fun k =>
  (mul_lt_of_lt_one_left (norm_pos_iff.2 h.ne) h.lt).not_ge (by simpa using h.norm_dvd ((mul_dvd_mul k.1 k.2).trans e.symm.dvd))).imp h.unit h.unit⟩
theorem isDiscreteValuationRing₂ : IsDiscreteValuationRing R := .ofHasUnitMulPowIrreducibleFactorization ⟨_, h.irr, fun {x} x0 => by
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (show x.1 ≠ 0 by simpa)) h.lt
  have : FiniteMultiplicity ⟨π, h.mem⟩ x := ⟨n, fun d => l.not_ge (by simpa using h.norm_dvd ((pow_dvd_pow _ n.le_succ).trans d))⟩
  obtain ⟨c, e, k⟩ := this.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, (h.unit k).unit, e.symm⟩⟩
theorem dvd_iff : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := by
  have := h.isDiscreteValuationRing₂
  refine ⟨h.norm_dvd, fun l => (ValuationRing.dvd_total a b).elim id ?_⟩
  rintro ⟨c, rfl⟩
  obtain rfl | b0 := eq_or_ne b 0; simp
  exact (h.unit (a := c) fun d => l.not_gt ((norm_mul b.1 c.1).trans_lt (mul_lt_of_lt_one_right (by simpa) ((h.norm_dvd d).trans_lt h.lt)))).mul_right_dvd.2 dvd_rfl
theorem mem_pow [IsDiscreteValuationRing R] {n : ℕ} : a ∈ maximalIdeal R ^ n ↔ ‖a.1‖ ≤ ‖π‖ ^ n := by
  rw [h.irr.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, h.dvd_iff]; simp
theorem point [IsDiscreteValuationRing R] : ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k, ∀ a ∈ maximalIdeal R ^ k, ‖R.subtype a‖ ≤ M * ρ ^ k :=
  ⟨1, _, norm_nonneg _, h.lt, fun _ _ m => (h.mem_pow.1 m).trans (one_mul _).ge⟩
theorem complete [IsDiscreteValuationRing R] [CompleteSpace F] : IsAdicComplete (maximalIdeal R) R := by
  have key (n : ℕ) (x y : R) : x ≡ y [SMOD (maximalIdeal R ^ n • ⊤ : Submodule R R)] ↔ dist x y ≤ ‖π‖ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, h.mem_pow, dist_eq_norm]; rfl
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h.lt
  have : CompleteSpace R := h.closed.completeSpace_coe
  refine { haus' := fun x hx => dist_le_zero.1 (ge_of_tendsto' t fun n => (key n _ _).1 (hx n)), prec' := fun f hf => ?_ }
  simp only [key] at hf ⊢
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ (fun _ _ => hf) t)
  exact ⟨l, fun n => le_of_tendsto (tendsto_const_nhds.dist hl) ((eventually_ge_atTop n).mono fun _ => hf)⟩

theorem ultra {W : Subring (Ultra F)} (e : ∀ z, z ∈ W ↔ ∃ a : ℕ → F, (∀ m, a m ∈ R) ∧ HasLim a z) : IsClosedDiscreteValuationRing W (algebraMap F _ π) := by
  refine ⟨(e _).2 ⟨_, fun _ => h.mem, .const π⟩, (map_ne_zero _).2 h.ne, (norm_const π).trans_lt h.lt,
    fun z m => let ⟨a, k, l⟩ := (e z).1 m; l.norm_le (.of_forall fun m => h.le _ (k m)), isClosed_of_closure_subset fun z m => ?_, fun z m => ?_⟩
  · obtain ⟨c, lc⟩ := exists_seq z
    have : ∀ n : ℕ, ∃ a : ℕ → F, (∀ m, a m ∈ R) ∧ ∀ᶠ m in hyperfilter ℕ, ‖a m - c m‖ < 1 / (n + 1) := fun n => by
      obtain ⟨y, k, l⟩ := Metric.mem_closure_iff.1 m _ (Nat.one_div_pos_of_nat (n := n))
      exact ((e y).1 k).imp fun a k => ⟨k.1, (k.2.sub lc).eventually_lt (by rwa [← dist_eq_norm'])⟩
    choose a k l using this
    obtain ⟨N, l⟩ := exists_diag l
    have t : Tendsto N (hyperfilter ℕ) atTop := tendsto_atTop.2 fun n => (l n).mono fun _ h => h.1
    exact (e z).2 ⟨fun m => a (N m) m, fun _ => k _ _, lc.of_sub (squeeze_zero_norm' ((l 0).mono fun _ h => h.2.le) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t))⟩
  obtain ⟨a, k, l⟩ := (e z).1 m
  choose b k o using fun m => h.alt _ (k m)
  obtain ⟨y, ly⟩ := exists_hasLim (.of_forall fun m => h.le _ (k m))
  exact ⟨y, (e y).2 ⟨b, k, ly⟩, (Ultrafilter.eventually_or.1 (.of_forall o)).imp (fun q => (l.congr q).unique ((HasLim.const π).mul ly)) fun q => ((l.mul ly).congr q).unique .one⟩
end

variable {p : ℕ} [hp : Fact p.Prime]
theorem dvd_small [CompleteSpace F] {S : Set F} (e : R = (Subring.closure S).topologicalClosure) (π : R) (π0 : π.1 ≠ 0) (d : π ∣ p)
    (h : ∀ x : R, x.1 ∈ S → π ∣ x ∨ ∃ m, Nat.Coprime m p ∧ π ∣ x ^ m - 1) {x} (m : x ∈ R) (l : ‖x‖ < 1) : x / π ∈ R := by
  have cl : IsClosed (R : Set F) := e ▸ isClosed_closure
  have : CompleteSpace R := cl.completeSpace_coe
  have le : Subring.closure S ≤ R := e ▸ Subring.le_topologicalClosure _
  obtain ⟨Q, _, q, z⟩ : ∃ (Q : Type) (_ : CommRing Q) (q : R →+* Q), ∀ x, q x = 0 ↔ π ∣ x := ⟨_, _, _, Ideal.Quotient.eq_zero_iff_dvd π⟩
  simp only [← z, map_natCast, map_sub, map_pow, map_one, sub_eq_zero] at d h
  let fr (n : ℕ) : Q →+* Q := .mk' (powMonoidHom (p ^ n.factorial)) fun a b => (exists_add_pow_prime_pow_eq hp.out a b n.factorial).elim fun _ e => by simp [e, d]
  have per : ∀ x (m : x ∈ Subring.closure S), ∀ᶠ n in atTop, (⟨x, le m⟩ : R) ∈ ((fr n).comp q).eqLocus q := fun x m => by
    refine Subring.closure_induction (fun x m => ?_) (.of_forall fun _ => zero_mem _) (.of_forall fun _ => one_mem _)
      (fun _ _ _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2) (fun _ _ a => a.mono fun _ h => neg_mem h) (fun _ _ _ _ a b => (a.and b).mono fun _ h => mul_mem h.1 h.2) m
    change ∀ᶠ n : ℕ in atTop, q _ ^ p ^ n.factorial = q _
    obtain e | ⟨k, c, e⟩ := h ⟨x, le (Subring.subset_closure m)⟩ m
    · simp [e, hp.out.ne_zero]
    refine (eventually_ge_atTop k.totient).mono fun n l => ?_
    obtain ⟨j, hj⟩ := Nat.dvd_factorial (Nat.totient_pos.2 (Nat.pos_of_ne_zero fun e => by simp [e, hp.out.ne_one] at c)) l
    simpa [hj, pow_mul] using pow_eq_pow_of_modEq ((Nat.ModEq.pow_totient c.symm).pow j) e
  refine closure_minimal (t := {x : F | x / π.1 ∈ R}) ?_ (cl.preimage (continuous_id.div_const _)) ((isOpen_lt continuous_norm (continuous_const (y := 1))).inter_closure ⟨l, e.le m⟩)
  rintro x ⟨l, m⟩
  obtain ⟨n, k : q _ ^ p ^ n.factorial = q _⟩ := (per x m).exists
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_pow n.factorial_ne_zero hp.out.one_lt)
  rw [hj, pow_succ] at k
  obtain ⟨c, e⟩ : π ∣ ⟨x, le m⟩ := (isUnit_one_sub_of_norm_lt_one (x := (⟨x, le m⟩ : R) ^ (j + 1))
    ((norm_pow x _).trans_lt (pow_lt_one₀ (norm_nonneg _) l j.succ_ne_zero))).dvd_mul_left.1 ((z _).1 (by rw [sub_mul, one_mul, map_sub, map_mul, map_pow, k, sub_self]))
  simp [show x = π.1 * c from congrArg Subtype.val e, π0]

variable {E : IntermediateField ℚ_[p] (PadicAlgCl p)} {O : Subring ℂ_[p]}
variable (E) in
def em : E →+* ℂ_[p] := (algebraMap (PadicAlgCl p) _).comp E.val.toRingHom
theorem norm_em (a : E) : ‖em E a‖ = ‖a‖ := PadicComplex.norm_extends p a.1
variable (O) in
def br : Subring ℂ_[p] := (Subring.closure (O ∪ {z | ∃ m : ℕ, Nat.Coprime m p ∧ z ^ m = 1})).topologicalClosure
theorem le_auxiliary_ring : O ≤ br O := fun _ m => subset_closure (Subring.subset_closure (.inl m))
theorem Wr_le_br : Z.WittSubring p ≤ br O := closure_mono (Subring.closure_mono fun _ ⟨m, n, e⟩ => .inr ⟨m, (hp.out.coprime_iff_not_dvd.2 n).symm, e⟩)

variable [FiniteDimensional ℚ_[p] E] (hO : ∀ x, x ∈ O ↔ ∃ a : E, ‖a‖ ≤ 1 ∧ em E a = x)
include hO
theorem exists_isClosedDiscreteValuationRing_br : ∃ π, IsClosedDiscreteValuationRing (br O) π := by
  obtain ⟨U⟩ : Nonempty (C.Rec.Unif p E) := inferInstance
  have mem : ∀ {a : E}, ‖a‖ ≤ 1 → em E a ∈ br O := fun h => le_auxiliary_ring ((hO _).2 ⟨_, h, rfl⟩)
  have π0 := (map_ne_zero (em E)).2 U.ne
  have le : ∀ x ∈ br O, ‖x‖ ≤ 1 := Subring.topologicalClosure_minimal _ (t := C.Rec.padicComplexIntegers₄ p) (Subring.closure_le.2 (by
    rintro x (m | ⟨m, c, e⟩)
    · obtain ⟨a, l, rfl⟩ := (hO x).1 m; exact (norm_em a).trans_le l
    · exact (pow_le_one_iff_of_nonneg (norm_nonneg x) (n := m) fun e => by simp [e, hp.out.ne_one] at c).1 (by rw [← norm_pow, e, norm_one])))
    (isClosed_le continuous_norm continuous_const)
  have near : ∀ x ∈ br O, 1 ≤ ‖x‖ → ∃ n ≠ 0, ‖x ^ n - 1‖ < 1 := fun x m l =>
    ((tendsto_iff_norm_sub_tendsto_zero.1 (C.Rec.tendsto_pow_factorial ((le x m).antisymm l))).eventually_lt_const one_pos).exists.elim fun n h => ⟨_, n.factorial_ne_zero, h⟩
  have cl : IsClosed (br O : Set ℂ_[p]) := isClosed_closure
  generalize e : br O = R at *
  refine ⟨_, mem U.lt.le, π0, (norm_em _).trans_lt U.lt, le, cl, fun x m => ?_⟩
  obtain l | l := le_or_gt 1 ‖x‖
  · obtain ⟨n, n0, k⟩ := near x m l
    have : CompleteSpace R := cl.completeSpace_coe
    have := isUnit_one_sub_of_norm_lt_one (x := 1 - (⟨x, m⟩ : R) ^ n) ((norm_sub_rev _ _).trans_lt k)
    rw [sub_sub_cancel, isUnit_pow_iff n0] at this
    exact this.exists_right_inv.elim fun y e => ⟨y, y.2, .inr (congrArg Subtype.val e)⟩
  have dv : ∀ (x : R) a, em E a = x → ‖x.1‖ < 1 → ⟨_, mem U.lt.le⟩ ∣ x := fun x a e l =>
    ⟨⟨_, mem (a := a / U.π) (by rw [norm_div]; exact div_le_one_of_le₀ (U.max a (by rwa [← norm_em, e])) (norm_nonneg _))⟩, Subtype.ext (by simp [e, mul_div_cancel₀ _ π0])⟩
  refine ⟨_, dvd_small (p := p) e.symm ⟨_, mem U.lt.le⟩ π0 (dv p p (by simp) (by simpa using Z.WittSubring.norm_p)) ?_ m l, .inl (mul_div_cancel₀ _ π0).symm⟩
  rintro x (m | ⟨m, c, e⟩)
  swap; exact .inr ⟨m, c, 0, Subtype.ext (by simp [e])⟩
  obtain ⟨a, -, e⟩ := (hO _).1 m
  refine (lt_or_ge ‖x.1‖ 1).imp (dv x a e) fun l => ?_
  obtain ⟨n, n0, k⟩ := near _ x.2 l
  obtain ⟨j, m, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p hp.out.ne_one
  refine ⟨m, (hp.out.coprime_iff_not_dvd.2 c).symm, dv _ (a ^ m - 1) (by simp [e]) ((pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero j hp.out.ne_zero)).1 ?_)⟩
  obtain ⟨r, q⟩ : ∃ r, (x ^ m - 1) ^ p ^ j = x ^ (p ^ j * m) - 1 + p * r := (exists_add_pow_prime_pow_eq hp.out (x ^ m - 1) 1 j).elim fun r q =>
    ⟨-((x ^ m - 1) * r), by rw [sub_add_cancel, ← pow_mul'] at q; rw [q]; ring⟩
  rw [← norm_pow, ← Subring.coe_pow, q]; push_cast
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt k ((norm_mul_le_of_le le_rfl (le _ r.2)).trans_lt (by simpa using Z.WittSubring.norm_p)))

theorem gens : ∃ (ι : Type) (_ : Fintype ι) (s : ι → O), ∀ x ∈ br O, ∃ w : ι → Z.WittSubring p, ∑ i, (w i).1 * s i = x := by
  obtain ⟨π, h⟩ := exists_isClosedDiscreteValuationRing_br hO
  have p0 : 0 < ‖(p : ℂ_[p])‖ := by simp [hp.out.ne_zero]
  obtain ⟨ι, _, s, net⟩ : ∃ (ι : Type) (_ : Fintype ι) (s : ι → O), ∀ x ∈ O, ∃ i, ‖x - s i‖ ≤ ‖(p : ℂ_[p])‖ := by
    have := FiniteDimensional.proper ℚ_[p] E
    obtain ⟨t, le, f, c⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls p0
    refine ⟨t, f.fintype, fun a => ⟨_, (hO _).2 ⟨a, mem_closedBall_zero_iff.1 (le a.2), rfl⟩⟩, fun x m => ?_⟩
    obtain ⟨a, l, rfl⟩ := (hO x).1 m
    obtain ⟨b, m, d⟩ := Set.mem_iUnion₂.1 (c (mem_closedBall_zero_iff.2 l))
    exact ⟨⟨b, m⟩, by simp only [← map_sub, norm_em]; exact (mem_ball_iff_norm.1 d).le⟩
  have add {x y z : ℂ_[p]} (a : ‖x‖ ≤ ‖(p : ℂ_[p])‖) (b : ‖y‖ ≤ ‖(p : ℂ_[p])‖) (e : x + y = z) : ‖z‖ ≤ ‖(p : ℂ_[p])‖ :=
    e ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  have sp : ∀ x ∈ AddSubgroup.closure ((Z.WittSubring p).toSubmonoid ⊔ O.toSubmonoid : Submonoid ℂ_[p]), ∃ w : ι → Z.WittSubring p, ‖x - ∑ i, (w i).1 * s i‖ ≤ ‖(p : ℂ_[p])‖ := fun x m => by
    classical
    refine AddSubgroup.closure_induction (fun x m => ?_) ⟨0, by simp⟩ (fun _ _ _ _ ⟨v, a⟩ ⟨w, b⟩ => ⟨v + w, add a b (by simp [add_mul, Finset.sum_add_distrib]; ring)⟩)
      (fun _ _ ⟨w, a⟩ => ⟨-w, by simpa [neg_add_eq_sub, norm_sub_rev] using a⟩) m
    obtain ⟨w, hw, y, hy, rfl⟩ := Submonoid.mem_sup.1 m
    obtain ⟨i, l⟩ := net y hy
    exact ⟨fun j => if j = i then ⟨w, hw⟩ else 0, by simpa [apply_ite Subtype.val, mul_sub] using norm_mul_le_of_le (h.le w (Wr_le_br hw)) l⟩
  have : ∀ x : br O, ∃ (w : ι → Z.WittSubring p) (y : br O), ∑ i, (w i).1 * s i = x - p * y := fun x => by
    obtain ⟨y, m, d⟩ := Metric.mem_closure_iff.1 x.2 _ p0
    obtain ⟨w, l⟩ := sp y (AddSubgroup.closure_mono (Submonoid.closure_le.2 (Set.union_subset (s := (O : Set ℂ_[p])) (t := {z : ℂ_[p] | ∃ m : ℕ, Nat.Coprime m p ∧ z ^ m = 1}) (fun _ m => Submonoid.mem_sup_right m) fun z ⟨m, c, e⟩ =>
      Submonoid.mem_sup_left (show z ∈ Z.WittSubring p from subset_closure (Subring.subset_closure (s := {z : ℂ_[p] | ∃ n : ℕ, ¬ p ∣ n ∧ z ^ n = 1}) ⟨m, hp.out.coprime_iff_not_dvd.1 c.symm, e⟩)))) (Subring.mem_closure_iff.1 m))
    obtain ⟨c, e⟩ := (h.dvd_iff (a := p) (b := ⟨_, sub_mem x.2 (sum_mem (t := .univ) fun i _ => mul_mem (Wr_le_br (w i).2) (le_auxiliary_ring (s i).2))⟩)).2
      (add ((dist_eq_norm _ _).ge.trans d.le) l (sub_add_sub_cancel _ _ _))
    exact ⟨w, c, (sub_sub_cancel _ _).symm.trans (congrArg (x.1 - ·.1) e)⟩
  choose w f e using this
  refine ⟨ι, inferInstance, s, fun x m => ?_⟩
  have su {a : ℕ → ℂ_[p]} (k : ∀ n, a n ∈ br O) : Summable fun n => (p : ℂ_[p]) ^ n * a n :=
    ((summable_geometric_of_lt_one p0.le Z.WittSubring.norm_p).mul_right 1).of_norm_bounded fun n => norm_mul_le_of_le (norm_pow _ n).le (h.le _ (k n))
  have t := (su fun n => (f^[n] ⟨x, m⟩).2).hasSum
  refine ⟨fun i => ⟨∑' n, (p : ℂ_[p]) ^ n * w (f^[n] ⟨x, m⟩) i, tsum_mem Z.WittSubring.isClosed fun n => mul_mem (pow_mem (natCast_mem _ p) n) (w _ i).2⟩,
    (hasSum_sum fun i _ => (su fun n => Wr_le_br (w (f^[n] ⟨x, m⟩) i).2).hasSum.mul_right (s i).1).unique ?_⟩
  simpa [mul_assoc, ← Finset.mul_sum, e, mul_sub, pow_succ, -Function.iterate_succ, Function.iterate_succ_apply'] using t.sub ((hasSum_nat_add_iff' 1).2 t)
end IsClosedDiscreteValuationRing
end ArtinSoluble.L.Fam
