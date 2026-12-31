import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Defs
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}
  {A Λ : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] {t : Qp p} {b : ℕ}
open PowerSeries

theorem IsPt.fin_with {I} {x : A →+* Qp p} (h : IsPt I x) (t : Qp p) : ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ t ∈ E ∧ ∀ a, x a ∈ E := by
  obtain ⟨E, _, m⟩ := h.fin
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) t)
  exact ⟨E ⊔ .adjoin _ {t}, inferInstance, le_sup_right (a := E) (IntermediateField.mem_adjoin_simple_self _ t), fun a => le_sup_left (a := E) (m a)⟩

theorem IsPt.exists_sum {I} {x : A →+* Qp p} (h : IsPt I x) (t1 : ‖t‖ < 1) :
    ∃ v : A⟦X⟧ →+* Qp p, (∀ F, v F = ∑' k, x (coeff k F) * t ^ k) ∧ IsPt ⊥ v ∧ v .X = t ∧ ∀ a, v (.C a) = x a := by
  obtain ⟨E, _, tE, m⟩ := h.fin_with t
  have := FiniteDimensional.complete ℚ_[p] E
  have le (F : A⟦X⟧) (k) : ‖x (coeff k F) * t ^ k‖ ≤ ‖t‖ ^ k := by simpa using mul_le_of_le_one_left (by positivity) (h.le _)
  have ns (F) := (summable_geometric_of_lt_one (norm_nonneg t) t1).of_nonneg_of_le (fun _ => norm_nonneg _) (le F)
  have hs (F : A⟦X⟧) : ∃ a : E, HasSum (fun k => x (coeff k F) * t ^ k) a :=
    ⟨_, (Summable.of_norm (f := fun k => (⟨_, mul_mem (m (coeff k F)) (pow_mem tE k)⟩ : E)) (ns F)).hasSum.map E.val continuous_subtype_val⟩
  choose s hs using hs
  have c (a : A) : ∑' k, x (coeff k (.C a)) * t ^ k = x a := by simp [coeff_C, apply_ite x]
  refine ⟨.mk' ⟨⟨fun F => ∑' k, x (coeff k F) * t ^ k, by simpa only [map_one] using c 1⟩, fun F G => ?_⟩ fun F G => ?_, fun _ => rfl,
    ⟨⟨E, ‹_›, fun F => (congrArg (· ∈ E) (hs F).tsum_eq).mpr (s F).2⟩,
      fun F => IsUltrametricDist.norm_tsum_le_of_forall_le fun k => (le F k).trans (pow_le_one₀ (norm_nonneg _) t1.le), by simp +contextual⟩,
    show ∑' k, x (coeff k .X) * t ^ k = t by simp [coeff_X, apply_ite x], c⟩
  · refine .trans (tsum_congr fun k => ?_) (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm' (ns F) (hs F).summable (ns G) (hs G).summable).symm
    rw [coeff_mul, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [map_mul, ← show i.1 + i.2 = k by simpa using m]; ring
  · exact .trans (tsum_congr fun k => by simp [add_mul]) ((hs F).summable.tsum_add (hs G).summable)

theorem exists_ring {D : Type} (v : D → A⟦X⟧ →+* Qp p) (le : ∀ i F, ‖v i F‖ ≤ 1) (lt : ∀ i, v i .X ≠ 0 ∧ ‖v i .X‖ < 1) :
    ∃ (R : Type) (_ : CommRing R) (π : A⟦X⟧ →+* R), Function.Surjective π ∧ IsAdicComplete (Ideal.span {π .X}) R ∧ (∀ a, π .X * a = 0 → a = 0) ∧
      ∀ F, π F = 0 ↔ ∀ i, v i F = 0 := by
  obtain ⟨R, _, _, s, k⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra A⟦X⟧ R), Function.Surjective (algebraMap A⟦X⟧ R) ∧ ∀ F, algebraMap A⟦X⟧ R F = 0 ↔ ∀ i, v i F = 0 :=
    ⟨_ ⧸ RingHom.ker (RingHom.pi v), inferInstance, inferInstance, Ideal.Quotient.mk_surjective, fun F => Ideal.Quotient.eq_zero_iff_mem.trans funext_iff⟩
  refine ⟨R, _, _, s, @IsAdicComplete.mk _ _ _ _ _ _ ⟨s.forall.2 fun F h => (k F).2 fun i => ?_⟩ ?_, s.forall.2 fun F h => (k F).2 fun i => ?_, k⟩
  · refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (lt i).2) fun n => ?_)
    obtain ⟨G, e⟩ : algebraMap A⟦X⟧ R .X ^ n ∣ algebraMap _ R F := by simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h n
    obtain ⟨G, rfl⟩ := s G
    rw [← map_pow, ← map_mul, ← sub_eq_zero, ← map_sub, k] at e
    simp only [map_sub, sub_eq_zero] at e
    simpa [e] using mul_le_of_le_one_right (by positivity) (le i G)
  · rw [← Set.image_singleton, ← Ideal.map_span, IsPrecomplete.map_algebraMap_iff, ← AdicCompletion.of_surjective_iff]
    exact .of_comp (g := algebraMap A⟦X⟧ R) ((AdicCompletion.map_surjective (Ideal.span {(.X : A⟦X⟧)}) (f := Algebra.linearMap A⟦X⟧ R) s).comp (AdicCompletion.of_surjective _ _))
  · rw [← map_mul, k] at h; simpa [(lt i).1] using h i

variable {x : Λ →+* Qp p}

theorem IsPt.rees (h : IsPt (maximalIdeal Λ) x) {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (t0 : t ≠ 0) (k : ∀ a ∈ maximalIdeal Λ, ‖x a‖ ≤ q * ‖t‖ ^ b)
    (F : reesAlgebra (maximalIdeal Λ)) : ‖F.1.eval₂ x (t ^ b)⁻¹ - x (F.1.coeff 0)‖ ≤ q := by
  have (j : ℕ) : ∀ a ∈ maximalIdeal Λ ^ j, ‖x a‖ ≤ (q * ‖t‖ ^ b) ^ j := by
    induction j with
    | zero => exact fun a _ => by simpa using h.le a
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact fun a m => Submodule.mul_induction_on m (fun a m c n => by rw [map_mul]; exact norm_mul_le_of_le (ih a m) (k c n))
        fun a c m n => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le m n)
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg q0 fun j _ => le_trans ?_ (pow_le_of_le_one q0 q1 j.succ_ne_zero)
  rw [norm_mul, inv_pow, norm_inv, mul_inv_le_iff₀ (norm_pos_iff.2 (by simp [t0])), norm_pow, norm_pow, ← mul_pow]
  exact this _ _ (F.2 _)

variable (b x t) in
structure Dom : Prop where
  pt : IsPt (maximalIdeal Λ) x
  ne : t ≠ 0
  lt : ‖t‖ < 1
  le : ∀ a ∈ maximalIdeal Λ, ‖x a‖ ≤ ‖t‖ ^ b

theorem Dom.exists_hom (h : Dom t b x) : ∃ v : Ser Λ →+* Qp p, (∀ F, v F = value b x t F) ∧ IsPt ⊥ v ∧ v PowerSeries.X = t ∧
    ∀ a, v (PowerSeries.C a) = a.1.eval₂ x (t ^ b)⁻¹ := by
  obtain ⟨E, fin, tE, m⟩ := h.pt.fin_with t
  refine IsPt.exists_sum (I := ⊥) (x := (Polynomial.eval₂RingHom x (t ^ b)⁻¹).comp (reesAlgebra (maximalIdeal Λ)).val.toRingHom)
    ⟨⟨E, fin, fun F => show F.1.eval₂ _ _ ∈ E from ?_⟩, fun F => show ‖F.1.eval₂ _ _‖ ≤ 1 from ?_, by simp +contextual⟩ h.lt
  · rw [Polynomial.eval₂_eq_sum]; exact sum_mem fun j _ => mul_mem (m _) (pow_mem (inv_mem (pow_mem tE _)) _)
  · simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.pt.rees (b := b) zero_le_one le_rfl h.ne (by simpa only [one_mul] using h.le) F) (h.pt.le (F.1.coeff 0)))

variable (Λ) in
def red : Ser Λ →+* (ResidueField Λ)⟦X⟧ := PowerSeries.map ((residue Λ).comp (Polynomial.constantCoeff.comp (reesAlgebra (maximalIdeal Λ)).val.toRingHom))

variable [IsNoetherianRing Λ] (h : IsPt (maximalIdeal Λ) x) {t : ℕ → Qp p} (t1 : ∀ n, ‖t n‖ < 1) (lim : Tendsto (‖t ·‖) atTop (𝓝 1)) (b)
include h t1 lim

theorem IsPt.dom : ∃ q, 0 ≤ q ∧ q < 1 ∧ (∀ a ∈ maximalIdeal Λ, ‖x a‖ ≤ q) ∧ ∀ᶠ n in atTop, Dom (t n) b x ∧ ∀ a ∈ maximalIdeal Λ, ‖x a‖ ≤ q * ‖t n‖ ^ b := by
  obtain ⟨s, e⟩ := IsNoetherian.noetherian (maximalIdeal Λ)
  obtain ⟨u, u1, hu⟩ := ((eventually_all_finset s).2 fun a m => eventually_ge_nhds (h.lt a (e ▸ Submodule.subset_span m))).and (eventually_ge_nhds zero_lt_one) |>.exists_lt
  have le : ∀ a ∈ maximalIdeal Λ, ‖x a‖ ≤ u := fun a m => Submodule.span_induction hu.1 (by simpa using hu.2)
    (fun a c _ _ m n => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le m n))
    (fun a c _ m => by simpa using norm_mul_le_of_le (h.le a) m) (e.ge m)
  obtain ⟨q, uq, q1⟩ := exists_between u1
  refine ⟨q, hu.2.trans uq.le, q1, fun a m => (le a m).trans uq.le, ?_⟩
  filter_upwards [((lim.pow b).const_mul q).eventually_const_le (u := u) (by simpa), lim.eventually_ne one_ne_zero] with n k n0
  exact ⟨⟨h, norm_ne_zero_iff.1 n0, t1 n, fun a m => ((le a m).trans k).trans (mul_le_of_le_one_left (by positivity) q1.le)⟩, fun a m => (le a m).trans k⟩

theorem IsPt.value_ne {F} (ne : red Λ F ≠ 0) : ∀ᶠ n in atTop, value b x (t n) F ≠ 0 := by
  suffices Tendsto (fun n => ‖value b x (t n) F‖) atTop (𝓝 1) by simpa using this.eventually_ne one_ne_zero
  obtain ⟨k, hk⟩ := exists_coeff_ne_zero_iff_ne_zero.2 ne
  replace hk : IsUnit ((coeff k F).1.coeff 0) := (residue_ne_zero_iff_isUnit _).1 hk
  obtain ⟨q, q0, q1, le, dom⟩ := h.dom b t1 lim
  clear ne
  induction k using Nat.strong_induction_on generalizing F with | _ k ih => ?_
  have st : ∀ᶠ n in atTop, ∃ e, ‖e‖ ≤ q ∧ ‖t n * value b x (t n) (.mk fun k => coeff (k + 1) F)‖ < 1 ∧
      value b x (t n) F = t n * value b x (t n) (.mk fun k => coeff (k + 1) F) + (e + x ((constantCoeff F).1.coeff 0)) := dom.mono fun n ⟨d, l⟩ => by
    obtain ⟨v, e, pt, vX, vC⟩ := d.exists_hom
    refine ⟨_, h.rees q0 q1.le d.ne l (constantCoeff F), ?_, ?_⟩
    · rw [← e, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) d.lt (pt.le _)
    rw [← e, ← e, congrArg v (eq_X_mul_shift_add_const F), v.map_add, v.map_mul, vX, vC, sub_add_cancel]
  have big {a c : Qp p} (l : ‖a‖ < ‖c‖) : ‖a + c‖ = ‖c‖ := (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne).trans (max_eq_right l.le)
  by_cases u : IsUnit ((constantCoeff F).1.coeff 0)
  · obtain ⟨u, eu⟩ := u
    have u1 : ‖x u‖ = 1 := (h.le _).antisymm ((inv_le_one₀ (norm_pos_iff.2 (u.isUnit.map x).ne_zero)).1 (by simpa using h.le ↑u⁻¹))
    refine tendsto_const_nhds.congr' (st.mono fun n ⟨e, a, c, k⟩ => ?_)
    dsimp only
    rw [k, ← add_assoc, ← eu, big (u1 ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c (a.trans_lt q1))), u1]
  obtain _ | k := k
  · exact (u (by rwa [← coeff_zero_eq_constantCoeff_apply])).elim
  have := lim.mul (ih k k.lt_succ_self (F := .mk fun k => coeff (k + 1) F) (by rwa [coeff_mk]))
  simp only [← norm_mul, mul_one] at this
  refine this.congr' ?_
  filter_upwards [st, this.eventually_const_lt q1] with n ⟨e, a, _, k⟩ l
  rw [k, add_comm, big (((IsUltrametricDist.norm_add_le_max _ _).trans (max_le a (le _ u))).trans_lt l)]

end ArtinSoluble.X.CohomologyInFamilies
