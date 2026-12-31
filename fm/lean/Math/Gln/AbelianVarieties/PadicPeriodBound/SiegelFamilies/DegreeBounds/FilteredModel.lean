import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.Cocycles
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.FrobeniusLifts
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.TorsionFree
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.ModelBaseRing
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.IntegersAtPlace
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields

open Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
section
variable {A κ v Λ : Type} [CommRing A] [CommRing Λ] [Fintype κ] {n g : ℕ} {X : Dat A n g κ} {γ : v → A} {O : Set A}
variable {q : ℕ} [Fact q.Prime] {Y : Amb q n g κ} {π : A →+* Y.A} {ρ : X.L →+* Λ} {e : Λ ≃+* Y.X.L}
theorem FilteredDatumConditions.cO (h : FilteredDatumConditions X γ O) : Subring.closure O ≤ X.L := Subring.closure_le.2 fun _ => h.mem_base_of_mem_constants
def LevelIdeal₂ (h : CompletionMapConditions X γ O Y π) (V : Subring A) (hV : X.L ≤ V) (m : ℕ) : Ideal V where
  carrier := {z | ∃ c ∈ Subring.closure O, LevelElementCondition₂ m (π c) ∧ ∃ b ∈ V, c * z = q ^ m • b}
  zero_mem' := ⟨1, one_mem _, by simpa using LevelElementCondition₂.nat h.ok m q.coprime_one_right, 0, zero_mem _, by simp⟩
  add_mem' := fun {x y} ⟨c, c1, c2, b, b1, b2⟩ ⟨c', c3, c4, b', b3, b4⟩ => ⟨c * c', mul_mem c1 c3, map_mul π c c' ▸ c2.mul h.ok c4, c' * b + c * b',
    add_mem (mul_mem (hV (h.fx.cO c3)) b1) (mul_mem (hV (h.fx.cO c1)) b3), by
      rw [smul_add, ← mul_smul_comm, ← mul_smul_comm, ← b2, ← b4, Subring.coe_add]; ring⟩
  smul_mem' := fun r x ⟨c, c1, c2, b, b1, b2⟩ => ⟨c, c1, c2, r * b, mul_mem r.2 b1, by
    rw [← mul_smul_comm, ← b2, smul_eq_mul, Subring.coe_mul]; ring⟩

theorem ker_of (h : CompletionMapConditions X γ O Y π) (hY : Y.Hat X 1 ρ π e) (hs : ∀ (N : ℕ) x, ∃ x', (q : Λ) ^ N ∣ x - ρ x')
    (hJ : ∀ m x, (q : Λ) ^ m ∣ ρ x → x ∈ LevelIdeal₂ h X.L le_rfl m) : Ker X O Y π := by
  rintro m s z ⟨i, hi⟩ hz hn
  have le := h.fx.datum_base_le_chartRing {i}
  have le' : X.B {i} ≤ X.B s := h.fx.BB (by simpa)
  obtain ⟨t, t1, t', t2, t3, t4⟩ : ∃ t ∈ X.B {i}, ∃ t' ∈ X.B s, t' * t = 1 ∧ t * z ∈ X.B {i} := by
    refine Subring.closure_induction (p := fun z _ => ∃ t ∈ X.B {i}, ∃ t' ∈ X.B s, t' * t = 1 ∧ t * z ∈ X.B {i}) ?_
      ⟨1, one_mem _, 1, one_mem _, by simp⟩ ⟨1, one_mem _, 1, one_mem _, by simp⟩ ?_ ?_ ?_ ((h.fx.gen.1 s).1.le hz)
    · rintro x (a | ⟨j, a, k, rfl⟩)
      · exact ⟨1, one_mem _, 1, one_mem _, by simpa using le a⟩
      · exact ⟨_, h.fx.uB (Set.mem_singleton i) j, _, h.fx.uB a i, h.fx.inv _ _, h.fx.rules.coc.2.2 i j k ▸ h.fx.uB (Set.mem_singleton i) k⟩
    · rintro x y - - ⟨t, a, t', b, c, d⟩ ⟨r, a', r', b', c', d'⟩
      exact ⟨_, mul_mem a a', _, mul_mem b b', by rw [mul_mul_mul_comm, c, c', one_mul], by
        convert add_mem (mul_mem a' d) (mul_mem a d') using 1; ring⟩
    · rintro x - ⟨t, a, t', b, c, d⟩
      exact ⟨t, a, t', b, c, by simpa using d⟩
    · rintro x y - - ⟨t, a, t', b, c, d⟩ ⟨r, a', r', b', c', d'⟩
      exact ⟨_, mul_mem a a', _, mul_mem b b', by rw [mul_mul_mul_comm, c, c', one_mul], by rw [mul_mul_mul_comm]; exact mul_mem d d'⟩
  obtain ⟨G, hG⟩ := M.lift_surj ((Ideal.Quotient.mk (Ideal.span {(q : Λ) ^ m})).comp ρ) (fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (hs m x).imp fun y a => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 a)).symm)
    ((Ideal.Quotient.mk (LevelIdeal₂ h _ le m)).comp (Subring.inclusion le)) fun x a => by
      obtain ⟨c, c1, c2, b, b1, b2⟩ := hJ m x (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 a))
      exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨c, c1, c2, b, le b1, b2⟩
  have q0 : ((q : ℕ) : X.B {i} ⧸ LevelIdeal₂ h _ le m) ^ m = 0 := by
    rw [← map_natCast (G.comp (Ideal.Quotient.mk _)), ← map_pow, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  obtain ⟨F, hF, -⟩ := hY.chart i m _ (Ideal.Quotient.mk (LevelIdeal₂ h _ le m)) (G.comp (Ideal.Quotient.mk _)) q0 fun x _ => (hG x).symm
  obtain ⟨y, y1, y2⟩ := exists_eq_prime_pow_mul_of_norm_le₃ m (x := π (t * z)) (by rw [map_mul]; exact nml (h.nπ t) hn)
  have h1 := hF ⟨_, t4⟩ (h.πB t4)
  rw [show (⟨_, h.πB t4⟩ : Y.X.B {i}) = q ^ m * ⟨y, mem_of_prime_pow_mul_mem_of_saturated h.ok (saturated_chartRing_singleton h.ok i) m y1 (y2 ▸ h.πB t4)⟩ from Subtype.ext y2,
    map_mul, map_pow, map_natCast, q0, zero_mul] at h1
  obtain ⟨c, c1, c2, b, b1, b2⟩ := Ideal.Quotient.eq_zero_iff_mem.1 h1.symm
  refine ⟨c, c1, c2, t' * b, mul_mem t2 (le' b1), ?_⟩
  rw [← mul_smul_comm, ← b2]
  linear_combination (-c * z) * t3
end

variable {K₀ : IntermediateField ℚ ℂ} {n g l M : ℕ} {Φ : Raw K₀ n g} {A : Subring (Tot Φ Φ.T → ℂ)} {X : Dat A n g Φ.ι} {a : Bool → A} {O : Set A}
theorem den [FiniteDimensional ℚ K₀] (b : ℕ) {c} (h : c ∈ K₀) : c ∈ P.subringLocalizationNat (IntegersAwayFrom₂ K₀ b) (nonZeroDivisors ℕ) := by
  obtain ⟨N, N0, k⟩ := fieldRow.2.2.2 K₀ inferInstance c h
  obtain ⟨r, a, d⟩ := P.integersAway_le_subringLocalizationNat N0 (mem_nonZeroDivisors_of_ne_zero N0) (k N N0 dvd_rfl)
  exact ⟨r, a, P.integerRing_one_le b d⟩

theorem datumCohomologyCondition_of_model [FiniteDimensional ℚ K₀] (m : Model Φ Φ.T (IntegersAwayFrom₂ K₀ M) id A X) (hC : P.CohA Φ Φ.T K₀) : DatumCohomologyCondition X := by
  have l2 : P.LL Φ Φ.T (IntegersAwayFrom₂ K₀ M) ≤ P.LL Φ Φ.T K₀ := P.baseRing_mono fun _ h => K.localisedIntegers_le_toSubring h
  have l4 : P.LL Φ Φ.T K₀ ≤ P.subringLocalizationNat (P.LL Φ Φ.T (IntegersAwayFrom₂ K₀ M)) (nonZeroDivisors ℕ) := P.baseRing_le_subringLocalizationNat fun c => den M
  have l5 : ∀ s (x : A), x ∈ X.B s → x.1 ∈ P.BB Φ Φ.T K₀ s := fun s x h => P.chB_mono l2 _ le_rfl ((P.mem_B m).1 h)
  refine ⟨fun x h => ?_, fun w h => ?_⟩
  · obtain ⟨N, a, b⟩ := l4 (hC.1 _ fun i => l5 _ _ (h i))
    exact ⟨N, nonZeroDivisors.ne_zero a, (P.mem_L m).2 b⟩
  obtain ⟨α, e, h1⟩ := hC.2.1 (fun i => (w i).1) fun i j => l5 _ _ (h i j)
  obtain ⟨N, N0, h2⟩ := P.comm (nonZeroDivisors ℕ) (fun (t : Fin g ⊕ Φ.ι) (N : ℕ) => N * t.elim (fun k => (α k).1) (fun i => (w i).1 - e - ∑ k, α k * P.TotalSpaceChartFunction Φ Φ.T i k) ∈
    t.elim (fun _ => P.LL Φ Φ.T (IntegersAwayFrom₂ K₀ M)) fun i => P.BB Φ Φ.T (IntegersAwayFrom₂ K₀ M) {i}) (fun t m k a => by
      rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) a) (Sum.forall.2 ⟨fun k => l4 (α k).2, fun i => P.chartRing_le_subringLocalizationNat l4 _ _ (h1 i)⟩)
  choose α' a1 a2 using fun k => m.L_eq.ge (h2 (.inl k))
  obtain ⟨β, -, b2⟩ := (congrFun (P.B_eq m) _).ge (h2 (.inr Φ.o))
  refine ⟨N, nonZeroDivisors.ne_zero N0, α', N * w Φ.o - β - ∑ k, α' k * X.ph Φ.o k, a1, fun i => (P.mem_B m).2 ?_⟩
  refine Set.mem_of_eq_of_mem ?_ (h2 (.inr i))
  rw [← Subring.subtype_apply]
  simp only [map_sub, map_mul, map_sum, map_natCast, a2, b2, Sum.elim_inl, Sum.elim_inr, fun i k => congrFun (congrFun (P.subtype_chartFunction_eq m) i) k,
    mul_assoc, ← Finset.mul_sum]
  simp only [Subring.subtype_apply]
  ring

def pp (Φ : Raw K₀ n g) : (MP (Fin n) K₀)[X] →+* (Tot Φ Φ.T → ℂ) := Pi.ringHom fun w => K.ev (Φ.y w.1.1) (Φ.a w.1.1)
theorem eval_C_C_eq_const (c : K₀) : pp Φ (C (MvPolynomial.C c)) = fun _ => c.1 := funext fun _ => (K.ev_C _ _ _).trans (MvPolynomial.aeval_C _ _)

structure FilteredModelConditions (M : ℕ) (X : Dat A n g Φ.ι) (a : Bool → A) (O : Set A) : Prop where
  fx : FilteredDatumConditions X (Sum.elim X.y a) O
  o1 : ∀ x ∈ O, ∃ c : K₀, x.1 = (fun _ => c.1) ∧ (c.1 ∈ IntegersAwayFrom₂ K₀ M ∨ c.1 ∈ IntegersAwayFrom₂ K₀ Φ.b)
  o2 : ∀ c ∈ IntegersAwayFrom₂ K₀ Φ.b, ∃ x ∈ Subring.closure O, x.1 = fun _ => c
  y : ∀ i, (X.y i).1 = pp Φ (C (MvPolynomial.X i))
  t : (a true).1 = pp Φ Polynomial.X
  f : pp Φ (C (K.dK Φ)) * (a false).1 = 1

theorem exists_filteredModel_of_model [FiniteDimensional ℚ K₀] (h : Φ.Fam l) (m : Model Φ Φ.T (IntegersAwayFrom₂ K₀ M) id A X) (hR : X.Rules) (hs : X.Smo)
    (ha : ∀ w, (a true).1 w = Φ.a w.1.1 ∧ (a false).1 w = (MvPolynomial.aeval (Φ.y w.1.1) Φ.d)⁻¹) : ∃ O, FilteredModelConditions M X a O := by
  obtain ⟨s, fs, s1, s2⟩ := S.integerRing_exists_finite_span K₀
  let ct := Pi.constRingHom (Tot Φ Φ.T) ℂ
  let s' := insert (M : ℂ)⁻¹ (insert (Φ.b : ℂ)⁻¹ s)
  have h1 : ∀ c ∈ s', c ∈ IntegersAwayFrom₂ K₀ M ∨ c ∈ IntegersAwayFrom₂ K₀ Φ.b := by
    rintro c (rfl | rfl | k)
    exacts [.inl (Subring.subset_closure (.inl rfl)), .inr (Subring.subset_closure (.inl rfl)), .inl (P.integerRing_one_le M (s1 k))]
  have h2 : ∀ c ∈ s', ct c ∈ P.LL Φ Φ.T (IntegersAwayFrom₂ K₀ M) := fun c k => (h1 c k).elim P.cst_mem fun k => P.reg_mem (Φ.Reg.algebraMap_mem ⟨c, k⟩)
  let V := ((Subring.closure (A.subtype ⁻¹' (ct '' s'))).map A.subtype).comap ct
  have h3 : ∀ c ∈ s', c ∈ V := fun c k => by
    obtain ⟨x, -, e⟩ := m.L_eq.ge (h2 c k)
    exact ⟨x, Subring.subset_closure ⟨c, k, e.symm⟩, e⟩
  have h4 : ∀ b : ℕ, (b : ℂ)⁻¹ ∈ s' → IntegersAwayFrom₂ K₀ b ≤ V := fun b k => Subring.closure_le.2 (by
    rintro x (rfl | k')
    · exact h3 _ k
    · exact (Submodule.span_le (p := V.toAddSubgroup.toIntSubmodule)).2 (fun x k => h3 x (.inr (.inr k))) (s2 x (mem_localizedIntegers_one_iff.2 k')))
  have y1 : ∀ i, (X.y i).1 = fun w => Φ.y w.1.1 i := fun i => funext fun w => (m.val w).2.2.1 i
  have t1 : (a true).1 = fun w => Φ.a w.1.1 := funext fun w => (ha w).1
  have f1 : (a false).1 = fun w => (MvPolynomial.aeval (Φ.y w.1.1) Φ.d)⁻¹ := funext fun w => (ha w).2
  refine ⟨A.subtype ⁻¹' (ct '' s'), ⟨⟨(((fs.insert _).insert _).image _).preimage A.subtype_injective.injOn, inferInstance⟩, le_antisymm (fun x hx => ?_)
    (Subring.closure_le.2 ?_), m.gen, hR, hs, fun k k0 x e => Subtype.ext (funext fun w => ?_)⟩, ?_, h4 _ (.inr (.inl rfl)),
    fun i => (y1 i).trans (funext fun w => ((K.ev_C _ _ _).trans (MvPolynomial.aeval_X _ _)).symm), t1.trans (funext fun w => (eval₂_X _ _).symm), funext fun w => ?_⟩
  · have h5 : ∀ c ∈ V, ct c ∈ (Subring.closure (A.subtype ⁻¹' (ct '' s') ∪ Set.range (Sum.elim X.y a))).map A.subtype :=
      fun c ⟨x, k, e⟩ => ⟨x, Subring.closure_mono Set.subset_union_left k, e⟩
    refine (P.mem_inj A.subtype_injective).1 (Subring.closure_le.2 ?_ ((P.mem_L m).1 hx))
    rintro _ (⟨c, hc, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact h5 c (h4 _ (.inl rfl) hc)
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl | ⟨i, rfl⟩
      exacts [⟨_, Subring.subset_closure (.inr ⟨.inr true, rfl⟩), t1⟩, ⟨_, Subring.subset_closure (.inr ⟨.inr false, rfl⟩), f1⟩,
        ⟨_, Subring.subset_closure (.inr ⟨.inl i, rfl⟩), y1 i⟩]
    | algebraMap c => exact h5 c (h4 _ (.inr (.inl rfl)) c.2)
    | add a b _ _ ha hb => exact Subring.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subring.mul_mem _ ha hb
  · rintro x (⟨c, k, e⟩ | ⟨i | _ | _, rfl⟩)
    · exact (P.mem_L m).2 ((show ct c = x.1 from e) ▸ h2 c k)
    · exact (hR.base.2 i).2.2.1
    · exact (P.mem_L m).2 (f1 ▸ P.reg_mem (h := fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹) (Algebra.subset_adjoin (.inr (.inl rfl))))
    · exact (P.mem_L m).2 (t1 ▸ P.reg_mem (Algebra.subset_adjoin (.inl rfl)))
  · exact (mul_eq_zero.1 (congrFun (congrArg Subtype.val e) w)).resolve_left (Nat.cast_ne_zero.2 k0)
  · rintro x ⟨c, k, e⟩
    exact ⟨⟨c, (h1 c k).elim (K.localisedIntegers_le_toSubring ·) (K.localisedIntegers_le_toSubring ·)⟩, e.symm, h1 c k⟩
  · change K.ev _ _ _ * _ = (1 : ℂ)
    rw [K.ev_d, (ha w).2]
    exact mul_inv_cancel₀ (h.dom.2.2 _ w.2.1)

end MumfordTateTateForms.LG.LevelRing.T
