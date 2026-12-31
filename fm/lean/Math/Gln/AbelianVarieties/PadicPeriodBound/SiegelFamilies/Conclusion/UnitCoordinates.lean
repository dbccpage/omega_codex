import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.NullConeSmoothness

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Z
open MvPolynomial

instance instIsAlgClosedSubtypeComplexMemIntermediateFieldRatQb : IsAlgClosed Qb := IsAlgClosure.isAlgClosed ℚ

theorem ev_smul {σ R : Type} [Fintype σ] [CommRing R] {Q : MP σ R} {e} (h : Q.IsHomogeneous e) (κ : R) (x : σ → R) :
    eval (κ • x) Q = κ ^ e * eval x Q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = e := by 
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem rad {F σ : Type} [Field F] [IsAlgClosed F] [Fintype σ] {S : Set (MP σ F)} {f} (h : Van S f) (i) : ∃ a, (X i * f) ^ a ∈ Ideal.span S := by
  show _ ∈ (Ideal.span S).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
  intro x hx
  by_cases h0 : x = 0
  · simp [h0]
  · simp [h x ⟨h0, fun f hf => by simpa using hx f (Ideal.subset_span hf)⟩]

theorem van_map {F L σ : Type} [Field F] [IsAlgClosed F] [Field L] [Fintype σ] (j : F →+* L) {S : Set (MP σ F)} {f} : Van S f ↔ Van (map j '' S) (map j f) := by
  refine ⟨fun h x hx => ?_, fun h x hx => j.injective ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    obtain ⟨a, ha⟩ := rad h i
    have : Ideal.span S ≤ RingHom.ker ((eval x).comp (map j)) := Ideal.span_le.2 fun f hf => hx.2 _ ⟨f, hf, rfl⟩
    have := (RingHom.ker_isPrime _).mem_of_pow_mem _ (this ha)
    rw [RingHom.mem_ker, map_mul, mul_eq_zero] at this
    exact this.resolve_left (by simpa using hi)
  · rw [map_eval, map_zero]
    refine h _ ⟨fun e => hx.1 (funext fun i => j.injective (by simpa using congrFun e i)), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [← map_eval, hx.2 f hf, map_zero]

theorem irr_map {F L σ : Type} [Field F] [IsAlgClosed F] [Field L] [Fintype σ] (j : F →+* L) {S : Set (MP σ F)} (h : Irr (map j '' S)) : Irr S := by
  refine ⟨by_contra fun k => ?_, fun f f' k => ?_⟩
  · obtain ⟨x, hx⟩ := h.1
    simpa using (van_map j (f := 1)).1 (fun y hy => (k ⟨y, hy⟩).elim) x hx
  · rw [van_map j, van_map j]
    exact h.2 _ _ (map_mul (map j) f f' ▸ (van_map j).1 k)

abbrev PadicComplexIntegers₅ (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] := (NormedField.valuation (K := ℂ_[p])).integer
theorem mem_Op {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} : x ∈ PadicComplexIntegers₅ p ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem large (c : Qb) : ∃ M, ∀ p [Fact p.Prime] (j : Qb →+* ℂ_[p]), M < p → ‖j c‖ ≤ 1 := by
  obtain ⟨d, H, hd, hi, -⟩ := exists_nat_mul_isSmallAlgebraicInteger (mem_algebraicClosure_iff.1 c.2)
  have hi' : IsIntegral ℤ ((d : Qb) * c) := (isIntegral_algHom_iff (algebraMap Qb ℂ).toIntAlgHom (algebraMap Qb ℂ).injective).1 (by simpa using hi)
  refine ⟨d, fun p hp j h => ?_⟩
  have h1 : j (d * c) ∈ PadicComplexIntegers₅ p := (Valuation.integer.integers _).mem_of_integral 
    (hi'.map_of_comp_eq (Int.castRingHom _) j (RingHom.ext_int _ _))
  have h2 : ‖(d : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd) h)
  rwa [mem_Op, map_mul, map_natCast, norm_mul, h2, one_mul] at h1

theorem large_poly {σ J : Type} [Finite J] [Fintype σ] (f : J → MP σ Qb) : ∃ M, ∀ p [Fact p.Prime] (j : Qb →+* ℂ_[p]) (x : σ → ℂ_[p]), M < p → ‖x‖ ≤ 1 →
    ∀ i, ‖(f i).eval₂ j x‖ ≤ 1 := by
  choose M hM using large
  obtain ⟨N, hN⟩ := (Set.finite_range fun i => (f i).support.sup fun d => M ((f i).coeff d)).bddAbove
  exact ⟨N, fun p _ j x h hx i => mem_Op.1 (eval₂_mem (fun d hd => hM _ p j (((Finset.le_sup (f := fun d => M ((f i).coeff d)) hd).trans (hN ⟨i, rfl⟩)).trans_lt h))
    fun k => (norm_le_pi_norm x k).trans hx)⟩

theorem top {σ F : Type} [Fintype σ] [NormedField F] {x : σ → F} (h : x ≠ 0) : ∃ i, ‖x i‖ = ‖x‖ := by
  by_contra! k
  exact ((pi_norm_lt_iff (norm_pos_iff.2 h)).2 fun i => (norm_le_pi_norm x i).lt_of_ne (k i)).false
end Z
open Z MvPolynomial

theorem unitRow : UnitRow := by
  intro σ _ S r t _ h0
  have : ∀ i, ∃ (a : ℕ) (c : Fin r → MP σ Qb), X i ^ a - ∑ μ, c μ * t μ ∈ Ideal.span S := fun i => by
    obtain ⟨a, ha⟩ := rad (S := S ∪ Set.range t) (f := 1) (fun x hx => by simp [h0] at hx) i
    rw [Ideal.span_union, mul_one] at ha
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hv
    exact ⟨a, c, by rwa [← e, add_sub_cancel_right]⟩
  choose a c hc using this
  obtain ⟨M, hM⟩ := large_poly (Sum.elim t fun s : σ × Fin r => c s.1 s.2)
  refine ⟨M, fun p _ j x h hx hS => le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun μ => hM p j x h hx.le (.inl μ)) ?_⟩
  obtain ⟨i, hi⟩ := top (x := x) (by rintro rfl; simp at hx)
  have := (Ideal.span_le.2 hS : Ideal.span S ≤ RingHom.ker (eval₂Hom j x)) (hc i)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_pow, map_sum, eval₂Hom_X'] at this
  have e : ‖x i ^ a i‖ = 1 := by rw [norm_pow, hi, hx, one_pow]
  rw [← e, this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun μ _ => ?_
  rw [map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hM p j x h hx.le (.inr (i, μ)))).trans (norm_le_pi_norm (fun i => (t i).eval₂ j x) μ)

namespace Z
variable {g : ℕ}
def hh (δ : CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g)) : MP (CharacteristicVector₂ (g + g)) Qb := ∏ β, X (β + δ β + δ β)
theorem isHomogeneous_card_characteristics (δ : CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g)) : (hh δ).IsHomogeneous (Fintype.card (CharacteristicVector₂ (g + g))) := by
  simpa [hh] using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun β _ => isHomogeneous_X Qb (β + δ β + δ β)
abbrev jj {p : ℕ} [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) : Qb →+* ℂ_[p] := io.toRingHom.comp (algebraMap Qb ℂ)

theorem smul_mem_zeroSet_of_ne_zero {x} (h : x ∈ Zs (XC g)) {κ : ℂ} (k : κ ≠ 0) : κ • x ∈ Zs (XC g) :=
  ⟨smul_ne_zero k h.1, fun f hf => (isHomogeneous_and_eval_thetaNull_eq_zero hf).1.elim fun e he => by rw [ev_smul he, h.2 f hf, mul_zero]⟩

theorem scale {σ : Type} [Fintype σ] {p : ℕ} [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]) {x : σ → ℂ} (h : x ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ io ∘ (κ • x) = io κ • (io ∘ x) ∧ ‖io ∘ (κ • x)‖ = 1 := by
  have h' : io ∘ x ≠ 0 := fun e => h (funext fun i => by simpa using congrFun e i)
  obtain ⟨i, hi⟩ := top h'
  have h1 := norm_ne_zero_iff.2 h'
  have e : io ∘ ((x i)⁻¹ • x) = io (x i)⁻¹ • (io ∘ x) := funext fun k => by simp
  refine ⟨(x i)⁻¹, inv_ne_zero fun e => h1 (by simp [← hi, e]), e, ?_⟩
  rw [e, norm_smul, map_inv₀, norm_inv, ← hi]
  exact inv_mul_cancel₀ (hi ▸ h1)

theorem forms (hX : SmoRow) (hD : DepRow) (hP : ParRow) (δ : CharacteristicVector₂ (g + g) → CharacteristicVector₂ (g + g)) {Ω} (s : Sieg Ω) (h : ∀ β, nul Ω (β + δ β + δ β) ≠ 0) :
    ∃ (l : Fin (dm g) → MP (CharacteristicVector₂ (g + g)) Qb) (M : ℕ), (∀ i, (l i).IsHomogeneous 1) ∧ Zs (IX g ∪ Set.range (Fin.cons (hh δ) l : Fin (dm g + 1) → _)) = ∅ ∧
      ∀ p [Fact p.Prime] (io : ℂ ≃+* ℂ_[p]), M < p → ∀ x ∈ Zs (XC g), ‖io ∘ x‖ = 1 →
        ‖fun i => ((Fin.cons (hh δ) l : Fin (dm g + 1) → _) i).eval₂ (jj io) (io ∘ x)‖ = 1 := by
  obtain ⟨l, h1, h2⟩ := (hP Qb _ (IX g) (dm g) (fun f hf => ⟨hf.1, fun _ => trivial⟩) (irr_map _ (hX g Ω).1) fun t =>
    (hD g t).imp fun Q hQ => ⟨hQ.1, fun x hx => hx.2 _ hQ.2⟩).2 _ _ (isHomogeneous_card_characteristics δ) fun k => by
      have := (van_map (algebraMap Qb ℂ)).1 k _ (mem_zeroSet_of_mem_nullCone ⟨_, s, 1, (one_smul _ _).symm⟩ fun e => h 0 (congrFun e _))
      simp [hh, Finset.prod_eq_zero_iff, h] at this
  rw [Set.insert_union, ← Set.union_insert, ← Fin.range_cons] at h2
  obtain ⟨M, hM⟩ := unitRow _ (IX g) _ _ (by
    rw [Fin.range_cons]
    rintro f (hf | rfl | ⟨i, rfl⟩)
    exacts [⟨hf.1, fun _ => trivial⟩, ⟨⟨_, isHomogeneous_card_characteristics δ⟩, fun _ => trivial⟩, ⟨⟨_, h1 i⟩, fun _ => trivial⟩]) h2
  refine ⟨l, M, h1, h2, fun p _ io hp x hx n => hM p _ _ hp n fun f hf => ?_⟩
  have := congrArg io.toRingHom (hx.2 _ ⟨f, hf, rfl⟩)
  rwa [eval_map, eval₂_comp_left, map_zero] at this

theorem one_le_norm_eval_iff_coordinates_unit {p : ℕ} [Fact p.Prime] (j : Qb →+* ℂ_[p]) (δ) {y : CharacteristicVector₂ (g + g) → ℂ_[p]} (n : ‖y‖ = 1) :
    1 ≤ ‖(hh δ).eval₂ j y‖ ↔ ∀ β, ‖y (β + δ β + δ β)‖ = 1 := by
  have le := fun i => (norm_le_pi_norm y i).trans n.le
  simp only [hh, eval₂_prod, eval₂_X, norm_prod]
  refine ⟨fun h β => (le _).antisymm (h.trans ?_), fun h => by simp [h]⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ β)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => le _)
end Z

end MumfordTateTateForms.LG.LevelRing
