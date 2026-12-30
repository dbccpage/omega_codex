import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Polynomial Subgroup
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_pow_sub_one_and_geom_sum_sub_lt_one {c : ℂ_[p]} (h : ‖c - 1‖ < 1) (b : ℕ) : ‖c ^ b - 1‖ < 1 ∧ ‖∑ i ∈ Finset.range b, c ^ i - b‖ < 1 := by
  have u : ∀ x y : ℂ_[p], ‖x‖ < 1 → ‖y‖ < 1 → ‖x + y‖ < 1 := fun x y a b => (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt a b)
  induction b with
  | zero => simp
  | succ b ih =>
    constructor
    · convert u _ _ (u _ _ ih.1 h) ((norm_mul (c ^ b - 1) (c - 1)).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ih.1 h.le)) using 2
      ring
    · convert u _ _ ih.1 ih.2 using 2
      rw [Finset.sum_range_succ]
      push_cast
      ring

theorem apply_eq_self_of_pow_apply_eq_self_of_not_dvd {W : Type} [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W] (A : Module.End ℂ_[p] W) (h : ∀ c, A.HasEigenvalue c → ‖c - 1‖ < 1) {b : ℕ} (hb : ¬ p ∣ b)
    (v : W) (e : (A ^ b) v = v) : A v = v := by
  nontriviality W
  have nb : ‖(b : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]
    exact hb
  have u : IsUnit (∑ i ∈ Finset.range b, A ^ i) := by
    by_contra n
    have := spectrum.map_polynomial_aeval_of_nonempty A (∑ i ∈ Finset.range b, X ^ i : ℂ_[p][X]) (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ A)
    simp only [map_sum, map_pow, aeval_X] at this
    obtain ⟨c, m, e⟩ := this.le ((spectrum.zero_mem_iff _).2 n)
    have := (norm_pow_sub_one_and_geom_sum_sub_lt_one (h c (.of_mem_spectrum m)) b).2
    simp only [eval_finsetSum, eval_pow, eval_X] at e
    simp [e, nb] at this
  refine sub_eq_zero.1 (((Module.End.isUnit_iff _).1 u).1 ?_)
  have := congrArg (· v) (geom_sum_mul A b)
  simpa only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, e, sub_self, map_zero] using this

theorem smoothVectorsLemma_of : IR.ProjectivePGroupCommutingPowers → SmoothVectorsLemma := by
  intro jb p n hp
  choose m m0 hm using fun r => jb p r
  refine ⟨∏ r ∈ Finset.range (n + 1), m r, Finset.prod_ne_zero_iff.2 fun r _ => m0 r, ?_⟩
  rintro N W _ _ _ _ τ U w hn hU hw ev P hP u hu
  have : U.FiniteIndex := ⟨hU⟩
  let V : Submodule ℂ_[p] W := ⨅ k : U.normalCore, LinearMap.eqLocus (τ k) 1
  have hV : ∀ v, v ∈ V ↔ ∀ k ∈ U.normalCore, τ k v = v := fun v => by simp [V]
  have iv : ∀ g, V ≤ V.comap (τ g) := fun g v m => (hV _).2 fun k hk => by
    have := congrArg (τ g) ((hV v).1 m _ ((normalCore_normal U).conj_mem' k hk g))
    rwa [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul] at this
  let σ : N →* Module.End ℂ_[p] V := Representation.subrepresentation τ V iv
  let ρ := (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ_[p] V)).toMonoidHom.comp σ
  have k : ∀ g, g ∈ ρ.ker ↔ ∀ v ∈ V, τ g v = v := fun g => (map_eq_one_iff _ (LinearMap.toMatrixAlgEquiv _).injective).trans
    ⟨fun e v m => congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩), fun e => LinearMap.ext fun v => Subtype.ext (e v v.2)⟩
  have fi : ρ.ker.FiniteIndex := finiteIndex_of_le (H := U.normalCore) fun g m => (k g).2 fun v h => (hV v).1 h g m
  obtain ⟨a, b, hb, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd fi.1 p hp.out.ne_one
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 (fun g => ⟨a, by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, k]
    refine fun v h => apply_eq_self_of_pow_apply_eq_self_of_not_dvd _ (ev _) hb v ?_
    rw [← map_pow, ← pow_mul, ← e]
    exact (k _).1 (pow_index_mem _ g) v h⟩ : IsPGroup p (N ⧸ ρ.ker))
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem m (Finset.mem_range.2 (Nat.lt_succ_of_le ((Submodule.finrank_le V).trans hn)))
  have c : ∀ y, (∀ x, Commute (ρ (x ^ (m _ * d))) (ρ y)) → ∀ x ∈ P, Commute (ρ y) (ρ x) := fun y h x hx => by
    have : P ≤ (centralizer {ρ.toHomUnits y}).comap ρ.toHomUnits := by
      rw [hP, hd, closure_le]
      rintro _ ⟨x, rfl⟩
      exact mem_centralizer_singleton_iff.2 (Units.ext (h x))
    exact (congrArg Units.val (mem_centralizer_singleton_iff.1 (this hx))).symm
  refine (k u).1 (commutator_le.2 (fun x hx y hy => ?_) hu) w ((hV w).2 fun g m => hw g (normalCore_le U m))
  have := c x (fun z => c _ (fun t => by
    simp only [map_pow, pow_mul]
    exact (hm _ _ N ρ ρ.ker e inferInstance he (fun z h => ⟨1, by rw [map_one]; exact h⟩) t z).pow_pow d d) x hx) y hy
  rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, this.eq, ← map_mul, ← map_mul, ← map_mul]
  simp
end ProPGrothendieck.CurveTowers
