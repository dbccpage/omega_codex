import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.RegularComb
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.VandermondeSums
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace FiniteCoverTheory.Isolation
open GaussianFoundations Set Real Filter
variable {Z : Flow} {Λ : Local Z} {R : Rep Z}

theorem ReadingData.Audible.entropy_zero {k : ReadingData} {η u} (h : k.Audible η u 0) : u.entropy = 0 := by
  have : Subsingleton u.κ := ⟨fun x y => h.injective (by simp)⟩
  simp [Push.entropy, le_antisymm (Fintype.card_le_one_iff_subsingleton.2 this) Fintype.card_pos]

theorem Rules.zero (Λ : Local Z) (a : ℕ) : Rules Λ 0 a (fun _ k _ => k.cap) 2 := by
  have key {k : ReadingData} {n : ℕ} (h : (0 : ℝ) < n) : k.cap / ((2 : ℕ) * n) ≤ k.cap :=
    div_le_self k.zero_le_cap (by norm_cast at h ⊢; omega)
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro c k n Q _ h; intros; exact key (by positivity)
  · intro b hb s hs k L n Q c _ _ _ _ _ _ _ _ T h
    rw [Finset.eq_empty_of_forall_notMem (s := T) fun p m => ?_, Finset.sum_empty]; positivity
    obtain ⟨-, z, -, -, h⟩ := h p m
    have e : ∀ j ≤ L, (k j).cap = (k 0).cap := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro l; obtain ⟨u, i, -⟩ := h j l; linarith [i.entropy, i.audible.entropy_zero, ih (by omega)]
    linarith [e L le_rfl, c.pos, c.last]
  · refine fun p _ b hb => ⟨.regular hb one_pos, 1, rfl, one_pos, ?_⟩
    intro r _ z _ k u n _ _ c _ _ _ e _ _ h
    linarith [h.entropy_zero, c.1]
  · intro c k I N Q δ _ _ h; intros; exact key (h.1.trans_le h.2)
  · intro c k n₀ n t Q s _ h; intros; exact key (h.1.trans_le h.2)

def _root_.FiniteCoverTheory.Rep.HasRules (R : Rep Z) (Λ : Local Z) : Prop :=
  ∀ φ : ℂ →ₗ[ℝ] ℝ, (fun z => φ (R.tr z)) ≠ 0 → ∃ strength C, Rules Λ (fun z => φ (R.tr z)) R.a strength C

theorem _root_.FiniteCoverTheory.Rep.HasRules.out (h : R.HasRules Λ) (φ : ℂ →ₗ[ℝ] ℝ) : ∃ strength C, Rules Λ (fun z => φ (R.tr z)) R.a strength C := by
  by_cases e : (fun z => φ (R.tr z)) = 0
  exacts [e ▸ ⟨_, _, .zero Λ R.a⟩, h φ e]

namespace Poles

theorem theta_eq_zero {z} (h : z ∉ R.H) : R.Θ z = 0 := by simp [Rep.Θ, h]

theorem root_eq_zero {z α} (h : z ∉ R.H) (m : α ∈ (R.Θ z).charpoly.roots) : α = 0 := by
  rw [theta_eq_zero h, Matrix.charpoly_zero] at m
  exact eq_zero_of_pow_eq_zero (n := Fintype.card (Fin R.d)) (by simpa using (Polynomial.mem_roots'.1 m).2)

theorem tr_conj {g} (m : g ∈ R.H) (z) : R.tr (g * z * g⁻¹) = R.tr z := by
  have e : g * z * g⁻¹ ∈ R.H ↔ z ∈ R.H := by rw [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m]
  by_cases h : z ∈ R.H
  · have : (⟨_, e.2 h⟩ : R.H) = ⟨g, m⟩ * ⟨z, h⟩ * (⟨g, m⟩ : R.H)⁻¹ := rfl
    simp only [Rep.tr, Rep.Θ, e.2 h, h, dite_true, Matrix.trace_smul, this, map_mul, map_inv, Submonoid.coe_mul]
    rw [Matrix.trace_mul_cycle]; simp [Z.pos_mul]
  · simp [Rep.tr, Rep.Θ, e, h]

theorem tr_pow {z} (m : z ∈ R.H) (r : ℕ) : R.tr (z ^ r) = ((R.Θ z).charpoly.roots.map (· ^ r)).sum := by
  have e : (⟨z ^ r, pow_mem m r⟩ : R.H) = ⟨z, m⟩ ^ r := rfl
  have : R.Θ (z ^ r) = R.Θ z ^ r := by
    simp only [Rep.Θ, m, pow_mem m r, dite_true, e, map_pow, smul_pow, SubmonoidClass.coe_pow, ← Complex.ofReal_pow, ← exp_nat_mul]
    congr 3; simp; ring
  have t := Motives.Arithmetic.trace_pow_end (Matrix.toLin' (R.Θ z)) r
  rwa [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, Matrix.charpoly_toLin', ← this] at t

theorem finite_quotient (H : OpenSubgroup Z) : Finite (Z ⧸ H.1) := by
  have := QuotientGroup.discreteTopology H.isOpen
  have real (t) : Z.real t ∈ H := by
    have := (H.isClopen.preimage Z.continuous_real).eq_univ ⟨0, by simp⟩
    exact eq_univ_iff_forall.1 this t
  refine finite_univ_iff.1 ((Z.isCompact_ker.image (QuotientGroup.continuous_mk (N := H.1))).finite_of_discrete.subset ?_)
  rintro ⟨z⟩ -
  exact ⟨z * Z.real (-Z.pos z), by simp [Z.pos_mul], QuotientGroup.mk_mul_of_mem _ (real _)⟩

theorem exists_encard_image_conj_le (R : Rep Z) : ∃ V : ℕ, ∀ (φ : ℂ → ℝ) z, ((fun z => φ (R.tr z)) '' {y | IsConj z y}).encard ≤ V := by
  have := finite_quotient R.H
  refine ⟨Nat.card (Z ⧸ R.H.1), fun φ z => ?_⟩
  refine le_trans (encard_le_encard (t := (fun g : Z ⧸ R.H.1 => φ (R.tr (g.out⁻¹ * z * g.out))) '' univ) ?_) ((encard_image_le ..).trans ?_)
  · rintro _ ⟨y, c, rfl⟩
    obtain ⟨g, rfl⟩ := isConj_iff.1 c
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul R.H.1 g⁻¹
    refine ⟨(g⁻¹ : Z), trivial, congrArg φ ?_⟩
    rw [e, ← tr_conj h.2]; group
  · simp [ENat.card_eq_coe_natCard]

theorem isPower_pow {p z} (h : Λ.IsPower p z) {n : ℕ} (pos : 0 < n) : Λ.IsPower p (z ^ n) :=
  let ⟨r, l, c⟩ := h
  ⟨r * n, Nat.mul_pos l pos, pow_mul (Λ.cls p) r n ▸ c.pow n⟩

end Poles
open Poles

@[simps Λ f a] def _root_.FiniteCoverTheory.Rep.HasRules.setting (h : R.HasRules Λ) (φ : ℂ →ₗ[ℝ] ℝ) : Setting Z where
  Λ := Λ
  f z := φ (R.tr z)
  a := R.a
  C := _
  V := _
  strength := _
  rules := (h.out φ).choose_spec.choose_spec
  few := (exists_encard_image_conj_le R).choose_spec φ

theorem isIntegral_of_den (h : ∀ p ∈ Λ.good, ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ z, IsConj (Λ.cls p ^ r) z →
    ∃ d : ℕ, 0 < d ∧ log d ≤ ε * r ∧ IsIntegral ℤ (d * R.tr z)) : R.IsIntegral Λ := by
  rintro p good z ⟨n, pos, c⟩ α m
  by_cases mem : z ∈ R.H
  swap; exact root_eq_zero mem m ▸ isIntegral_zero
  refine isIntegral_of_sums (fun ε e => ?_) m
  filter_upwards [(tendsto_id.const_mul_atTop' pos).eventually (h p good (ε / n) (by positivity))] with r k
  obtain ⟨d, d0, l, i⟩ := k (z ^ r) (pow_mul (Λ.cls p) n r ▸ c.pow r)
  exact ⟨d, d0, l.trans_eq (by simp; field_simp), tr_pow mem r ▸ i⟩

theorem isBounded_of_traces {C : ℝ} (h : ∀ᶠ p in cofinite, ∀ σ : ℂ →+* ℂ, ∃ K, ∀ z, Λ.IsPower p z → ‖σ (R.tr z)‖ ≤ K * exp (C * Z.pos z)) :
    R.IsBounded Λ := by
  refine ⟨C, h.mono fun p k z w α m α' m' => ?_⟩
  obtain ⟨σ, rfl⟩ := SlidingFunctions.Relations.exists_automorphism_root m'
  by_cases mem : z ∈ R.H
  swap; simp [root_eq_zero mem m, exp_nonneg]
  obtain ⟨K, k⟩ := k σ
  refine SlidingFunctions.Traces.norm_le_of_sums (s := (R.Θ z).charpoly.roots.map σ) (exp_pos _) ⟨max K ‖σ (R.tr 1)‖, fun r => ?_⟩ (Multiset.mem_map_of_mem _ m)
  have : (((R.Θ z).charpoly.roots.map σ).map (· ^ r)).sum = σ (R.tr (z ^ r)) := by simp [tr_pow mem, map_multiset_sum]
  rw [this]
  obtain rfl | pos := r.eq_zero_or_pos
  · simp
  refine (k _ (isPower_pow w pos)).trans ?_
  rw [← exp_nat_mul, show C * Z.pos (z ^ r) = r * (C * Z.pos z) by simp; ring]
  gcongr; apply le_max_left

end FiniteCoverTheory.Isolation
