import Gln.GaussianModel.ArthurParameters.Arithmetic.Completion
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.AdelesOfExtension
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.CyclicNorm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.RamificationInertia.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Filter Topology Module GaussianFoundations.Ideles Norms
open scoped AdeleRing Classical
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field L] [NumberField L] (f : E →+* F) (w : Place F)

def below : Place E := letI := f.toAlgebra; w.under (𝓞 E)

def localDegree : ℕ := letI := f.toAlgebra; w.asIdeal.ramificationIdx (𝓞 E) * w.asIdeal.inertiaDeg (𝓞 E)

theorem localDegree_ne : localDegree f w ≠ 0 := letI := f.toAlgebra; (Nat.mul_pos (w.asIdeal.ramificationIdx_pos (𝓞 E)) (w.asIdeal.inertiaDeg_pos (𝓞 E))).ne'

variable {w} {v : Place E}

theorem norm_eq_pow_iff [Algebra E F] [w.asIdeal.LiesOver v.asIdeal] {x : v.adicCompletion E} {y : w.adicCompletion F} :
    ‖y‖ = ‖x‖ ^ (w.asIdeal.ramificationIdx (𝓞 E) * w.asIdeal.inertiaDeg (𝓞 E)) ↔ Valued.v y = Valued.v x ^ w.asIdeal.ramificationIdx (𝓞 E) := by
  have e := (w.asIdeal.ramificationIdx_pos (𝓞 E)).ne'
  by_cases a : x = 0
  · simp [a, e, (w.asIdeal.inertiaDeg_pos (𝓞 E)).ne']
  by_cases b : y = 0
  · simp [b, eq_comm (a := (0 : ℝ)), eq_comm (a := (0 : WithZero _)), a]
  have p := (WithZero.exp_log ((Valued.v.ne_zero_iff).2 a)).symm
  have q := (WithZero.exp_log ((Valued.v.ne_zero_iff).2 b)).symm
  generalize WithZero.log (Valued.v x) = i at p
  generalize WithZero.log (Valued.v y) = j at q
  rw [norm_eq_zpow p, norm_eq_zpow q, p, q, ← WithZero.exp_nsmul, WithZero.exp_inj, ← zpow_right_inj₀ (pnorm_pos w) (one_lt_pnorm' w).ne']
  simp only [pnorm, ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, Nat.cast_mul, nsmul_eq_mul]
  ring_nf

theorem exists_localMap (h : below f w = v) : ∃ g : v.adicCompletion E →+* w.adicCompletion F,
    Continuous g ∧ (∀ x, g (algebraMap E _ x) = algebraMap F _ (f x)) ∧ ∀ x, ‖g x‖ = ‖x‖ ^ localDegree f w := by
  have norm (x) : ‖algebraMap F (w.adicCompletion F) (f x)‖ = ‖algebraMap E (v.adicCompletion E) x‖ ^ localDegree f w := by
    let := f.toAlgebra
    have : w.asIdeal.LiesOver v.asIdeal := ⟨h ▸ rfl⟩
    refine norm_eq_pow_iff.2 ?_
    rw [valued_algebraMap, valued_algebraMap, ← Ideal.ramificationIdx'_eq_ramificationIdx _ w.asIdeal v.ne_bot]
    exact (v.valuation_liesOver F w x).symm
  have d := v.denseRange_algebraMap E
  obtain ⟨g, c, e⟩ : ∃ g : v.adicCompletion E →+ w.adicCompletion F, Continuous g ∧ ∀ x, g (algebraMap E _ x) = algebraMap F _ (f x) :=
    exists_extension (algebraMap E (v.adicCompletion E)).toAddMonoidHom d ((algebraMap F (w.adicCompletion F)).comp f).toAddMonoidHom
      (tendsto_zero_iff_norm_tendsto_zero.2 ((((continuous_norm.pow _).tendsto' 0 0 (by simp [localDegree_ne])).comp tendsto_comap).congr fun x => (norm x).symm))
  exact ⟨{ g with map_one' := by simpa only [map_one] using! e 1, map_mul' := (d.induction_on₂ (isClosed_eq (c.comp continuous_mul) (c.fst'.mul c.snd')) fun x y =>
    show g _ = g _ * g _ by rw [← map_mul, e, e, e, map_mul, map_mul]) }, c, e,
    fun x => d.induction_on (p := fun x => ‖g x‖ = ‖x‖ ^ localDegree f w) x (isClosed_eq c.norm (by fun_prop)) fun x => by rw [e, norm]⟩

@[irreducible] def localMap (h : below f w = v) : v.adicCompletion E →+* w.adicCompletion F := (exists_localMap f h).choose

section
variable {f} (h : below f w = v)

@[fun_prop] theorem continuous_localMap : Continuous (localMap f h) := by unfold localMap; exact (exists_localMap f h).choose_spec.1
theorem localMap_algebraMap (x) : localMap f h (algebraMap E _ x) = algebraMap F _ (f x) := by unfold localMap; exact (exists_localMap f h).choose_spec.2.1 x
theorem norm_localMap (x) : ‖localMap f h x‖ = ‖x‖ ^ localDegree f w := by unfold localMap; exact (exists_localMap f h).choose_spec.2.2 x
theorem localMap_le_one {x} : ‖localMap f h x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by rw [norm_localMap, pow_le_one_iff_of_nonneg (norm_nonneg _) (localDegree_ne f w)]
theorem localMap_lt_one {x} : ‖localMap f h x‖ < 1 ↔ ‖x‖ < 1 := by rw [norm_localMap, pow_lt_one_iff_of_nonneg (norm_nonneg _) (localDegree_ne f w)]

theorem localMap_le_nat {x} {N : ℕ} : ‖localMap f h x‖ ≤ ‖(N : w.adicCompletion F)‖ ↔ ‖x‖ ≤ ‖(N : v.adicCompletion E)‖ := by
  rw [← map_natCast (localMap f h), norm_localMap, norm_localMap, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (localDegree_ne f w)]

theorem ev_adeleMap : ∀ x, ev w (adeleMap f x) = localMap f h (ev v x) := eq_of_pair fun _ _ => by simp only [adeleMap_pair, ev_pair, localMap_algebraMap]

end

@[simp] theorem norm_localMap_self {θ : F →+* F} (h : below θ w = w) (x) : ‖localMap θ h x‖ = ‖x‖ := by
  obtain ⟨N, ne, lt⟩ := exists_nat_small {w} fun _ => one_pos
  have := norm_localMap h N
  rw [map_natCast] at this
  rw [norm_localMap, ← (pow_right_inj₀ (by simpa using ne) (lt w (by simp)).ne).1 ((pow_one _).trans this), pow_one]

theorem below_surjective : Function.Surjective (below f) := fun v => by
  let := f.toAlgebra
  obtain ⟨⟨P, p, o⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 F)
  exact ⟨⟨P, p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, IsDedekindDomain.HeightOneSpectrum.ext o.1.symm⟩

theorem adeleMap_mem_multiples {x N} : adeleMap f x ∈ multiples F N ↔ x ∈ multiples E N := by
  rw [mem_multiples, mem_multiples, (below_surjective f).forall]
  exact forall_congr' fun w => by rw [ev_adeleMap rfl, localMap_le_nat]

theorem adeleMap_mem_integral {x} : adeleMap f x ∈ integral F ↔ x ∈ integral E := by simpa using adeleMap_mem_multiples f (N := 1)

variable (F) in
abbrev Spot := InfinitePlace F ⊕ Place F

namespace Spot

def field : Spot F → Type
  | .inl w => w.Completion
  | .inr w => w.adicCompletion F

instance : ∀ p : Spot F, NormedField p.field
  | .inl w => (inferInstance : NormedField w.Completion)
  | .inr w => (inferInstance : NormedField (w.adicCompletion F))

def eval : ∀ p : Spot F, 𝔸[F] →+* p.field
  | .inl w => (Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) w).comp (RingHom.fst (InfiniteAdeleRing F) _)
  | .inr w => ev w

def under : Spot F → Spot E := Sum.map (·.comap f) (below f)

theorem ext {x y : 𝔸[F]} (h : ∀ p : Spot F, p.eval x = p.eval y) : x = y := Prod.ext (funext fun w => h (.inl w)) (Subtype.ext (funext fun w => h (.inr w)))

theorem exists_adele (x : ∀ p : Spot F, p.field) (h : ∀ᶠ v in cofinite, ‖x (.inr v)‖ ≤ 1) : ∃ z, ∀ p, eval p z = x p :=
  ⟨(fun w => x (.inl w), ⟨fun v => x (.inr v), h.mono fun _ => mem_integers.2⟩), by rintro (w | w) <;> rfl⟩

theorem norm_adeleMap : ∀ p : Spot F, ∃ k : ℕ, k ≠ 0 ∧ ∀ x, ‖p.eval (adeleMap f x)‖ = ‖(p.under f).eval x‖ ^ k
  | .inl w => ⟨1, one_ne_zero, fun x => by
    have : ∀ x, mixedEmbedding.normAtPlace w (arch (adeleMap f x)) = mixedEmbedding.normAtPlace (w.comap f) (arch x) := eq_of_pair (by simp)
    simpa only [normAtPlace_arch, pow_one] using! this x⟩
  | .inr w => ⟨_, localDegree_ne f w, fun x => (congrArg (‖·‖) (ev_adeleMap (w := w) rfl x)).trans (norm_localMap _ _)⟩

theorem map_congr {p : Spot F} {x y} (e : (p.under f).eval x = (p.under f).eval y) : p.eval (adeleMap f x) = p.eval (adeleMap f y) := by
  obtain ⟨k, ne, h⟩ := norm_adeleMap f p
  simpa [e, ne, sub_eq_zero] using h (x - y)

theorem iterate_congr (θ : F →+* F) (k) {p : Spot F} {x y} (e : ((under θ)^[k] p).eval x = ((under θ)^[k] p).eval y) :
    p.eval ((adeleMap θ)^[k] x) = p.eval ((adeleMap θ)^[k] y) := by
  induction k generalizing p with
  | zero => exact e
  | succ k ih => simpa only [Function.iterate_succ_apply'] using map_congr θ (ih (p := under θ p) e)

theorem under_inl_ne {θ : F →+* F} (big : 2 < orderOf θ) (w) : under θ (.inl w) ≠ .inl w := fun e => by
  have e : w.comap θ = w := Sum.inl_injective e
  rw [← w.mk_embedding, InfinitePlace.comap_mk, InfinitePlace.mk_eq_iff] at e
  refine big.not_ge (orderOf_le_of_pow_eq_one two_pos (RingHom.ext fun x => w.embedding.injective ?_))
  obtain e | e := e
  · exact congr($e (θ x)).trans congr($e x)
  · simpa [← congr($e (θ x))] using congr($e x)

theorem exists_index {θ : F →+* F} {l} (prime : l.Prime) (e : θ ^ l = 1) : ∃ κ : Spot F → ZMod l, ∀ p, under θ p ≠ p → ∀ k, κ ((under θ)^[k] p) = κ p + k := by
  have : Fact l.Prime := ⟨prime⟩
  have it (k p) : (under θ)^[k] p = under (θ ^ k) p := by
    induction k generalizing p with
    | zero => cases p <;> rfl
    | succ k ih => rw [Function.iterate_succ_apply, ih, pow_succ']; cases p <;> rfl
  have per (p) : Function.IsPeriodicPt (under θ) l p := (it l p).trans (by rw [e]; cases p <;> rfl)
  let r (p : Spot F) := Classical.epsilon fun q => ∃ k, (under θ)^[k] q = p
  choose κ h using fun p => Classical.epsilon_spec (p := fun q => ∃ k, (under θ)^[k] q = p) ⟨p, 0, rfl⟩
  refine ⟨(κ ·), fun p ne k => ?_⟩
  have same : r ((under θ)^[k] p) = r p := congrArg Classical.epsilon (funext fun q => propext ⟨fun ⟨j, e⟩ => ⟨l * k - k + j, by
    rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ prime.pos)]; exact (per p).mul_const k⟩,
    fun ⟨j, e⟩ => ⟨k + j, by rw [Function.iterate_add_apply, e]⟩⟩)
  change ∀ p, (under θ)^[κ p] (r p) = p at h
  have min := Function.minimalPeriod_eq_prime (per (r p)) fun e => ne (by rw [← h p, (e.iterate _).eq]; exact e)
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  refine Function.iterate_injOn_Iio_minimalPeriod ((Nat.mod_lt _ prime.pos).trans_eq min.symm) ((Nat.mod_lt _ prime.pos).trans_eq min.symm) ?_
  simp only [(per _).iterate_mod_apply]
  rw [add_comm, Function.iterate_add_apply, h, ← same, h]

end Spot

theorem one_mem_span_fixed {K R : Type} [Field K] [CommRing R] (i : K →+* R) {θ : K →+* K} (pos : 0 < orderOf θ) (Θ : R →+* R) (h : Function.Semiconj i θ Θ)
    {c} (e : twistedNorm Θ c (orderOf θ) = 1) : 1 ∈ Ideal.span {b | c * Θ b = b} := by
  have top := span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom K K).comp (fun k : Fin (orderOf θ) => (θ ^ k.1).toMonoidHom)
    fun a b e => Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 (RingHom.coe_monoidHom_injective e)))
  have (x : Fin (orderOf θ) → K) : ∑ k : Fin _, twistedNorm Θ c k * i (x k) ∈ Ideal.span {b | c * Θ b = b} := by
    induction top.ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
    | mem x m =>
      obtain ⟨a, rfl⟩ := m
      refine Ideal.subset_span ?_
      have := (Finset.sum_range_succ' (fun k => twistedNorm Θ c k * i ((θ ^ k) a)) (orderOf θ)).symm.trans (Finset.sum_range_succ _ _)
      simp only [e, pow_orderOf_eq_one, twistedNorm, pow_zero, add_left_inj, Finset.sum_range] at this
      refine Eq.trans ?_ this
      simp only [map_sum, Finset.mul_sum, map_mul, ← h.eq, mul_assoc, pow_succ']; rfl
    | zero => simp
    | add x y _ _ p q => simpa [mul_add, Finset.sum_add_distrib] using add_mem p q
    | smul a x _ p => simpa [Finset.mul_sum, mul_left_comm] using Ideal.mul_mem_left _ (i a) p
  simpa [Pi.single_apply, twistedNorm] using this (Pi.single ⟨0, pos⟩ 1)

theorem hilbert90_field {K : Type} [Field K] {θ : K →+* K} (pos : 0 < orderOf θ) {c} (e : twistedNorm θ c (orderOf θ) = 1) : ∃ b : Kˣ, c * θ b = b := by
  by_contra! no
  exact one_ne_zero (Ideal.span_le (I := ⊥).2 (fun b e => by_contra fun ne => no (.mk0 b ne) e) (one_mem_span_fixed (.id K) pos θ (fun _ => rfl) e))

theorem hilbert90_idele {θ : F →+* F} (pos : 0 < orderOf θ) {c : 𝔸[F]ˣ} (e : twistedNorm (adeleMap θ) c.1 (orderOf θ) = 1) : ∃ b : 𝔸[F]ˣ, c * adeleMap θ b = b := by
  obtain ⟨T, sub, one⟩ := Submodule.mem_span_finite_of_mem_span (one_mem_span_fixed (algebraMap F 𝔸[F]) pos _ (fun x => (adeleMap_algebraMap θ x).symm) e)
  have fixed : ∀ b ∈ insert 0 T, c * adeleMap θ b = b := (Finset.forall_mem_insert ..).2 ⟨by simp, sub⟩
  let P (p : Spot F) (b : 𝔸[F]) := b ∈ insert 0 T ∧ ∀ a ∈ insert 0 T, ‖p.eval a‖ ≤ ‖p.eval b‖
  have max (p) : P p (Classical.epsilon (P p)) := Classical.epsilon_spec (Finset.exists_max_image _ (‖p.eval ·‖) (Finset.insert_nonempty ..))
  have same (p : Spot F) : P (p.under θ) = P p := funext fun b => propext <| and_congr_right fun mb => forall₂_congr fun a ma => by
    obtain ⟨k, ne, h⟩ := p.norm_adeleMap θ
    conv_rhs => rw [← fixed a ma, ← fixed b mb]
    simp only [map_mul, norm_mul, h]
    rw [mul_le_mul_iff_right₀ (norm_pos_iff.2 (c.isUnit.map p.eval).ne_zero), pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) ne]
  obtain ⟨z, h⟩ := Spot.exists_adele (fun p => p.eval (Classical.epsilon (P p)))
    (((insert 0 T).eventually_all.2 fun b _ => eventually_norm_le b).mono fun v h => h _ (max _).1)
  have : IsUnit z := isUnit_of_dvd_one <| Ideal.mem_span_singleton.1 <| (Ideal.span_le.2 fun b m => by
    have le (p : Spot F) := ((max p).2 b (Finset.mem_insert_of_mem m)).trans_eq congr(‖$(h p)‖).symm
    obtain ⟨y, e⟩ := Spot.exists_adele (fun p => p.eval b / p.eval z) (.of_forall fun v => (norm_div _ _).trans_le (div_le_one_of_le₀ (le _) (norm_nonneg _)))
    exact Ideal.mem_span_singleton'.2 ⟨y, Spot.ext fun p => by rw [map_mul, e, div_mul_cancel_of_imp fun e => by simpa [e] using le p]⟩) one
  refine ⟨this.unit, Spot.ext fun p => ?_⟩
  rw [this.unit_spec, map_mul, Spot.map_congr θ (h _), same, ← map_mul, fixed _ (max p).1, h]

end ArthurParameters.Change
