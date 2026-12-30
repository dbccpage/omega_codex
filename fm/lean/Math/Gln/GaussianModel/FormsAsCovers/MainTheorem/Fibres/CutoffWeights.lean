import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.ProductRecurrence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.UniformBound

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Global FormsAsCovers.Period Filter NumberField Real
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph IsGauss)
open GaussianFoundations.Ideles (Place)

variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {P ι : Type} [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes (Fld n) Y ι}
  {𝒯 : AddSubmonoid (Y → ℝ)} {D : Base B (total P) 𝒯} {S : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {pr : P → Pair n} {𝔭 : Place (Fld n)}
  {ρ : ℝ → ℝ} {s : ℝ}

variable (N φ ρ) in
def weightOf : Lattices n N → ℝ := Cusp.weight N φ fun σ => (ρ (-σ) * exp ((frank n - 1) / 2 * σ) : ℝ)

variable (N φ) in
def weightTestProduct (l : List ((P → Pair n) × ℂ)) (Z : P → ℝ) (ρ : ℝ → ℝ) : Operator P := fun T χ => l.foldr (fun x => test x.1 T (weightOf N (x.2 • φ) ρ) Z) χ

structure IsCutoff (s : ℝ) (ρ : ℝ → ℝ) : Prop where
  lipschitz : LocallyLipschitz ρ
  near {x} : ρ x ≠ 0 → |x - s| ≤ 1 / 4

theorem IsCutoff.compact (h : IsCutoff s ρ) : HasCompactSupport ρ := .intro (isCompact_closedBall s (1 / 4)) fun _ => Not.imp_symm h.2

theorem IsCutoff.mul (h : IsCutoff s ρ) {f : ℝ → ℝ} (l : LocallyLipschitz f) : IsCutoff s (ρ * f) := ⟨(weights ℝ).mul_mem h.1 l, fun z => h.2 (left_ne_zero_of_mul z)⟩

theorem isCutoff_plateau (s) : IsCutoff s fun x => plateau (-x + s) :=
  ⟨(((show ContDiff ℝ 1 fun x : ℝ => 2 - 8 * x by fun_prop).locallyLipschitz.comp
    (lipschitzWith_one_norm.locallyLipschitz.comp (LocallyLipschitz.id.neg.add (.const s)))).const_min 1).const_max 0, fun {x} z => by
      contrapose! z
      exact max_eq_left (min_le_of_right_le (by rw [neg_add_eq_sub, abs_sub_comm]; linarith))⟩

omit [NeZero n] in
theorem IsCutoff.spot (h : IsCutoff s ρ) {z} (ne : weightOf (n := n) N φ ρ z ≠ 0) : |spot z + s| ≤ 1 / 4 := by
  rw [← abs_neg, neg_add']; exact h.2 fun e => ne (by simp [weightOf, Cusp.weight, e])

variable (tame : Cusp.IsTame N φ)
include tame

theorem IsCutoff.isShort (h : IsCutoff s ρ) : IsShort (weightOf (n := n) N φ ρ) (-s) :=
  ⟨tame.isWeight (Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp ((weights ℝ).mul_mem (h.1.comp LocallyLipschitz.id.neg)
    (show ContDiff ℝ 1 fun σ : ℝ => exp ((frank n - 1) / 2 * σ) by fun_prop).locallyLipschitz))
    ((h.compact.comp_homeomorph (.neg ℝ)).mul_right.comp_left Complex.ofReal_zero), fun z => sub_neg_eq_add _ s ▸ h.spot z⟩

variable (N) in
omit tame in
def IsNear (T : Sheaves P) (Z U : P → ℝ) (c a : ℝ) (Φ Ψ : Operator P) : Prop := ∀ ⦃b χ⦄, T.IsTest (T.LiesOn Z) b χ →
  ∃ e, T.IsTest (T.LiesOn Z) (a * b) e ∧ ∀ M, T.LiesOn Z M → T.LiesOn U M → Φ T χ M = c * Ψ T χ M + e M

variable [IsGauss (Fld n)] [Countable 𝒯] (good : 𝔭 ∉ S) (cut : IsCutoff s ρ)
include good cut

theorem IsFactor.isNear (h : IsFactor N D S pr) : ∀ᶠ T in theories P d, ∃ E, ∀ (x ε : ℚ) (ψ : 𝒯), (0 : ℝ) < ε → Window (1 / 16) s ψ.1 →
    (∀ y ∈ tsupport ψ.1, |ρ (Y.pos y) - ρ x| ≤ ε) → IsNear T (D.special 𝔭) (D.band ψ) (ρ x) (E * ε) (fun T => test pr T (weightOf N φ ρ) (D.special 𝔭))
      fun T => test pr T (weightAt N φ 1 s) (D.special 𝔭) := by
  have sp := h.isSpecial good
  obtain ⟨H, cH, norm⟩ := exists_norm N h.1 h.liesOver.places.two
  obtain ⟨e, q, E, norm⟩ := norm d
  obtain ⟨C, bound⟩ := tame.bound (n := n) e
  let f (x ε : ℚ) (y : ℝ) := max (-ε : ℝ) (min ε (ρ y - ρ x))
  have lip (x ε) : LocallyLipschitz (f x ε) := ((cut.1.sub (.const _)).const_min _).const_max _
  have small (x ε) := (isCutoff_plateau (snap s)).mul (lip x ε)
  have sum (x ε : ℚ) := (isCutoff_plateau (snap s)).mul ((LocallyLipschitz.const (ρ x)).add (lip x ε))
  have le (x ε : ℚ) := eventually_imp_distrib_left.2 fun p : (0 : ℝ) < ε => norm (ρ := id) (fun _ => id) sp ((small x ε).isShort tame)
    (bound _ (ε * exp (|((frank n : ℝ) - 1) / 2| * (|snap s| + 1))) (|snap s| + 1) (by positivity) fun σ z => by
      have := abs_le.1 ((small x ε).2 (left_ne_zero_of_mul (Complex.ofReal_ne_zero.1 z)))
      have l : |σ| ≤ |snap s| + 1 := abs_le.2 (by constructor <;> linarith [le_abs_self (snap s), neg_abs_le (snap s)])
      refine ⟨?_, l⟩
      grw [Complex.norm_real, norm_eq_abs, abs_mul, Pi.mul_apply, abs_mul, abs_exp, ← l, ← abs_mul _ σ, ← le_abs_self (_ * σ), show |f x ε (-σ)| ≤ ε by simp [f, abs_le, p.le],
        show |plateau _| ≤ 1 by simp [plateau, abs_le], one_mul])
  have eq (x ε : ℚ) (ψ : 𝒯) := eventually_imp_distrib_left.2 fun k : Window (1 / 16) s ψ.1 ∧ ∀ y ∈ tsupport ψ.1, |ρ (Y.pos y) - ρ x| ≤ ε =>
    sp.congr_weight (d := d) (cut.isShort tame) ((sum x ε).isShort tame) (D.band_mem_div ψ.2) fun p z a b g => by
      obtain far | near := lt_or_ge (1 / 2) |spot z + s|
      · rw [of_not_not fun e => far.not_ge ((cut.spot (N := N) (φ := φ) e).trans (by norm_num))]
        exact .symm (of_not_not fun e => far.not_ge (abs_le.2 (by constructor <;> linarith [abs_le.1 ((sum x ε).spot e), round_sub_self_bounds s])))
      obtain ⟨y, m, l⟩ := (h.liesOver.band ψ.2).choose_spec.2 ⟨p, sp.1.mem p a⟩ b
      have u : |Y.pos y - s| ≤ 1 / 16 := closure_minimal (fun _ z => (k.1.near z).le) (isCompact_abs_pos_sub_le _ s).isClosed m
      have e : spot z = -Y.pos y := graph_apart (pr p).det_fixed g.ne' (right_ne_zero_of_mul (b.trans_le l).ne')
        (abs_lt.2 (by constructor <;> linarith [abs_le.1 u, abs_le.1 near, log_two_gt_d9]))
      have := abs_le.1 (k.2 y m)
      simp only [weightOf, Cusp.weight, e, neg_neg, Pi.mul_apply, plateau_eq (σ := -Y.pos y) (s := s) (by rwa [neg_add_eq_sub, abs_sub_comm]), f, min_eq_right this.2,
        max_eq_right this.1, add_sub_cancel, one_mul]
  have lin (x ε : ℚ) := sp.linear (d := d) (isShort_weightAt tame 1 s) ((small x ε).isShort tame) (ρ x) 1
  simp only [← eventually_countable_forall] at le eq lin
  filter_upwards [le, eq, lin, eventually_theories_of_rich (Space.eventually_absorbs (Y := total P) cH)] with T le eq lin ⟨R, one, big⟩
  refine ⟨E * R ^ q * C * exp (|((frank n : ℝ) - 1) / 2| * (|snap s| + 1)) * exp (|snap s| + 1) ^ e, fun x ε ψ p w k b χ t =>
    ⟨_, (le x ε p R one big t).of_le (le_of_eq (by ring)), fun M m on => ?_⟩⟩
  refine (eq x ε ψ ⟨w, k⟩ t M m on).trans (.trans ?_ ((lin x ε t M m).trans (by rw [one_mul]; rfl)))
  congr 1; ext z
  simp only [weightOf, weightAt, Cusp.weight, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, one_mul, Complex.re_ofReal_mul, neg_neg, smul_eq_mul]; ring

theorem isNear {l : List ((P → Pair n) × ℂ)} (h : ∀ x ∈ l, IsFactor N D S x.1) (supply : IsDenseProfileMonoid 𝒯) : IsLocal (D.special 𝔭) d (weightTestProduct N φ l (D.special 𝔭) ρ) ∧
    ∀ᶠ T in theories P d, ∃ E, ∀ (x ε : ℚ) (ψ : 𝒯), (0 : ℝ) < ε → Window (1 / 16) s ψ.1 → (∀ y ∈ tsupport ψ.1, |ρ (Y.pos y) - ρ x| ≤ ε) →
      IsNear T (D.special 𝔭) (D.band ψ) (ρ x ^ l.length) (E * ε) (weightTestProduct N φ l (D.special 𝔭) ρ) (factorTestProduct N φ l (D.special 𝔭) s) := by
  obtain ⟨C, le⟩ := cut.1.continuous.bounded_above_of_compact_support cut.compact
  induction l with
  | nil => exact ⟨isLocal_id, .of_forall fun T => ⟨0, fun _ _ _ _ _ _ _ _ t => ⟨_, (t.smul 0).of_le (by simp), by simp [factorTestProduct, weightTestProduct]⟩⟩⟩
  | cons pr l i =>
    obtain ⟨h, k⟩ := List.forall_mem_cons.1 h
    have loc := (h.areFibreIndependent_test (d := d) (tame_smul tame pr.2) supply).isLocal good s
    refine ⟨((h.isSpecial good).isLocal (cut.isShort (tame_smul tame pr.2))).comp (i k).1 (D.special_div 𝔭), ?_⟩
    filter_upwards [h.isNear (tame_smul tame pr.2) good cut, (i k).2, (i k).1.bound, loc.bound, ((areFibreIndependent_factorTestProduct tame k supply).isLocal good s).bound, loc.linear,
      eventually_countable_forall.2 fun ψ : 𝒯 => loc.congr (D.band_mem_div ψ.2)] with T ⟨E, one⟩ ⟨E', two⟩ ⟨A, a⟩ ⟨A', a'⟩ ⟨_, all⟩ linear congr
    refine ⟨C * A' * E' + E * A, fun x ε ψ p w k b χ t => ?_⟩
    obtain ⟨⟨e, u, eq⟩, e', v, eq'⟩ := And.intro (one x ε ψ p w k (a t)) (two x ε ψ p w k t)
    refine ⟨_, (((a' v).smul (ρ x)).add u).of_le (by linarith [mul_le_mul_of_nonneg_right (show |ρ x| ≤ C from le x) (a' v).2]), fun M m on => (eq M m on).trans ?_⟩
    have := (congr ψ (a t) (((all t).smul (ρ x ^ l.length)).add (v.smul 1)) (by simpa using eq') M m on).trans (linear (all t) v _ _ M m)
    dsimp only at this ⊢
    rw [this]; simp [factorTestProduct]; ring

end FormsAsCovers.Summit.Fibres
