import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.DiscreteSeriesExponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace SegmentsLc
open BoundedParameterInverseRoots ParameterBijection
variable {n d k : ℕ} {π : Irr v n} {ρ : Irr v d} {σ φ φ' : CompletionLanglandsSubgroup t → ℂ} {x : ℝ} (H : Ctx L R a ε par) (P : St_parts t)
include H
theorem parts_add {s s'} (b : Parts φ s) (b' : Parts φ' s') : Parts (φ + φ') (s + s') ∧ flat (s + s') = flat s + flat s' := by
  have S := (s_slopes H.set.place).1
  refine ⟨⟨fun k => ⟨fun g g' e => congrArg₂ (· + ·) ((b.1 k).1 g g' e) ((b'.1 k).1 g g' e), ?_⟩, ?_⟩, Finsupp.sum_add_index' (by simp) (by simp [add_mul])⟩
  · obtain ⟨r, e⟩ := (b.1 k).2
    obtain ⟨r', e'⟩ := (b'.1 k).2
    exact ⟨r + r', (S _ _).2 ⟨by simp [((S _ _).1 e).1, ((S _ _).1 e').1], slopes_add ((S _ _).1 e).2 ((S _ _).1 e').2⟩⟩
  · rw [b.2, b'.2, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]

include P
variable (i : Irred σ) (u : NoMonodromy σ)
include i u
theorem flat_eq (e : par π = nu x * σ * sym k) {s} (b : Parts (par π) s) : (seg σ x k).sum = flat s := by
  obtain rfl : s = Finsupp.single k (nu x * σ) := (P.parts n _ (H.built.bijection.parameter π)).unique b ⟨fun j => by
    rw [Finsupp.single_apply]
    split_ifs
    · obtain ⟨r, τ, e⟩ := exists_par H i x
      exact ⟨noMonodromy_nu _ u, r, e ▸ H.built.bijection.parameter τ⟩
    · exact ⟨fun _ _ _ => rfl, 0, 1, continuous_const, fun g => by simp⟩, by rw [Finsupp.sum_single_index (zero_mul _), e]⟩
  rw [flat, Finsupp.sum_single_index (zero_mul _), Finset.mul_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_)
  rw [mul_right_comm, ← nu_add]
  exact congrArg (nu · * σ) (by push_cast; ring)

theorem segment [Footing] (s : ρ.Supercuspidal) (e : par ρ = nu x * σ) : ρ.Segment k π ↔ par π = nu (x + k / 2 : ℝ) * σ * sym k := by
  have B := H.built.bijection
  induction k generalizing n ρ x with
  | zero =>
    rw [show nu (x + (0 : ℕ) / 2 : ℝ) * σ * sym 0 = par ρ from funext fun g => by simp [e, sym, QuaternionForms.spinChar_zero]]
    refine ⟨fun b => ?_, fun b => ?_⟩
    · cases b with | zero _ _ b => exact ((B.injective _ _).2 b).symm
    · obtain rfl := rank_eq H b
      exact .zero _ _ ((B.injective _ _).1 b.symm)
  | succ k ih =>
    have f {ρ' : Irr v d} (tw : ρ.Twist ρ' (absPow 1)) {m} (τ : Irr v m) : ρ'.Segment k τ ↔ par τ = nu (x + (k + 1 : ℕ) / 2 + 1 / 2 : ℝ) * σ * sym k := by
      refine (ih (π := τ) (x := 1 + x) ((Irr.Twist.supercuspidal (χ := absHom 1) tw (continuous_absHom 1)).1 s) (by rw [B.twist _ _ _ tw, e, ← mul_assoc, ← nu_add]; simp)).trans ?_
      rw [show 1 + x + k / 2 = x + (k + 1 : ℕ) / 2 + 1 / 2 by push_cast; ring]
    have g {n} {π : Irr v n} (b : par π = nu (x + (k + 1 : ℕ) / 2 : ℝ) * σ * sym (k + 1)) :
        ∃ (m : ℕ) (h : m + d = n) (τ : Irr v m), π.Embeds h τ ρ ∧ par τ = nu (x + (k + 1 : ℕ) / 2 + 1 / 2 : ℝ) * σ * sym k := by
      obtain ⟨m, m', h, τ, τ', em, c, c'⟩ := step H P i u b
      replace c' : par τ' = par ρ := by rw [c', e]; simp
      obtain rfl := rank_eq H c'
      exact ⟨m, h, τ, em.congr (.refl _) (.refl _) ((B.injective _ _).1 c'), c⟩
    refine ⟨fun b => ?_, fun b => ?_⟩
    · cases b with | succ h _ ρ' _ τ _ tw b em => ?_
      obtain ⟨n', π', c⟩ := exists_par H ((P.irred _).2 ⟨σ, k + 1, i, u, rfl⟩) (x + (k + 1 : ℕ) / 2)
      rw [← mul_assoc] at c
      obtain ⟨m, h', τ', em', c'⟩ := g c
      have w := c'.trans ((f tw τ).1 b).symm
      obtain rfl := rank_eq H w
      obtain rfl := h.symm.trans h'
      exact ((B.injective _ _).2 (iso_of_apart (apart H P i u ((f tw τ).1 b) s (pure H i.1 e) (by push_cast; linarith)) em
        (em'.congr (.refl _) ((B.injective _ _).1 w) (.refl _)))).trans c
    · obtain ⟨m, h, τ, em, c⟩ := g b
      obtain ⟨ρ', tw⟩ := ρ.exists_twist 1
      exact .succ h ρ ρ' k τ π tw ((f tw τ).2 c) em
end SegmentsLc
open SegmentsLc BoundedParameterInverseRoots

theorem c_segments [Footing] (H : Ctx L R a ε par) (P : St_parts t) (S : St_split par) : KeepsSegments par ∧ KeepsSupports par := by
  have B := H.built.bijection
  refine ⟨fun n π => ⟨fun d ρ k s => ?_, fun b => ?_⟩, fun n π s b => ⟨?_, fun c T d => ?_⟩⟩
  · obtain ⟨u, x, i⟩ := (B.supercuspidal ρ).1 s
    rw [segment H P i (noMonodromy_nu _ u) (x := -x) s (by rw [ofReal_neg, nu_neg_mul]), ← mul_assoc, ← nu_add]
    simp
  · obtain ⟨σ, k, i, u, e⟩ := (P.irred _).1 ((B.discrete π).1 b)
    obtain ⟨d, ρ, c⟩ := exists_par H i (-(k / 2))
    have s := (B.supercuspidal ρ).2 ⟨c ▸ noMonodromy_nu _ u, k / 2, by rwa [c, ofReal_neg, nu_mul_neg]⟩
    exact ⟨d, ρ, k, s, (segment H P i u s c).2 (by simp [e, nu_zero])⟩
  · induction n using Nat.strong_induction_on generalizing s with | _ n ih => ?_
    obtain ⟨π₀, x, c, tw⟩ | ⟨m, m', h, τ, τ', x, em, e, -⟩ := S n π
    · obtain ⟨σ, k, i, u, e⟩ := (P.irred _).1 ((B.discrete π₀).1 c)
      replace e : par π = nu x * σ * sym k := by rw [B.twist _ _ _ tw, e, mul_assoc]
      exact (exists_support L π).imp fun T d => ⟨d, (congrArg _ (support H P i u e d)).trans (flat_eq H P i u e b)⟩
    · obtain ⟨s₁, b₁⟩ := (P.parts _ _ (B.parameter τ)).exists
      obtain ⟨s₂, b₂⟩ := (P.parts _ _ (B.parameter τ')).exists
      obtain rfl := (P.parts _ _ (B.parameter π)).unique b (e ▸ (parts_add H b₁ b₂).1)
      have := τ.pos
      have := τ'.pos
      obtain ⟨T, c, d⟩ := ih m (by omega) τ _ b₁
      obtain ⟨T', c', d'⟩ := ih m' (by omega) τ' _ b₂
      exact ⟨_, .step h π τ τ' T T' em c c', by rw [Multiset.map_add, Multiset.sum_add, d, d', (parts_add H b₁ b₂).2]⟩
  · obtain ⟨σ, k, i, u, e⟩ := (P.irred _).1 ((B.discrete π).1 c)
    replace e : par π = nu (0 : ℝ) * σ * sym k := by simp [e, nu_zero]
    exact (congrArg _ (support H P i u e d)).trans (flat_eq H P i u e b)

end GeneralLinearForms.LocalBijection
