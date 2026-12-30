import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.LeadingForms
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.ColumnSpan
import Gln.GaussianModel.AllRanks.Zeta.AdelicTestFunctions

set_option backward.isDefEq.respectTransparency false

namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open Grand.Column (lift tate cols)
open scoped Classical ComplexConjugate SchwartzMap

theorem tilde_periodic {E : Type} [Field E] [NumberField E] {a b N : ℕ} {Φ : Mat a b E → ℂ} (s : ∀ X, Φ X ≠ 0 → ∀ i j, N * X i j ∈ integral E)
    {X Y : Mat a b E} (h : ∀ i j, X i j - Y i j ∈ small E N 0) : tilde Φ X = tilde Φ Y := by
  simp only [tilde_eq, transform]
  refine congrArg _ (funext fun y => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => congrArg _ ?_))
  rw [eq_comm, ← div_eq_one, ← AddChar.map_sub_eq_div, neg_sub_neg, ← sub_dotProduct]
  refine psi_finite ((map_sum ..).trans (Finset.sum_eq_zero fun i _ => ?_)) (sum_mem fun i _ => fun v => ?_)
  · exact (map_mul ..).trans (mul_eq_zero_of_left (norm_le_zero_iff.1 (h i.1 i.2).1) _)
  · refine le_trans ?_ (s _ z i.1 i.2 v)
    rw [map_mul, map_mul, norm_mul, norm_mul, map_natCast]
    exact mul_le_mul_of_nonneg_right ((h i.1 i.2).2 v) (norm_nonneg _)

variable {n j : ℕ} [HasField n] {S V : Finset (Place (Fld n))} {α : Place (Fld n) → Fin (frank n) → ℂ} {f : GA (frank n) (Fld n) → ℂ} {L : ℂ → ℂ} {s : ℂ}
  {Ψ : Test (Fin n × Fin (frank n)) ℂ}

theorem IsProduct.exists_lift {φ : 𝓢(_, ℂ)} {F : Mat (frank n) j (Fld n) → ℂ} (p : IsProduct φ F) : ∃ Ψ, lift Ψ = F := by
  obtain ⟨b, c, e⟩ := p
  have d := bruhat_tilde (bruhat_tilde b)
  obtain ⟨M, m, first⟩ := b.rapid.support
  obtain ⟨N, ne, second⟩ := (bruhat_tilde d).rapid.support
  refine (Column.exists_lift (Φ := F) (mul_ne_zero m ne) (fun Y z i c => integral_of_dvd (first (fun p => Y p.1 p.2) z (i, c)) (M.dvd_mul_right N)) (fun X Y h => ?_)
    fun Y => ⟨c (fun v => Y.map (ev v)) • φ, fun u => ?_⟩).imp fun _ => And.right
  · simpa only [tilde_tilde d, tilde_tilde b, neg_neg] using tilde_periodic (Φ := tilde (tilde (tilde F))) (fun Y z i c => second (fun p => Y p.1 p.2) z (i, c))
      fun i c => ⟨(h i c).1, multiples_le (N.dvd_mul_left M) (h i c).2⟩
  · rw [e, mul_comm]
    exact congrArg₂ (c · * φ ·) (funext fun v => Matrix.ext fun _ _ => ev_withArch ..) (funext fun _ => arch_withArch ..)

theorem lift_moved (g) (h : GA j (Fld n)) (Ψ) (X : Mat (frank n) j (Fld n)) : lift (Test.turn h (Test.slide (resGL n g) 1 Ψ)) X = lift Ψ (g.1 * X * h.1) := by
  rw [Column.lift_turn, Column.lift_slide, Matrix.mul_assoc]

theorem IsGood.exists_lift {F} (h : IsGood V F) : ∃ Ψ : Test (Fin n × Fin (frank n)) ℂ, lift Ψ = F := by
  obtain ⟨b, φ, S, -, cut⟩ := h
  obtain ⟨Ψ, e⟩ := cut.1.exists_lift
  refine ⟨tate (tate (tate Ψ)), funext fun X => ?_⟩
  rw [← tilde_lift, ← tilde_lift, ← tilde_lift, tilde_tilde (bruhat_tilde (Column.bruhat_lift Ψ)), e, tilde_tilde b, neg_neg]

theorem IsGood.admissible {ℓ : Fin 2 → ℕ} [∀ i, Fact (ℓ i).Prime] (h : IsGood V (lift Ψ)) (ne : ℓ 0 ≠ ℓ 1) (m : ∀ i v, ↑(ℓ i) ∈ v.asIdeal → v ∈ V) :
    Tube.Admissible ℓ Ψ := by
  obtain ⟨b, φ, S, inside, cut⟩ := h
  obtain ⟨g, moved⟩ : ∃ g : GA (frank n) (Fld n), ∀ Y, (Test.fieldFourierTransform Ψ).mat (cols n Y) = tilde (lift Ψ) (Y * g.1) :=
    ⟨_⁻¹, fun Y => by rw [tilde_lift, tate, Column.lift_turn, Units.inv_mul_cancel_right, Column.lift_apply]⟩
  refine ⟨fun _ => Fact.out, ne, ?_, fun i => (cols n).surjective.forall.2 fun Y z => regularAt_cols fun v o d => z ?_,
    fun i => (cols n).surjective.forall.2 fun Y z => regularAt_cols fun v o d => z ?_⟩
  · obtain ⟨c, e⟩ := cut.product
    exact (inside.spansBy g).imp fun C h => (cols n).surjective.forall.2 fun Y z => h Y (left_ne_zero_of_mul (by rwa [moved, e] at z))
  · simpa only [tilde_tilde b, neg_neg, Column.lift_apply] using (cut.avoids v (m i v o)).2 (-Y) (by rw [det_neg, map_mul, d, mul_zero])
  · exact (moved Y).trans ((cut.avoids v (m i v o)).1 _ (by rw [det_mul, map_mul, d, zero_mul]))

structure ZeroWithTestFunctions (n : ℕ) [HasField n] where
  s : ℂ
  lower : (frank n - 1) / 2 < s.re
  upper : s.re < frank n / 2
  o : ℕ
  ℓ : Fin 2 → ℕ
  (f f' : GA (frank n) (Fld n) → ℂ)
  (Ψ Ψ' : Test (Fin n × Fin (frank n)) ℂ)
  root : IsRoot f s o
  root' : IsRoot f' s o
  admissible : Tube.Admissible ℓ Ψ
  admissible' : Tube.Admissible ℓ Ψ'
  lead_ne : leadForm Ψ f s o 1 ≠ 0
  lead_dual (g) : leadForm Ψ' f' s o (dual g) = conj (leadForm Ψ f s o g)

theorem ZeroWithTestFunctions.eventually_level (T : ZeroWithTestFunctions n) : ∀ᶠ N in 𝔸.divisible, N ≠ 0 ∧ (∀ i, T.ℓ i ∣ N) ∧ T.Ψ.level ∣ N ∧ T.Ψ'.level ∣ N :=
  𝔸.divisible_ne_zero.and ((eventually_all.2 fun i => 𝔸.divisible_dvd (T.admissible.prime i).ne_zero).and
    ((𝔸.divisible_dvd T.Ψ.level_pos.ne').and (𝔸.divisible_dvd T.Ψ'.level_pos.ne')))

theorem ZeroWithTestFunctions.exists_level (T : ZeroWithTestFunctions n) : ∃ N, N ≠ 0 ∧ (∀ i, T.ℓ i ∣ N) ∧ T.Ψ.level ∣ N ∧ T.Ψ'.level ∣ N := T.eventually_level.exists

open scoped Grand.𝔸

theorem eventually_away (T : Finset (Place (Fld n))) : ∀ᶠ p : Nat.Primes in cofinite, ∀ v ∈ T, ↑p.1 ∉ v.asIdeal := T.eventually_all.2 fun v _ => by
  obtain ⟨q, e, -⟩ := Restrict.exists_below v
  filter_upwards [eventually_cofinite_ne q] with p ne m using ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 ((e _).1 m)).symm)

theorem finite_above (n) [HasField n] (p : Nat.Primes) : {v : Place (Fld n) | ↑p.1 ∈ v.asIdeal}.Finite := by
  simpa only [Ideal.dvd_span_singleton] using Ideal.finite_factors (I := .span {(p.1 : 𝓞 (Fld n))}) (by simpa using p.2.ne_zero)

theorem IsPartialLFunction₂.nonempty_zeroWithTestFunctions (h : IsPartialLFunction₂ S α L) (two : 2 ≤ frank n) (c : IsForm S α f) (ne : f ≠ 0) (l : frank n / 2 < s.re) (r : s.re < (frank n + 1) / 2)
    (z : L s = 0) : Nonempty (ZeroWithTestFunctions n) := by
  obtain ⟨T, pair⟩ := h.exists_pair two c ne l r z
  obtain ⟨p, a, q, b, other⟩ := (frequently_cofinite_iff_infinite.1 (eventually_away T).frequently).nontrivial
  obtain ⟨V, m⟩ := ((finite_above n p).union (finite_above n q)).exists_finset
  obtain ⟨w, o, f, f', _, _, e, root, root', good, good', lead⟩ := pair V fun v i t => ((m v).1 i).elim (a v t) (b v t)
  obtain ⟨Ψ, rfl⟩ := good.exists_lift
  obtain ⟨Ψ', rfl⟩ := good'.exists_lift
  have {Ψ : Test (Fin n × Fin (frank n)) ℂ} (h : IsGood V (lift Ψ)) := h.admissible (ℓ := fun i => (![p, q] i).1) (Subtype.coe_ne_coe.2 other)
    (Fin.forall_fin_two.2 ⟨fun v o => (m v).2 (.inl o), fun v o => (m v).2 (.inr o)⟩)
  exact ⟨w, by linarith, by linarith, o, _, f, f', Ψ, Ψ', root, root', this good, this good', lead.1, lead.2⟩

end Grand.Jacquet
