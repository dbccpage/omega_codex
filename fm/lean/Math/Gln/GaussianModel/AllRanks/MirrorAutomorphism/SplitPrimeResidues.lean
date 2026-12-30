import Gln.GaussianModel.AllRanks.MirrorAutomorphism.SiteResidues
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeIdeals
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

namespace Grand.Mirror.Lifting
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Far 𝔸 Matrix NumberField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} {p : Nat.Primes} (𝕜 : Residue W p) {ε : ℝ}

noncomputable def resDir (α : Fin n → Qbar) (i : Fin n) : ℤ := Classical.epsilon fun a : ℤ => 𝕜.Has (α i) a

variable (W) in
theorem eventually_value_agree (t : FarTest L n) (pos : 0 < ε) : ∀ᶠ q in cofinite ×ˢ recedingFilter n, ∀ g', Agree q.1 q.2 g' →
    ∀ (𝕜 : Residue W q.1) α s, |t.value 𝕜.neutral (𝕜.farModel q.2 α s) - t.value 𝕜.neutral (𝕜.farModel g' α s)| ≤ ε :=
  let ⟨η, z, fine⟩ := exists_pos_mul_lt pos t.weight
  (eventually_all.2 fun f => eventually_all.2 fun s => eventually_dist_farModel W (t.kind f) (t.label s) z).mono fun q h g' a 𝕜 α l =>
    (t.abs_value_sub_le 𝕜.neutral fun f => .of_dist fun s => h f s g' a 𝕜 α l).trans (by linarith)

variable [HasField n]

theorem eventually_far {P : Nat.Primes × GL (Fin n) 𝔸 → Prop} (h : ∀ᶠ q in cofinite ×ˢ recedingFilter n, P q) :
    ∀ᶠ B in atTop, ∀ p (c : Crossing n p), c.Apart B → P (p, twist n * c.h) := by
  obtain ⟨U, u, V, v, h⟩ := eventually_prod_iff.1 h
  filter_upwards [Crossing.eventually_recedingFilter v, (eventually_cofinite.1 u).eventually_all.2 fun p _ => eventually_gt_atTop (p : ℝ)] with B far large p c a
  exact h (not_not.1 (mt (large p) a.le.not_gt)) (far p _ a.twisted)

variable (n) in
def largeSplit : Filter Nat.Primes := cofinite ⊓ 𝓟 {p | SplitsIn (Fld n) p}

theorem largeSplit_le : largeSplit n ≤ cofinite := inf_le_left

theorem eventually_splits : ∀ᶠ p : Nat.Primes in largeSplit n, SplitsIn (Fld n) p := le_principal_iff.1 inf_le_right

theorem exists_has (s : SplitsIn (Fld n) p) {c} (h : IsIntegral ℤ c) : ∃ a : ℤ, 𝕜.Has (embeddingInAlgebraicClosure₂ n c) a := by
  obtain ⟨ρ, has⟩ := s.exists_res (𝕜.num.comp (embeddingInAlgebraicClosure₂ n))
  exact ⟨(ρ ⟨c, h⟩).val, has_iff.2 (by rw [map_sub, Int.cast_natCast, map_natCast]; exact (has _).2)⟩

theorem has_resDir (s : SplitsIn (Fld n) p) (α : Fin n → 𝓞 (Fld n)) (i) : 𝕜.Has (intDir α i) (resDir 𝕜 (intDir α) i) :=
  Classical.epsilon_spec (exists_has 𝕜 s (α i).2)

variable (W) in
theorem eventually_exists_has (c : Fld n) : ∀ᶠ p in largeSplit n, ∀ 𝕜 : Residue W p, ∃ j, 𝕜.Has (embeddingInAlgebraicClosure₂ n c) j := by
  obtain ⟨N, z, int⟩ := (divisible_ne_zero.and (eventually_isIntegral c)).exists
  filter_upwards [eventually_splits, largeSplit_le (eventually_isLow fun _ : Fin 1 => (N : ℚ)⁻¹)] with p s low 𝕜
  obtain ⟨a, h⟩ := exists_has 𝕜 s int
  exact ⟨_, by simpa [dotProduct, z] using has_mul (𝕜.has_res 1 low) h⟩

variable (W) in
theorem eventually_not_has {c : Fld n} (z : c ≠ 0) : ∀ᶠ p in largeSplit n, ∀ 𝕜 : Residue W p, ¬𝕜.Has (embeddingInAlgebraicClosure₂ n c) 0 :=
  (eventually_exists_has W c⁻¹).mono fun p h 𝕜 k => (h 𝕜).elim fun j h =>
    zero_ne_one (α := ZMod p) (has_unique (𝕜 := 𝕜) (s := 1) (by simpa [z] using has_mul h k) (by simpa using 𝕜.has_int 1))

theorem site_intDir (g) (α : Fin n → 𝓞 (Fld n)) (t) : FarPoint.site ⟨g, intDir α⟩ t = embeddingInAlgebraicClosure₂ n (∑ i, t i * (α i : Fld n)) := by simp [FarPoint.site]

end Grand.Mirror.Lifting
