import Gln.GaussianModel.FiniteCovers.Companions.Representations.Main
import Gln.GaussianModel.FiniteCovers.Companions.Representations.AdicMotives

namespace FiniteCoverTheory.Stage
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Filter FrobeniusIntegralMatrices.Reps

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {S : Stage L Z} {q : Motives.Onto Z Z'} {Λ : Local Z'} {R : Rep Z'}
  {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]
  (h : S.HasClasses q Λ) (ex : S.Existence) (mem : ∀ z, q z ∈ R.H ↔ S.T.galois z ∈ k.fixingSubgroup) (weil : R.IsWeil Λ)
include h ex mem weil

theorem HasClasses.exists_motives (ι : ℚ_[ℓ] →+* ℂ) : ∃ (V : System k ℓ) (s : Multiset (Motive V ι)), (s.map (·.d)).sum = R.d ∧
    (∀ U ∈ s, U.HasWeight R.a) ∧ (IsIrreducible (fun x => (R.ρ x).1) → s.card = 1) ∧
    ∀ᶠ p in cofinite, ∀ z, S.T.InClass p z → ∀ (n : ℕ) (σ : k.fixingSubgroup), σ = S.T.galois (z ^ n) →
      R.tr (q (z ^ n)) = (s.map fun U => (U.ρ σ).trace).sum := by
  obtain ⟨s, mot, dim, irr, tr⟩ := exists_sum h ex mem weil ι
  obtain ⟨V, s, rfl⟩ := exists_system s fun u m => (mot u m).1
  have := S.ground.sections.2.2
  have sum (σ : k.fixingSubgroup) : (s.map (·.char)).sum σ = (s.map fun U => (U.ρ σ).trace).sum := by simp [Pi.multiset_sum_apply]
  refine ⟨V, s, ?_, fun U m => PureSystem.hasWeight_iff.2 (mot _ (Multiset.mem_map_of_mem _ m)).2, by simpa using irr,
    tr.mono fun p h z c n σ e => by rw [h z c n, ← e, sum]⟩
  have : (s.map (·.char)).sum 1 = ((s.map (·.d)).sum : ℕ) := (sum 1).trans (by simp)
  rw [← dim, Systems.dim, this, Complex.natCast_re, Nat.floor_natCast]

theorem HasClasses.exists_galois (j : PadicAlgCl ℓ ≃+* ℂ) : ∃ r : k.fixingSubgroup →ₜ* GL (Fin R.d) (PadicAlgCl ℓ),
    IsSemisimple (fun σ => (r σ).1) ∧ (IsIrreducible (fun x => (R.ρ x).1) → IsIrreducible fun σ => (r σ).1) ∧
    (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → r σ = 1) ∧
    ∀ᶠ p : Nat.Primes in cofinite, (∀ σ : k.fixingSubgroup, σ.1 ∈ Motives.inertia p → r σ = 1) ∧
      ∀ z, S.T.InClass p z → ∀ (n : ℕ) (σ : k.fixingSubgroup), σ = S.T.galois (z ^ n) →
        (r σ).1.charpoly.map (j : PadicAlgCl ℓ →+* ℂ) = (R.Θ (q (z ^ n))).charpoly := by
  obtain ⟨s, mot, dim, one, tr⟩ := exists_sum h ex mem weil (j.toRingHom.comp (algebraMap ℚ_[ℓ] _))
  obtain ⟨r, semisimple, irr, ker, roots⟩ := exists_continuous j (.multiset_sum fun u m => (mot u m).1.isChar)
    (multiset_sum_mem _ fun u m => (mot u m).1.mem_adic) dim
  have good : ∀ᶠ p : ℕ in atTop, p.Prime → Motives.inertia p ≤ kernel s.sum :=
    Multiset.sum_induction (fun u => ∀ᶠ p : ℕ in atTop, p.Prime → Motives.inertia p ≤ kernel u) s
      (fun _ _ a b => (a.and b).mono fun _ h p _ m σ => congrArg₂ (· + ·) (h.1 p m σ) (h.2 p m σ)) (.of_forall fun _ _ _ _ _ => rfl)
      fun u m => (mot u m).1.eventually_good.mono fun _ g p => (g p).le
  refine ⟨r, semisimple, fun i => irr ?_, (tendsto_primeOf.eventually good).mono fun 𝔭 g σ i =>
    ker σ (g (Ideals.prime_primeOf 𝔭) (Ideals.inInertiaAt_inInertia i).mem), ?_⟩
  · obtain ⟨u, rfl⟩ := Multiset.card_eq_one.1 (one i)
    simpa using (mot u (by simp)).1.isIrr
  filter_upwards [tr, Subtype.val_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ good)] with p tr good
  refine ⟨fun σ m => ker σ (good p.2 m), fun z c n σ e => ?_⟩
  have : eigen s.sum σ = (R.Θ (q (z ^ n))).charpoly.roots := eigen_eq fun i => by
    rw [e, ← map_pow, ← pow_mul, ← tr z c, pow_mul, map_pow _ _ i]
    exact Join.tr_pow R ((mem _).2 (e ▸ σ.2)) i
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((r σ).1.charpoly_monic.map (j : PadicAlgCl ℓ →+* ℂ)), roots, this,
    ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)]

end FiniteCoverTheory.Stage
