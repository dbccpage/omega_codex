import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.Towers
import Gln.AutomorphicForms.GeneralLinear.Proofs.ComplexPlaces.FiniteSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InductionEigenforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers GeneralLinearForms.Proofs₂.ComplexPlaceFiniteSupport

theorem ex_aux {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime] : ∀ n : ℕ, n ≠ 0 → (n : R) ∈ I → ∃ p : ℕ, p.Prime ∧ (p : R) ∈ I := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h0 hn
    have h1 : n ≠ 1 := by
      rintro rfl
      exact hI.ne_top ((Ideal.eq_top_iff_one I).2 (by simpa using hn))
    have hp := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hm)
    have hlt : m < n := by
      calc m = 1 * m := (one_mul m).symm
        _ < n.minFac * m := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm0)
        _ = n := hm.symm
    have h2 : ((n.minFac : ℕ) : R) * (m : R) ∈ I := by
      have : (n : R) = ((n.minFac : ℕ) : R) * (m : R) := by exact_mod_cast congrArg (Nat.cast : ℕ → R) hm
      rwa [this] at hn
    rcases hI.mem_or_mem h2 with h | h
    · exact ⟨_, hp, h⟩
    · exact ih m hlt hm0 h

theorem ex_p {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := by
  have := v.isPrime
  refine ex_aux v.asIdeal (Ideal.absNorm v.asIdeal) ?_ (Ideal.absNorm_mem _)
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem fs_mul {a : ℂ → ℤ} (ha : HasFiniteSupportOffZero a) (c : ℂ) (hc : c ≠ 0) : HasFiniteSupportOffZero fun z => a (z * c) := by
  refine (Set.Finite.preimage (f := fun z : ℂ => z * c) (fun x _ y _ h => mul_right_cancel₀ hc h) ha).subset fun z hz => ?_
  exact ⟨mul_ne_zero hz.1 hc, hz.2⟩

theorem fs_pow {a : ℂ → ℤ} (ha : HasFiniteSupportOffZero a) (f : ℕ) (hf : 0 < f) : HasFiniteSupportOffZero fun z => a (z ^ f) := by
  refine (Set.Finite.preimage' (f := fun z : ℂ => z ^ f) ha fun b _ => ?_).subset fun z hz => ⟨pow_ne_zero _ hz.1, hz.2⟩
  refine ((Polynomial.nthRoots f b).toFinset.finite_toSet).subset fun z hz => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hf]
  exact hz

theorem eig {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (e : Form E) (Y : RealIsobaricSum F) (h : IsWeakInduction e Y) (i : Fin Y.r) : Eigen (Y.f i) := by
  obtain ⟨b, _, h2⟩ := h
  exact h2.mono fun v hv => by
    obtain ⟨b', hb, _⟩ := hv
    exact ⟨b' i, hb i⟩

end GeneralLinearForms.Proofs₂.InductionEigenforms
