import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.DataExistence
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.DominatedSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem unif_ex (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h : Valued.v (π : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have ne : (π : v.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at h; exact WithZero.exp_ne_zero.symm h
  exact ⟨Units.mk0 _ ne, h⟩

theorem prime_in {R : Type} [CommRing R] (P : Ideal R) [hP : P.IsPrime] : ∀ n : ℕ, n ≠ 0 → (n : R) ∈ P → ∃ r : ℕ, r.Prime ∧ (r : R) ∈ P := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h0 hn
    have h1 : n ≠ 1 := fun e => hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [e] using hn))
    have hd : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' n.minFac_dvd
    have hn' : ((n.minFac : ℕ) : R) * ((n / n.minFac : ℕ) : R) ∈ P := by rw [← Nat.cast_mul, hd]; exact hn
    rcases hP.mem_or_mem hn' with h | h
    · exact ⟨_, Nat.minFac_prime h1, h⟩
    · exact ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (Nat.minFac_prime h1).one_lt)
        (fun e => h0 (by rw [← hd, e, mul_zero])) h

theorem prime_under (u : Pl k) : ∃ r : ℕ, r.Prime ∧ (r : 𝓞 k) ∈ u.asIdeal :=
  haveI := u.isPrime
  prime_in u.asIdeal _ (mt Ideal.absNorm_eq_zero_iff.1 u.ne_bot) (Ideal.absNorm_mem _)

theorem two_primes (w : Pl k) {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (h1 : (r : 𝓞 k) ∈ w.asIdeal) (h2 : (p : 𝓞 k) ∈ w.asIdeal) : r = p := by
  by_contra hne
  have hc : IsCoprime (r : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hr hp).2 hne)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 k))
  refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (by simpa using h1)) (Ideal.mul_mem_left _ _ (by simpa using h2))

theorem mem_of_q (u : Pl k) {p f : ℕ} (h : q u = (p : ℝ) ^ f) : (p : 𝓞 k) ∈ u.asIdeal := by
  have e : Ideal.absNorm u.asIdeal = p ^ f := by unfold q at h; exact_mod_cast h
  have := Ideal.absNorm_mem u.asIdeal
  rw [e, Nat.cast_pow] at this
  exact u.isPrime.mem_of_pow_mem _ this

theorem exS [IsTotallyReal k] (q3 : NumberFieldPlaces.St_q3) (B T : Finset (Pl k)) (hBT : ∀ u ∈ B, u ∉ T) (G : ℕ → Prop)
    (hG : ∀ p, G p → p.Prime ∧ ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → u ∈ T) :
    ∃ S'' : Finset (Pl k), LevelPlaces S'' ∧ B ⊆ S'' ∧ ∀ w : Pl k, ∀ p, G p → (p : 𝓞 k) ∈ w.asIdeal → w ∉ S'' := by
  choose r hr hru using fun u : Pl k => prime_under u
  have hN : (∏ u ∈ B, r u) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ => (hr u).ne_zero
  obtain ⟨S'', hS, -⟩ := q3 k ((∏ u ∈ B, r u : ℕ) : 𝓞 k) (by exact_mod_cast hN)
  refine ⟨S'', ⟨_, hN, Or.inl inferInstance, hS⟩, fun u hu => (hS u).2 ?_, fun w p hp hw hwS => ?_⟩
  · rw [Nat.cast_prod]
    exact (u.isPrime.prod_mem_iff).2 ⟨u, hu, hru u⟩
  · have := (hS w).1 hwS
    rw [Nat.cast_prod] at this
    obtain ⟨u, hu, h⟩ := (w.isPrime.prod_mem_iff).1 this
    have e := two_primes w (hr u) (hG p hp).1 h hw
    exact hBT u hu ((hG p hp).2 u (e ▸ hru u))

theorem sat_ne {u : Pl k} {φ : G k m → ℂ} (hφ : φ ≠ 0) {a : Multiset ℂ} (h : Sat u φ a) : (0 : ℂ) ∉ a := by
  intro h0
  obtain ⟨ϖ, hϖ⟩ := unif_ex u
  apply hφ
  funext g
  have h1 := h.2.2 ϖ hϖ m le_rfl (g * (finitePlaceEmbedding u (blockScalarDiagonal m ϖ))⁻¹)
  rw [GeneralLinearForms.Proofs₂.BandIdentityComparison.hecke_cen u ϖ φ h.2.1, inv_mul_cancel_right] at h1
  have h2 : a.esymm m = 0 := by
    rw [← h.1, Multiset.esymm, Multiset.powersetCard_self]
    simpa using Multiset.prod_eq_zero h0
  rw [h1, h2]; simp

theorem ex_fn {a : Multiset ℂ} (h : a.card = m) : ∃ b : Fin m → ℂ, Finset.univ.val.map b = a := by
  induction a using Quot.inductionOn with
  | _ l =>
    have : l.length = m := h
    subst this
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

theorem not_inj {b : Fin m → ℂ} (h : ¬ (Finset.univ.val.map b).Nodup) : ¬ Function.Injective b :=
  fun hi => h (Multiset.Nodup.map hi Finset.univ.nodup)

end GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters
