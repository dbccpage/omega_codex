import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ModularitySteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PlaceOfEmbedding
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Main.Top
namespace RankTwoFunctionalEquation

theorem second {w : ℕ} (hw : Odd w) {a b : ℂ} (hb : 0 ≤ b.re) (m : Artin.Match {(w : ℂ) / 2, -((w : ℂ) / 2)} {a, b})
    (ha : 2 - -((w : ℂ) / 2) = 1 + conj a) : ({a, b} : Multiset ℂ) = {(w : ℂ) / 2, (w : ℂ) / 2 + 1} := by
  have ea : a = (w : ℂ) / 2 + 1 := by
    have := congrArg conj ha
    simp only [map_sub, map_add, map_neg, map_div₀, map_ofNat, map_natCast, map_one, conj_conj] at this
    linear_combination -this
  have e : ({1 - (w : ℂ) / 2, 2 - -((w : ℂ) / 2)} : Multiset ℂ) + {1 - -((w : ℂ) / 2), 2 - (w : ℂ) / 2} =
      {1 - (w : ℂ) / 2, 2 - -((w : ℂ) / 2)} + {2 - b, 1 + conj b} := by
    have e1 : 2 - a = 1 - (w : ℂ) / 2 := by rw [ea]; ring
    simp only [Artin.Match, Multiset.insert_eq_cons, Multiset.map_singleton, ← ha, e1, ← Multiset.singleton_add, Multiset.map_add] at m ⊢
    calc _ = _ := by abel
      _ = _ := m
      _ = _ := by abel
  have h : 2 - b ∈ ({1 - -((w : ℂ) / 2), 2 - (w : ℂ) / 2} : Multiset ℂ) := by rw [add_left_cancel e]; simp
  have eb : b = (w : ℂ) / 2 := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
    rcases h with h | h
    · have e2 : b = 1 - (w : ℂ) / 2 := by linear_combination -h
      have : (w : ℝ) ≤ 2 := by
        rw [e2] at hb
        simp at hb
        linarith
      have h2 : w ≤ 2 := by exact_mod_cast this
      obtain rfl : w = 1 := by obtain ⟨k, hk⟩ := hw; omega
      rw [e2]; norm_num
    · linear_combination -h
  rw [ea, eb, Multiset.pair_comm]

theorem shifts {w : ℕ} (hw : Odd w) {μ : Multiset ℂ} (h : ∀ x ∈ μ, 0 ≤ x.re) (m : Artin.Match {(w : ℂ) / 2, -((w : ℂ) / 2)} μ) :
    μ = (ClassicalNewforms.ArchimedeanType.hol w).shifts 0 1 := by
  have e : (ClassicalNewforms.ArchimedeanType.hol w).shifts 0 1 = {(w : ℂ) / 2, (w : ℂ) / 2 + 1} := by simp [ClassicalNewforms.ArchimedeanType.shifts]
  have c := congrArg Multiset.card m
  simp only [Multiset.card_add, Multiset.card_map, Multiset.card_pair] at c
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 (by omega : μ.card = 2)
  have ha := h a (by simp)
  have hb := h b (by simp)
  have w0 : (0 : ℝ) < w := by exact_mod_cast hw.pos
  have neg : ∀ x : ℂ, 0 ≤ x.re → 2 - -((w : ℂ) / 2) ≠ 2 - x := fun x hx k => by
    have := congrArg re k
    simp at this
    linarith
  have k : 2 - -((w : ℂ) / 2) ∈ ({a, b} : Multiset ℂ).map (2 - ·) + ({a, b} : Multiset ℂ).map fun w => 1 + conj w := by
    rw [← show _ = _ from m]; simp
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton] at k
  rw [e]
  rcases k with (k | k) | k | k
  · exact absurd k (neg a ha)
  · exact absurd k (neg b hb)
  · exact second hw hb m k
  · rw [Multiset.pair_comm a b] at m ⊢
    exact second hw ha m k

theorem named (v : Pl ℚ) : ∃ (p : Nat.Primes) (t : ℚ →+* PadicAlgCl p), PlaceOf t v := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨p, rfl⟩ := e.surjective v
  let t : ℚ →+* PadicAlgCl p := Rat.castHom _
  obtain ⟨u, hu⟩ := PlaceOfEmbedding₆.place t
  obtain ⟨p', rfl⟩ := e.surjective u
  have hp : ((p : ℕ) : 𝓞 ℚ) ∈ (e p').asIdeal := (hu _).2 (by simpa [← PadicAlgCl.norm_extends] using Padic.norm_p_lt_one (p := p))
  obtain rfl : p' = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p'.2 p.2).1 (((he p').2 p).1.1 hp))
  exact ⟨p', t, hu⟩

end RankTwoFunctionalEquation

theorem s_eqn : St_eqn := by
  rintro ⟨⟨-, -, an, R, A, par⟩, con⟩ φ b w ⟨cu, sat⟩ hw inf
  have := s_Ra_adelesLocallyCompact ℚ
  have api := an.systems ℚ
  have pr := (con.product ℚ).2.2
  have eq := con.exponent R ℚ par.parameters.1
  let γ : Sys ℚ := fun v => two (b (nm v)) 1
  let Y₀ : RealIsobaricSum ℚ := ⟨1, fun _ => ⟨2, two_pos, φ, cu⟩, fun _ => 0⟩
  have s₀ : ∀ᶠ v in cofinite, Y₀.HasIsobaricSatakeParameters v (γ v) := sat.mono fun v h => ⟨fun _ => γ v, fun _ => h, by simp [Y₀]⟩
  have h₀ : Has Y₀ γ := ⟨fun _ => rfl, s₀⟩
  have wa := (api.sat Y₀ γ h₀).1
  obtain ⟨Y, h, c⟩ := api.full γ wa
  obtain ⟨T, bd, μ, N, ε, Λ, m, h3, h4, h5, h6, h7, -, h9⟩ := (an.riemann ℚ).2.1 γ (fun _ => {(w : ℂ) / 2, -((w : ℂ) / 2)}) wa
    ⟨Y₀, s₀, fun τ => ⟨fun _ => _, fun _ => inf τ, by simp [Y₀]⟩⟩
  have E : EpsilonFactors₂.HasFunctionalEquation q (lr γ) μ N ε := ⟨⟨_, fun v => ⟨(c v).1, fun z hz => ⟨by
    obtain ⟨_, _, -, -, po⟩ := api.ex γ wa v
    rintro rfl
    simpa [hz] using po 0, bd v z hz⟩⟩⟩, h3, h4, h5, T, Λ, h6, h7, fun s hs => h9 s (by linarith)⟩
  obtain ⟨-, -, e, -⟩ := (pr Y γ h).2.2 μ N ε E
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∏ᶠ v, q v ^ EpsilonFactors₂.cond Y v = k := finprod_induction (fun x : ℝ => ∃ k : ℕ, x = k) ⟨1, by simp⟩
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by simp [ha, hb]⟩) fun v => by
        obtain ⟨p, t, ht⟩ := RankTwoFunctionalEquation.named v
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (eq Y γ h p t v ht).1
        exact ⟨Ideal.absNorm v.asIdeal ^ j, by simp [hj, q]⟩
    exact ⟨(discr ℚ).natAbs ^ Y.rank * k, by simp [e, hk]⟩
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card ℚ ℂ, Module.finrank_self, one_smul] at m
  obtain rfl := RankTwoFunctionalEquation.shifts hw h3 m
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨⟨D, hD⟩, -, -, -, T, Λ, k1, k2, k3⟩ := E
  refine ⟨n, fun p => lr γ (e p), ε, ⟨⟨D, fun p => hD _⟩, h3, h4, h5, T, Λ, k1, k2, fun s hs => ?_⟩, ?_⟩
  · have := e.hasProd_iff.2 (k3 s hs)
    simpa only [Function.comp_def, q, (he _).1] using this
  · refine (e.injective.tendsto_cofinite.eventually s₀).mono fun p hp => ?_
    refine ((api.sat Y₀ γ h₀).2 _ _ hp).trans ?_
    simp only [γ, nm, (he p).1]

end GeneralLinearForms.Examples₂
