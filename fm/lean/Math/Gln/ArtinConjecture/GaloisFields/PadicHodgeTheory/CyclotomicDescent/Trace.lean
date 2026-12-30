import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.ApproximateInvariants
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent Finset
namespace ArtinGaloisProofs.CyclotomicDescentTrace
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

lemma part1 {z : Fl p} (hz : IsZeta z) (G' : Subgroup (Γ p)) (c : ℕ) (y : Γ p → (ℤ → Fl p))
    (hy : ∀ g ∈ Hof p G', IsHat z (y g))
    (hcont : ∀ g₀ ∈ Hof p G', ∀ᶠ g in 𝓝[(Hof p G' : Set (Γ p))] g₀, CongrModVarpiPow z c (y g) (y g₀))
    (hcoc : ∀ g ∈ Hof p G', ∀ h ∈ Hof p G', CongrModVarpiPow z c (y (g * h)) (y g + completedCircleAction z g (y h))) :
    ∃ w, IsHat z w ∧ ∀ g ∈ Hof p G', CongrModVarpiPow z c (completedCircleMulXPow z 1 (y g)) (completedCircleAction z g w - w) := by
  classical
  have h1H : (1 : Γ p) ∈ Hof p G' := one_mem _
  have hy1 : ∀ n, varpi z ^ c ∣ y 1 n := by
    intro n
    have := hcoc 1 h1H 1 h1H n
    rw [mul_one, completedCircleAction_of hz (mem_chi h1H)] at this
    simp only [Pi.add_apply, σF_one] at this
    have e : y 1 n = -(y 1 n - (y 1 n + y 1 n)) := by ring
    rw [e]; exact dvd_neg.2 this
  obtain ⟨U, hU, hUsub⟩ : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ u ∈ U, u ∈ Hof p G' → ∀ n, varpi z ^ c ∣ y u n := by
    have h := hcont 1 h1H
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨U, hU, hsub⟩ := open_sub h
    refine ⟨U, hU, fun u hu huH n => ?_⟩
    have h2 : CongrModVarpiPow z c (y u) (y 1) := hsub hu huH
    have e : y u n = (y u n - y 1 n) + y 1 n := by ring
    rw [e]; exact dvd_add (h2 n) (hy1 n)
  obtain ⟨S, t, hS, h3, hinv, htr⟩ := core hz G' U hU c
  refine ⟨fun n => -∑ s ∈ S, σF s t * y s (n - 1), fun k => ?_, fun g hg n => ?_⟩
  · refine (S.finite_toSet.biUnion fun s hs => (hy s (hS s hs) k).image (· + 1)).subset ?_
    intro n hn
    by_contra hc
    apply hn
    refine dvd_neg.2 (dvd_sum fun s hs => dvd_mul_of_dvd_right ?_ _)
    by_contra h'
    exact hc (Set.mem_biUnion (Finset.mem_coe.2 hs) ⟨n - 1, h', sub_add_cancel n 1⟩)
  · rw [completedCircleAction_of hz (mem_chi hg)]
    simp only [completedCircleMulXPow, Pi.sub_apply, pow_one, Nat.cast_one]
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    set m := n - 1
    have hcg : ∀ s ∈ S, Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (σF g (y s m)) =
        Ideal.Quotient.mk _ (y (g * s) m) - Ideal.Quotient.mk _ (y g m) := fun s hs => by
      have := hcoc g hg s (hS s hs) m
      rw [completedCircleAction_of hz (mem_chi hg)] at this
      simp only [Pi.add_apply] at this
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, sub_eq_zero] at this
      rw [this]; ring
    have a1 : ∀ s ∈ Hof p G', ∀ u ∈ Hof p G', u ∈ U →
        Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (σF (s * u) t) = Ideal.Quotient.mk _ (σF s t) :=
      fun s hs u hu hUu => by
        rw [σF_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← map_sub]
        exact dvd_σ hz (mem_chi hs) (hinv u hu hUu)
    have a2 : ∀ s ∈ Hof p G', ∀ u ∈ Hof p G', u ∈ U →
        Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (y (s * u) m) = Ideal.Quotient.mk _ (y s m) :=
      fun s hs u hu hUu => by
        have := hcoc s hs u hu m
        rw [completedCircleAction_of hz (mem_chi hs)] at this
        simp only [Pi.add_apply] at this
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have e : y (s * u) m - y s m = (y (s * u) m - (y s m + σF s (y u m))) + σF s (y u m) := by ring
        rw [e]
        exact dvd_add this (dvd_σ hz (mem_chi hs) (hUsub u hUu hu m))
    have hF := h3 _ (fun s => Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (σF s t) *
        Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (y s m))
      (fun s hs u hu hUu => by
        show Ideal.Quotient.mk _ (σF (s * u) t) * Ideal.Quotient.mk _ (y (s * u) m) = _
        rw [a1 s hs u hu hUu, a2 s hs u hu hUu]) g hg
    have hG := h3 _ (fun s => Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (σF s t))
      (fun s hs u hu hUu => a1 s hs u hu hUu) g hg
    have htr' : ∑ s ∈ S, Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (σF s t) =
        Ideal.Quotient.mk _ (varpi z) := by
      rw [← map_sum, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact htr
    have hgw : Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (σF g (-∑ s ∈ S, σF s t * y s m)) =
        -∑ s ∈ S, Ideal.Quotient.mk _ (σF (g * s) t) * Ideal.Quotient.mk _ (y (g * s) m) +
          Ideal.Quotient.mk _ (y g m) * ∑ s ∈ S, Ideal.Quotient.mk _ (σF (g * s) t) := by
      simp only [map_neg, map_sum, map_mul, ← σF_mul]
      rw [sum_congr rfl fun s hs => by rw [hcg s hs]]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      ring
    have hw : Ideal.Quotient.mk (Ideal.span {varpi z ^ c}) (-∑ s ∈ S, σF s t * y s m) =
        -∑ s ∈ S, Ideal.Quotient.mk _ (σF s t) * Ideal.Quotient.mk _ (y s m) := by
      simp only [map_neg, map_sum, map_mul]
    rw [map_sub, hgw, hw, hF, hG, htr', map_mul]
    ring

lemma part2 {z : Fl p} (hz : IsZeta z) (G' : Subgroup (Γ p)) (c : ℕ) (x : ℤ → Fl p) (hx : IsHat z x)
    (hinv : ∀ g ∈ Hof p G', CongrModVarpiPow z c (completedCircleAction z g x) x) :
    ∃ d, InD z (Hof p G') d ∧ CongrModVarpiPow z c (completedCircleMulXPow z 1 x) d := by
  classical
  have hb : ∀ n : ℤ, ∃ b, (∀ g ∈ Hof p G', σF g b = b) ∧ varpi z ^ c ∣ b - varpi z * x n := fun n =>
    exact_inv hz G' c (x n) (fun g hg => by
      have := hinv g hg n
      rwa [completedCircleAction_of hz (mem_chi hg)] at this)
  choose b hb1 hb2 using hb
  refine ⟨fun n => if varpi z ^ c ∣ varpi z * x (n - 1) then 0 else b (n - 1), ⟨fun k => ?_, fun g hg => ?_⟩,
    fun n => ?_⟩
  · refine ((hx c).image (· + 1)).subset ?_
    intro n hn
    refine ⟨n - 1, fun hxc => hn ?_, sub_add_cancel n 1⟩
    simp only [if_pos (dvd_mul_of_dvd_right hxc _)]
    exact dvd_zero _
  · funext n
    rw [completedCircleAction_of hz (mem_chi hg)]
    simp only
    split_ifs
    · exact map_zero _
    · exact hb1 _ g hg
  · simp only [completedCircleMulXPow, pow_one, Nat.cast_one]
    split_ifs with h
    · rwa [sub_zero]
    · rw [← neg_sub]; exact dvd_neg.2 (hb2 (n - 1))

end
end ArtinGaloisProofs.CyclotomicDescentTrace

theorem ArtinGalois.PadicHodgeTateDualityStatements.circleCohomologyKilledByXAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.CircleCohomologyKilledByXAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.CircleCohomologyKilledByXAllPrimes
  intro q _
  unfold ArtinGalois.CyclotomicTiltDescent.CircleCohomologyKilledByX
  intro z hz _ G' _ _ c
  exact ⟨fun y hy hcont hcoc => ArtinGaloisProofs.CyclotomicDescentTrace.part1 hz G' c y hy hcont hcoc,
    fun x hx hinv => ArtinGaloisProofs.CyclotomicDescentTrace.part2 hz G' c x hx hinv⟩
