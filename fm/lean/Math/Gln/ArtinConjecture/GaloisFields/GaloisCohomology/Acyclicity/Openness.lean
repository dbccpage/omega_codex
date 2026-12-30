import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.MainStatement
set_option autoImplicit false

open Filter Topology PadicHodge

namespace ArtinGaloisProofs.AcyclicityOpen

variable {R : Type*} [CommRing R] {x : R} {M : Type*} [AddCommGroup M] [Module R M]

theorem mem_pow (k : ℕ) (m : M) :
    m ∈ (Ideal.span {x} ^ k) • (⊤ : Submodule R M) ↔ ∃ u, x ^ k • u = m := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem pow_cancel (h0 : ∀ m : M, x • m = 0 → m = 0) (k : ℕ) {u v : M}
    (h : x ^ k • u = x ^ k • v) : u = v := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      apply ih
      refine sub_eq_zero.1 (h0 _ ?_)
      rw [smul_sub, sub_eq_zero, smul_smul, smul_smul, ← pow_succ']
      exact h

theorem eq_zero_of_div [IsHausdorff (Ideal.span {x}) M] {m : M}
    (h : ∀ k : ℕ, ∃ u, x ^ k • u = m) : m = 0 := by
  refine IsHausdorff.haus ‹_› m fun k => ?_
  rw [SModEq.zero]
  exact (mem_pow k m).2 (h k)

end ArtinGaloisProofs.AcyclicityOpen

theorem ArtinGalois.PadicHodgeTateDualityStatements.open178C_holds : ArtinGalois.PadicHodgeTateDualityStatements.Open178C := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.Open178C
  intro q hq
  unfold ArtinGalois.FrobeniusAnnulusCircle.Open178
  intro R _ x M _ _ _ G ρ a h0 hmul h1 hcont
  dsimp only
  refine ⟨fun H m hm => ?_, fun H y hyc hyz => ?_⟩
  ·
    have hdiv : ∀ k : ℕ, ∃ u, (∀ g ∈ G, ρ g u = u) ∧ x ^ k • u = m := by
      intro k
      induction k with
      | zero => exact ⟨m, hm, by simp⟩
      | succ k ih =>
          obtain ⟨u, hu, rfl⟩ := ih
          have h2 := H u (fun g hg => by rw [hu g hg, sub_self]; exact Submodule.zero_mem _)
          rw [sub_zero] at h2
          obtain ⟨v, hv⟩ := (ArtinGaloisProofs.AcyclicityOpen.mem_pow _ _).1 h2
          have huv : x • v = u := by
            apply ArtinGaloisProofs.AcyclicityOpen.pow_cancel h0 a
            rw [smul_smul, ← pow_succ]
            exact hv
          refine ⟨v, fun g hg => ?_, ?_⟩
          · apply ArtinGaloisProofs.AcyclicityOpen.pow_cancel h0 1
            rw [← map_smul, pow_one, huv, hu g hg]
          · rw [pow_succ, mul_smul, huv]
    rw [ArtinGaloisProofs.AcyclicityOpen.eq_zero_of_div (x := x) (fun k => (hdiv k).imp fun u h => h.2), smul_zero]
  ·
    classical
    let P : (Γ q → M) → Prop := fun y =>
      (∀ k, ∀ g₀ ∈ G, ∀ᶠ g in 𝓝[(G : Set (Γ q))] g₀,
          y g - y g₀ ∈ (Ideal.span {x} ^ k) • (⊤ : Submodule R M)) ∧
      ∀ g ∈ G, ∀ h ∈ G, y (g * h) = y g + ρ g (y h)
    have step : ∀ y, P y → ∃ w y', P y' ∧ ∀ g ∈ G, x ^ a • y g = ρ g w - w + x ^ (a + 1) • y' g := by
      rintro y ⟨hc, hz⟩
      obtain ⟨w, hw⟩ := H y hc (fun g hg h hh => by rw [hz g hg h hh, sub_self]; exact Submodule.zero_mem _)
      have hw' : ∀ g, ∃ u, g ∈ G → x ^ (a + 1) • u = x ^ a • y g - (ρ g w - w) := fun g => by
        by_cases hg : g ∈ G
        · obtain ⟨u, hu⟩ := (ArtinGaloisProofs.AcyclicityOpen.mem_pow _ _).1 (hw g hg)
          exact ⟨u, fun _ => hu⟩
        · exact ⟨0, fun h => absurd h hg⟩
      choose y' hy' using hw'
      refine ⟨w, y', ⟨?_, ?_⟩, fun g hg => by rw [hy' g hg]; abel⟩
      · intro k g₀ hg₀
        filter_upwards [hc (k + 1) g₀ hg₀, hcont w (a + 1 + k) g₀ hg₀, eventually_mem_nhdsWithin]
          with g h₁ h₂ hg
        obtain ⟨u, hu⟩ := (ArtinGaloisProofs.AcyclicityOpen.mem_pow _ _).1 h₁
        obtain ⟨v, hv⟩ := (ArtinGaloisProofs.AcyclicityOpen.mem_pow _ _).1 h₂
        refine (ArtinGaloisProofs.AcyclicityOpen.mem_pow _ _).2 ⟨u - v, ArtinGaloisProofs.AcyclicityOpen.pow_cancel h0 (a + 1) ?_⟩
        calc x ^ (a + 1) • x ^ k • (u - v) = x ^ a • (x ^ (k + 1) • u) - x ^ (a + 1 + k) • v := by
              simp only [smul_sub, smul_smul, ← pow_add, add_assoc, add_comm k 1]
          _ = x ^ a • (y g - y g₀) - (ρ g w - ρ g₀ w) := by rw [hu, hv]
          _ = x ^ (a + 1) • (y' g - y' g₀) := by
              rw [smul_sub (x ^ (a + 1)), hy' g hg, hy' g₀ hg₀, smul_sub]; abel
      · intro g hg h hh
        apply ArtinGaloisProofs.AcyclicityOpen.pow_cancel h0 (a + 1)
        rw [smul_add, ← map_smul, hy' g hg, hy' h hh, hy' (g * h) (G.mul_mem hg hh), hz g hg h hh,
          hmul g hg h hh, LinearMap.comp_apply]
        simp only [map_sub, map_smul, smul_add]
        abel
    choose! fw fy hfy hstep using step
    let Y : ℕ → Γ q → M := fun n => fy^[n] y
    have hY : ∀ n, P (Y n) := fun n => by
      induction n with
      | zero => exact ⟨hyc, hyz⟩
      | succ n ih =>
          show P (fy^[n + 1] y)
          rw [Function.iterate_succ_apply']
          exact hfy _ ih
    let W : ℕ → M := fun n => ∑ i ∈ Finset.range n, x ^ i • fw (Y i)
    have hW : ∀ n, ∀ g ∈ G, x ^ a • y g = ρ g (W n) - W n + x ^ n • x ^ a • Y n g := by
      intro n g hg
      induction n with
      | zero => simp [W, Y]
      | succ n ih =>
          rw [ih, hstep _ (hY n) g hg]
          have hs : Y (n + 1) = fy (Y n) := Function.iterate_succ_apply' _ _ _
          have hWs : W (n + 1) = W n + x ^ n • fw (Y n) := Finset.sum_range_succ _ _
          rw [hs, hWs]
          simp only [smul_add, smul_sub, smul_smul, map_add, map_smul, pow_succ,
            mul_assoc, mul_comm, mul_left_comm]
          abel
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {x}) inferInstance (f := W) (fun {m n} hmn => by
      rw [SModEq.sub_mem]
      have hs : W m - W n = -(∑ i ∈ Finset.Ico m n, x ^ i • fw (Y i)) := by
        rw [← neg_sub]; exact congrArg Neg.neg (Finset.sum_Ico_eq_sub _ hmn).symm
      rw [hs]
      refine neg_mem (Submodule.sum_mem _ fun i hi => (ArtinGaloisProofs.AcyclicityOpen.mem_pow _ _).2 ⟨x ^ (i - m) • fw (Y i), ?_⟩)
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hi).1])
    refine ⟨L, fun g hg => sub_eq_zero.1 (ArtinGaloisProofs.AcyclicityOpen.eq_zero_of_div (x := x) fun n => ?_)⟩
    obtain ⟨d, hd⟩ := (ArtinGaloisProofs.AcyclicityOpen.mem_pow _ _).1 (SModEq.sub_mem.1 (hL n))
    refine ⟨ρ g d - d + x ^ a • Y n g, ?_⟩
    rw [hW n g hg, smul_add, smul_sub, ← map_smul, hd, map_sub]
    abel
