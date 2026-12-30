import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Base
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Reduction

set_option autoImplicit false

open Filter Fintype

namespace MainClauses.AnabelianReciprocity.ProP.Bound

open TranscendenceDegreeOne.E MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

def WidePeriodBound : Prop :=
  ∀ (K₀ : IntermediateField ℚ ℂ) (n g l : ℕ) [Fact l.Prime] (Φ : Raw K₀ n g), Φ.Fam l → 0 < g →
    ∀ (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (z : Fin n → ℂ) (x : Fin n → ℂ_[p])
      (A : Approximation x) (d Θ : ℕ), Φ.Good io z → Φ.OnEtaleSheet io z → Φ.Near io z x →
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x)) ≤ d →
      ∃ C : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (δ ρ : ℕ) (e : TensorCoordinates₂ g δ ℤ)
        (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x)))
        (q : TensorCoordinates₂ g δ ℤ_[l] →ₗ[ℤ_[l]] Fin ρ → ℤ_[l]),
        MumfordTateTateForms.ee (1 / (16 * l)) ∈ K → (∀ i, x i ∈ closure (io '' K)) → Φ.PeriodBoundDef1 l K z e →
        (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p]
          ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x)))) →
        (∀ᶠ j in A.filter, ∃ c : ℕ, l ^ c ≤ A.scale j ^ (Θ * (δ + 1)) ∧ ∀ v : Fin ρ → ℤ_[l],
          (l : ℤ_[l]) ^ c • v ∈ Submodule.span ℤ_[l]
            ((fun γ : Mx g ℤ_[l] => q (act γ e)) '' Φ.Gal io K z (A.point j))) →
        ρ ≤ C * (δ + 1) ^ d * Module.finrank (Φ.Kx io K z x) U

theorem widePeriodBound_of (cut : ExistsCut) (nearby : NearbyConjugatesAgree)
    (readings : ReadingsAgree) (rank : RankLE) : WidePeriodBound := by
  intro K₀ n g l _ Φ fam g0 p _ io z x P d Θ good sheet near degree
  obtain ⟨a₀, base⟩ := exists_adapted
  obtain ⟨a₁, nearby⟩ := nearby n
  obtain ⟨a, ha⟩ : ∃ a, a = a₀ + a₁ + 10 := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := P.free_nonempty
  have tr := P.transcendental_of_mem_free hi
  obtain ⟨C, base⟩ := base a (by omega) K₀ n g l Φ fam g0 p x P i hi
  refine ⟨128 * (2 * (C + 8 * a * Θ + 1)) ^ d, fun K _ δ ρ e U q ee closed seeded mem index => ?_⟩
  obtain ⟨hz, fl, rational, -⟩ := seeded.1
  have kl : K₀ ≤ K := le_sup_left.trans fl
  have point : Φ.Point io K z x := by
    have : Algebra.Transcendental ℚ (Φ.Kx io K z x) :=
      ⟨⟨x i, IntermediateField.subset_adjoin _ _ (.inr (.inr ⟨i, rfl⟩))⟩,
        fun h => tr (IntermediateField.isAlgebraic_iff.1 h)⟩
    exact ⟨good, near, ⟨closed, sheet⟩, (trdeg_pos ℚ _).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (C + 8 * a * Θ + 1) * (δ + 1) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  obtain ⟨E, b, base⟩ := base K δ k io z e ee seeded point k0
    (hk ▸ Nat.mul_le_mul_right _ (by omega))
  obtain ⟨m', cut⟩ := cut K₀ n g l Φ K fam kl inferInstance ee p k δ E b d io z x e i U k0 hz fl
    point tr degree rational mem
  obtain ⟨A, m, c, s, h, readings, hE, hb, hi, spare⟩ := base m' _ readings
  obtain ⟨χ, size, centres⟩ := cut A _ c s .inr hE hb hi h.liesOver spare h.f_eq
  obtain ⟨_, num⟩ := s.num
  have pos : ∀ᶠ j in c.UU, 0 < c.Q₀ j :=
    (num.and c.κ_pos).mono fun j u => u.1.1 ▸ pow_pos u.2 _
  have agree := nearby K₀ g Φ K A l k δ _ c p s io z x P (2 * a * (P.exponent + a)) h.liesOver
    h.window.some h.filter_eq (by
      filter_upwards [h.scales, pos] with j u pos
      refine ⟨(Nat.pow_le_pow_right pos (by omega)).trans u.1, ?_, u.2.2.le⟩
      rw [u.2.2, pow_mul]
      exact (Nat.pow_le_pow_left u.2.1 _).trans (Nat.pow_le_pow_right (pow_pos pos _) (by omega)))
  have deep : ∀ᶠ j in c.UU, c.Q₀ j ^ 10 ≤ s.π.r j := by
    filter_upwards [h.scales, pos] with j u pos
    rw [u.2.2]
    exact Nat.pow_le_pow_right pos (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
  have bound : ρ ≤ 128 * card χ.J := by
    refine rank _ _ _ _ _ _ _ _ _ _ c p s χ _ ρ e q ⟨io, z, x, e, h.liesOver, h.lam_eq, h.f_eq⟩
      h.lam_eq h.entropy_pos h.error_le (fun T => readings p s χ _ ρ T deep centres agree) ?_
    rw [← h.filter_eq] at index
    filter_upwards [index, h.scales, num, pos, c.κ_pos] with j ⟨u, small, span⟩ sc num pos κ0
    refine ⟨u, ?_, fun v => Submodule.span_mono (Set.image_mono ?_) (span v)⟩
    · calc l ^ (4 * u) = (l ^ u) ^ 4 := pow_mul' _ _ _
        _ ≤ ((c.Q₀ j ^ (2 * a)) ^ (Θ * (δ + 1))) ^ 4 :=
          Nat.pow_le_pow_left (small.trans (Nat.pow_le_pow_left sc.2.1 _)) _
        _ = c.Q₀ j ^ (8 * a * Θ * (δ + 1)) := by ring
        _ ≤ c.Q₀ j ^ k :=
          Nat.pow_le_pow_right pos ((Nat.mul_le_mul_right _ (by omega)).trans hk.ge)
        _ = c.sc 4 j ^ (2 * k) := by rw [FJ.sc_eq num.1 κ0 (by omega), num.1]; ring
        _ ≤ c.μ' j := num.2.2.2.2.1
    · rintro γ ⟨τ, sends⟩
      have near' : Φ.Near io z (P.point j) := fun i => by
        rw [← sub_add_sub_cancel _ (x i)]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (P.norm_sub_lt_one j i) (near i))
      obtain ⟨γ', unique, cover⟩ :=
        torsionTower_galois_holds K₀ n g l Φ K fam kl inferInstance ee p io z _ hz fl good near' τ
      obtain ⟨σ, hr, hτ⟩ := cover _ (c.X j)
      exact ⟨σ, ⟨τ, hτ⟩, (unique γ).1 sends ▸ hr⟩
  refine bound.trans ((Nat.mul_le_mul_left _ size).trans_eq ?_)
  rw [hk, ← mul_assoc 2, mul_pow _ (δ + 1)]
  ring

theorem periodBound_of (cut : ExistsCut) (nearby : NearbyConjugatesAgree)
    (readings : ReadingsAgree) (rank : RankLE) : PeriodBound := by
  intro K₀ n g l _ Φ fam g0 p _ io z x P d Θ good near degree
  have two : 2 ∣ Φ.b := (Dvd.intro _ rfl).trans fam.b_dvd.2.2
  obtain ⟨C, h⟩ := widePeriodBound_of cut nearby readings rank K₀ n g l Φ fam.wide g0 p io z x P d Θ
    good (.inl (good.ne_two two)) near degree
  exact ⟨C, fun K _ δ ρ e U q ee closed seeded => h K δ ρ e U q ee closed (seeded.odd two)⟩

end MainClauses.AnabelianReciprocity.ProP.Bound
