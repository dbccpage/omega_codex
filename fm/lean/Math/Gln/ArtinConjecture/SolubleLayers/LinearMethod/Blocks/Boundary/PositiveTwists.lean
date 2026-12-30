import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {Φ : weil K} {R : Type} [NormedCommRing R]

theorem norm_recip_eq {w : weil K} : ‖(recip w : K)‖ = 1 ↔ deg w.1 = 0 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne', norm_recip,
    zpow_eq_one_iff_right₀ p.cast_nonneg (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one), neg_eq_zero]

theorem exists_split (hΦ : IsFrob Φ) (u : Kˣ) : ∃ (k : ℤ) (v : Kˣ), ‖(v : K)‖ = 1 ∧ u = v * recip Φ ^ k := by
  obtain ⟨w, rfl⟩ := recip_surjective u
  obtain ⟨k, e⟩ := hΦ.2 w
  exact ⟨k, recip (w * (Φ ^ k)⁻¹), norm_recip_eq.2 (by simp [e, mul_comm]), by simp⟩

structure Red (Φ : weil K) (χ δ : Kˣ →ₜ* Rˣ) : Prop where
  one : χ (recip Φ) = 1
  eq : ∀ u : Kˣ, ‖(u : K)‖ = 1 → χ u = δ u

theorem exists_red (hΦ : IsFrob Φ) (δ : Kˣ →ₜ* Rˣ) : ∃ χ, Red Φ χ δ := by
  choose k v un e using exists_split hΦ
  have key : ∀ {u w : Kˣ} (l : ℤ), ‖(w : K)‖ = 1 → u = w * recip Φ ^ l → v u = w := fun {u w} l h eq => by
    have eq := (e u).symm.trans eq
    have := congrArg (‖·.val‖) eq
    simp only [Units.val_mul, norm_mul, un, h, one_mul, Units.val_zpow_eq_zpow_val, norm_zpow] at this
    rwa [zpow_right_injective₀ (Units.norm_pos _) (mt norm_recip_eq.1 hΦ.1.ne') this, mul_left_inj] at eq
  let π : Kˣ →* Kˣ := .mk' v fun a b => key (k a + k b) (by rw [Units.val_mul, norm_mul, un, un, one_mul]) (by rw [zpow_add, mul_mul_mul_comm, ← e, ← e])
  have fix := fun u h => @key u u 0 h (by simp)
  exact ⟨δ.comp ⟨π, continuous_of_tendsto_nhds_one π (tendsto_id.congr' ((LocalCharacterWeights.eventually_norm p K).mono fun u h => (fix u h).symm))⟩,
    (congrArg δ (key (w := 1) 1 (by simp) (by simp))).trans (map_one δ), fun u h => congrArg δ (fix u h)⟩

variable (K) in
theorem exists_zeta : ∃ (ζ : Kˣ) (f : ℕ), 0 < f ∧ ζ ^ (p ^ f - 1) = 1 ∧ ∀ u : Kˣ, ‖(u : K)‖ = 1 → ∃ k : ℕ, ∃ v ∈ StrictBoundaryNorm.principalUnits₄ K, u = ζ ^ k * v := by
  obtain ⟨U⟩ := C.Rec.LF.nonempty_unif p K
  have f0 := C.Rec.LF.f_pos U
  have : NeZero (p ^ U.f - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow f0.ne' (Fact.out : p.Prime).one_lt)⟩
  obtain ⟨ζ, gen⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity (p ^ U.f - 1) K)
  refine ⟨ζ, U.f, f0, ζ.2, fun u h => ?_⟩
  obtain ⟨t, ⟨e, l⟩, -⟩ := C.Rec.LF.existsUnique_digit U h.le
  obtain ⟨t, rfl⟩ : IsUnit t := Ne.isUnit fun z => l.ne (by rwa [z, sub_zero])
  obtain ⟨k, ek⟩ := gen ⟨t, mul_eq_right.1 ((pow_sub_one_mul (NeZero.ne _) t).trans (Units.ext e))⟩
  refine ⟨k, (t / u)⁻¹, inv_mem (show ‖(t / u).val - 1‖ < 1 from ?_), by simp [show ζ.1 ^ k = t from congrArg Subtype.val ek]⟩
  rwa [Units.val_div_eq_div_val, div_sub_one u.ne_zero, norm_div, h, div_one, norm_sub_rev]

theorem exists_far (hp : p ≠ 2) {ζ : Kˣ} (hζ : IsOfFinOrder ζ) (k c : ℕ) : ∃ (δ : Kˣ →ₜ* ℂ_[p]ˣ) (n : ℕ), Near c δ ∧ Level (2 * n) δ ∧
    (∀ σ, Pos δ σ) ∧ (δ ζ : ℂ_[p]) = algebraMap (PadicAlgCl p) _ ζ.1.1 ^ k := by
  classical
  obtain ⟨π, hπ⟩ := Vec.CoefficientExtension₂.exists_retract p K
  obtain ⟨ℓ, ⟨u, ne⟩, hℓ⟩ := Vec.CoefficientExtension₂.exists_ℓ p K
  obtain ⟨γ, a, b, d⟩ := Edge.exists_γ (ℓ.comp π) _ (Vec.CoefficientExtension₂.zpFinite p K) ⟨u, u.2, by simpa [hπ]⟩
  obtain ⟨E, loc⟩ : ∃ E : Edge p Kˣ, IsLocal E (.id Kˣ) := ⟨⟨ℓ.comp π, _, Vec.CoefficientExtension₂.zpFinite p K, γ, a, b, d⟩, 1, fun u h => ⟨h, by
    rw [one_smul]; exact (congrArg (fun x => (ℓ x).toAdd) (hπ ⟨u, h⟩)).trans (hℓ _)⟩⟩
  obtain ⟨z⟩ : Nonempty (Roots p ℂ_[p]) := inferInstance
  obtain ⟨N, N0, eN⟩ := hζ.exists_pow_eq_one
  let η : Kˣ →ₜ* ℂ_[p]ˣ := (∏ σ : Emb p K, LocalCharacterWeights.char ℂ_[p] σ) ^ N * LocalCharacterWeights.char ℂ_[p] K.val ^ k
  obtain ⟨n, h⟩ := (loc.level hp z η (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (StrictBoundaryNorm.nil η (cyc_gen K).mem)) c 0 one_pos).exists_forall_of_atTop
  obtain ⟨near, lev⟩ := h (2 * n) (by omega) (even_two_mul n) 1 (by simp [Chars.ball]) (E.θ z (2 * n) * η) (by simp)
  refine ⟨_, n, near, lev, fun σ => ⟨N + k * if σ = K.val then 1 else 0, by omega, ?_⟩, ?_⟩
  · rw [wt_mul, wt_θ, wt_mul, wt_pow, wt_pow, wt_prod]; simp [wt_char]
  have : E.ℓ ζ = 1 := (pow_eq_one_iff_left N0.ne').1 (by rw [← map_pow, eN, map_one])
  have : E.θ z (2 * n) ζ = 1 := show z.e (.ofAdd ((E.ℓ ζ).toAdd / _)) = 1 by simp [this]
  simp only [η, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply]
  rw [this, ← map_pow, eN]; simp

end ArtinSoluble.L.Blk.BlockBoundary
