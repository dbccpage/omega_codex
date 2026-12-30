import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.HolomorphicVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedVanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Tori
namespace ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
open Chars
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

namespace DenseTwists
open Filter Topology

theorem exists_scalar {G C V : Type} [CommGroup G] [TopologicalSpace G] [NontriviallyNormedField C] [CompleteSpace C] [NormedAddCommGroup V]
    [NormedSpace C V] [IsUltrametricDist V] {U} {f : Chars G C → V} (h : Approx U f) {χ₀} (ne : f χ₀ ≠ 0) :
    ∃ g : Chars G C → C, Approx U g ∧ g χ₀ ≠ 0 ∧ ∀ χ, f χ = 0 → g χ = 0 := by
  classical
  choose a H using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  obtain ⟨W, l, m, cl, sub, l0⟩ := BoundedVanishing.hahn C (Set.countable_iUnion fun n => (a n).finite_range.countable) ne
  replace H {ε : ℝ} (ε0 : 0 < ε) : ∃ b : G →₀ W, ∀ χ ∈ U, ‖f χ - (Chars.poly b χ : W)‖ < ε := by
    obtain ⟨n, lt⟩ := exists_nat_one_div_lt ε0
    exact ⟨⟨(a n).support, fun g => ⟨a n g, sub (Set.mem_iUnion.2 ⟨n, g, rfl⟩)⟩, by simp⟩, fun χ m => by
      simpa [Chars.poly, Finsupp.sum] using (H n χ m).trans_lt lt⟩
  have mem (χ) (hχ : χ ∈ U) : f χ ∈ W := cl.closure_subset <| Metric.mem_closure_iff.2 fun ε ε0 =>
    (H ε0).elim fun b h => ⟨_, (Chars.poly b χ).2, (dist_eq_norm _ _).trans_lt (h χ hχ)⟩
  have : Approx U fun χ => if h : f χ ∈ W then (⟨_, h⟩ : W) else 0 := fun ε ε0 => (H ε0).imp fun b h χ k => by simpa [mem χ k] using (h χ k).le
  exact ⟨_, (this.unif.map l).approx, by simpa [m], fun χ z => by simp only [z, W.zero_mem, dite_true]; exact l.map_zero⟩

theorem exists_torus {s : Set Kˣ} (hs : s ∈ 𝓝 1) : ∃ (d k : ℕ) (_ : Fin d) (u : Fin d → Kˣ) (π : Kˣ →ₜ* Multiplicative (Fin d → ℤ_[p])),
    (∀ i, u i ∈ s ∧ ‖(u i : K)‖ = 1) ∧ (∀ i, π (u i) = .ofAdd (Pi.single i 1) ^ p ^ k) ∧
    ∀ δ : Chars Kˣ ℂ_[p], (∀ i, (δ (u i) : ℂ_[p]) = 1) → ∀ σ : Emb p K, wt δ σ = 0 := by
  have b := Module.finBasis ℚ_[p] K
  choose n n0 u hu eu using fun i => LocalCharacterWeights.exists_padicLog_eq_nat_mul (p := p) (inter_mem hs (LocalCharacterWeights.eventually_norm p K)) (b i)
  obtain ⟨-, ρ, e, e0, -, -, one, pw⟩ := Blk.Red.exists_retr K
  obtain ⟨L, hL⟩ : ∃ L : K →ₗ[ℚ_[p]] _ → ℚ_[p], ∀ i, L (b i) = (e * n i : ℚ_[p])⁻¹ • Pi.single i 1 := ⟨_, b.constr_basis ℕ _⟩
  have := FiniteDimensional.proper ℚ_[p] K
  have c : ContinuousOn (fun x : K => L (P.padicLogarithm x)) (Metric.sphere 0 1) := L.continuous_of_finiteDimensional.comp_continuousOn fun x m =>
    (HasLog.of_norm p (mem_sphere_zero_iff_norm.1 m)).continuousAt_padicLog.continuousWithinAt
  have m (u) := mem_sphere_zero_iff_norm.2 (one u)
  obtain ⟨M, hM⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn c
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (show (1 : ℝ) < p from mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨f, cf, ef⟩ : ∃ f : Kˣ → _ → ℤ_[p], Continuous f ∧ ∀ u i, f u i = (p : ℚ_[p]) ^ k * L (P.padicLogarithm (ρ u : K)) i := by
    refine ⟨fun u i => ⟨(p : ℚ_[p]) ^ k * L (P.padicLogarithm (ρ u : K)) i, ?_⟩, continuous_pi fun i => .subtype_mk (continuous_const.mul
      (continuous_pi_iff.1 (c.comp_continuous (Units.continuous_val.comp ρ.continuous) m) i)) _, fun _ _ => rfl⟩
    simpa using inv_mul_le_one_of_le₀ ((norm_le_pi_norm _ i).trans ((hM _ (m u)).trans hk.le)) (by positivity)
  refine ⟨_, k, ⟨0, Module.finrank_pos⟩, u, ⟨.mk' (fun u => .ofAdd (f u)) fun u v => show f _ = f u + f v from ?_, cf⟩, hu,
    fun i => show f _ = p ^ k • Pi.single i 1 from ?_, fun δ h => ?_⟩
  · exact funext fun i => PadicInt.ext (by simp [ef, (HasLog.of_norm p (one u)).padicLog_mul (.of_norm p (one v)), mul_add])
  · have : L (P.padicLogarithm (ρ (u i) : K)) = Pi.single i 1 := by
      rw [← (eq_inv_smul_iff₀ (by simp [e0, n0])).1 (hL i), ← map_smul, pw _ (hu i).2, Units.val_zpow_eq_zpow_val,
        (HasLog.of_norm p (hu i).2).padicLog_zpow₂, eu, Algebra.smul_def, RingHom.map_mul, map_intCast, map_natCast, mul_assoc]
    exact funext fun j => PadicInt.ext (by by_cases h : j = i <;> simp [ef, this, h])
  obtain ⟨l, hl⟩ := LocalCharacterWeights.exists_linear (p := p) δ
  obtain rfl : l = 0 := b.ext fun i => by
    have := hl _ (hu i).2
    rw [h, eu, ← nsmul_eq_mul, map_nsmul] at this
    simpa [n0] using this
  exact fun σ => wt_eq_of_units (p := p) δ 0 (by simpa using hl)

theorem dense {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (π : Kˣ →ₜ* G)
    (h : ∀ σ : Emb p K, ∃ η : Chars G ℂ_[p], ∀ τ : Emb p K, wt (pull π η) τ = wt (LocalCharacterWeights.char ℂ_[p] σ) τ) (N : ℕ) :
    GermDense {η : Chars G ℂ_[p] | ∀ σ : Emb p K, ∃ k ≥ N, wt (pull π η) σ = k} := by
  classical
  choose c _ e using exists_logForm_wt (p := p) (K := K) ℂ_[p] univ_mem
  choose x hx using h
  have k (σ) (η : Chars G ℂ_[p]) : wt (pull π η) σ = logForm ((c σ).mapDomain π) η := by rw [← logForm_comp, ← e]; rfl
  simp only [k] at hx ⊢
  refine GermDense.positive (p := p) (c := fun σ => (c σ).mapDomain π) (Fintype.linearIndependent_iff.2 fun g h σ => ?_) N
  simpa [hx, wt_char] using congrFun h (x σ)

theorem good {n : ℕ} {m : ℤ} {χ : Chars Kˣ ℂ_[p]} (h : ∀ σ : Emb p K, ∃ k ≥ (1 - m).toNat, wt χ σ = k) {u : Kˣ} (one : ‖(u : K)‖ = 1)
    (H : Subgroup ℂ_[p]ˣ) (a : ∀ σ : Emb p K, LocalCharacterWeights.char ℂ_[p] σ u ∈ H) (b : χ u ^ n ∉ H) : Good n m χ := by
  choose k le e using h
  have w (σ) : Loc.integerWeights χ σ = k σ := by rw [Loc.integerWeights, e, ← Int.cast_natCast, Function.leftInverse_invFun Int.cast_injective]
  refine ⟨fun σ => by simp [w, e], fun σ => by have := le σ; rw [w]; omega, u, one, fun z => b ?_⟩
  rw [Loc.sm, Chars.div_apply, div_pow, div_eq_one] at z
  rw [z, Loc.algHom, Chars.prod_apply]
  exact pow_mem (prod_mem fun σ _ => by rw [Chars.zpow_apply]; exact zpow_mem ((congrArg (· ∈ H) (Units.ext (by rfl))).mp (a σ)) _) _
end DenseTwists

open Pointwise in
theorem exists_dense (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V] [CompleteSpace V] {n : ℕ} (pos : 0 < n) (m : ℤ)
    {U : Set (Chars Kˣ ℂ_[p])} (h : Affinoid U) : ∃ U', U ⊆ U' ∧ Affinoid U' ∧
      ∀ f : Chars Kˣ ℂ_[p] → V, Approx U' f → (∀ χ ∈ U', Good n m χ → f χ = 0) → ∀ χ ∈ U', f χ = 0 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have ζ1 : ‖ζ - 1‖ < 1 := Pow.lt_of_pow p (k := n) (by simp [hζ.1])
  obtain ⟨ε, ε0, lt⟩ := exists_between (norm_sub_pos_iff.2 (hζ.pow_ne_one_of_pos_of_lt pos.ne' (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)))
  have le := lt.le.trans (Pow.pow_sub_one_le ζ1.le le_rfl n)
  have ε1 := le.trans_lt ζ1
  obtain ⟨d, k, i, u, π, hu, eπ, zero⟩ := DenseTwists.exists_torus ((h.equi ε ε0).and
    (Filter.eventually_all.2 fun σ : Emb p K => (Affinoid.singleton (LocalCharacterWeights.char ℂ_[p] σ)).equi ε ε0))
  obtain ⟨s, s0, s1, root⟩ := Pow.exists_of_pow p ℂ_[p] k ζ1
  have onto (c : Fin d → ℂ_[p]) (hc : ∀ i, ‖c i - 1‖ ≤ ‖ζ - 1‖) : ∃ η ∈ Chars.ball ℂ_[p] .univ s, ∀ i, (pull π η (u i) : ℂ_[p]) = c i := by
    choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (NeZero.pos (p ^ k))
    have l (i) := root (b i) (hb i ▸ hc i)
    obtain ⟨η, e, m⟩ := exists_of_free (IsFreeFamily.of_hom (p := p) (.id _) (g := fun i : Fin d => .ofAdd (Pi.single i 1)) fun _ => rfl) b fun i => (l i).trans_lt s1
    exact ⟨η, m s s0.le l, fun i => show (η (π _) : ℂ_[p]) = _ by rw [eπ, map_pow, Units.val_pow_eq_pow_val, e, hb]⟩
  have dense := (DenseTwists.dense π (fun σ => (onto _ fun i => ((hu i).1.2 σ _ rfl).trans le).imp fun η e τ => by
    rw [← sub_eq_zero, ← wt_div]
    exact zero _ (fun i => by rw [Chars.div_apply, Units.ext (e.2 i), div_self', Units.val_one]) τ) (1 - m).toNat).inter_ball ε0
  refine ⟨U * (·.comp π) '' Chars.ball ℂ_[p] .univ s, fun χ m => ⟨χ, m, 1, ⟨1, fun _ _ => by simpa using s0.le, rfl⟩, mul_one χ⟩, h.mul ((affinoid_ball (p := p) s1).comp π), ?_⟩
  rintro f hf z _ ⟨χ, hχ, _, ⟨ψ, hψ, rfl⟩, rfl⟩
  by_contra ne
  obtain ⟨g, hg, g0, gz⟩ := DenseTwists.exists_scalar hf ne
  obtain ⟨η, hη, e⟩ := onto (fun i => ζ * (χ (u i) : ℂ_[p])⁻¹) fun i => have l := (hu i).1.1 χ hχ
    Pow.mul_sub_one_le ζ1.le le_rfl ((Pow.inv_sub_one (l.trans_lt ε1)).trans_le (l.trans le))
  replace e (i) : ((χ * pull π η) (u i) : ℂ_[p]) = ζ := by rw [Chars.mul_apply, Units.val_mul, e, mul_comm]; simp
  refine g0 ((hg.affine (affinoid_ball (p := p) s1) χ π fun ψ m => Set.mul_mem_mul hχ ⟨ψ, m, rfl⟩).eq_zero (p := p) s0 dense hη
    (fun θ hθ b => gz _ (z _ (Set.mul_mem_mul hχ ⟨_, mul_mem_ball s1 hη b, rfl⟩) (?_ : Good n m (χ * pull π (η * θ))))) ψ hψ)
  rw [map_mul, ← mul_assoc]
  generalize χ * pull π η = δ at e
  refine DenseTwists.good (fun σ => ?_) (hu i).2 (Pow.nearOne _ ε0.le ε1) (fun σ => (hu i).1.2 σ _ rfl) ?_
  · have := zero (δ ^ p ^ n) (by simp [e, hζ.1]) σ
    rw [wt_pow, mul_eq_zero_iff_left (NeZero.ne _)] at this
    rw [wt_mul, this, zero_add]; exact hθ.1 σ
  · rw [Chars.mul_apply, mul_pow, mul_mem_cancel_right (pow_mem (by exact hθ.2 _ trivial) _)]
    simpa [e] using lt

end ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
