import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Criterion
noncomputable section
namespace ArtinSoluble.C.Spread
open P PadicHodge Filter

variable {p : ℕ} [Fact p.Prime] {𝕂 σ V : Type} [NormedField 𝕂] [NormedAlgebra (Qp p) 𝕂] [CompleteSpace 𝕂] [Fintype σ]
  {X : Set (Chars p σ)}

variable (𝕂 X) in
def hol : Subalgebra 𝕂 (Chars p σ → 𝕂) :=
  have := IsUltrametricDist.of_normedAlgebra (Qp p) (L := 𝕂)
  have c {r} {a : MvPowerSeries σ 𝕂} : ConvOn r a ↔ a.IsRestricted fun _ => r := by
    simp only [MvPowerSeries.IsRestricted, Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl
  have s {r} {a : MvPowerSeries σ 𝕂} {χ : Chars p σ} (h : ConvOn r a) (k : ∀ i, ‖coord χ i‖ ≤ r) :
      Summable fun m => a.coeff m * Disc.mon 𝕂 χ m := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun m => ?_) h)
    rw [norm_mul, Disc.norm_mon, Disc.wt, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    gcongr; exact k _
  { carrier := {y | HolOn X y}
    algebraMap_mem' a r _ _ := ⟨.C a, c.2 (MvPowerSeries.isRestricted_C ..), by simp⟩
    add_mem' h k r r0 r1 := by
      obtain ⟨a, ha, ea⟩ := h r r0 r1
      obtain ⟨b, hb, eb⟩ := k r r0 r1
      refine ⟨a + b, c.2 (MvPowerSeries.isRestricted.add _ (c.1 ha) (c.1 hb)), fun χ x l => ?_⟩
      simp only [Pi.add_apply, ea χ x l, eb χ x l, Disc.ev_eq, map_add, add_mul, (s ha l).tsum_add (s hb l)]
    mul_mem' h k r r0 r1 := by
      classical
      obtain ⟨a, ha, ea⟩ := h r r0 r1
      obtain ⟨b, hb, eb⟩ := k r r0 r1
      refine ⟨a * b, c.2 (MvPowerSeries.isRestricted.mul _ (c.1 ha) (c.1 hb)), fun χ x l => ?_⟩
      have : NonarchimedeanRing 𝕂 := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
      simp only [Pi.mul_apply, ea χ x l, eb χ x l, Disc.ev_eq, MvPowerSeries.coeff_mul, Finset.sum_mul]
      have k (f g : (σ →₀ ℕ) → 𝕂) (a : Summable f) (b : Summable g) :=
        Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (f := f) (g := g) a b (Summable.mul_of_nonarchimedean (f := f) (g := g) a b)
      rw [k _ _ (s ha l) (s hb l)]
      refine tsum_congr fun m => Finset.sum_congr rfl fun i hi => ?_
      simp only [← Finset.HasAntidiagonal.mem_antidiagonal.1 hi, Disc.mon, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]; ring }

theorem ev_mem_hol {a : MvPowerSeries σ 𝕂} (h : Bdd a) : ev a ∈ hol 𝕂 X := fun r r0 r1 => by
  obtain ⟨M, h⟩ := h
  have d : Tendsto (fun m : σ →₀ ℕ => m.degree) cofinite atTop := tendsto_atTop.2 fun n =>
    (Finsupp.finite_of_degree_le n).eventually_cofinite_notMem.mono fun _ k => Nat.le_of_not_le k
  exact ⟨a, squeeze_zero (fun _ => by positivity) (fun m => mul_le_mul_of_nonneg_right (h m) (by positivity))
    (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).comp d).const_mul M), fun _ _ _ => rfl⟩

variable (𝕂 X) in
def Irred : Prop := ∀ y ∈ hol 𝕂 X, (∀ χ ∈ X, ∃ θ, IsOfFinOrder θ ∧ y (θ * χ) = 0) → ∀ χ ∈ X, y χ = 0

theorem C2_2 (h : P9_2 p) [Finite V] {f : ℕ} [NeZero f] {G : V → Subgroup (Γ p)} (hG : ∀ v, IsExt f (G v))
    {π : V → Γ p → σ → ℤ_[p]} (hπ : ∀ v, P.IsHom (G v) (π v))
    (span : ∀ l : V → Γ p → ℚ_[p], (∀ v, P.IsHom (G v) (l v)) → ∃ c : σ → ℚ_[p], ∀ v, ∀ g ∈ G v, ∑ i, c i * π v g i = l v g)
    {v₀ : V} {ℓ : σ → ℚ_[p]} (hℓ : ∀ g ∈ G v₀, ∑ i, ℓ i * π v₀ g i = logEps g) (ν : V → ZMod f)
    (hX : ∀ χ ∈ X, ∀ ξ, (∀ v s, ¬ Over f s (ν v) → wt (along (π v) ξ) s = wt (along (π v) χ) s) → ξ ∈ X) : Irred 𝕂 X := by
  obtain ⟨d, sur, hd⟩ := exists_overHom p f
  choose t ht using fun v => sur (.ofAdd (ν v))
  let e (v) := (MulAut.conj (t v)).symm
  have ce (v) : Continuous (e v) := (continuous_const.mul continuous_id).mul continuous_const
  have ce' (v) : Continuous (e v).symm := (continuous_const.mul continuous_id).mul continuous_const
  have mem {v g} (hg : g ∈ G v) : (e v).symm g ∈ (G v).comap (e v).toMonoidHom := by simpa
  let L : Layer p f σ := {
    W := V, w₀ := v₀, ℓ, μ₀ := epsL, isChar := PadicPeriodWeights.isChar_eps, a := 0, a_mul := by simp
    G v := (G v).comap (e v).toMonoidHom
    isExt v := ⟨(hG v).1.preimage (ce v), fun g hg => by simpa [hd, e] using (hG v).2 _ hg⟩
    π v g := π v (e v g)
    isHom v := ⟨fun a ha b hb => by simpa using (hπ v).1 _ ha _ hb, (hπ v).2.comp (ce v).continuousOn fun _ => id⟩
    span l hl := (span (fun v g => l v ((e v).symm g)) fun v => ⟨fun a ha b hb => by simpa using (hl v).1 _ (mem ha) _ (mem hb),
      (hl v).2.comp (ce' v).continuousOn fun _ => mem⟩).imp fun c hc v g hg => by simpa using hc v _ hg
    ℓ_eq g hg := (hℓ _ hg).trans ((algebraMap _ (Qp p)).injective (by
      let k : Γ p →* (Qp p)ˣ := .mk' epsL fun a b => (PadicPeriodWeights.isChar_eps (H := ⊤)).1 a trivial b trivial
      rw [PadicPeriodWeights.logEps_eq, PadicPeriodWeights.logEps_eq]
      exact congrArg (fun x : (Qp p)ˣ => padicLogarithm x.1) (show k (e v₀ g) = k g by simp [e]))) }
  intro y hy h0 χ hχ
  have sub : L.coset {0}ᶜ χ ⊆ X := fun ξ hξ => hX χ hχ ξ fun v s hs => by
    have k (ξ) : wt (along (L.π v) ξ) (s * (t v)⁻¹) = wt (along (π v) ξ) s :=
      (wtHom_conj (l := logOf (along (π v) ξ)) (t v)).trans (by rw [inv_mul_cancel_right]; rfl)
    rw [← k, ← k]
    exact hξ (d (s * (t v)⁻¹)).toAdd (mt toAdd_eq_zero.1 (by rwa [map_mul_inv, mul_inv_eq_one, ht, ← hd])) v _ ((hd _ _).2 rfl)
  exact h f (NeZero.pos f) 𝕂 σ L {0}ᶜ (by simp) χ y (fun r a b => (hy r a b).imp fun _ k => ⟨k.1, fun ξ x => k.2 ξ (sub x)⟩)
    (fun ξ x => h0 ξ (sub x)) χ fun _ _ _ _ _ => rfl

theorem Irred.spread (hX : Irred 𝕂 X) {Λ α : Type} [CommRing Λ] [Finite α] {N r : α → Type} [∀ a, Fintype (r a)]
    {B : Boundary p 𝕂} {ℓ} {𝓕 : Filter ℕ} [𝓕.NeBot] (h𝓕 : 𝓕 ≤ atTop) {y : Chars p σ → Λ →+* 𝕂}
    {tw : Λ →+* MvPowerSeries σ B.F} (ht : ∀ c, B.IsTw ℓ (y · c) (tw c)) (hy : ∀ c, HolOn X (y · c))
    {W : ∀ a, Chars p σ → Submodule 𝕂 (N a → 𝕂)} {𝔟 : ∀ a, r a → N a → _} (hb : ∀ χ ∈ X, ∀ a, HasBoundaryValue B ℓ 𝓕 (W a) (𝔟 a) χ)
    {Φ} (h : Van Φ tw fun a => rows (𝔟 a)) {x : Chars p σ → ∀ a, N a → 𝕂} (hx : ∀ a j, HolOn X (x · a j))
    (mem : ∀ χ ∈ X, ∀ᶠ n in 𝓕, ∀ a, x (B.θ ℓ n * χ) a ∈ W a (B.θ ℓ n * χ)) :
    ∀ χ ∈ X, Φ.eval₂ (y χ) (fun j => x χ j.1 j.2) = 0 := by
  refine hX _ ?_ fun χ hχ => ?_
  · clear h
    simp only [MvPolynomial.eval₂_eq, ← Finset.sum_fn]
    refine Subalgebra.sum_mem _ fun d _ => (hol 𝕂 X).mul_mem (x := (y · (Φ.coeff d))) (hy _) ?_
    rw [← Finset.prod_fn]
    exact Subalgebra.prod_mem _ fun j _ => (hol 𝕂 X).pow_mem (x := (x · j.1 j.2)) (hx j.1 j.2) _
  · obtain ⟨n, a, b⟩ := ((C3_1b h𝓕 ht (hb χ hχ) h).and (mem χ hχ)).exists
    exact ⟨_, B.isOfFinOrder_θ ℓ n, a _ b⟩

end ArtinSoluble.C.Spread
