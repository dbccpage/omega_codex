import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Disc
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Kummer
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Unramified

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y : X.Cover} {v z : ValuationSubring X.Ω} {g : ℕ}

namespace Rank
variable {c : X.Galois → ℚ_[p]} {s : X.Ω}

theorem norm_coeff_mul_le {P Q : PowerSeries ℂ_[p]} {n : ℕ} (hP : ∀ i, ‖coeff i P‖ ≤ 1)
    (hQ : ∀ i ≤ n, ‖coeff i Q‖ ≤ 1) : ‖coeff n (P * Q)‖ ≤ 1 := by
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hP _)).trans (hQ _ (by simp at hi; omega))

theorem exists_norm_coeff_le (n : ℕ) : ∃ j : ℕ, ∀ T L : PowerSeries ℂ_[p], T.constantCoeff = 1 →
    (∀ i, ‖coeff i L‖ ≤ 1) → PowerSeries.derivative (R := ℂ_[p]) T = (p ^ j : ℕ) * (L * T) →
    ∀ i ≤ n, ‖coeff i T‖ ≤ 1 := by
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hpos (i : ℕ) : 0 < ‖(i + 1 : ℂ_[p])‖ := norm_pos_iff.2 i.cast_add_one_ne_zero
  obtain ⟨j, hj⟩ := ((Finset.range n).eventually_all.2 fun i _ =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).eventually_le_const (hpos i)).exists
  refine ⟨j, fun T L h₁ hL h i => ?_⟩
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  intro hi
  obtain _ | i := i
  · simp [h₁]
  have e := congrArg (‖coeff i ·‖) h
  simp only [PowerSeries.coeff_derivative, ← nsmul_eq_mul, map_nsmul] at e
  rw [nsmul_eq_mul, norm_mul, norm_mul, Nat.cast_pow, norm_pow] at e
  exact (mul_le_iff_le_one_left (hpos i)).1 <| e.trans_le <| (mul_le_of_le_one_right (by positivity)
    (norm_coeff_mul_le hL fun k hk => ih k (by omega) (by omega))).trans (hj i (Finset.mem_range.2 hi))

theorem mem_of_sub_one_mem (h : s - 1 ∈ z.nonunits) : s ∈ z := by
  simpa using add_mem (z.nonunits_subset h : s - 1 ∈ z) (one_mem z)

theorem pow_sub_one_mem (h : s - 1 ∈ z.nonunits) (n : ℕ) : s ^ n - 1 ∈ z.nonunits := by
  rw [← mul_geom_sum, z.mem_nonunits_iff, map_mul]
  exact mul_lt_one_of_lt_of_le h
    ((z.valuation_le_one_iff _).2 (sum_mem fun i _ => pow_mem (mem_of_sub_one_mem h) i))

theorem exists_normalized (D : ResidueDisc Y v z) {j : ℕ}
    (h : ∃ s, IsKummer Y c j s ∧ logDerivative D.coord s ∈ v) :
    ∃ s, IsKummer Y c j s ∧ s ^ p ^ j ∈ D.ring ∧ s - 1 ∈ z.nonunits ∧
      logDerivative D.coord s ∈ D.ring := by
  obtain ⟨s, hs, hv⟩ := h
  have hn : p ^ j ≠ 0 := NeZero.ne _
  obtain ⟨f, hf, hr, h₁⟩ := D.normalize s hs.mem hs.ne_zero _ hn hs.pow_mem
  have h₀ : f ≠ 0 := by rintro rfl; simp [z.mem_nonunits_iff] at h₁
  refine ⟨s * f, hs.mul_of_mem D.isEtale hf h₀, hr, h₁, ?_⟩
  have h := D.constant_mul_mem (mem_algebraicClosure_iff.1 (natCast_mem X.constants (p ^ j))).inv
    (mul_mem (D.derivation_mem hr) (D.inv_mem hr (pow_sub_one_mem h₁ _)))
  rw [← div_eq_mul_inv, ← logDerivative, logDerivative_pow,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)] at h
  exact h (logDerivative_mul D.coord hs.ne_zero h₀ ▸ add_mem hv (D.logDerivative_mem hf))

theorem exists_integral_expansion (D : ResidueDisc Y v z)
    (h : ∀ j, ∃ s, IsKummer Y c j s ∧ logDerivative D.coord s ∈ v) :
    ∃ s, IsKummer Y c 1 s ∧ s ∈ germs z ∧ ∀ i, ‖coeff i (expansion z D.coord s)‖ ≤ 1 := by
  have ht := D.isParameter
  obtain ⟨s, hs, hsr, hs₁, -⟩ := exists_normalized D (h 1)
  refine ⟨s, hs, ⟨hs.mem, mem_of_sub_one_mem hs₁⟩, fun n => ?_⟩
  obtain ⟨j, hj⟩ := exists_norm_coeff_le (p := p) n
  obtain ⟨u, hu, hur, hu₁, hL⟩ := exists_normalized D (h (1 + j))
  have hT : u ^ p ^ j ∈ germs z := ⟨hu.pow.mem, mem_of_sub_one_mem (pow_sub_one_mem hu₁ _)⟩
  have hq : s / u ^ p ^ j ∈ D.ring := D.mem_of_pow_mem _ (hs.div_mem hu.pow) (p ^ 1) (NeZero.ne _) <| by
    rw [div_pow, ← pow_mul, ← pow_add, add_comm, div_eq_mul_inv]
    exact mul_mem hsr (D.inv_mem hur (pow_sub_one_mem hu₁ _))
  rw [← div_mul_cancel₀ s hu.pow.ne_zero, ht.expansion_mul (D.mem_germs hq) hT]
  refine norm_coeff_mul_le (D.norm_coeff_le hq) (hj _ _ ?_ (D.norm_coeff_le hL) ?_)
  · rw [constantCoeff_expansion, value_eq ht.isPlace (a := 1) (pow_sub_one_mem hu₁ _), map_one]
  · rw [← expansion_derivation, ← ht.expansion_natCast, ← ht.expansion_mul (D.mem_germs hL) hT,
      ← ht.expansion_mul (natCast_mem _ _) (mul_mem (D.mem_germs hL) hT), ← mul_assoc,
      ← logDerivative_pow, logDerivative, div_mul_cancel₀ _ hu.pow.ne_zero]

theorem norm_le_of_inertial (D : ResidueDisc Y v z) (hc : c ∈ X.cohomology p (Y ⊔ X.geometric))
    (h : ∀ j, ∃ s, IsKummer Y c j s ∧ logDerivative D.coord s ∈ v) {σ : X.Galois}
    (hσ : σ ∈ (Y ⊔ X.geometric).fixingSubgroup) (hi : Inertial v σ) : ‖c σ‖ ≤ ‖(p : ℚ_[p])‖ ^ 1 := by
  obtain ⟨s, hs, hg, hb⟩ := exists_integral_expansion D h
  obtain ⟨w, hw⟩ := D.isParameter.exists_isGaussPoint
  obtain ⟨τ, hτ, rfl⟩ := mem_fibre_iff_smul.1 (D.gauss w hw)
  have hm := mul_mem (mul_mem hτ hσ) (inv_mem hτ)
  have hsb : s ∈ D.isParameter.bounded := ⟨hg, 1, hb⟩
  rw [← conjugation_eq_self (inv_mem hτ) hc, conjugation_apply, inv_inv, ← hs.apply_eq_self_iff hm]
  refine hw.apply_eq_of_inertial (inertial_conj hi τ) (fun a => mem_fixingSubgroup_geometric.1
    (mem_fixingSubgroup_sup.1 hm).2 _ (mem_algebraicClosure_iff.1 a.2))
    (mem_iff_forall_fixed.1 (D.mem_cover D.coord_mem) _ hm) hsb ?_ ((hw.mem_iff hsb).2 hb)
  obtain ⟨m, -, e⟩ := hs.apply_eq _ hm
  rw [e]
  exact mul_mem (D.isParameter.constant_mem_bounded ⟨_, zpow_mem (mem_algebraicClosure_iff.2
    (isAlgebraic_of_pow_eq_one (NeZero.ne _) (isPrimitiveRoot_rootOfUnity 1).pow_eq_one)) m⟩) hsb

theorem exists_primitive {W : X.Cover} (hc : c ∈ X.cohomology p W) (h₀ : c ≠ 0) :
    ∃ (a : ℚ_[p]) (σ : W.fixingSubgroup), (a • c) σ = 1 ∧ ∀ τ, ‖(a • c) τ‖ ≤ 1 := by
  obtain ⟨σ, hσ, hmax⟩ := (InfiniteGalois.fixingSubgroup_isClosed W).isCompact.exists_isMaxOn
    ⟨1, one_mem _⟩ hc.1.norm
  have hle (τ) : ‖c τ‖ ≤ ‖c σ‖ := by
    by_cases hτ : τ ∈ W.fixingSubgroup
    exacts [hmax hτ, by simp [hc.2.1 τ hτ]]
  have hne : c σ ≠ 0 := fun h => h₀ (funext fun τ => by simpa [h] using hle τ)
  exact ⟨(c σ)⁻¹, ⟨σ, hσ⟩, inv_mul_cancel₀ hne, fun τ => by
    simpa using inv_mul_le_one_of_le₀ (hle τ) (norm_nonneg _)⟩

theorem exists_characters {W : X.Cover} (n : ℕ) (N : Submodule ℚ_[p] (X.Galois → ℚ_[p]))
    [FiniteDimensional ℚ_[p] N] (hN : N ≤ X.cohomology p W) (hn : n ≤ Module.finrank ℚ_[p] N) :
    ∃ χ : Fin n → W.fixingSubgroup →* Multiplicative (ZMod p),
      (∀ i, ∃ c ∈ N, (∀ σ, ‖c σ‖ ≤ 1) ∧ ∀ σ : W.fixingSubgroup, ‖c σ‖ < 1 → χ i σ = 1) ∧
      ∀ a : Fin n → Multiplicative (ZMod p), ∃ σ, ∀ i, χ i σ = a i := by
  induction n generalizing N with
  | zero => exact ⟨1, finZeroElim, fun _ => ⟨1, finZeroElim⟩⟩
  | succ n ih =>
    obtain ⟨c, hc, σ, h₁, hint⟩ : ∃ c ∈ N, ∃ σ : W.fixingSubgroup, c σ = 1 ∧ ∀ τ, ‖c τ‖ ≤ 1 := by
      obtain ⟨c, hc, h₀⟩ := N.ne_bot_iff.1 (by rintro rfl; simp at hn)
      obtain ⟨a, h⟩ := exists_primitive (hN hc) h₀
      exact ⟨_, N.smul_mem a hc, h⟩
    let e : N →ₗ[ℚ_[p]] ℚ_[p] := LinearMap.proj σ.1 ∘ₗ N.subtype
    obtain ⟨χ, hχ, hsurj⟩ := ih ((LinearMap.ker e).map N.subtype) ((N.map_subtype_le _).trans hN) <| by
      have h := e.finrank_range_add_finrank_ker
      have h' := (LinearMap.range e).finrank_le.trans_eq (Module.finrank_self _)
      rw [Submodule.finrank_map_subtype_eq]
      omega
    let d (τ : X.Galois) : ℤ_[p] := ⟨c τ, hint τ⟩
    let ψ : W.fixingSubgroup →* Multiplicative (ZMod p) :=
      .mk' (fun τ => .ofAdd (PadicInt.toZMod (d τ))) fun τ τ' => by
        rw [show d ↑(τ * τ') = d τ + d τ' from PadicInt.ext ((hN hc).2.2.1 _ τ.2 _ τ'.2), map_add,
          ofAdd_add]
    refine ⟨Fin.cons ψ χ, Fin.forall_fin_succ.2 ⟨⟨c, hc, hint, fun τ hτ => ?_⟩, fun i => ?_⟩,
      fun a => ?_⟩
    · obtain ⟨r, hr⟩ := (PadicInt.norm_lt_one_iff_dvd (d τ)).1 hτ
      simp [ψ, hr]
    · obtain ⟨c, hc, h⟩ := hχ i
      exact ⟨c, N.map_subtype_le _ hc, h⟩
    · obtain ⟨τ, hτ⟩ := hsurj (Fin.tail a)
      refine ⟨σ ^ (a 0 / ψ τ).toAdd.val * τ, Fin.forall_fin_succ.2 ⟨?_, fun i => ?_⟩⟩
      · have : ψ σ = .ofAdd 1 := by simp [ψ, show d σ = 1 from PadicInt.ext h₁]
        simp [this, ← ofAdd_nsmul]
      · obtain ⟨_, ⟨c, hc : c.1 σ = 0, rfl⟩, -, h⟩ := hχ i
        simp [h σ (by simp [hc]), hτ, Fin.tail]

end Rank

theorem finrank_le_genus (hP : PRankAtMost X Y v g) (D : ResidueDisc Y v z)
    {N : Submodule ℚ_[p] (X.Galois → ℚ_[p])} [FiniteDimensional ℚ_[p] N]
    (hN : N ≤ X.cohomology p (Y ⊔ X.geometric))
    (h : ∀ c ∈ N, (∀ σ, ‖c σ‖ ≤ 1) → ∀ j, ∃ s, IsKummer Y c j s ∧ logDerivative D.coord s ∈ v) :
    Module.finrank ℚ_[p] N ≤ g := by
  obtain ⟨χ, hχ, hsurj⟩ := Rank.exists_characters _ N hN le_rfl
  choose c hc hint hχ using hχ
  choose s hs _ using fun i => h _ (hc i) (hint i) 1
  let ψ : (Y ⊔ X.geometric).fixingSubgroup →* Multiplicative (Fin (Module.finrank ℚ_[p] N) → ZMod p) :=
    .mk' (fun σ => .ofAdd fun i => (χ i σ).toAdd) fun σ τ => by simp only [map_mul]; rfl
  have hker (σ : (Y ⊔ X.geometric).fixingSubgroup) (h : ∀ i, ‖c i σ‖ ≤ ‖(p : ℚ_[p])‖ ^ 1) : ψ σ = 1 :=
    funext fun i => hχ i σ ((h i).trans_lt ((pow_one _).trans_lt Padic.norm_p_lt_one))
  exact hP _ _ ψ (isEtale_adjoin (Set.finite_range s) (Set.range_subset_iff.2 fun i => (hs i).mem))
    (fun a => (hsurj fun i => .ofAdd (a.toAdd i)).imp fun σ => funext)
    (fun σ hσ => hker σ fun i =>
      ((hs i).apply_eq_self_iff σ.2).1 (mem_fixingSubgroup_adjoin.1 hσ _ ⟨i, rfl⟩))
    fun σ hσ => hker σ fun i => Rank.norm_le_of_inertial D (hN (hc i)) (h _ (hc i) (hint i)) σ.2 hσ

end MainClauses.AnabelianReciprocity.PadicSection.Forms
