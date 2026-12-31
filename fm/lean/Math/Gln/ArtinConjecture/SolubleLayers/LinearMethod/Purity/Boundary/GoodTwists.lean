import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
noncomputable section
namespace ArtinSoluble.L.Purity₂.BoundaryIdentity
open Chars Multivectors
variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ} {C G V : Type} [CommGroup G] [TopologicalSpace G] [CompactSpace G]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]

omit hp in
theorem finite_sum {σ : Type} [Fintype σ] (s : ℤ) : {m : σ → ℤ | (0 ≤ m ∨ m ≤ 0) ∧ ∑ i, m i = s}.Finite := by
  refine (Set.Finite.pi' fun _ => Set.finite_uIcc 0 s).subset ?_
  rintro m ⟨h | h, rfl⟩ i
  · exact Set.mem_uIcc_of_le (h i) (Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i))
  · exact Set.mem_uIcc_of_ge (Finset.single_le_sum (N := ℤᵒᵈ) (fun j _ => h j) (Finset.mem_univ i)) (h i)

open Blk Blk.BlockBundleRank in
theorem exists_good (β : Multivectors.Blocks N C K) (loc : ∀ v, (K v)ˣ →ₜ* G) {χ₀ : Chars G C} (h : ∀ v, Good (blk β loc χ₀ v)) :
    ∃ g : Chars G C → C, Hol g ∧ g χ₀ = 1 ∧ (∀ χ ψ : Chars G C, (∀ v u, χ (loc v u) = ψ (loc v u)) → g χ = g ψ) ∧
      ∀ χ, g χ ≠ 0 → ∀ v, Good (blk β loc χ v) := by
  let F : Filter (Chars G C) :=
    { sets := {s | ∃ g : Chars G C → C, Hol g ∧ g χ₀ = 1 ∧ (∀ χ ψ : Chars G C, (∀ v u, χ (loc v u) = ψ (loc v u)) → g χ = g ψ) ∧
        ∀ χ, g χ ≠ 0 → χ ∈ s}
      univ_sets := ⟨_, .const 1, by simp⟩
      sets_of_superset := fun ⟨g, a, b, c, d⟩ e => ⟨g, a, b, c, fun χ n => e (d χ n)⟩
      inter_sets := fun ⟨g, a, b, c, d⟩ ⟨g', a', b', c', d'⟩ => ⟨_, a.mul a', by simp [b, b'], fun χ ψ e => by rw [c χ ψ e, c' χ ψ e],
        fun χ n => ⟨d χ (left_ne_zero_of_mul n), d' χ (right_ne_zero_of_mul n)⟩⟩ }
  refine (Filter.eventually_all (l := F)).2 fun v => ?_
  have val (k : Fin N → ℕ) (χ : Chars G C) u : ((∏ i, blk β loc χ v i ^ k i) u : C) = ∏ i, ((β v i u : C) * χ (loc v u)) ^ k i := by
    simp [Chars.prod_apply]
  have one (k : Fin N → ℕ) κ (a : Avoids (∏ i, blk β loc χ₀ v i ^ k i) κ) : ∀ᶠ χ in F, Avoids (∏ i, blk β loc χ v i ^ k i) κ := by
    simp only [avoids_iff, isUnit_iff_ne_zero, val] at a ⊢
    obtain ⟨u, a⟩ := a
    exact ⟨_, ((Hol.prod .univ fun i _ => ((Hol.const (β v i u : C)).mul (.apply (loc v u))).pow (k i)).sub (.const _)).mul (.const _),
      mul_inv_cancel₀ a, fun χ ψ e => by simp only [e], fun χ n => ⟨u, left_ne_zero_of_mul n⟩⟩
  have key (k : Fin N → ℕ) κ (ne : κ (P (K v)) ≠ 0) : ∀ᶠ χ in F, ∀ m, 0 ≤ m ∨ m ≤ 0 →
      Avoids (∏ i, blk β loc χ₀ v i ^ k i) (mono m * κ) → Avoids (∏ i, blk β loc χ v i ^ k i) (mono m * κ) := by
    have np : ‖(p : C)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    have inj : Function.Injective fun s : ℤ => ‖(p : C)‖ ^ s * ‖κ (P _)‖ := (mul_left_injective₀ (norm_ne_zero_iff.2 ne)).comp
      (zpow_right_injective₀ (by simp [np, hp.1.pos]) (by simp [np, hp.1.ne_one]))
    obtain ⟨s, hs⟩ := inj.hasLeftInverse
    filter_upwards [(finite_sum (s (∏ i, ‖(β v i (P _) : C)‖ ^ k i))).eventually_all.2 fun m _ =>
      Filter.eventually_imp_distrib_left.2 (one k (mono m * κ))] with χ h m hm a
    by_contra n
    refine n (h m ⟨hm, (hs _).symm.trans (congrArg s ?_)⟩ a)
    simp only [avoids_iff, isUnit_iff_ne_zero, val, not_exists, not_not, sub_eq_zero, Pi.mul_apply, map_mul, ← X_val] at n
    simpa [X_P, Chars.norm_eq_one χ] using congrArg norm (n (P _)).symm
  have ab : absK (P (K v)) ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
  refine .and (Filter.eventually_all.2 fun i => ?_) ?_
  · filter_upwards [key (Pi.single i 1) 1 one_ne_zero, key (Pi.single i 1) _ ab] with χ a b
    simp only [Pi.single_apply, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true, mul_one] at a b
    exact ⟨fun m e => a m (.inr e) (((h v).1 i).1 m e), fun m e => b m (.inl fun σ => (e σ).le) (((h v).1 i).2 m e)⟩
  filter_upwards [(Set.finite_Iic fun _ : Fin N => 2 ^ (N * half (K v))).eventually_all.2 fun k _ => key k _ ab] with χ a k n le m e
  exact a k le m (.inl fun σ => (e σ).le) ((h v).2 k n le m e)

end ArtinSoluble.L.Purity₂.BoundaryIdentity
