import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem exists_rat_sum_pow_of_mem_cyclotomic_closure {L : Type} [Field L] [CharZero L] {n : ℕ} {θ : L} (h : IsPrimitiveRoot θ n) (n0 : 0 < n) {z} (hz : z ∈ Subfield.closure {θ}) : ∃ q : Fin n.totient → ℚ, z = ∑ t, (q t : L) * θ ^ t.1 := by
  rw [← natDegree_cyclotomic n ℚ, cyclotomic_eq_minpoly_rat h n0]
  have m : z ∈ ℚ⟮θ⟯ := (Subfield.closure_le (t := ℚ⟮θ⟯.toSubfield)).2 (Set.singleton_subset_iff.2 (mem_adjoin_simple_self ℚ θ)) hz
  let b := adjoin.powerBasis (K := ℚ) (h.isIntegral n0).tower_top
  refine ⟨fun t => b.basis.repr ⟨z, m⟩ t, ?_⟩
  have := congrArg ℚ⟮θ⟯.val (b.basis.sum_repr ⟨z, m⟩).symm
  rw [map_sum] at this
  refine this.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [Rat.smul_def, map_mul, map_ratCast, b.basis_eq_pow, map_pow]
  rfl
theorem rootOfUnity_pow_span_and_linearIndependent {m : ℕ} {θ : ℂ_[p]} (h : IsPrimitiveRoot θ (p ^ (m + 1))) : ∃ (N : ℕ) (l : Fin N → ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]), (∀ s t : Fin N, l s (θ ^ t.1) = if t = s then 1 else 0) ∧
    ∀ z ∈ Subfield.closure {θ}, ∃ q : Fin N → ℚ, z = ∑ t, (q t : ℂ_[p]) * θ ^ t.1 := by
  have n0 : 0 < p ^ (m + 1) := pow_pos (Fact.out : p.Prime).pos _
  have : NeZero (p ^ (m + 1)) := ⟨n0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ (m + 1))
  have ir : Irreducible (cyclotomic (p ^ (m + 1)) ℚ_[p]) := by
    rw [← ProPGrothendieck.SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic (Nat.le_add_left 1 m) hζ]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral ζ)
  have li := linearIndependent_pow (K := ℚ_[p]) θ
  rw [← h.minpoly_eq_cyclotomic_of_irreducible ir, natDegree_cyclotomic] at li
  obtain ⟨f, hf⟩ := (Finsupp.linearCombination ℚ_[p] fun t : Fin (p ^ (m + 1)).totient => θ ^ t.1).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 li)
  refine ⟨_, fun s => Finsupp.lapply s ∘ₗ f, fun s t => ?_, fun z hz => exists_rat_sum_pow_of_mem_cyclotomic_closure h n0 hz⟩
  simpa [Finsupp.single_apply] using DFunLike.congr_fun (LinearMap.congr_fun hf (Finsupp.single t 1)) s
theorem equivariant_mem_span_of_range_le {L H N Γ : Type} [Field L] [AddCommGroup H] [Module L H] [AddCommGroup N] [Module L N] (η : Γ → End L H) (ρ : Γ → End L N) (h : Algebra.adjoin L (Set.range η) = ⊤)
    {B : Set (H →ₗ[L] N)} (hB : ∀ e, ∀ S ∈ B, S ∘ₗ η e = ρ e ∘ₗ S) {T : H →ₗ[L] N} (hT : ∀ e, T ∘ₗ η e = ρ e ∘ₗ T) (hr : ∀ x, T x ∈ ⨆ S ∈ B, S.range) : T ∈ Submodule.span L B := by
  have k : ∀ A ∈ Algebra.adjoin L (Set.range η), ∃ A' : End L N, ∀ S ∈ insert T B, ∀ x, S (A x) = A' (S x) := fun A hA => by
    induction hA using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨e, rfl⟩ := m
      exact ⟨ρ e, fun S m x => m.elim (fun o => o ▸ LinearMap.congr_fun (hT e) x) fun o => LinearMap.congr_fun (hB e S o) x⟩
    | algebraMap c => exact ⟨algebraMap L _ c, fun S _ x => by simp⟩
    | add _ _ _ _ a b => obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; exact ⟨a + b, fun S m x => by simp [ha S m, hb S m]⟩
    | mul _ _ _ _ a b => obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; exact ⟨a * b, fun S m x => by simp [ha S m, hb S m]⟩
  by_cases o : T = 0
  · simp [o]
  obtain ⟨x, hx⟩ : ∃ x, x ≠ (0 : H) := by
    by_contra! n
    exact o (LinearMap.ext fun x => by rw [n x, map_zero, map_zero])
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one L hx
  choose A hA using fun y => k (f.smulRight y) (h ▸ Algebra.mem_top)
  suffices ∀ w ∈ ⨆ S ∈ B, S.range, ∃ S ∈ Submodule.span L B, ∀ y, A y w = S y by
    obtain ⟨S, m, e⟩ := this _ (hr x)
    rwa [show T = S from LinearMap.ext fun y => by rw [← e, ← hA y T (.inl rfl)]; simp [hf]]
  intro w hw
  rw [iSup_subtype'] at hw
  induction hw using Submodule.iSup_induction' with
  | mem S _ m =>
    obtain ⟨z, rfl⟩ := m
    exact ⟨f z • S.1, Submodule.smul_mem _ _ (Submodule.subset_span S.2), fun y => by rw [← hA y S (.inr S.2)]; simp⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ a b => obtain ⟨a, m, ha⟩ := a; obtain ⟨b, n, hb⟩ := b; exact ⟨a + b, add_mem m n, fun y => by simp [ha, hb]⟩
theorem exists_finset_fixing_subset_of_mem_nhds {K F : Type} [Field K] [Field F] [Algebra K F] {s : Set (F ≃ₐ[K] F)} (h : s ∈ nhds 1) : ∃ J : Finset F, ∀ σ : F ≃ₐ[K] F, (∀ z ∈ J, σ z = z) → σ ∈ s := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K F s).1 h
  let b := Module.finBasis K E
  refine ⟨Finset.univ.image fun i => (b i).1, fun σ a => hE ((IntermediateField.mem_fixingSubgroup_iff E σ).2 fun x m => ?_)⟩
  exact LinearMap.congr_fun (b.ext (f₁ := σ.toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun i => a _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) ⟨x, m⟩
end ProPGrothendieck.AbsoluteGenusZero.N
