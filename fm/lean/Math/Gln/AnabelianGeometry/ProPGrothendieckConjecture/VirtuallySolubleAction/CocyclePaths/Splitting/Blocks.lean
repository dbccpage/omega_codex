import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Splitting.NoTrivialConstituent

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {U Y I : Type} [Group U] [Group Y] [Fintype I] (θ : I → Pt p U) (j : Y →* U) (ω : Pt p Y)
def blockProjection₂ : End ℂ_[p] (I → U → ℂ_[p]) := LinearMap.pi fun η => if (θ η).comp j = ω then LinearMap.proj η else 0
def blockSumOnSubgroup : (I → U → ℂ_[p]) →ₗ[ℂ_[p]] Y → ℂ_[p] := (∑ η, LinearMap.funLeft _ _ j ∘ₗ LinearMap.proj η) ∘ₗ blockProjection₂ θ j ω
def blockCoboundaries : Submodule ℂ_[p] (I → U → ℂ_[p]) := pi .univ fun η => TwistedCoboundaries (θ η)
variable {θ j ω}
omit [Fintype I] in
theorem blockProjection_apply (z η) : blockProjection₂ θ j ω z η = if (θ η).comp j = ω then z η else 0 := by rw [blockProjection₂, LinearMap.pi_apply]; split_ifs <;> rfl
theorem blockSumOnSubgroup_eq_sum_blockProjection (z) : blockSumOnSubgroup θ j ω z = ∑ η, blockProjection₂ θ j ω z η ∘ j := by rw [blockSumOnSubgroup, LinearMap.comp_apply, LinearMap.sum_apply]; rfl
theorem blockSumOnSubgroup_eq_sum_ite (z) : blockSumOnSubgroup θ j ω z = ∑ η, if (θ η).comp j = ω then z η ∘ j else 0 := by
  rw [blockSumOnSubgroup_eq_sum_blockProjection]; exact Finset.sum_congr rfl fun η _ => by rw [blockProjection_apply]; split_ifs <;> rfl
omit [Fintype I] in
theorem blockProjection_idem (z) : blockProjection₂ θ j ω (blockProjection₂ θ j ω z) = blockProjection₂ θ j ω z := funext fun η => by simp only [blockProjection_apply]; split_ifs <;> rfl
theorem blockSumOnSubgroup_blockProjection (z) : blockSumOnSubgroup θ j ω (blockProjection₂ θ j ω z) = blockSumOnSubgroup θ j ω z := by rw [blockSumOnSubgroup_eq_sum_blockProjection, blockProjection_idem, blockSumOnSubgroup_eq_sum_blockProjection]
theorem blockSumOnSubgroup_single {η} (h : (θ η).comp j = ω) (c) : blockSumOnSubgroup θ j ω (Pi.single η c) = c ∘ j := by
  rw [blockSumOnSubgroup_eq_sum_ite, Finset.sum_eq_single η (fun b _ n => by rw [Pi.single_eq_of_ne n]; split_ifs <;> rfl) (by simp), if_pos h, Pi.single_eq_same]
theorem blockSumOnSubgroup_mem {L : Submodule ℂ_[p] (Y → ℂ_[p])} {z} (h : ∀ η, (θ η).comp j = ω → z η ∘ j ∈ L) : blockSumOnSubgroup θ j ω z ∈ L := by
  rw [blockSumOnSubgroup_eq_sum_ite]; exact sum_mem fun η _ => by split_ifs with e; exacts [h η e, zero_mem _]
omit [Fintype I] in
theorem mem_blockCoboundaries_iff {z} : z ∈ blockCoboundaries θ ↔ ∀ η, z η ∈ TwistedCoboundaries (θ η) := by simp [blockCoboundaries, mem_pi]
theorem blockSumOnSubgroup_mem_coboundaries {z} (m : z ∈ blockCoboundaries θ) : blockSumOnSubgroup θ j ω z ∈ TwistedCoboundaries ω := blockSumOnSubgroup_mem fun η e => comp_mem_coboundaries j (DFunLike.congr_fun e) (mem_blockCoboundaries_iff.1 m η)
theorem blockSumOnSubgroup_comp {k : U → U} {k' : Y → Y} (h : ∀ y, j (k' y) = k (j y)) (z) : blockSumOnSubgroup θ j ω (fun η => z η ∘ k) = blockSumOnSubgroup θ j ω z ∘ k' := by
  rw [blockSumOnSubgroup_eq_sum_ite, blockSumOnSubgroup_eq_sum_ite]; funext y
  simp only [Function.comp, Finset.sum_apply]
  exact Finset.sum_congr rfl fun η _ => by split_ifs <;> simp [h]
section
variable [Group I] {τ : I} {ψ : Pt p U} (hτ : ∀ η, ψ * θ η = θ (τ * η)) {S₀ : I → (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] U → ℂ_[p]} {S : (U → ℂ_[p]) →ₗ[ℂ_[p]] End ℂ_[p] (I → U → ℂ_[p])}
  (hS : ∀ u z η, S u z (τ * η) = S₀ η u (z η))
include hτ hS
theorem blockSumOnSubgroup_mul_eq_sum_ite (u z) : blockSumOnSubgroup θ j (ψ.comp j * ω) (S u z) = ∑ η, if (θ η).comp j = ω then S₀ η u (z η) ∘ j else 0 := by
  rw [blockSumOnSubgroup_eq_sum_ite, ← Equiv.sum_comp (Equiv.mulLeft τ)]
  refine Finset.sum_congr rfl fun η _ => if_congr ?_ (congrArg (· ∘ j) (hS u z η)) rfl
  rw [Equiv.coe_mulLeft, ← hτ]
  exact ⟨fun e => MonoidHom.ext fun y => ((Group.isUnit (j y)).map ψ).mul_left_cancel (DFunLike.congr_fun e y), fun e => e ▸ rfl⟩
theorem blockSumOnSubgroup_primitive_add_mem_coboundaries (h : ∀ η c, S₀ η (⇑ψ - 1) c + c ∈ TwistedCoboundaries (ψ * θ η)) (z) : blockSumOnSubgroup θ j (ψ.comp j * ω) (S (⇑ψ - 1) z) + blockSumOnSubgroup θ j ω z ∈ TwistedCoboundaries (ψ.comp j * ω) := by
  rw [blockSumOnSubgroup_mul_eq_sum_ite hτ hS, blockSumOnSubgroup_eq_sum_ite, ← Finset.sum_add_distrib]
  refine sum_mem fun η _ => ?_
  split_ifs with e
  exacts [comp_mem_coboundaries j (fun y => by rw [← e]; rfl) (h η (z η)), by simp]
theorem exists_blockSumOnSubgroup_eq_smul (h : ∀ η v, S₀ η v (⇑(θ η) - 1) = v * θ η) {z} (m : z ∈ blockCoboundaries θ) : ∃ s : ℂ_[p], blockSumOnSubgroup θ j ω z = s • (⇑ω - 1) ∧ ∀ u, blockSumOnSubgroup θ j (ψ.comp j * ω) (S u z) = s • (u ∘ j * ω) := by
  choose a e using fun η => mem_coboundaries_iff_exists_smul.1 (mem_blockCoboundaries_iff.1 m η)
  refine ⟨∑ η, if (θ η).comp j = ω then a η else 0, ?_, fun u => ?_⟩ <;> rw [Finset.sum_smul]
  · rw [blockSumOnSubgroup_eq_sum_ite]; exact Finset.sum_congr rfl fun η _ => by split_ifs with o; exacts [by rw [← e, ← o]; rfl, (zero_smul ..).symm]
  · rw [blockSumOnSubgroup_mul_eq_sum_ite hτ hS]; exact Finset.sum_congr rfl fun η _ => by split_ifs with o; exacts [by rw [← e, map_smul, h, ← o]; rfl, (zero_smul ..).symm]
variable [TopologicalSpace U] [TopologicalSpace Y]
theorem isCupProductPrimitive_blockSumOnSubgroup (c : Continuous j) {u z} (h : ∀ η, IsCupProductPrimitive₂ ψ (θ η) u (z η) (S₀ η u (z η))) : IsCupProductPrimitive₂ (ψ.comp j) ω (u ∘ j) (blockSumOnSubgroup θ j ω z) (blockSumOnSubgroup θ j (ψ.comp j * ω) (S u z)) := by
  rw [blockSumOnSubgroup_mul_eq_sum_ite hτ hS]
  refine isCupProductPrimitive_sum _ (v := fun _ => u ∘ j) (c := fun η => if (θ η).comp j = ω then z η ∘ j else 0) (fun η _ => ?_) fun x y => by rw [blockSumOnSubgroup_eq_sum_ite, Finset.sum_apply, Finset.mul_sum]
  split_ifs with e
  exacts [isCupProductPrimitive_comp₃ j c (fun _ => rfl) (DFunLike.congr_fun e) (h η), ⟨continuous_const, by simp⟩]
end
variable [TopologicalSpace U] [TopologicalSpace Y]
variable (θ) in
def blockCocycles : Submodule ℂ_[p] (I → U → ℂ_[p]) := pi .univ fun η => ContinuousTwistedCocycles (θ η)
omit [Fintype I] [TopologicalSpace Y] in
theorem mem_blockCocycles_iff {z} : z ∈ blockCocycles θ ↔ ∀ η, z η ∈ ContinuousTwistedCocycles (θ η) := by simp [blockCocycles, mem_pi]
theorem blockSumOnSubgroup_mem_cocycles (c : Continuous j) {z} (m : z ∈ blockCocycles θ) : blockSumOnSubgroup θ j ω z ∈ ContinuousTwistedCocycles ω := blockSumOnSubgroup_mem fun η e => comp_mem_cocycles₂ j c (DFunLike.congr_fun e) (mem_blockCocycles_iff.1 m η)
omit [Fintype I] [TopologicalSpace Y] in
theorem blockProjection_mem_blockCocycles {z} (m : z ∈ blockCocycles θ) : blockProjection₂ θ j ω z ∈ blockCocycles θ := mem_blockCocycles_iff.2 fun η => by rw [blockProjection_apply]; split_ifs; exacts [mem_blockCocycles_iff.1 m η, zero_mem _]
omit [TopologicalSpace Y] in
theorem blockProjection_mem_blockCoboundaries (i : θ.Injective) (n : j.range.Normal) (n1 : ω ≠ 1) {z} (m : z ∈ blockCocycles θ) (h : blockSumOnSubgroup θ j ω z ∈ TwistedCoboundaries ω) : blockProjection₂ θ j ω z ∈ blockCoboundaries θ :=
  mem_blockCoboundaries_iff.2 (mem_coboundaries_of_sum_comp_mem i j n n1 (mem_blockCocycles_iff.1 (blockProjection_mem_blockCocycles m)) (fun η e => by rw [blockProjection_apply, if_neg e]) (by rwa [blockSumOnSubgroup_eq_sum_blockProjection] at h))
theorem splitting_on_subgroup_of_splitting_on_blocks {K : Type} [Group I] {τ : I} {ψ : Pt p U} (hτ : ∀ η, ψ * θ η = θ (τ * η)) {S₀ : I → (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] U → ℂ_[p]} {S T : (U → ℂ_[p]) →ₗ[ℂ_[p]] End ℂ_[p] (I → U → ℂ_[p])}
    (hS : ∀ u z η, S u z (τ * η) = S₀ η u (z η)) (h0 : ∀ η, ∀ u ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles (θ η), IsCupProductPrimitive₂ ψ (θ η) u c (S₀ η u c)) (h1 : ∀ η c, S₀ η (⇑ψ - 1) c + c ∈ TwistedCoboundaries (ψ * θ η)) (h2 : ∀ η v, S₀ η v (⇑(θ η) - 1) = v * θ η)
    (cj : Continuous j) (i : θ.Injective) (n : j.range.Normal) [j.range.FiniteIndex] (n1 : ω ≠ 1) (n2 : ψ.comp j ≠ 1) {σ : K → U → U} {σ' : K → Y → Y} (e : ∀ k y, j (σ' k y) = σ k (j y)) {A} (sA : IsStableCocycleSubmodule (Set.range σ) ψ A)
    {a : K → End ℂ_[p] (I → U → ℂ_[p])} (ha : ∀ k z η, a k z η = z η ∘ σ k) {W} (w1 : blockCoboundaries θ ≤ W) (w2 : W ≤ blockCocycles θ) (w3 : ∀ z ∈ W, blockProjection₂ θ j ω z ∈ W) (az : ∀ k, ∀ z ∈ blockCocycles θ, a k z ∈ blockCocycles θ) (ab : ∀ k, ∀ z ∈ blockCoboundaries θ, a k z ∈ blockCoboundaries θ)
    (db : ∀ k, ∀ u ∈ A, ∀ z ∈ blockCoboundaries θ, a k (S u z) - S (u ∘ σ k) (a k z) ∈ blockCoboundaries θ)
    (hT : ∀ u, (∀ z, T u z ∈ blockCocycles θ) ∧ (∀ z ∈ blockCoboundaries θ, T u z = 0) ∧ (u ∈ TwistedCoboundaries ψ → T u = 0) ∧ (u ∈ A → ∀ k, ∀ z ∈ W, a k (S u z) - S (u ∘ σ k) (a k z) + a k (T u z) - T (u ∘ σ k) (a k z) ∈ W)) :
    HasInvariantPrimitives (Set.range σ') (ψ.comp j) ω (A.map (LinearMap.funLeft _ _ j)) (TwistedCoboundaries ω) (W.map (blockSumOnSubgroup θ j ω)) (W.map (blockSumOnSubgroup θ j (ψ.comp j * ω))) := by
  have ne : ∀ {ω : Pt p Y} {s : ℂ_[p]}, ω ≠ 1 → s • (⇑ω - 1) = 0 → s = 0 := fun n o => (smul_eq_zero.1 o).resolve_right fun o => n (DFunLike.ext' (sub_eq_zero.1 o))
  obtain ⟨l, hl⟩ := exists_leftInverse_on_submodule (LinearMap.funLeft ℂ_[p] ℂ_[p] j) (ContinuousTwistedCocycles ψ) fun v m o => by
    obtain ⟨s, rfl⟩ := mem_coboundaries_iff_exists_smul.1 (mem_coboundaries_of_comp_eq_zero_of_finiteIndex j v m o)
    rw [ne n2 o, zero_smul]
  replace hl : ∀ v ∈ A, l (v ∘ j) = v := fun v m => hl v (sA.2.1 m)
  obtain ⟨G, g1, g2⟩ := exists_generalised_inverse_into_submodule (blockSumOnSubgroup θ j ω) (blockCocycles θ)
  obtain ⟨μ, m1, m2, m3⟩ : ∃ μ : (Y → ℂ_[p]) →ₗ[ℂ_[p]] I → U → ℂ_[p], (∀ c, μ c ∈ blockCocycles θ) ∧ (∀ c, blockProjection₂ θ j ω (μ c) = μ c) ∧ ∀ z ∈ blockCocycles θ, blockSumOnSubgroup θ j ω (μ (blockSumOnSubgroup θ j ω z)) = blockSumOnSubgroup θ j ω z :=
    ⟨blockProjection₂ θ j ω ∘ₗ G, fun c => blockProjection_mem_blockCocycles (g1 c), fun c => blockProjection_idem _, fun z m => (blockSumOnSubgroup_blockProjection _).trans (g2 z m)⟩
  have rk : ∀ ω k z, blockSumOnSubgroup θ j ω (a k z) = blockSumOnSubgroup θ j ω z ∘ σ' k := fun ω k z => (congrArg _ (funext (ha k z))).trans (blockSumOnSubgroup_comp (e k) z)
  refine ⟨((S + T).compl₁₂ l μ).compr₂ (blockSumOnSubgroup θ j (ψ.comp j * ω)), ?_⟩
  rintro _ ⟨u, mu, rfl⟩ _ ⟨w, mw, rfl⟩
  have r := m3 w (w2 mw)
  have y1 := m1 (blockSumOnSubgroup θ j ω w)
  have y2 := m2 (blockSumOnSubgroup θ j ω w)
  have y3 : μ (blockSumOnSubgroup θ j ω w) ∈ W := by
    have := blockProjection_mem_blockCoboundaries i n n1 (sub_mem y1 (w2 mw)) (by rw [map_sub, r, sub_self]; exact zero_mem _)
    rw [map_sub, y2] at this
    simpa using add_mem (w1 this) (w3 w mw)
  have yb : blockSumOnSubgroup θ j ω w ∈ TwistedCoboundaries ω → μ (blockSumOnSubgroup θ j ω w) ∈ blockCoboundaries θ := fun o => y2 ▸ blockProjection_mem_blockCoboundaries i n n1 y1 (r.symm ▸ o)
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.add_apply, map_add, show LinearMap.funLeft ℂ_[p] ℂ_[p] j u = u ∘ j from rfl, hl u mu]
  refine ⟨?_, fun o _ => ?_, fun o => ?_, ?_⟩
  · have := pr_sub₂ (isCupProductPrimitive_blockSumOnSubgroup hτ hS cj (ω := ω) fun η => h0 η u (sA.2.1 mu) _ (mem_blockCocycles_iff.1 y1 η)) (pr_zero_iff_mem_cocycles.2 (neg_mem (blockSumOnSubgroup_mem_cocycles cj ((hT u).1 (μ (blockSumOnSubgroup θ j ω w))))))
    rwa [sub_zero, sub_neg_eq_add, r] at this
  · obtain rfl : u = ⇑ψ - 1 := (hl u mu).symm.trans ((congrArg l o).trans (hl _ (sA.1 (sub_one_mem_coboundaries _))))
    rw [(hT _).2.2.1 (sub_one_mem_coboundaries _), LinearMap.zero_apply, map_zero, add_zero]
    simpa only [r] using blockSumOnSubgroup_primitive_add_mem_coboundaries hτ hS h1 (ω := ω) (j := j) (μ (blockSumOnSubgroup θ j ω w))
  · obtain ⟨s, s1, s2⟩ := exists_blockSumOnSubgroup_eq_smul hτ hS h2 (ω := ω) (j := j) (yb (o ▸ sub_one_mem_coboundaries _))
    rw [(hT u).2.1 _ (yb (o ▸ sub_one_mem_coboundaries _)), map_zero, add_zero, s2, sub_eq_zero.1 (ne (s := s - 1) n1 (by rw [sub_smul, ← s1, r, o, one_smul, sub_self])), one_smul, sub_self]
    exact zero_mem _
  rintro _ ⟨k, rfl⟩
  generalize μ (blockSumOnSubgroup θ j ω w) = y at *
  have mu' := sA.2.2 _ ⟨k, rfl⟩ u mu
  have r' := m3 _ (az k y y1)
  have b := blockProjection_mem_blockCoboundaries i n n1 (sub_mem (m1 _) (az k y y1)) (by rw [map_sub, r', sub_self]; exact zero_mem _)
  rw [map_sub, m2, show blockProjection₂ θ j ω (a k y) = a k y from funext fun η => by rw [ha, ← congrFun y2 η, blockProjection_apply, blockProjection_apply, ha]; split_ifs <;> rfl] at b
  obtain ⟨s, s1, s2⟩ := exists_blockSumOnSubgroup_eq_smul hτ hS h2 (ω := ω) (j := j) b
  have t := (hT (u ∘ σ k)).2.1 _ b
  replace s2 := s2 (u ∘ σ k)
  rw [map_sub, r', sub_self] at s1
  rw [ne n1 s1.symm, zero_smul, map_sub, map_sub, sub_eq_zero] at s2
  rw [map_sub, sub_eq_zero] at t
  rw [show (u ∘ j) ∘ σ' k = (u ∘ σ k) ∘ j from funext fun x => congrArg u (e k x), hl _ mu', ← r, ← rk, s2, t, ← map_add, ← map_add, ← rk, ← map_sub, ← neg_mem_iff, ← map_neg, neg_sub, map_add, ← sub_sub, add_sub_right_comm]
  refine ⟨⟨_, (hT u).2.2.2 mu k y y3, rfl⟩, ?_⟩
  split_ifs with o
  · rw [(hT u).2.1 y (yb (r ▸ o)), (hT _).2.1 _ (ab k y (yb (r ▸ o))), map_zero, add_zero, sub_zero]
    exact blockSumOnSubgroup_mem_coboundaries (db k u mu y (yb (r ▸ o)))
  · trivial
end ProPGrothendieck.VirtuallySolubleAction
