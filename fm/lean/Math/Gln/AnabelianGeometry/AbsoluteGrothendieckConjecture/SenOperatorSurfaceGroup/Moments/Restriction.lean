import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.Restriction

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments
open AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mem_continuousHoms_of_continuous_of_map_mul {F : Type} [Group F] [TopologicalSpace F] {N : Subgroup F} (l : N → ℂ_[p])
    (hc : Continuous l) (ha : ∀ x y, l (x * y) = l x + l y) : l ∈ ContinuousPadicComplexHoms p N :=
  And.intro hc ha

theorem continuousHom_map_mul {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (lam : ContinuousPadicComplexHoms p N)
    (x y : N) : (lam : N → ℂ_[p]) (x * y) = (lam : N → ℂ_[p]) x + (lam : N → ℂ_[p]) y :=
  And.right lam.2 x y

theorem continuousHom_continuous {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (lam : ContinuousPadicComplexHoms p N) :
    Continuous (lam : N → ℂ_[p]) :=
  And.left lam.2

theorem map_one_eq_zero_of_map_mul_eq_add₄ {G : Type} [Group G] (f : G → ℂ_[p]) (hf : ∀ x y, f (x * y) = f x + f y) :
    f 1 = 0 := by
  have := hf 1 1
  rw [one_mul] at this
  simpa using this

theorem map_pow_eq_mul_of_map_mul_eq_add₂ {G : Type} [Group G] (f : G → ℂ_[p]) (hf : ∀ x y, f (x * y) = f x + f y)
    (x : G) (n : ℕ) : f (x ^ n) = n * f x := by
  induction n with
  | zero => simp [map_one_eq_zero_of_map_mul_eq_add₄ p f hf]
  | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring

theorem continuousHom_map_inv {F : Type} [Group F] [TopologicalSpace F] {N : Subgroup F} (lam : ContinuousPadicComplexHoms p N) (a : N) :
    (lam : N → ℂ_[p]) a⁻¹ = - (lam : N → ℂ_[p]) a := by
  have h1 := continuousHom_map_mul p N lam 1 1
  rw [mul_one] at h1
  have h0 : (lam : N → ℂ_[p]) 1 = 0 := by linear_combination -h1
  have h2 := continuousHom_map_mul p N lam a⁻¹ a
  rw [inv_mul_cancel, h0] at h2
  linear_combination -h2

theorem exists_continuousHom_extend_of_invariant {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (N N' : Subgroup F) (h : N' ≤ N) (hN : IsOpen (N : Set F)) (hN' : IsOpen (N' : Set F))
    (hnorm : N'.Normal) :
    (∀ lam : ContinuousPadicComplexHoms p N, (∀ x : N', (lam : N → ℂ_[p]) (Subgroup.inclusion h x) = 0) → lam = 0) ∧
    ∀ lam' : ContinuousPadicComplexHoms p N',
      (∀ n ∈ N, ∀ x y : N', (y : F) = n * x * n⁻¹ →
        (lam' : N' → ℂ_[p]) y = (lam' : N' → ℂ_[p]) x) →
      ∃ lam : ContinuousPadicComplexHoms p N, ∀ x : N', (lam : N → ℂ_[p]) (Subgroup.inclusion h x) = (lam' : N' → ℂ_[p]) x := by
  classical
  have : Finite (N ⧸ N'.subgroupOf N) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ N N' hN hN'
  have : (N'.subgroupOf N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (N'.subgroupOf N).Normal := hnorm.subgroupOf N
  have hk0 : (N'.subgroupOf N).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hk : ((N'.subgroupOf N).index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hk0
  refine ⟨fun lam hlam => ?_, fun lam' hinv => ?_⟩
  · apply Subtype.ext
    funext y
    have hy : y ^ (N'.subgroupOf N).index ∈ N'.subgroupOf N := Subgroup.pow_index_mem _ y
    have h0 : (lam : N → ℂ_[p]) (y ^ (N'.subgroupOf N).index) = 0 :=
      hlam ⟨_, Subgroup.mem_subgroupOf.1 hy⟩
    rw [map_pow_eq_mul_of_map_mul_eq_add₂ p _ (continuousHom_map_mul p N lam) y] at h0
    have : (lam : N → ℂ_[p]) y = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 hk
      · exact h1
    simpa using this
  · have memK : ∀ z : N, z ∈ N'.subgroupOf N ↔ (z : F) ∈ N' := fun z => Subgroup.mem_subgroupOf
    let ϕ : N'.subgroupOf N →* Multiplicative ℂ_[p] :=
      { toFun := fun z =>
          Multiplicative.ofAdd ((lam' : N' → ℂ_[p]) ⟨((z : N) : F), (memK _).1 z.2⟩)
        map_one' := by
          show Multiplicative.ofAdd ((lam' : N' → ℂ_[p]) 1) = 1
          rw [map_one_eq_zero_of_map_mul_eq_add₄ p _ (continuousHom_map_mul p N' lam')]
          rfl
        map_mul' := fun a b => by
          show Multiplicative.ofAdd ((lam' : N' → ℂ_[p])
            (⟨_, (memK _).1 a.2⟩ * ⟨_, (memK _).1 b.2⟩)) = _
          rw [continuousHom_map_mul]
          rfl }
    have hϕ : ∀ (g : N) (x y : N'.subgroupOf N), (y : N) = g * x * g⁻¹ → ϕ y = ϕ x := by
      intro g x y hxy
      show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
      congr 1
      apply hinv (g : F) g.2
      have := congrArg Subtype.val hxy
      simpa using this
    have hkey : ∀ z : N'.subgroupOf N,
        ϕ.transfer (z : N) = ϕ z ^ (N'.subgroupOf N).index :=
      AbsoluteGrothendieck.SecondMomentModules.T1.transfer_eq_pow_index_of_conj_invariant (N'.subgroupOf N) ϕ hϕ
    let ℓ : F → ℂ_[p] := fun z => if hz : z ∈ N' then (lam' : N' → ℂ_[p]) ⟨z, hz⟩ else 0
    have hℓ : ContinuousOn ℓ (N' : Set F) := by
      rw [continuousOn_iff_continuous_restrict]
      refine (continuousHom_continuous p N' lam').congr fun z => ?_
      simp [ℓ, z.2]
    have hτ : Continuous ϕ.transfer := by
      apply continuous_of_continuousAt_one
      have hopen : IsOpen {y : N | (y : F) ∈ N'} := hN'.preimage continuous_subtype_val
      have hev : (fun y : N => ϕ.transfer y) =ᶠ[nhds 1] fun y =>
          Multiplicative.ofAdd (((N'.subgroupOf N).index : ℂ_[p]) * ℓ (y : F)) := by
        filter_upwards [hopen.mem_nhds (show ((1 : N) : F) ∈ N' from N'.one_mem)] with y hy
        refine (hkey ⟨y, (memK y).2 hy⟩).trans ?_
        show (Multiplicative.ofAdd ((lam' : N' → ℂ_[p]) ⟨(y : F), _⟩)) ^ (N'.subgroupOf N).index = _
        rw [← ofAdd_nsmul, nsmul_eq_mul]
        simp [ℓ, hy]
      have hc : ContinuousAt (fun y : N =>
          Multiplicative.ofAdd (((N'.subgroupOf N).index : ℂ_[p]) * ℓ (y : F))) 1 := by
        have h1 : ContinuousAt ℓ ((1 : N) : F) := hℓ.continuousAt (hN'.mem_nhds N'.one_mem)
        have h2 : ContinuousAt (fun y : N => ℓ (y : F)) 1 :=
          h1.comp continuous_subtype_val.continuousAt
        exact continuous_ofAdd.continuousAt.comp (continuousAt_const.mul h2)
      exact hc.congr_of_eventuallyEq hev
    let lamFun : N → ℂ_[p] := fun y =>
      ((N'.subgroupOf N).index : ℂ_[p])⁻¹ * Multiplicative.toAdd (ϕ.transfer y)
    have hcont : Continuous lamFun := continuous_const.mul (continuous_toAdd.comp hτ)
    have hadd : ∀ x y, lamFun (x * y) = lamFun x + lamFun y := by
      intro x y
      simp only [lamFun, map_mul, toAdd_mul]
      ring
    refine ⟨⟨lamFun, mem_continuousHoms_of_continuous_of_map_mul p lamFun hcont hadd⟩, fun x => ?_⟩
    show ((N'.subgroupOf N).index : ℂ_[p])⁻¹ *
      Multiplicative.toAdd (ϕ.transfer (Subgroup.inclusion h x)) = _
    rw [show ϕ.transfer (Subgroup.inclusion h x) = _ from hkey ⟨Subgroup.inclusion h x, (memK _).2 x.2⟩]
    show ((N'.subgroupOf N).index : ℂ_[p])⁻¹ * Multiplicative.toAdd
      ((Multiplicative.ofAdd ((lam' : N' → ℂ_[p]) ⟨_, (memK _).1
        (((memK _).2 x.2 : Subgroup.inclusion h x ∈ N'.subgroupOf N))⟩)) ^
          (N'.subgroupOf N).index) = _
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    rfl

end
end AbsoluteGrothendieck.SenOperatorClosedSurface.SenOperatorMoments
