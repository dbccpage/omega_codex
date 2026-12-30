import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Approximation
import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Obstruction
import Gln.AnabelianGeometry.CoveringTowers.Surface.Covers

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Example

open scoped commutatorElement
open Subgroup Tower.Profinite

variable {H : Type*} [Group H]

open scoped IsMulCommutative in
theorem exists_corestriction (A : Subgroup H) [A.Normal] [IsMulCommutative A] [A.FiniteIndex] :
    ∃ d : H → A, (∀ x y, d (x * y) = d x * MulAut.conjNormal x (d y)) ∧ ∀ x : A, d x = x ^ A.index := by
  let _ := A.fintypeQuotientOfFiniteIndex
  let c (x : H) (δ : H ⧸ A) : A :=
    ⟨x * δ.out * ((x : H ⧸ A) * δ).out⁻¹, (QuotientGroup.eq_one_iff _).1 (by simp [mul_assoc])⟩
  refine ⟨fun x => ∏ δ, c x δ, fun x y => ?_, fun x => ?_⟩
  · dsimp only
    rw [← Equiv.prod_comp (.mulLeft (y : H ⧸ A)) (c x), map_prod, mul_comm (G := A),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun δ _ => Subtype.ext (by simp [c, mul_assoc])
  · simp [c, (QuotientGroup.eq_one_iff _).2 x.2, index]

open scoped IsMulCommutative in
theorem exists_powerMaps [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] {N : Subgroup H}
    [N.Normal] (hN : IsOpen (N : Set H)) : ∃ d : H → H, (∀ x, d x ∈ N) ∧ ∀ k : ℕ,
      ∃ ψ : H →ₜ* H ⧸ derived N 1, (∀ x, ψ x = (d x ^ k * x : H)) ∧
        ∀ x ∈ N, ψ x = (x ^ (N.index * k + 1) : H) := by
  let A := N.map (QuotientGroup.mk' (derived N 1))
  have := finiteIndex_of_isOpen hN
  have hi : A.index = N.index := N.index_map_eq (QuotientGroup.mk'_surjective _)
    ((QuotientGroup.ker_mk' _).trans_le (derived_le (N.isClosed_of_isOpen hN) 1))
  have : A.FiniteIndex := ⟨hi.trans_ne FiniteIndex.index_ne_zero⟩
  have : IsMulCommutative A := ⟨⟨by
    rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.1
      ((QuotientGroup.eq_one_iff _).2 (commutator_mem_derived hx hy)))⟩⟩
  obtain ⟨c, hc, hA⟩ := exists_corestriction A
  choose d hd hdc using fun x : H => (c x).2
  refine ⟨d, hd, fun k => ?_⟩
  let ψ : H →* H ⧸ derived N 1 := .mk' (fun x => (c x ^ k : A) * x) fun x y => by
    rw [QuotientGroup.mk_mul, hc, mul_pow, ← map_pow, coe_mul, MulAut.conjNormal_apply]
    simp [mul_assoc]
  have hψ (x) (hx : x ∈ N) : ψ x = (x ^ (N.index * k + 1) : H) := by
    simp [ψ, hA ⟨x, x, hx, rfl⟩, hi, pow_succ, pow_mul]
  refine ⟨⟨ψ, continuous_of_continuousAt_one ψ ?_⟩, fun x => congr($((hdc x).symm) ^ k * x), hψ⟩
  exact (QuotientGroup.continuous_mk.comp (continuous_pow _)).continuousAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hN.mem_nhds N.one_mem) hψ)

variable {p g : ℕ} [Fact p.Prime] {N : Subgroup (SurfaceGroup p g)} (hg : 1 ≤ g)
  (hN : IsOpen (N : Set (SurfaceGroup p g)))
include hg hN

theorem exists_lift_pow {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [TotallyDisconnectedSpace E] [IsProP p E] [TopologicalSpace H] [T2Space H] (f : SurfaceGroup p g →* E)
    (hf : ⁅N.map f, N.map f⁆ ≤ center E) (q : E →ₜ* H) (ψ : SurfaceGroup p g →ₜ* H) {c : ℕ}
    (hψ : ∀ x ∈ N, ψ x = q (f x) ^ c) : ∃ l : N →* E, ∀ x : N, q (l x) = ψ x := by
  obtain ⟨g', θ, hθ, rfl⟩ : ∃ (g' : ℕ) (θ : SurfaceGroup p g' →ₜ* SurfaceGroup p g),
    Function.Injective θ ∧ θ.toMonoidHom.range = N := ⟨_, SurfaceGroup.exists_embedding hg hN⟩
  let l := SurfaceGroup.lift p (fun i => f (θ (SurfaceGroup.gen p g' i)) ^ c) <| by
    rw [surfaceRelator_pow (x := fun i => f (θ (SurfaceGroup.gen p g' i))) fun i j =>
      hf (commutator_mem_commutator ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, rfl⟩)]
    simp [← map_surfaceRelator]
  have hl : q.comp l = ψ.comp θ := SurfaceGroup.hom_ext fun i => by
    simpa [l] using (hψ (θ (SurfaceGroup.gen p g' i)) ⟨_, rfl⟩).symm
  exact ⟨l.toMonoidHom.comp (MonoidHom.ofInjective (f := θ.toMonoidHom) hθ).symm, fun x =>
    (DFunLike.congr_fun hl _).trans (congrArg ψ (MonoidHom.apply_ofInjective_symm (f := θ.toMonoidHom) hθ x))⟩

variable [N.Normal]

theorem exists_unobstructed : ∃ (c : ℕ) (ψ : SurfaceGroup p g →ₜ* SurfaceGroup p g ⧸ derived N 1)
    (u : Fin g ⊕ Fin g → SurfaceGroup p g), 1 < c ∧ (∀ x ∈ N, ψ x = (x ^ c : SurfaceGroup p g)) ∧
      (∀ i, ψ (SurfaceGroup.gen p g i) = (u i ^ p * SurfaceGroup.gen p g i : SurfaceGroup p g)) ∧
      (surfaceRelator fun i => u i ^ p * SurfaceGroup.gen p g i) ∈ topologicalClosure ⁅derived N 1, ⊤⁆ := by
  obtain ⟨d, hd, h⟩ := exists_powerMaps hN
  choose ψ hψ hpow using h
  let Z : Subgroup (SurfaceGroup p g) := topologicalClosure ⁅derived N 1, ⊤⁆
  have : Z.Normal := is_normal_topologicalClosure _
  have hK := isClosed_derived_succ N 0
  have := totallyDisconnectedSpace_quotient Z (isClosed_topologicalClosure _)
  have := finiteIndex_of_isOpen hN
  let f := QuotientGroup.mk' Z
  let q := quotientLift Z (quotientMap (derived N 1)) <|
    (topologicalClosure_minimal _ (commutator_le_left _ _) hK).trans (ker_quotientMap _).ge
  have hc (x) (hx : x ∈ derived N 1) : f x ∈ center _ :=
    mem_center_iff.2 <| QuotientGroup.forall_mk.2 fun y => .symm <| commutatorElement_eq_one_iff_mul_comm.1 <|
      (QuotientGroup.eq_one_iff ⁅x, y⁆).2 (le_topologicalClosure _ (commutator_mem_commutator hx trivial))
  have hf : ⁅N.map f, N.map f⁆ ≤ center _ := by
    rw [← map_commutator, map_le_iff_le_comap]
    exact fun x hx => hc x (le_topologicalClosure _ hx)
  have key := surfaceRelator_pow_mul_eq_one hf (d := fun i => f (d (SurfaceGroup.gen p g i)))
    (x := fun i => f (SurfaceGroup.gen p g i)) (fun i => ⟨_, hd _, rfl⟩) (by simp [← map_surfaceRelator])
    (n := N.index) (m := p) fun k => by
      obtain ⟨l, hl⟩ := exists_lift_pow hg hN f hf q (ψ k) (c := N.index * k + 1) (hpow k)
      exact surfaceRelator_pow_index q.toMonoidHom (QuotientGroup.forall_mk.2 fun x => ⟨f x, rfl⟩)
        (QuotientGroup.forall_mk.2 fun x hx => hc x ((QuotientGroup.eq_one_iff x).1 hx))
        (ψ k).toMonoidHom l hl (SurfaceGroup.surfaceRelator_gen p g) fun i => (hψ k _).symm
  refine ⟨_, ψ (2 * N.index * p), fun i => d (SurfaceGroup.gen p g i) ^ (2 * N.index), ?_, hpow _,
    fun i => by rw [hψ, pow_mul], (QuotientGroup.eq_one_iff (N := Z) _).1 <|
      (map_surfaceRelator f _).trans (by simpa [pow_mul] using key)⟩
  simp [Nat.pos_iff_ne_zero, FiniteIndex.index_ne_zero, (Fact.out : p.Prime).ne_zero]

theorem exists_homothety : ∃ (c : ℕ) (α : SurfaceGroup p g ≃ₜ* SurfaceGroup p g), 1 < c ∧
    ∀ x ∈ N, (x ^ c)⁻¹ * α x ∈ derived N 1 := by
  obtain ⟨c, ψ, u, hc, hpow, hψ, hu⟩ := exists_unobstructed hg hN
  have hK : derived N 1 ≤ derived ⊤ 1 := derived_mono le_top 1
  have hgen (t : Fin g ⊕ Fin g → SurfaceGroup p g) (ht : ∀ i, t i ∈ derived N 1) :
      TopologicallyGenerates (Set.range fun i => u i ^ p * SurfaceGroup.gen p g i * t i) := by
    have := isClosed_proPFrattini (p := p) (⊤ : Subgroup (SurfaceGroup p g))
    refine IsProP.topologicallyGenerates_of_image p (quotientMap (proPFrattini p ⊤)) (ker_quotientMap _).le <|
      ((SurfaceGroup.topologicallyGenerates p g).range_comp _ (quotientMap_surjective _)).mono <|
        Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, ?_⟩
    simp only [quotientMap_apply]
    rw [QuotientGroup.mk_mul_of_mem _ (derived_one_le_proPFrattini _ (hK (ht i))), QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).2 (pow_mem_proPFrattini (mem_top _)), one_mul]
  have hclosed := isClosed_derived_succ N 0
  obtain ⟨t, ht, h⟩ := exists_surfaceRelator_mul_eq_one p (by simpa using hgen 1 fun _ => one_mem _) hclosed hK hu
  have hs := SurfaceGroup.lift_surjective p h (hgen t ht)
  have hα : ψ = (quotientMap _).comp (SurfaceGroup.lift p _ h) :=
    SurfaceGroup.hom_ext fun i => by simp [hψ, ht i]
  exact ⟨c, equivOfBijective _ ⟨IsTopologicallyFG.injective_of_surjective _ hs, hs⟩, hc, fun x hx =>
    QuotientGroup.eq.1 ((hpow x hx).symm.trans (DFunLike.congr_fun hα x))⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Example
