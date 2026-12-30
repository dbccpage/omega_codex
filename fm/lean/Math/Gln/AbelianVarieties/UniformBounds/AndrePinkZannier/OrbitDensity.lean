import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem OrbitDensityInFibres.cm {g : ℕ} (Y : Mat g ℝ) (t : Mat g ℚ) : (∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l * t = t * Y.map l) ↔ Y * toR t = toR t * Y := by
  have a : ∀ (l : ℝ →ₗ[ℚ] ℚ) (q : ℚ) (x : ℝ), l (q * x) = q * l x := fun l q x => (congrArg l (Rat.smul_def q x).symm).trans (l.map_smul q x)
  have b : ∀ (l : ℝ →ₗ[ℚ] ℚ) i j, l ((toR t * Y) i j) = (t * Y.map l) i j := fun l i j => by
    rw [mul_apply, mul_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => a l (t i k) (Y k j)
  have c : ∀ (l : ℝ →ₗ[ℚ] ℚ) i j, l ((Y * toR t) i j) = (Y.map l * t) i j := fun l i j => by
    rw [mul_apply, mul_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => (congrArg l (mul_comm _ _)).trans ((a l (t k j) (Y i k)).trans (mul_comm _ _))
  exact ⟨fun h => Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, b, c, h, sub_self]),
    fun h l => Matrix.ext fun i j => by rw [← b, ← c, h]⟩

theorem clo (rs : AndrePinkZannierTheory.RealSpanCharacterisation) (fib : AndrePinkZannierTheory.FibreLieAlgebra) (den : AndrePinkZannierTheory.WeaklySpecialDensity) (l2 : SiegelZilberPink.L2) : AndrePinkZannierTheory.FibreOrbitDensity := by
  refine fun g => ⟨fun h 𝔥 s li τ m => ?_, ?_⟩
  · obtain ⟨𝔩, -, f⟩ := fib g h 𝔥 li
    obtain ⟨n, e⟩ := f s τ m
    refine closure_mono ?_ (den g 𝔩 τ n)
    rintro τ₁ ⟨w, t, -, u⟩
    rw [← e] at w u
    obtain ⟨𝔨, k⟩ : ∃ 𝔨 : Pair g h, ∀ A, A ∈ 𝔨 ↔ A ∈ 𝔥 ∧ Commute A.1 t :=
      ⟨𝔥 ⊓ LinearMap.eqLocus (LinearMap.mulRight ℚ t ∘ₗ LinearMap.fst ℚ _ _) (LinearMap.mulLeft ℚ t ∘ₗ LinearMap.fst ℚ _ _), fun _ => Iff.rfl⟩
    have r : ∀ x : Pt g, (cx x, cx s) ∈ rspan 𝔨 ↔ (cx x, cx s) ∈ rspan 𝔥 ∧ cx x * toR t = toR t * cx x := fun x => by
      rw [(rs g h).2.2, (rs g h).2.2, ← OrbitDensityInFibres.cm, ← forall_and]
      exact forall_congr' fun l => k _
    refine ⟨w, 𝔨, fun A a B b => (k _).2 ⟨li A ((k A).1 a).1 B ((k B).1 b).1,
      (((k A).1 a).2.mul_left ((k B).1 b).2).sub_left (((k B).1 b).2.mul_left ((k A).1 a).2)⟩, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨w.1, (r _).2 ⟨w.2, (u _ w).2 rfl⟩⟩, fun x y => (u x ⟨y.1, ((r x).1 y.2).1⟩).1 ((r x).1 y.2).2⟩⟩
  rintro Γ _ ⟨T, hT, rfl⟩
  refine ⟨?_, fun τ ⟨a, b⟩ => ⟨a, fun f m => ?_⟩⟩
  · rintro _ ⟨γ, m, τ, ⟨a, b⟩, rfl⟩
    refine ⟨?_, fun f u => (hT u).elim fun k v => by rw [v.inv γ m τ a, b f u, mul_zero]⟩
    rw [(l2 g).1]
    exact (((l2 g).2.2.2 _ ((l2 g).2.1 γ).1).2 τ a).1
  · obtain ⟨k, v⟩ := hT m
    have c : ContinuousOn f (siegel g) := v.holo.continuousOn
    have := ((c τ a).mono fun _ x => x.1).mem_closure (t := {0}) b fun x y => y.2 f m
    rwa [closure_singleton] at this
end AndrePinkZannierTheory.P
