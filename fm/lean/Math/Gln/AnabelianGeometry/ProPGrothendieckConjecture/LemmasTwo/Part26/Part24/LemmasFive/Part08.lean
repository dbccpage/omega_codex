import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped Classical
open Multiplicative
section
variable {R M G : Type} [CommRing R] [AddCommGroup M] [Module R M] [Group G] [Fintype G] {ρ : G →* Module.End R M} {u : Subgroup G → R} {B C : Subgroup G}
theorem subgroupAverage_selfAdjoint (ω : LinearMap.BilinForm R M) (h : ∀ g ∈ B, ∀ x y, ω (ρ g x) (ρ g y) = ω x y) (x y : M) : ω (subgroupAverage₂ ρ u B x) y = ω x (subgroupAverage₂ ρ u B y) := by
  unfold subgroupAverage₂
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv B) _ _ fun b => ?_
  rw [← h (b : G)⁻¹ (B.inv_mem b.2) (ρ b x) y, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rfl
theorem relativeAverageProjection_selfAdjoint_of_subgroup (ω : LinearMap.BilinForm R M) (hB : B ≤ C) (h : ∀ g ∈ C, ∀ x y, ω (ρ g x) (ρ g y) = ω x y) (x y : M) : ω (relativeAverageProjection ρ u B C x) y = ω x (relativeAverageProjection ρ u B C y) := by
  unfold relativeAverageProjection
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, map_sub, LinearMap.sub_apply, subgroupAverage_selfAdjoint ω fun g hg => h g (hB hg), subgroupAverage_selfAdjoint ω h]
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {U V : Subgroup X.P} {l : ℕ} [nV : V.Normal] [Fintype (X.P ⧸ V)] {u : Subgroup (X.P ⧸ V) → ℤ_[p]} (hy : ElementaryAbelianQuotient X U V l u)
  (s : Finset (Subgroup X.P)) (hs : ∀ H ∈ s, IsLineSubgroup X U V l H)
  (om : ∀ g (a b : Fin g → V), IsProPSurfaceGroup p a b → (∀ α β, ∃! E, E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β) ∧ ∀ E ∈ HomClassModule p, ∀ E' ∈ HomClassModule p, CupProductVanishes E E' ↔ ∑ i, (E (a i) * E' (b i) - E (b i) * E' (a i)) = 0)
  (sf : ∃ g, ∃ a b : Fin g → V, IsProPSurfaceGroup p a b) {x₀ y₀ : HomClassModule p (P := V)} (f1 : ∀ g ∈ U, conjugationOnClasses V g x₀ = x₀) (f2 : ∀ g ∈ U, conjugationOnClasses V g y₀ = y₀) (n : ¬ CupProductVanishes x₀.1 y₀.1)
include hy hs om sf f1 f2 n
theorem v1_up : Up X U V (ClassSubmoduleOfSubgroups X U V l (s : Set (Subgroup X.P))) := by
  obtain ⟨e, he⟩ : ∃ e, e = ∑ K ∈ s, lineIdempotent X U V u K := ⟨_, rfl⟩
  have mt : ∀ {E : V → ℤ_[p]}, E ∈ ClassSubmoduleOfSubgroups X U V l (s : Set (Subgroup X.P)) ↔ ∃ h : E ∈ HomClassModule p, e ⟨E, h⟩ = ⟨E, h⟩ := he ▸ v1_to hy s hs
  have p0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have adj : ∀ g (a b : Fin g → V), IsProPSurfaceGroup p a b → ∀ x y, markingBilinForm a b (e x) y = markingBilinForm a b x (e y) := fun g a b sf x y => by
    rw [he, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun H hH => relativeAverageProjection_selfAdjoint_of_subgroup _ (Subgroup.map_mono (hs H hH).2.1) ?_ x y
    rintro _ ⟨z, hz, rfl⟩ E E'
    exact v1_inv (om g a b sf).2 z (f1 z hz) (f2 z hz) n E E'
  have idem : ∀ y, e (e y) = e y := fun y => by
    rw [he]
    have h1 : (∑ K ∈ s, lineIdempotent X U V u K) ((∑ K ∈ s, lineIdempotent X U V u K) y) = ∑ H ∈ s, lineIdempotent X U V u H ((∑ K ∈ s, lineIdempotent X U V u K) y) := LinearMap.sum_apply _ _ _
    rw [h1, Finset.sum_congr rfl fun H hH => v1_es2 hy s hs hH y, ← LinearMap.sum_apply]
  refine ⟨fun E hE => (mt.1 hE).1, fun E => ⟨fun h => ?_, fun hE => ?_⟩⟩
  · obtain ⟨h1, e1⟩ := mt.1 h
    have hE := v1_sat h1
    refine mt.2 ⟨hE, ?_⟩
    rw [show (⟨(p : ℤ_[p]) • E, h1⟩ : HomClassModule p (P := V)) = (p : ℤ_[p]) • ⟨E, hE⟩ from rfl, map_smul] at e1
    exact smul_right_injective _ p0 e1
  obtain ⟨h1, e1⟩ := mt.1 hE
  refine ⟨fun E' hE' inv => ?_, fun hd d => ?_, fun g a b sf hd => ?_⟩
  · obtain ⟨g, a, b, sf⟩ := sf
    refine ((om g a b sf).2 E h1 E' hE').2 ?_
    show markingBilinForm a b ⟨E, h1⟩ ⟨E', hE'⟩ = 0
    have z : e ⟨E', hE'⟩ = 0 := by
      rw [he, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun H hH => v1_e0 hy.hu (Subgroup.map_mono (hs H hH).2.1) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact Subtype.ext (funext fun d => (inv z⁻¹ (U.inv_mem hz) d (v1c V z d) (by simp [v1c])).symm)
    rw [← e1, adj g a b sf, z, map_zero]
  · let D : Submodule ℤ_[p] (HomClassModule p (P := V)) :=
      { carrier := {x | ∀ d, (p : ℤ_[p]) ∣ x.1 d}
        add_mem' := fun a b d => dvd_add (a d) (b d)
        zero_mem' := fun d => dvd_zero _
        smul_mem' := fun t x a d => Dvd.dvd.mul_left (a d) t }
    have : e ⟨E, h1⟩ ∈ D := by
      rw [he, LinearMap.sum_apply]
      refine D.sum_mem fun H hH => relativeAverageProjection_mem_of_sub_mem hy.hu (Subgroup.map_mono (hs H hH).2.1) ?_
      rintro _ ⟨z, hz, rfl⟩ d
      exact hd z⁻¹ (U.inv_mem hz) d (v1c V z d) (by simp [v1c])
    rw [e1] at this
    exact this d
  · have k : ∀ y : HomClassModule p (P := V), (p : ℤ_[p]) ∣ markingBilinForm a b ⟨E, h1⟩ y := fun y => by
      have : markingBilinForm a b ⟨E, h1⟩ y = markingBilinForm a b ⟨E, h1⟩ (e y) := by
        conv_lhs => rw [← e1]
        exact adj g a b sf _ _
      rw [this]
      exact hd (e y).1 (mt.2 ⟨(e y).2, idem y⟩)
    have ka : ∀ i, (p : ℤ_[p]) ∣ E (a i) := fun i => by
      obtain ⟨y, ⟨hy1, ya, yb⟩, -⟩ := (om g a b sf).1 0 (Pi.single i 1)
      have := k ⟨y, hy1⟩
      rw [homClassModule_generators_pair_lemma] at this
      simpa [show ∀ j, y (a j) = 0 from fun j => congrFun ya j, show ∀ j, y (b j) = Pi.single (M := fun _ => ℤ_[p]) i 1 j from fun j => congrFun yb j, Pi.single_apply] using this
    have kb : ∀ i, (p : ℤ_[p]) ∣ E (b i) := fun i => by
      obtain ⟨y, ⟨hy1, ya, yb⟩, -⟩ := (om g a b sf).1 (Pi.single i 1) 0
      have := k ⟨y, hy1⟩
      rw [homClassModule_generators_pair_lemma] at this
      simpa [show ∀ j, y (b j) = 0 from fun j => congrFun yb j, show ∀ j, y (a j) = Pi.single (M := fun _ => ℤ_[p]) i 1 j from fun j => congrFun ya j, Pi.single_apply] using this
    choose α hα using ka
    choose β hβ using kb
    obtain ⟨E₂, ⟨h2, ea, eb⟩, -⟩ := (om g a b sf).1 α β
    have := ((om g a b sf).1 (E ∘ a) (E ∘ b)).unique ⟨h1, rfl, rfl⟩ ⟨(HomClassModule p).smul_mem (p : ℤ_[p]) h2, funext fun i => by simp [hα i, ← ea], funext fun i => by simp [hβ i, ← eb]⟩
    intro d
    rw [this]
    exact Dvd.intro _ rfl
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
