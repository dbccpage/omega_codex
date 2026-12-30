import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.FlatLineBundle
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.Evaluation
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Flat
open CategoryTheory ArtinAllFields.Tr Bary Eval TensorProduct

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] {χ : Γ →* ℂ} (hχ : ∀ γ, χ γ ^ p = 1) {Y : Type} [TopologicalSpace Y]
  [CompactSpace Y]

def charClass (ξ : PadicCompletedKTheory p (B Γ)) : CharClass p Γ where
  val c := ev (classifyingMap c) ξ
  natural f _ c h := (pull_ev ξ _ f).trans (ev_homotopic ξ (cmap_homotopic_comp_of_isPull c h)).symm

def euler : PadicCompletedKTheory p (B Γ) := ⟨fun A => 1 ⊗ₜ (flat hχ (inc A) - 1), (Eval.mem_iff _).2 fun A A' h => by
  rw [Eval.padicPullback_tmul, map_sub, map_one, pull_flat, inc_comp]⟩

theorem ev_euler (g : C(Y, SSet.toTop.obj (B Γ))) : ev g (euler hχ) = 1 ⊗ₜ (flat hχ g - 1) := by
  obtain ⟨A, u, rfl⟩ := exists_inc g
  rw [ev_eq]
  refine (Eval.padicPullback_tmul ..).trans ?_
  rw [map_sub, map_one, pull_flat]

theorem exists_root {n : ℕ} (g : Cyc p n) (h : g ^ p ^ n = 1) : ∃ a, a ^ p = g := by
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective g.toAdd
  replace h := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, ← hk, toAdd_one, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ] at h
  obtain ⟨a, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos _) h
  exact ⟨.ofAdd a, Multiplicative.toAdd.injective (by simp [← hk])⟩

theorem flat_proper [T2Space Y] {n d : ℕ} (s : Cyc p n →* Γ) (g : C(Y, SSet.toTop.obj (proper p n d).toSSet)) :
    p ^ (d + 1) • (flat hχ ((SSet.toTop.map (ClassifyingSpaceMap s)).hom.comp ((SSet.toTop.map (proper p n d).ι).hom.comp g)) - 1) = 0 := by
  refine flat_torsion hχ _ fun y => ?_
  obtain ⟨m, x, t, h⟩ := RealisationPoints.exists_pt (g y)
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← h, RealisationPoints.map_pt, RealisationPoints.map_pt]
  refine sec_ne_of_skeleton χ s (powMonoidHom (p ^ n)) (fun g hg => ?_) x.1 x.2 t
  obtain ⟨a, rfl⟩ := exists_root g hg
  rw [map_pow, map_pow, hχ]

include hχ in
theorem of_theory (h : HomologyTheory p) {Q : Type} [AddCommGroup Q] [Module ℤ_[p] Q]
    (e : ∀ Z, ((h.H 0).obj Z →ₗ[ℤ_[p]] Q) ≃ₗ[ℤ_[p]] PadicCompletedKTheory p Z)
    (he : ∀ (Z' Z : SSet.{0}) (f : Z' ⟶ Z) φ, PadicCompletedKTheory.IsPull p f (e Z' (φ ∘ₗ ((h.H 0).map f).hom)) (e Z φ))
    (Ξ : (h.H 0).obj (B Γ) ⟶ (h.H 0).obj (B Γ)) : ∃ Θ : CharClass p Γ, ∀ n (s : Cyc p n →* Γ) c, h.HasMark Ξ s c →
      ∃ d : ℕ, ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (z : Cocycle (Cyc p n) Y),
        p ^ d • (Θ.val (z.map s) - c ⊗ₜ[ℤ] (z.line (χ.comp s) - 1)) = 0 := by
  obtain ⟨φ, hφ⟩ := (e _).surjective (euler hχ)
  refine ⟨charClass (e _ (φ ∘ₗ Ξ.hom)), fun n s c ⟨d, hd⟩ => ⟨d + 1, fun Y _ _ _ z => ?_⟩⟩
  have h1 : p ^ (d + 1) • ((φ ∘ₗ ((h.H 0).map (ClassifyingSpaceMap s)).hom) ∘ₗ ((h.H 0).map (proper p n d).ι).hom) = 0 := by
    refine (e _).map_eq_zero_iff.1 (Subtype.ext (funext fun A => ?_))
    rw [← ev_inc, map_nsmul, map_nsmul, ev_isPull (he _ _ _ _), ev_isPull (he _ _ _ _), hφ, ev_euler, ← tmul_smul, flat_proper, tmul_zero]
    rfl
  have h2 : p ^ (d + 1) • ((φ ∘ₗ Ξ.hom) ∘ₗ ((h.H 0).map (ClassifyingSpaceMap s)).hom) = p ^ (d + 1) • c • (φ ∘ₗ ((h.H 0).map (ClassifyingSpaceMap s)).hom) := by
    ext x
    obtain ⟨y, hy⟩ := hd x
    simpa [hy] using LinearMap.congr_fun h1 y
  replace h2 := congrArg (ev (classifyingMap z) ∘ₗ (e _).toLinearMap) h2
  rw [map_nsmul, map_nsmul, map_smul] at h2
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2
  rw [ev_isPull (he _ _ _ _), ev_isPull (he _ _ _ φ), classifyingSpaceMap_comp_cmap, hφ, ev_euler, flat_cmap_eq_line, smul_tmul' c, smul_eq_mul, mul_one] at h2
  rw [nsmul_sub, sub_eq_zero]
  exact h2

end ArtinAllFields.ComplexKTheory.Flat
