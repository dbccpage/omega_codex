import Gln.AnabelianGeometry.Foundations.MagnusExpansion.LinearCharacter

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps LinearLetterCharacter

namespace GeneratingFamilyLinearPart

theorem hN1 (p g w : ℕ) [Fact p.Prime] (i : SL g) :
    (p : ℤ) • SurfaceWordRing.mk p g w (w + 1) (FreeAlgebra.ι ℤ i) = 0 := by
  have h := mono_mem p w (w + 1) 1 [i]
  have e : SurfaceWordRing.mk p g w (w + 1) ((p : FreeAlgebra ℤ (SL g)) ^ 1 * freeAlgebraWord [i]) =
      (p : ℤ) • SurfaceWordRing.mk p g w (w + 1) (FreeAlgebra.ι ℤ i) := by
    rw [zsmul_eq_mul, map_mul, map_pow, map_natCast]; simp [freeAlgebraWord]
  rw [← e]
  exact eq_zero (by simp only [List.length_singleton, mul_one]; omega) h

theorem hρ1 (p : ℕ) [Fact p.Prime] (z : ℤ_[p])
    (hz : z ∈ (Ideal.span {(p : ℤ_[p]) ^ 1} : Ideal ℤ_[p])) : PadicInt.toZMod z = 0 :=
  RingHom.mem_ker.mp (by rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]; simpa using hz)

noncomputable def linearCharacterAddHom {p g w n : ℕ} [Fact p.Prime] (N : ℕ)
    (hN : ∀ i : SL g, (N : ℤ) • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) = 0)
    (ρ : ℤ_[p] →+* ZMod N) : (SL g → ℤ_[p]) →+ SurfaceWordRing p g w n :=
  AddMonoidHom.mk' (ee N hN ρ) (residueCombination_add N hN ρ)

theorem zmod_sum (p : ℕ) [Fact p.Prime] {Y : Type} [Fintype Y] (c : Y → ZMod p) (a : Y → ℤ_[p]) :
    PadicInt.toZMod (∑ b, ((c b).val : ℤ) • a b) = ∑ b, c b * PadicInt.toZMod (a b) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem lin {p g w : ℕ} [Fact p.Prime] (hw : 1 ≤ w) {F : Type} [Group F] [TopologicalSpace F]
    (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (ab : F → (SL g → ℤ_[p])) (hc : Continuous ab) (hab : ∀ a b, ab (a * b) = ab a + ab b)
    (hx : ∀ i, ab (x i) = Pi.single i 1) {Y : Type} [Fintype Y] (y : Y → F)
    (hspan : Submodule.span (ZMod p) (Set.range fun b i => PadicInt.toZMod (ab (y b) i)) = ⊤)
    {n : ℕ} (hn : w + 1 ≤ n) (Φ : F →* (SurfaceWordRing p g w n)ˣ) (hΦ : Good p g w x n Φ) (i : SL g) :
    ∃ M : Y → ℤ, SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) -
      ∑ b, M b • (((Φ (y b) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) ∈ J p g w n (w + 1) := by
  have := hF.prop.grp
  have hmem : (Pi.single i 1 : SL g → ZMod p) ∈
      Submodule.span (ZMod p) (Set.range fun b i => PadicInt.toZMod (ab (y b) i)) := by
    rw [hspan]; trivial
  obtain ⟨c, hcs⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hmem
  refine ⟨fun b => ((c b).val : ℤ), ?_⟩
  have hv := val_eq p (hN1 p g w) PadicInt.toZMod ab hab (by omega) x hF hc hx 1 (hρ1 p) _
    (down_good p hw hn x Φ hΦ)
  let u : SL g → ℤ_[p] := ∑ b, ((c b).val : ℤ) • ab (y b)
  have hu : ∀ j, PadicInt.toZMod (u j - (Pi.single i 1 : SL g → ℤ_[p]) j) = 0 := fun j => by
    have h1 := congrFun hcs j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have e0 : u j = ∑ b, ((c b).val : ℤ) • ab (y b) j := by
      simp only [u, Finset.sum_apply, Pi.smul_apply]
    have e2 : PadicInt.toZMod ((Pi.single i 1 : SL g → ℤ_[p]) j) = (Pi.single i 1 : SL g → ZMod p) j := by
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    refine (RingHom.map_sub (PadicInt.toZMod (p := p)) _ _).trans ?_
    rw [e0, zmod_sum p c (fun b => ab (y b) j), e2, h1, sub_self]
  have hsum : ∑ b, ((c b).val : ℤ) • ee p (hN1 p g w) PadicInt.toZMod (ab (y b)) =
      ee p (hN1 p g w) PadicInt.toZMod u := by
    change ∑ b, ((c b).val : ℤ) • linearCharacterAddHom p (hN1 p g w) PadicInt.toZMod (ab (y b)) =
      linearCharacterAddHom p (hN1 p g w) PadicInt.toZMod u
    simp only [u, map_sum, map_zsmul]
  have h0 := linearCharacter_eq_zero_of_residue p (hN1 p g w) PadicInt.toZMod (u - (Pi.single i 1 : SL g → ℤ_[p]))
    (fun j => by rw [Pi.sub_apply]; exact hu j)
  have hs : ee p (hN1 p g w) PadicInt.toZMod (u - (Pi.single i 1 : SL g → ℤ_[p])) =
      ee p (hN1 p g w) PadicInt.toZMod u - ee p (hN1 p g w) PadicInt.toZMod (Pi.single i 1) :=
    eq_sub_of_add_eq (by rw [← residueCombination_add, sub_add_cancel])
  have hk := proj_ker p g hw hn (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) -
      ∑ b, ((c b).val : ℤ) • (((Φ (y b) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1)) 0 (by
    rw [map_zero, map_sub, map_sum, proj_mk]
    simp only [map_zsmul, map_sub, map_one, ← down_val, hv, add_sub_cancel_left]
    rw [hsum, ← linearCharacter_single p (hN1 p g w) PadicInt.toZMod i, ← neg_sub, ← hs, h0, neg_zero])
  rwa [sub_zero] at hk

end GeneratingFamilyLinearPart

end MagnusFiltration
end PadicSections
