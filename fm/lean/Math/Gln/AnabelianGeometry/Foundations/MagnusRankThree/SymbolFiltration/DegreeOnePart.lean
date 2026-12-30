import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.DegreeOneDualNumbers

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration MagnusFiltration.SurfaceMagnusMaps TrivSqZeroExt

theorem symbol_degree_one_congr_abelianization (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 3 ≤ g)
    (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g})
    (ab : F → (SL g → ℤ_[p])) (hc : Continuous ab) (hadd : ∀ a b, ab (a * b) = ab a + ab b)
    (hx : ∀ i, ab (x i) = Pi.single i 1)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (w r : ℕ) (hwr : r + 1 ≤ w) (sg : ℕ → F → IntWordComb (SL g))
    (hsg : ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f)) :
    ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ a, ∃ z : ℤ_[p],
      ((sg m f [a] : ℤ) : ℤ_[p]) - κ (ab f) a = (p : ℤ_[p]) ^ (m - w + r) * z := by
  intro m hm f hf a
  have hw : 1 ≤ w := by omega
  have := hF.prop.grp
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF (m + r)
  have hK : (m - w + r) + w ≤ m + r := by omega
  have heq := ExistUniq.eq x hF.dense
    ((Units.map (ToDualNumbersModPow p g w (m + r) (m - w + r) hK hw
      (fun j => PadicInt.toZModPow (m - w + r) (κ (Pi.single j 1) a))).toMonoidHom).comp φ)
    (CharacterToDualNumbers (p ^ (m - w + r)) (AbelianizationLinearForm p ab hadd (m - w + r)
      (fun j => PadicInt.toZModPow (m - w + r) (κ (Pi.single j 1) a)))).toHomUnits
    (Subgroup.isOpen_mono (fun k hk => by
      rw [MonoidHom.mem_ker] at hk ⊢
      rw [MonoidHom.comp_apply, hk, map_one]) hφ.1)
    (Subgroup.isOpen_mono (fun k hk => by
      rw [MonoidHom.mem_ker] at hk ⊢
      apply Units.ext
      simp [CharacterToDualNumbers, hk]) (isOpen_ker_abelianizationLinearForm p ab hc hadd (m - w + r)
      (fun j => PadicInt.toZModPow (m - w + r) (κ (Pi.single j 1) a))))
    (fun i => by
      apply Units.ext
      rw [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_toHomUnits]
      simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [hφ.2 i, map_add, map_one, toDualNumbersModPow_mk, FreeAlgebra.lift_ι_apply]
      simp only [CharacterToDualNumbers, MonoidHom.coe_mk, OneHom.coe_mk, AbelianizationLinearForm, toAdd_ofAdd, hx]
      congr 2
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, mul_zero])
        (by simp), Pi.single_eq_same, map_one, mul_one])
  have e3 := (hsg m hm f hf).2.2 φ hφ.1 hφ.2
  have hv := congrArg (fun u : (TrivSqZeroExt (ZMod (p ^ (m - w + r))) (ZMod (p ^ (m - w + r))))ˣ =>
    (u : TrivSqZeroExt (ZMod (p ^ (m - w + r))) (ZMod (p ^ (m - w + r))))) (DFunLike.congr_fun heq f)
  simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_toHomUnits,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at hv
  rw [e3, map_add, map_one, toDualNumbersModPow_mk] at hv
  have hs := congrArg TrivSqZeroExt.snd hv
  simp only [snd_add, snd_one, zero_add, CharacterToDualNumbers, MonoidHom.coe_mk, OneHom.coe_mk, snd_inr,
    AbelianizationLinearForm, toAdd_ofAdd] at hs
  rw [snd_lift_inr_fromAdaptedLetters_wordComb p (by omega : m - w + r ≤ m + r) κ a] at hs
  have hfin : ((sg m f [a] : ℤ) : ZMod (p ^ (m - w + r))) =
      PadicInt.toZModPow (m - w + r) (κ (ab f) a) := by
    rw [hs, linearEquiv_apply_eq_sum_single p κ (ab f) a, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_comm]
  have hz : ((sg m f [a] : ℤ) : ℤ_[p]) - κ (ab f) a ∈
      RingHom.ker (PadicInt.toZModPow (m - w + r) : ℤ_[p] →+* ZMod (p ^ (m - w + r))) := by
    rw [RingHom.mem_ker, map_sub, map_intCast, hfin, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hz
  obtain ⟨z, hz⟩ := hz
  exact ⟨z, by rw [← hz, mul_comm]⟩

end MagnusRankThree
end PadicSections
