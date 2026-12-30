import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.WeightArithmetic


namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration

theorem symbolFiltration_lemma2 (p g w n : ℕ) {F : Type} [Group F] (φ : F →* (SurfaceWordRing p g w n)ˣ)
    (hφ : ∀ f, ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w) (x : SL g → F)
    (hx : ∀ i, ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i))
    (c : SL g → ℤ) :
    ((φ ((Finset.univ.toList.map fun i => x i ^ c i).prod) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 -
      ∑ i, c i • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) ∈ J p g w n (w + w) := by
  have key : AdditiveMapModDoubleWeight p g w n φ hφ ((Finset.univ.toList.map fun i => x i ^ c i).prod) =
      Multiplicative.ofAdd (QuotientAddGroup.mk (∑ i, c i • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) :
        SurfaceWordRing p g w n ⧸ J p g w n (w + w)) := by
    rw [map_list_prod, List.map_map]
    have hf : (AdditiveMapModDoubleWeight p g w n φ hφ) ∘ (fun i => x i ^ c i) =
        Multiplicative.ofAdd ∘ (fun i => (QuotientAddGroup.mk (c i • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) :
          SurfaceWordRing p g w n ⧸ J p g w n (w + w))) := by
      funext i
      simp only [Function.comp_apply, map_zpow]
      show (Multiplicative.ofAdd (QuotientAddGroup.mk
        (((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) : SurfaceWordRing p g w n ⧸ J p g w n (w + w))) ^ c i = _
      rw [hx i, add_sub_cancel_left, ← ofAdd_zsmul, QuotientAddGroup.mk_zsmul]
    rw [hf, ← List.map_map, ← ofAdd_list_prod]
    congr 1
    rw [Finset.sum_map_toList, QuotientAddGroup.mk_sum]
  have k2 := congrArg Multiplicative.toAdd key
  simp only [AdditiveMapModDoubleWeight, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at k2
  have k3 := QuotientAddGroup.eq.mp k2
  have e : ((φ ((Finset.univ.toList.map fun i => x i ^ c i).prod) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 -
      ∑ i, c i • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) =
      -(-(((φ ((Finset.univ.toList.map fun i => x i ^ c i).prod) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) +
        ∑ i, c i • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) := by abel
  rw [e]
  exact neg_mem k3

theorem symbolFiltration_lemma3 (p : ℕ) [Fact p.Prime] {n N : ℕ} (h : n ≤ N) (z : ℤ_[p]) :
    (p : ℤ) ^ n ∣ padicIntRepresentative p N z - padicIntRepresentative p n z := by
  have e : ∀ M, n ≤ M → ((padicIntRepresentative p M z : ℤ) : ZMod (p ^ n)) = PadicInt.toZModPow n z := by
    intro M hM
    unfold padicIntRepresentative
    rw [Int.cast_natCast, ZMod.natCast_val, PadicInt.cast_toZModPow n M hM]
  have h0 : ((padicIntRepresentative p N z - padicIntRepresentative p n z : ℤ) : ZMod (p ^ n)) = 0 := by
    rw [Int.cast_sub, e N h, e n le_rfl, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mp h0
  simpa using this

theorem symbolFiltration_lemma1 (p : ℕ) [Fact p.Prime] {g w n N N' : ℕ} (h : n ≤ N) (h' : n ≤ N')
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (c : FreeAlgebra ℤ (SL g)) :
    SurfaceWordRing.mk p g w n (s3back p N g κ c) = SurfaceWordRing.mk p g w n (s3back p N' g κ c) := by
  have hh : ((SurfaceWordRing.mk p g w n).toIntAlgHom.comp (s3back p N g κ)) =
      ((SurfaceWordRing.mk p g w n).toIntAlgHom.comp (s3back p N' g κ)) := by
    apply FreeAlgebra.hom_ext
    funext a
    show SurfaceWordRing.mk p g w n (s3back p N g κ (FreeAlgebra.ι ℤ a)) =
      SurfaceWordRing.mk p g w n (s3back p N' g κ (FreeAlgebra.ι ℤ a))
    rw [s3back, s3back, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_sum, map_sum]
    simp only [map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_eq_zero, ← sub_smul]
    have hd : (p : ℤ) ^ n ∣ padicIntRepresentative p N (κ.symm (Pi.single a 1) i) - padicIntRepresentative p N' (κ.symm (Pi.single a 1) i) := by
      have h1 := symbolFiltration_lemma3 p h (κ.symm (Pi.single a 1) i)
      have h2 := symbolFiltration_lemma3 p h' (κ.symm (Pi.single a 1) i)
      have := dvd_sub h1 h2
      rwa [sub_sub_sub_cancel_right] at this
    exact eq_zero (by omega) (zsmul_mem_weightIdeal_of_pow_dvd _ hd (X_mem p g w n i))
  have := congrArg (fun φ => φ c) hh
  exact this

end MagnusRankThree
end PadicSections
