import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.DensityAtInfinity

open scoped Classical Topology
open NumberField IsDedekindDomain LocalCorrespondence ArtinGalois.AutZ ArtinGalois.OddCardinalityValueVanishing
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

theorem adeleSingle_eq_update (w : RamanujanSelberg.Pl K) (y : (lf w).K) : adeleSingle₂ w y = ((0 : InfiniteAdeles₂ K), AutomorphicRepresentationsGL.upd w 0 y) := by
  refine Prod.ext rfl (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  by_cases h : u = w
  · subst h
    rw [AutomorphicRepresentationsGL.ev_update_self]
    exact RestrictedProduct.single_eq_same (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) _ _
  · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero]
    exact RestrictedProduct.single_eq_of_ne (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) _ h

theorem loc_ne {Ψ : AddChar (RamanujanSelberg.Ad K) Circle} (hc : Continuous Ψ) (h1 : Ψ ≠ 1)
    (hK : ∀ x : K, Ψ (algebraMap K _ x) = 1) (w : RamanujanSelberg.Pl K) : ∃ y, Ψ (adeleSingle₂ w y) ≠ 1 := by
  by_contra H
  push Not at H
  let φ : AddChar (AutomorphicRepresentationsGL.FiniteAdeles₄ K) Circle :=
    { toFun := fun y => Ψ ((0 : InfiniteAdeles₂ K), y)
      map_zero_eq_one' := AddChar.map_zero_eq_one Ψ
      map_add_eq_mul' := fun a b => by
        refine (congrArg Ψ ?_).trans (AddChar.map_add_eq_mul Ψ _ _)
        exact Prod.ext (zero_add (0 : InfiniteAdeles₂ K)).symm rfl }
  obtain ⟨N, hN, hNy⟩ := exists_level φ (hc.comp (Continuous.prodMk continuous_const continuous_id))
  have split : ∀ (u : InfiniteAdeles₂ K) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K), Ψ ((u, y) : InfiniteAdeles₂ K × AutomorphicRepresentationsGL.FiniteAdeles₄ K) =
      Ψ ((u, 0) : InfiniteAdeles₂ K × AutomorphicRepresentationsGL.FiniteAdeles₄ K) * φ y := fun u y => by
    show _ = Ψ _ * Ψ _
    refine (congrArg Ψ ?_).trans (AddChar.map_add_eq_mul Ψ _ _)
    exact Prod.ext (add_zero u).symm (zero_add y).symm
  have key : ∀ r : K, Away w r → Ψ ((algebraMap K (InfiniteAdeles₂ K) ((N : K) * r), 0) : InfiniteAdeles₂ K × AutomorphicRepresentationsGL.FiniteAdeles₄ K) = 1 := by
    intro r hr
    have hf : φ (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) ((N : K) * r)) = 1 := by
      have ho : algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) r - AutomorphicRepresentationsGL.upd w 0 (AdelicSymplecticBasics.toV w r) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K := fun v => by
        rw [map_sub]
        by_cases hv : v = w
        · subst hv
          rw [AutomorphicRepresentationsGL.ev_update_self, show AutomorphicRepresentationsGL.ev v (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) r) = AdelicSymplecticBasics.toV v r from rfl, sub_self, norm_zero]
          exact zero_le_one
        · rw [AutomorphicRepresentationsGL.ev_update_ne hv, map_zero, sub_zero]
          exact hr v hv
      have hs : (N : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * AutomorphicRepresentationsGL.upd w 0 (AdelicSymplecticBasics.toV w r) = N • AutomorphicRepresentationsGL.upd w 0 (AdelicSymplecticBasics.toV w r) := (nsmul_eq_mul _ _).symm
      rw [map_mul, map_natCast,
        show (N : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) r =
          N • AutomorphicRepresentationsGL.upd w 0 (AdelicSymplecticBasics.toV w r) + (N : AutomorphicRepresentationsGL.FiniteAdeles₄ K) * (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) r - AutomorphicRepresentationsGL.upd w 0 (AdelicSymplecticBasics.toV w r)) by
            rw [← hs]; ring,
        AddChar.map_add_eq_mul, hNy _ ho, mul_one, AddChar.map_nsmul_eq_pow]
      have h0 : φ (AutomorphicRepresentationsGL.upd w 0 (AdelicSymplecticBasics.toV w r)) = 1 := by
        show Ψ _ = 1
        exact (congrArg Ψ (adeleSingle_eq_update w _)).symm.trans (H _)
      rw [h0, one_pow]
    have := (split (algebraMap K (InfiniteAdeles₂ K) ((N : K) * r)) (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) ((N : K) * r))).symm.trans (hK _)
    rwa [hf, mul_one] at this
  have inf1 : ∀ u : InfiniteAdeles₂ K, Ψ ((u, 0) : InfiniteAdeles₂ K × AutomorphicRepresentationsGL.FiniteAdeles₄ K) = 1 := by
    have hcl : IsClosed {x : mixedEmbedding.mixedSpace K |
        Ψ (((N : InfiniteAdeles₂ K) * GT.San.bk x, 0) : InfiniteAdeles₂ K × AutomorphicRepresentationsGL.FiniteAdeles₄ K) = 1} :=
      isClosed_eq (hc.comp (Continuous.prodMk (continuous_const.mul GT.San.continuous_toInfiniteAdele₃) continuous_const)) continuous_const
    intro u
    have hNK : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
    have h := closure_minimal (s := {z | ∃ r : K, Away w r ∧ mixedEmbedding K r = z}) ?_ hcl
      (dense_away w (InfiniteAdeleRing.ringEquiv_mixedSpace K (algebraMap K (InfiniteAdeles₂ K) (N : K)⁻¹ * u)))
    · simp only [Set.mem_setOf_eq, GT.San.bk_ringEquiv_mixedSpace] at h
      rwa [← mul_assoc, ← map_natCast (algebraMap K (InfiniteAdeles₂ K)), ← map_mul, mul_inv_cancel₀ hNK, map_one, one_mul] at h
    · rintro _ ⟨r, hr, rfl⟩
      show Ψ (((N : InfiniteAdeles₂ K) * GT.San.bk (mixedEmbedding K r), 0) : InfiniteAdeles₂ K × AutomorphicRepresentationsGL.FiniteAdeles₄ K) = 1
      rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, GT.San.bk_ringEquiv_mixedSpace,
        ← map_natCast (algebraMap K (InfiniteAdeles₂ K)), ← map_mul]
      exact key r hr
  have fin1 : ∀ y, φ y = 1 := congrFun (AutomorphicRepresentationsGL.ring_ext (hc.comp (Continuous.prodMk continuous_const continuous_id))
    continuous_const fun a => by
      have := (split (algebraMap K (InfiniteAdeles₂ K) a) (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) a)).symm.trans (hK _)
      rw [inf1, one_mul] at this
      exact this)
  refine h1 (DFunLike.ext _ _ fun z => ?_)
  exact (split z.1 z.2).trans (by rw [inf1, fin1, one_mul]; rfl)

theorem psi_ne {c : K ≃+* K} {ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle} (hp : IsPsiAnti c ψ')
    (w : RamanujanSelberg.Pl K) : ψ' w ≠ 1 := by
  obtain ⟨Ψ, hc, h1, hK, -, hψ⟩ := hp
  obtain ⟨y, hy⟩ := loc_ne hc h1 hK w
  exact fun e => hy ((hψ w y).symm.trans (DFunLike.congr_fun e y))

end ArtinGaloisProofs.SplitTateLocalConstantDuality
