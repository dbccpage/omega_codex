import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.EigenspaceDuality.Duality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.EigenspaceDuality.CuspPermutation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.WeightOneStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Eigenforms.CuspElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupQuotient

namespace AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section

theorem character_or_inverse_in_weight_one (p : ℕ) [Fact p.Prime] : Dual_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π n x U lam w hΓ hπ hs hN hH hw
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, g1, n1, α, β, y, cb, tb, hQ, hL, hI, hM, hK, hW, -⟩ := hH
  obtain ⟨hE, hm, -, q4, -, q6, -, q8, q9, hq⟩ := hQ
  obtain ⟨⟨u0, hu0, w0⟩, wc, wa, wk, we⟩ := hw
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p q4
  have hUn := ProfiniteSurfaceGroupLocal.TowerChain.as_normal p hN
  have : Finite (π.ker ⧸ U) := U.quotient_finite_of_isOpen hN.1
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n1 = m + 1 := ⟨n1 - 1, by have := hM.1; omega⟩
  obtain ⟨κ, hκ⟩ := FieldAction₂.ac_kap p ProLQuotients.gr_up hπ hN hq
  obtain ⟨v, v1, v2, v3⟩ := ProLQuotientsDensityOne.DensityOneEigenforms.ad_lift hN.1 hq wc wa
  have hy : ∀ b, q ⟨_, cu_mem_subgroup (tb b) (x (cb b))⟩ = y b := fun b => hI b _ rfl
  have k1 : ∀ (f : π.ker) (u : U), κ (π.ker.subtype f) (q u) = q ⟨f * u * f⁻¹, hUn.conj_mem _ u.2 f⟩ := fun f u =>
    ((hκ f).2 u _ (Subtype.ext (by simp))).symm
  have k2 : ∀ (d : EU) (z : π1.ker), ((κ d z : π1.ker) : E1) = Q d * z * (Q d)⁻¹ := fun d z => by
    obtain ⟨u, rfl⟩ := hq.2.1 z
    rw [← (hκ d).2 u ⟨_, hN.2 d _ u.2⟩ rfl, ← q9 u ⟨_, (hm u).2 u.2⟩ rfl, ← map_inv, ← map_mul, ← map_mul]
    exact (q9 _ _ (by simp)).symm
  obtain ⟨z, z0, ⟨z1, z2, W, z3, z4⟩, z5⟩ := eigenspace_duality_of_cuspidal_eigenvector (r := Γ.subtype.comp π) (κ := κ) (j := π.ker.subtype) (N := U)
    (lam := lam) (w := v) hp hM (continuous_subtype_val.comp hπ)
    (fun W hW => by
      have h := ProLQuotientsDensityOne.DensityOneEigenforms.isOpen_range_proj_of_isOpen hΓ hπ hs hW
      rwa [FieldAction₂.subgroupGaloisProjection, ← MonoidHom.map_range, Subgroup.range_subtype] at h)
    (by
      choose e he he1 hx using hK
      refine ⟨e, EU, he, he1, hE, fun d hd c => ?_⟩
      obtain ⟨s, hs⟩ := hx c (Q ⟨d, hd⟩)
      rw [q8] at hs
      exact ⟨s, Subtype.ext ((k2 ⟨d, hd⟩ _).trans hs)⟩)
    (fun e => (hκ e).1) (fun f => congrArg Subtype.val (show π (f : E) = 1 from f.2))
    (fun u hu => ⟨q ⟨u, hu⟩, fun z => by
      obtain ⟨a, rfl⟩ := hq.2.1 z
      rw [k1, ← map_inv, ← map_mul, ← map_mul]; rfl⟩)
    (fun f => by
      obtain ⟨τ, hτ⟩ := exists_perm_cusps_conj hL f
      refine ⟨τ, fun c => ?_⟩
      obtain ⟨u, hu, h⟩ := hτ c
      refine ⟨q ⟨u, hu⟩, ?_⟩
      rw [← hy, ← hy, k1, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg q (Subtype.ext h))
    (fun φ hφ => by
      refine (Submodule.mem_comap (f := LinearMap.funLeft ℂ_[p] ℂ_[p] (iso0_t : π1.ker → (⊤ : Subgroup π1.ker)))
        (x := fun u : (⊤ : Subgroup π1.ker) => φ u)).1
        (Submodule.span_le.2 ?_ (hW ⊤ isOpen_univ _ (isHom_top_of_isContinuousAdditiveMap hφ)))
      rintro ψ ⟨h1, k, V, hk, hV, h2⟩
      have h3 : AdditiveMapHasWeight (Γ.subtype.comp π) κ k fun u => ψ (iso0_t u) := by
        refine ⟨(V.comap Q).map EU.subtype, hE.isOpenMap_subtype_val _ (hV.preimage q6), ?_⟩
        rintro _ ⟨d, hd, rfl⟩ a
        obtain ⟨_, h⟩ := h2 (Q d) hd (iso0_t a) (κ d a) (k2 d a)
        rw [q8] at h
        exact h
      refine Submodule.mem_comap.2 (Submodule.subset_span ⟨isContinuousAdditiveMap_of_isHom_top h1, ?_⟩)
      rcases hk with rfl | rfl
      · exact .inl h3
      · exact .inr h3)
    (fun e => w0 ((v3 ⟨u0, hu0⟩).symm.trans (congrFun e _))) ⟨v1, v2⟩
    (fun c => by
      rw [← hy, v3]
      have h := cu_mem_subgroup (U := U) (tb c) (x (cb c))
      rw [cu, conj_pow] at h
      show w (cu U _ _) = 0
      rw [cu, conj_pow]
      exact wk _ _ _ h)
    (fun f a => by
      obtain ⟨u, rfl⟩ := hq.2.1 a
      rw [k1, v3, v3]
      exact we f u u.2)
  let w' : π.ker → ℂ_[p] := fun f => if h : f ∈ U then z (q ⟨f, h⟩) else 0
  have ev : ∀ (f : π.ker) (h : f ∈ U), w' f = z (q ⟨f, h⟩) := fun f h => dif_pos h
  have hC : ∀ ν : π.ker →* (Qb p)ˣ, (∀ (f : π.ker) (a : π1.ker), z (κ (π.ker.subtype f) a) = charValuePadicComplex ν f * z a) →
      IsCuspidalEigenHom p x U ν w' := fun ν hν => by
    refine ⟨?_, ?_, fun a ha b hb => ?_, fun c f a h => ?_, fun f u hu => ?_⟩
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 z0
      obtain ⟨u, rfl⟩ := hq.2.1 a
      exact ⟨u, u.2, fun e => ha ((ev u u.2).symm.trans e)⟩
    · exact continuousOn_iff_continuous_domRestrict.2 ((z1.1.comp hq.1).congr fun u => (ev u u.2).symm)
    · rw [ev a ha, ev b hb, ev _ (U.mul_mem ha hb), ← z1.2, ← map_mul]; rfl
    · obtain ⟨b, u, k, hu, e⟩ := exists_conj_cusp_pow_eq hL c f a h
      have e1 : (⟨_, h⟩ : U) = ⟨u, hu⟩ * ⟨_, cu_mem_subgroup (tb b) (x (cb b))⟩ ^ k * ⟨u, hu⟩⁻¹ := Subtype.ext e
      rw [ev _ h, e1, map_mul, map_mul, map_inv, continuousAdditiveMap_conj z1, map_pow, hy, ProLQuotientsDensityOne.DensityOneEigenforms.ad_pow z1.2, z2, mul_zero]
    · rw [ev u hu, ev _ (hUn.conj_mem _ hu f)]
      exact (congrArg z (k1 f ⟨u, hu⟩)).symm.trans (hν f _)
  refine ⟨w', ⟨W, z3, fun e he u hu => ?_⟩, z5.imp (hC _) (hC _)⟩
  have h := z4 e he (q ⟨u, hu⟩)
  rw [zpow_one, ← (hκ e).2 ⟨u, hu⟩ ⟨_, hN.2 e _ hu⟩ rfl] at h
  rw [ev u hu, ev _ (hN.2 e _ hu)]
  exact h

end
end AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
