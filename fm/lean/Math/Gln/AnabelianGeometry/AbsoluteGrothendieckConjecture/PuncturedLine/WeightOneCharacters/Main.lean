import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.WeightOneCharacters.CrossedHomomorphismRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.WeightOneCharacters.EigenformExponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Theorems

namespace AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.ProLQuotientsDensityOne AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section

theorem tw_out {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {pr : E →* AbsGaloisGroup₂ k} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p} {m : ℕ} {x : Fin (m + 3) → E}
    {x' : Fin (m + 3) → (prT pr p ι).ker} (hx : Same pr x p ι x') {M : ℕ+} (hUn : (Uab pr M).Normal)
    {lam : (prT pr p ι).ker →* (Qb p)ˣ} {w : (prT pr p ι).ker → ℂ_[p]}
    (h1 : Wt1 p (prT pr p ι) ((Uab pr M).comap (pr.ker.subtype.comp kt)) w)
    (h2 : IsCuspidalEigenHom p x' ((Uab pr M).comap (pr.ker.subtype.comp kt)) lam w) :
    ∃ w' : E → ℂ_[p], (∃ u ∈ Uab pr M, w' u ≠ 0) ∧
      ContinuousOn w' (Uab pr M : Set E) ∧ (∀ u ∈ Uab pr M, ∀ u' ∈ Uab pr M, w' (u * u') = w' u + w' u') ∧
      (∃ W : Subgroup (Gam pr p ι), IsOpen (W : Set (Gam pr p ι)) ∧ ∀ g ∈ W, ∀ u ∈ Uab pr M,
        w' ((g : E × padicAbsGaloisGroup p).1 * u * (g : E × padicAbsGaloisGroup p).1⁻¹) =
          chi p (g : E × padicAbsGaloisGroup p).2 * (g : E × padicAbsGaloisGroup p).2 • w' u) ∧
      (∀ (c : Fin (m + 3)), ∀ f ∈ pr.ker, w' (f * x c ^ (M : ℕ) * f⁻¹) = 0) ∧
      ∀ (f : E) (hf : f ∈ pr.ker), ∀ u ∈ Uab pr M,
        w' (f * u * f⁻¹) = algebraMap (Qb p) ℂ_[p] (lam (ks ⟨f, hf⟩) : Qb p) * w' u := by
  classical
  let w' : E → ℂ_[p] := fun e => if h : e ∈ pr.ker then w (ks ⟨e, h⟩) else 0
  have hw : ∀ (g : (prT pr p ι).ker) (e : E), ((g : Gam pr p ι) : E × padicAbsGaloisGroup p).1 = e → w' e = w g := by
    rintro g _ rfl
    exact (dif_pos (kt g).2).trans (congrArg w (ks_kt_apply g))
  obtain ⟨⟨u0, a0, a1⟩, a2, a3, a4, a5⟩ := h2
  obtain ⟨W, b1, b2⟩ := h1
  refine ⟨w', ⟨_, a0, fun e => a1 ((hw u0 _ rfl).symm.trans e)⟩, ?_, fun u hu v hv => ?_, ⟨W, b1, fun g hg u hu => ?_⟩,
    fun c f hf => ?_, fun f hf u hu => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (Uab pr M : Set E).domRestrict w' = w ∘ fun u : (Uab pr M : Set E) => ks ⟨u, u.2.1⟩ :=
      funext fun u => hw _ _ rfl
    rw [e]
    exact a2.comp_continuous (continuous_ks.comp (continuous_subtype_val.subtype_mk _)) fun u => u.2
  · rw [hw (ks ⟨u, hu.1⟩ * ks ⟨v, hv.1⟩) (u * v) rfl, hw (ks ⟨u, hu.1⟩) u rfl, hw (ks ⟨v, hv.1⟩) v rfl]
    exact a3 _ hu _ hv
  · rw [hw (MulAut.conjNormal g (ks ⟨u, hu.1⟩)) ((g : E × padicAbsGaloisGroup p).1 * u * (g : E × padicAbsGaloisGroup p).1⁻¹) rfl,
      hw (ks ⟨u, hu.1⟩) u rfl]
    exact b2 g hg _ hu
  · have e : (((ks ⟨f, hf⟩ * x' c ^ (M : ℕ) * (ks ⟨f, hf⟩)⁻¹ : (prT pr p ι).ker) : Gam pr p ι) :
        E × padicAbsGaloisGroup p).1 = f * x c ^ (M : ℕ) * f⁻¹ := by rw [← hx c]; rfl
    rw [hw _ _ e]
    refine a4 c _ _ ?_
    show (((ks ⟨f, hf⟩ * x' c ^ (M : ℕ) * (ks ⟨f, hf⟩)⁻¹ : (prT pr p ι).ker) : Gam pr p ι) :
      E × padicAbsGaloisGroup p).1 ∈ Uab pr M
    rw [e]
    exact hUn.conj_mem _ (AbelianCover.pow_mem_characterKernel (hx c ▸ (kt (x' c)).2)) _
  · rw [hw (ks ⟨f, hf⟩ * ks ⟨u, hu.1⟩ * (ks ⟨f, hf⟩)⁻¹) (f * u * f⁻¹) rfl, hw (ks ⟨u, hu.1⟩) u rfl]
    exact a5 _ _ hu

theorem tw_main (p : ℕ) [Fact p.Prime] (hAt : At_Cut p) (hC : LocalTheoremConverse p) (hD : Dual_Cut p) : LineWeightOneCharacters p := by
  intro hp k _ _ E _ _ _ _ _ _ pr ε m x _ ι x' y Ω _ _ _ _ _ ι0 φ hε hc hs hP hk hι hx hy hL M l hl
  have hM : Mark pr x := markedExtensionProperties_holds k E pr (m + 3) x (by omega) hc hs hP hk
  have : CompactSpace (Gam pr p ι) := isCompact_iff_compactSpace.1 (gm_isClosed hc).isCompact
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p (continuous_padicRestrictionProj (pr := pr) (p := p) (ι := ι))
  have hP' := MarkedRestriction.gm_pre hP hx
  have hs' := padicRestrictionProj_surjective hs hι
  let j : (prT pr p ι).ker →* E := pr.ker.subtype.comp kt
  have jk : ∀ f : (prT pr p ι).ker, j f ∈ pr.ker := fun f => (kt f).2
  have jx : ∀ c : Fin (m + 3), j (x' c) = x c := hx
  have hUn : (Uab pr M).Normal := ⟨fun u hu e => ⟨(inferInstance : pr.ker.Normal).conj_mem _ hu.1 e, fun l' hl' => by
    obtain ⟨a, ha⟩ := MarkedExtensions.gr_chi (pr e) M
    rw [MarkedExtensions.gr_conj hM hl' ha hu.1, hu.2 l' hl', mul_zero]⟩⟩
  have hN : ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p (prT pr p ι) ((Uab pr M).comap j) :=
    ⟨(AbelianCover.isOpen_characterKernel₂ hM).preimage continuous_padicRestrictionKerMap, fun e u hu => hUn.conj_mem _ hu (e : E × padicAbsGaloisGroup p).1⟩
  have hη : IsPrimitiveRoot (ι (ε M)) (M : ℕ) := (hε.1 M).map_of_injective ι.injective
  have l1 : IsLocallyConstant fun f : (prT pr p ι).ker => l (j f) := hl.1.1.comp_continuous continuous_padicRestrictionKerMap
  have l2 : ∀ u v : (prT pr p ι).ker, l (j (u * v)) = l (j u) + l (j v) := fun u v => by
    rw [map_mul, hl.1.2 _ (jk u) _ (jk v)]
  obtain ⟨t1, t2⟩ := tw_tri (fun c : Fin (m + 3) => l (x c)) hl.2.1 hl.2.2
  obtain ⟨w, w1, w2, w3, w4⟩ := tw_eig p _ m x' M _ (fun f => l (j f)) hP'
    (hη.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective) l1 l2 fun c => by rw [jx]; exact t1 c
  obtain ⟨lam, m1, m2⟩ := tw_lam (l := fun f => l (j f)) hη l2
  have hCu : IsCuspidalEigenHom p x' ((Uab pr M).comap j) lam w := isCuspidalEigenHom_of_crossedHom (l := fun f => l (j f)) x' ((Uab pr M).comap j) l2
    (fun u hu => hu.2 l hl.1) (fun f => by rw [m1, map_pow]) w1 w2 w3 ⟨_, ⟨jk _, fun l' hl' => by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hl'.2 _ (pr.ker.mul_mem
        (pr.ker.mul_mem (jk _) (jk _)) (pr.ker.inv_mem (jk _))) _ (pr.ker.inv_mem (jk _)),
        MarkedExtensions.characterModOn_conj_eq hl' (jk _) (jk _), MarkedExtensions.characterModOn_inv hl' (jk _), add_neg_cancel]⟩, w4⟩
  obtain ⟨KK, _, _, ac, i, hA, i1, i2, i3⟩ := hAt _ _ (m + 2) x' y Ω ι0 _ φ hy hL
  have hH := (hC hp ⊤ _ (prT pr p ι) 0 (m + 3) Fin.elim0 Fin.elim0 x' KK ac isOpen_univ continuous_padicRestrictionProj hs' (by omega)
    (by omega) hP' (MarkedRestriction.gm_mk hc hk hx) hA).1 _ hN
  obtain ⟨w', d1, d2 | d2⟩ := hD hp ⊤ _ (prT pr p ι) (m + 3) x' _ lam w isOpen_univ continuous_padicRestrictionProj hs' hN hH hCu
  · obtain ⟨v, v1, v2, v3, v4, v5, v6⟩ := tw_out hx hUn d1 d2
    exact ⟨v, v1, v2, v3, v4, v5, fun f hf u hu => by rw [v6 f hf u hu, m1, map_pow]; rfl⟩
  · exfalso
    obtain ⟨t, ht⟩ := i3 (algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X) fun γ _ => γ.commutes _
    obtain ⟨g0, r0, r1, r2, r3⟩ := exists_eigenforms_wholeGroup (weightOneForms_holds p) (ProfiniteSurfaceGroupLocal.openSubgroupProPQuotientType_holds p) ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds (ProfiniteSurfaceGroupLocal.malnormality_holds p)
      (ProfiniteSurfaceGroupLocal.larger_normal_subgroup_fixedField_holds p) ProfiniteSurfaceGroupLocal.openSubgroup_riemannHurwitz_holds hp isOpen_univ continuous_padicRestrictionProj hs' hP' hN hA (tw_tr hL.1 i1 ht)
      (fun e => by
        obtain ⟨γ, rfl⟩ := hL.2.2.1 e
        exact i.injective (by rw [i2, ht, γ.commutes])) d2.1 d2.2.1 d2.2.2.1 d1 M.pos fun c f => by
      have h : f * x' c ^ (M : ℕ) * f⁻¹ ∈ (Uab pr M).comap j := by
        show j _ ∈ Uab pr M
        rw [map_mul, map_mul, map_inv, map_pow]
        exact hUn.conj_mem _ (AbelianCover.pow_mem_characterKernel (jk _)) _
      exact ⟨h, d2.2.2.2.1 c f _ h⟩
    have hb := tw_big hy hL (l := fun f => - l (j f)) (l1.comp fun a => -a) (fun u v => by rw [l2, neg_add])
      ((map_ne_zero i).2 r0) (tw_reg hL.1 i1 ht r1 r2) fun γ h => by
        have e := congrArg i (r3 ⟨φ γ, h⟩ _ (d2.2.2.2.2 _))
        rwa [map_mul, i1, m2, map_pow, i2] at e
    simp only [jx] at hb
    omega

end
end AbsoluteGrothendieck.PuncturedLineGroup.WeightOneCharacters
