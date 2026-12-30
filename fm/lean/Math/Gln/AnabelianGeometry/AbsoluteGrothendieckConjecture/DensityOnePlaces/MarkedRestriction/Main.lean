import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Eigenforms.RestrictionKernel

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.MarkedRestriction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p} {m : ℕ} {x : Fin (m + 3) → E}
  {x' : Fin (m + 3) → (prT pr p ι).ker}

theorem gm_pre (hP : Pre0 pr.ker x) (hx : Same pr x p ι x') : ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 x' := by
  have e : ∀ c : Fin (m + 3), kt (x' c) = ⟨x c, hP.1 c⟩ := fun c => Subtype.ext (hx c)
  have e' : ∀ c : Fin (m + 3), ks ⟨x c, hP.1 c⟩ = x' c := fun c => by rw [← e, ks_kt_apply]
  refine ⟨padicRestrictionKerMap_injective ?_, fun P _ _ a b ξ h => ?_⟩
  · apply Subtype.ext
    have := map_list_prod (pr.ker.subtype.comp kt) (List.ofFn x')
    rw [List.map_ofFn] at this
    simp only [rel, List.ofFn_zero, List.prod_nil, one_mul, map_one]
    refine this.trans (Eq.trans ?_ hP.2.1)
    congr 2
    exact funext hx
  · obtain ⟨t, ⟨t1, t2⟩, t3⟩ := hP.2.2 P ξ (by simpa only [rel, List.ofFn_zero, List.prod_nil, one_mul] using h)
    refine ⟨t.comp kt, ⟨t1.comp_continuous continuous_padicRestrictionKerMap, fun i => i.elim0, fun i => i.elim0, fun c => ?_⟩,
      fun t' ht => ?_⟩
    · rw [MonoidHom.comp_apply, e, t2]
    · rw [← t3 (t'.comp ks) ⟨ht.1.comp_continuous continuous_ks, fun c _ => by rw [MonoidHom.comp_apply, e', ht.2.2.2]⟩]
      exact MonoidHom.ext fun g => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ks_kt_apply]

theorem gm_mk [CharZero k] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (hc : Continuous pr)
    (hk : IsCyclotomicMarking pr x) (hx : Same pr x p ι x') : ProfiniteSurfaceGroupLocal.MkAll p (prT pr p ι) x' := by
  intro e c
  obtain ⟨f, hf, h⟩ := hk (e : E × padicAbsGaloisGroup p).1 c
  refine ⟨ks ⟨f, hf⟩, fun N hN hO a ha => ?_⟩
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (MarkedExtensions.ker_closed hc).isCompact
  have : CompactSpace (prT pr p ι).ker := ⟨by
    rw [← (Function.RightInverse.surjective ks_kt_apply).range_eq]; exact isCompact_range continuous_ks⟩
  have : Finite ((prT pr p ι).ker ⧸ N) := Subgroup.quotient_finite_of_isOpen N hO
  obtain ⟨A, hA, hA'⟩ := isOpen_induced_iff.1 (hO.preimage (continuous_ks (pr := pr) (p := p) (ι := ι)))
  have h1 : ∀ u : pr.ker, (u : E) ∈ A ↔ ks u ∈ N := fun u => Set.ext_iff.1 hA' u
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hA
    ((h1 1).2 (by rw [map_one]; exact N.one_mem))
  have : Finite (E ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
  let n : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨b, hb⟩ := MarkedExtensions.gr_chi (pr (e : E × padicAbsGaloisGroup p).1)
    (⟨V.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩ * n)
  have h2 := h V.toSubgroup V.isNormal' V.isOpen b (MarkedExtensions.chi_dvd hb (Dvd.intro (n : ℕ) rfl))
  have h3 : Chi (pr (e : E × padicAbsGaloisGroup p).1) n a := fun ζ hζ => ι.injective (by
    rw [e.2 ζ, map_pow]; exact ha _ (by rw [← map_pow]; exact (congrArg ι hζ).trans (map_one ι)))
  have h4 : a ≡ b [MOD N.index] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (MarkedExtensions.chi_eq h3 (MarkedExtensions.chi_dvd hb (Dvd.intro_left _ rfl)))
  let z : (prT pr p ι).ker := ks ⟨f, hf⟩ * MulAut.conjNormal e (x' c) * (ks ⟨f, hf⟩)⁻¹
  have h5 : z * (x' c ^ b)⁻¹ ∈ N := by
    rw [← ks_kt_apply (z * (x' c ^ b)⁻¹), ← h1]
    refine hV ?_
    have e1 : ((kt (z * (x' c ^ b)⁻¹) : pr.ker) : E) = f * ((e : E × padicAbsGaloisGroup p).1 *
        ((x' c : Gam pr p ι) : E × padicAbsGaloisGroup p).1 * (e : E × padicAbsGaloisGroup p).1⁻¹) * f⁻¹ *
        (((x' c : Gam pr p ι) : E × padicAbsGaloisGroup p).1 ^ b)⁻¹ := rfl
    rw [e1, hx c]
    have e2 : f * ((e : E × padicAbsGaloisGroup p).1 * x c * (e : E × padicAbsGaloisGroup p).1⁻¹) * f⁻¹ =
        f * (e : E × padicAbsGaloisGroup p).1 * x c * (f * (e : E × padicAbsGaloisGroup p).1)⁻¹ := by group
    rw [e2]
    exact h2
  have h6 : ((x' c ^ a : (prT pr p ι).ker) : (prT pr p ι).ker ⧸ N) = (x' c ^ b : (prT pr p ι).ker) := by
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, pow_eq_pow_iff_modEq]
    exact h4.of_dvd (orderOf_dvd_natCard _)
  show z * (x' c ^ a)⁻¹ ∈ N
  rw [← QuotientGroup.eq_one_iff] at h5 ⊢
  rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h6, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]

theorem gm_main (p : ℕ) [Fact p.Prime] : Gm_Cut p := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hs hP hk hι hx =>
  ⟨gm_isClosed hc, continuous_padicRestrictionProj, padicRestrictionProj_surjective hs hι, gm_pre hP hx, gm_mk hc hk hx⟩

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.MarkedRestriction
