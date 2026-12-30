import Gln.ArtinConjecture.AllFields.IwahoriLevel.Apartment
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Loc
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

theorem hecke_mul_of_mem_monomials (hU : IsDeep Λ U) {m m' : GL ι F} (hm : m ∈ monomials ι F) (hm' : m' ∈ monomials ι F) :
    hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U) (m * m') = hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U) m' ∘ₗ hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U) m := by
  have h := hU.toIsTame
  refine (ApartmentLocalization.hecke_equivariant _ _ _).ext h le_rfl le_rfl ((ApartmentLocalization.hecke_equivariant _ _ _).comp (ApartmentLocalization.hecke_equivariant _ _ _)) ?_
  refine (ApartmentLocalization.hecke_iwahori_single_smodEq h (ApartmentLocalization.mono_mul hm hm') ApartmentLocalization.mono_one).trans (.symm ?_)
  refine ((ApartmentLocalization.hecke_equivariant _ _ m').congr hU (.inl rfl) le_rfl (ApartmentLocalization.hecke_iwahori_single_smodEq h hm ApartmentLocalization.mono_one)).trans ?_
  rw [one_mul, one_mul]
  exact ApartmentLocalization.hecke_iwahori_single_smodEq h hm' hm

theorem hecke_eq_one_of_mem {G : Type} [Group G] {J : Subgroup G} {g : G} (h : g ∈ J) : hk Λ J J g = 1 :=
  Finsupp.lhom_ext fun x c => QuotientGroup.induction_on x fun x => hecke_single_of_le_of_mem le_rfl h x c

theorem tor_eq_one (hU : IsTame U) {t : ι → Fˣ} (h : ∀ i, t i ∈ U) : tor Λ U t = 1 := hecke_eq_one_of_mem (ApartmentLocalization.diag_mem_iwahori h hU)
theorem tor_mul (hU : IsDeep Λ U) (s t : ι → Fˣ) : tor Λ U (s * t) = tor Λ U s * tor Λ U t := by
  rw [mul_comm s, tor, map_mul]
  exact hecke_mul_of_mem_monomials hU (ApartmentLocalization.mono_diag t) (ApartmentLocalization.mono_diag s)
omit [IsUltrametricDist F] [ProperSpace F] in
theorem weyl_one : weyl Λ U (1 : Equiv.Perm ι) = 1 := hecke_eq_one_of_mem (by simp)
theorem weyl_mul (hU : IsDeep Λ U) (v w : Equiv.Perm ι) : weyl Λ U (v * w) = weyl Λ U v * weyl Λ U w := by
  rw [weyl, mul_inv_rev, map_mul]
  exact hecke_mul_of_mem_monomials hU (ApartmentLocalization.mono_perm _) (ApartmentLocalization.mono_perm _)
theorem tor_mul_weyl (hU : IsDeep Λ U) (t : ι → Fˣ) (w : Equiv.Perm ι) :
    tor Λ U t * weyl Λ U w = weyl Λ U w * tor Λ U (t ∘ w) := by
  refine (hecke_mul_of_mem_monomials hU (ApartmentLocalization.mono_perm w⁻¹) (ApartmentLocalization.mono_diag t)).symm.trans ?_
  rw [ApartmentLocalization.perm_diag]
  exact hecke_mul_of_mem_monomials hU (ApartmentLocalization.mono_diag _) (ApartmentLocalization.mono_perm _)

theorem down_single (hU : IsTame U) (g : GL ι F) (c : Λ) :
    down Λ U (Finsupp.single (g : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) c) = Finsupp.single (g : GL ι F ⧸ maxCompact ι F) c :=
  hecke_single_of_le_of_mem (iwahori_le_maxCompact hU) (one_mem _) g c
theorem up_apply (hU : IsTame U) (f : GL ι F ⧸ maxCompact ι F →₀ Λ) (g : GL ι F) : up Λ U f g = f g := by
  suffices h : Finsupp.lapply (g : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) ∘ₗ up Λ U = Finsupp.lapply (g : GL ι F ⧸ maxCompact ι F) from
    LinearMap.congr_fun h f
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  induction x using QuotientGroup.induction_on with | H x =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lapply_apply]
  rw [up, hecke_single_one_apply (finite_orbit hU le_rfl le_rfl _), Finsupp.single_apply]
  refine if_congr (Iff.trans ?_ QuotientGroup.eq.symm) rfl rfl
  exact ⟨fun ⟨a, ha, b, hb, e⟩ => e ▸ mul_mem (mul_mem ha (one_mem _)) (iwahori_le_maxCompact hU hb), fun h => ⟨_, h, 1, one_mem _, by simp⟩⟩

theorem up_down (hU : IsDeep Λ (units F)) :
    up Λ (units F) ∘ₗ down Λ (units F) = ∑ w : Equiv.Perm ι, weyl Λ (units F) w := by
  have h := hU.toIsTame
  refine ApartmentLocalization.Eqv.ext h le_rfl le_rfl ((ApartmentLocalization.hecke_equivariant _ _ _).comp (ApartmentLocalization.hecke_equivariant _ _ _)) (.sum _ fun _ => ApartmentLocalization.hecke_equivariant _ _ _) ?_
  rw [LinearMap.comp_apply, down_single h, ← Equiv.sum_comp (Equiv.inv _), LinearMap.sum_apply]
  exact (ApartmentLocalization.up_congr h ApartmentLocalization.mono_one).trans (SModEq.sum fun w _ => (ApartmentLocalization.hecke_iwahori_single_smodEq h (ApartmentLocalization.mono_perm w) ApartmentLocalization.mono_one).symm)
theorem weyl_up (hU : IsDeep Λ (units F)) (w : Equiv.Perm ι) : weyl Λ (units F) w ∘ₗ up Λ (units F) = up Λ (units F) := by
  have : weyl Λ (units F) w * (up Λ (units F) ∘ₗ down Λ (units F)) = up Λ (units F) ∘ₗ down Λ (units F) := by
    rw [up_down hU, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun v => (weyl_mul hU w v).symm
  refine Finsupp.lhom_ext fun x c => QuotientGroup.induction_on x fun x => ?_
  rw [← down_single hU.toIsTame]
  exact LinearMap.congr_fun this _
theorem down_weyl (hU : IsDeep Λ (units F)) (w : Equiv.Perm ι) :
    down Λ (units F) ∘ₗ weyl Λ (units F) w = down Λ (units F) := by
  have : (up Λ (units F) ∘ₗ down Λ (units F)) * weyl Λ (units F) w = up Λ (units F) ∘ₗ down Λ (units F) := by
    rw [up_down hU, Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight w) _ _ fun v => (weyl_mul hU v w).symm
  refine LinearMap.ext fun f => Finsupp.ext fun x => QuotientGroup.induction_on x fun x => ?_
  rw [← up_apply hU.toIsTame, ← up_apply hU.toIsTame]
  exact DFunLike.congr_fun (LinearMap.congr_fun this f) _

theorem satake_hecke_eq_esymm (hU : IsDeep Λ (units F)) {ϖ : Fˣ} (hϖ : IsUniformizer ϖ) (I : Finset ι) :
    up Λ (units F) ∘ₗ hk Λ (maxCompact ι F) (maxCompact ι F) (diag (onSet ϖ I)) =
      (∑ I' ∈ (Finset.univ : Finset ι).powersetCard I.card, tor Λ (units F) (onSet ϖ I')) ∘ₗ up Λ (units F) := by
  have h := hU.toIsTame
  have eU : ApartmentLocalization.Eqv (up (ι := ι) Λ (units F)) := ApartmentLocalization.hecke_equivariant _ _ _
  have eT : ApartmentLocalization.Eqv (∑ I' ∈ (Finset.univ : Finset ι).powersetCard I.card, tor Λ (units F) (onSet ϖ I')) :=
    .sum _ fun _ => ApartmentLocalization.hecke_equivariant _ _ _
  refine (eU.comp (ApartmentLocalization.hecke_equivariant _ _ _)).ext h (iwahori_le_maxCompact h) le_rfl (eT.comp eU) ?_
  refine (eU.congr hU (.inr rfl) le_rfl (ApartmentLocalization.hecke_maxCompact_single_smodEq_sum h hϖ I ApartmentLocalization.mono_one)).trans (.trans ?_
    (eT.congr hU (.inl rfl) le_rfl (ApartmentLocalization.up_congr h ApartmentLocalization.mono_one)).symm)
  rw [map_sum, map_sum]
  simp only [one_mul, LinearMap.sum_apply]
  refine (SModEq.sum fun I' _ => ApartmentLocalization.up_congr h (ApartmentLocalization.mono_diag (onSet ϖ I'))).trans (.trans ?_
    (SModEq.sum fun w _ => SModEq.sum fun I' _ => (ApartmentLocalization.hecke_iwahori_single_smodEq h (ApartmentLocalization.mono_diag (onSet ϖ I')) (ApartmentLocalization.mono_perm w)).symm))
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => (Finset.sum_equiv w.finsetCongr (by simp) fun I' _ => ?_).symm)
  rw [ApartmentLocalization.perm_onSet]; rfl

theorem ApartmentLocalization.panel_sum_eq_of_chamber (hU : IsTame (units F)) {i j : ι} (h : i ⋖ j) (g : GL ι F) :
    (weyl Λ (units F) (Equiv.swap i j) + 1) (Finsupp.single ((g * perm (Equiv.swap i j) : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F)) 1) =
      (weyl Λ (units F) (Equiv.swap i j) + 1) (Finsupp.single (g : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F)) 1) := by
  obtain ⟨P, hP⟩ := exists_subgroup_iwahori_panel hU h
  have key (x z : GL ι F) : (weyl Λ (units F) (Equiv.swap i j) + 1) (Finsupp.single (x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F)) 1) z =
      if x⁻¹ * z ∈ P then 1 else 0 := by
    rw [LinearMap.add_apply, Finsupp.add_apply, weyl, hecke_single_one_apply (finite_orbit hU (iwahori_le_maxCompact hU) le_rfl _), Module.End.one_apply,
      Finsupp.single_apply, Equiv.swap_inv]
    by_cases h1 : x⁻¹ * z ∈ iwahoriSubgroupWithDiagonal ι (units F)
    · rw [if_pos (QuotientGroup.eq.2 h1), if_pos ((hP _).2 (.inl h1)), if_neg, zero_add]
      rintro ⟨a, ha, b, hb, e⟩
      rw [e, mul_mem_cancel_right hb, mul_mem_cancel_left ha] at h1
      exact h.ne (Equiv.swap_eq_one_iff.1 (ApartmentLocalization.eq_one_of_perm_mem hU h1))
    · rw [if_neg (mt QuotientGroup.eq.1 h1), add_zero]
      exact if_congr (by rw [hP, or_iff_right h1]) rfl rfl
  refine Finsupp.ext fun z => QuotientGroup.induction_on z fun z => ?_
  rw [key, key, mul_inv_rev, mul_assoc]
  exact if_congr (mul_mem_cancel_left (inv_mem ((hP _).2 (.inr ⟨1, one_mem _, 1, one_mem _, by simp⟩)))) rfl rfl

theorem ApartmentLocalization.maxCompact_le (hU : IsTame (units F)) {H : Subgroup (GL ι F)} (hI : iwahoriSubgroupWithDiagonal ι (units F) ≤ H)
    (hs : ∀ i j : ι, i ⋖ j → perm (Equiv.swap i j) ∈ H) : maxCompact ι F ≤ H := by
  let _ : LocallyFiniteOrder ι := Fintype.toLocallyFiniteOrder
  have lt {i j : ι} (h : i < j) : Equiv.swap i j ∈ H.comap perm := by
    replace h := transGen_covBy_of_lt h
    induction h with
    | single h => exact hs _ _ h
    | tail _ h ih => exact SubmonoidClass.swap_mem_trans (H.comap perm) ih (hs _ _ h)
  have all (w : Equiv.Perm ι) : w ∈ H.comap perm := by
    induction w using Equiv.Perm.swap_induction_on with
    | one => exact one_mem _
    | swap_mul w i j h ih => exact mul_mem (h.lt_or_gt.elim lt fun h => Equiv.swap_comm i j ▸ lt h) ih
  intro g hg
  obtain ⟨a, ha, m, hm, b, hb, rfl⟩ := bruhat hU g
  rw [mul_mem_cancel_right (iwahori_le_maxCompact hU hb), mul_mem_cancel_left (iwahori_le_maxCompact hU ha)] at hg
  obtain ⟨w, hw⟩ := ApartmentLocalization.exists_perm hU hm hg
  exact mul_mem (mul_mem (hI ha) ((mul_mem_cancel_left (H.inv_mem (all w))).1 (hI hw))) (hI hb)

theorem ker_down (hU : IsDeep Λ (units F)) (two : IsUnit (2 : Λ)) :
    LinearMap.ker (down Λ (units F)) = ⨆ w : Equiv.Perm ι, LinearMap.range (weyl Λ (units F) w - 1) := by
  have h := hU.toIsTame
  refine le_antisymm ?_ (iSup_le fun w => LinearMap.range_le_ker_iff.2 (by rw [LinearMap.comp_sub, down_weyl hU]; exact sub_self _))
  have hN (w : Equiv.Perm ι) (f) : weyl Λ (units F) w f - f ∈ ⨆ w : Equiv.Perm ι, LinearMap.range (weyl Λ (units F) w - 1) :=
    Submodule.mem_iSup_of_mem w ⟨f, rfl⟩
  generalize (⨆ w : Equiv.Perm ι, LinearMap.range (weyl Λ (units F) w - 1)) = N at hN
  have hw (w : Equiv.Perm ι) (f) : N.mkQ ((weyl Λ (units F) w + 1) f) = (2 : Λ) • N.mkQ f := by
    rw [two_smul, LinearMap.add_apply, map_add]
    exact congrArg (· + N.mkQ f) ((Submodule.Quotient.eq N).2 (hN w f))
  let c (g : GL ι F) := N.mkQ (Finsupp.single (g : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F)) 1)
  let H : Subgroup (GL ι F) :=
    { carrier := {k | ∀ g, c (g * k) = c g}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun a b g => by rw [← mul_assoc, b, a]
      inv_mem' := fun {k} a g => by rw [← a (g * k⁻¹), inv_mul_cancel_right] }
  have hH : maxCompact ι F ≤ H := ApartmentLocalization.maxCompact_le h (fun k hk g => by simp only [c, QuotientGroup.mk_mul_of_mem _ hk])
    fun i j hij g => two.smul_left_cancel.1 (by
      simp only [c]; rw [← hw (Equiv.swap i j), ← hw (Equiv.swap i j), ApartmentLocalization.panel_sum_eq_of_chamber h hij])
  have : Finsupp.linearCombination Λ (fun x : GL ι F ⧸ maxCompact ι F => c x.out) ∘ₗ down Λ (units F) = N.mkQ := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (QuotientGroup.induction_on x fun x => ?_)
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (maxCompact ι F) x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [down_single h, Finsupp.linearCombination_single, one_smul, e]
    exact hH k.2 x
  exact (LinearMap.ker_le_ker_comp _ _).trans ((congrArg LinearMap.ker this).trans N.ker_mkQ).le
end ArtinAllFields.Loc
