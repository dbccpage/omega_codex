import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.NormQuotient

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup

theorem sectionsWithEqualNorms_of : L1 → BU → O2 → LiftingObstruction → OpenSubgroupGeneration → TrivialOnFrattiniQuotient → SectionsWithEqualNorms := by
  intro l1 bu o2 ob fg wt p hp G oG D hD hW E S _ _ _ _ q κ R s x qc qr gq pj ba cr hR rs fu
  obtain ⟨sc, sq, sα⟩ := (hR s x).1 rs
  have hM := (l1 p).2.2.2.2 (RootsOfUnityFixer p p) (.inr ⟨p, rfl⟩)
  have hH : IsClosed ((RootsOfUnityFixer p p).comap q : Set E) := hM.2.preimage qc
  have hQ : IsClosed (q.ker : Set E) := isClosed_eq qc continuous_const
  have cD : IsClosed (D : Set (G0 p)) := isClosed_of_isOpen _ (isOpen_mono hD oG)
  have : CompactSpace G := isCompact_iff_compactSpace.mp (isClosed_of_isOpen _ oG).isCompact
  obtain ⟨-, cZ, nZ, -, -, -, mZ⟩ := bu p E _ hH
  have := hM.1.comap q
  rw [normalizer_eq_top, top_le_iff, normalizer_eq_top_iff] at nZ
  replace mZ := (mZ _ q qc).1
  rw [map_comap_eq, qr] at mZ
  obtain ⟨F, _, _, _, φ, φc, φk⟩ := exists_profinite_quotient_ker_eq₂ _ nZ cZ
  obtain ⟨pj', κ', ba', hκ⟩ := projective_map_and_exists_basis_transport hQ φ φc (fun u m e => (mem_bot).1 (gq.2.le ⟨m, wt p E _ _ inferInstance hQ gq.1 (commutator_mem_characterKernelMod ba cr) (φk.le e)⟩)) pj ba
  obtain ⟨-, -, -, -, o5⟩ := o2 p G oG D hD hW
  set N := (WildInertia₂ p ⊓ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p)).subgroupOf G with hN
  have cN : IsClosed (N : Set G) := (((l1 p).2.2.2.2 (WildInertia₂ p) (.inl (by simp))).2.inter (bu p _ _ (cD.inter hM.2)).2.1).preimage continuous_subtype_val
  have dec : ∀ n ∈ N, ∃ u ∈ q.ker, ∃ z ∈ ProPResidual₃ p ((RootsOfUnityFixer p p).comap q), s n = u * z ∧ φ (s n) = φ u := fun n m => by
    obtain ⟨z, hz, e⟩ := mZ.ge m.2
    exact ⟨s n * z⁻¹, by simp [MonoidHom.mem_ker, sq, e], z, hz, by simp, by rw [map_mul, map_inv, MonoidHom.mem_ker.1 (φk.ge hz), inv_one, mul_one]⟩
  have hΓ : N.map (φ.comp s) = q.ker.map φ := by
    refine le_antisymm ?_ (map_le_iff_le_comap.2 (inf_eq_left.1 ?_))
    · rintro _ ⟨n, m, rfl⟩
      obtain ⟨u, hu, -, -, -, e⟩ := dec n m
      exact ⟨u, hu, e.symm⟩
    refine (bu p E _ hQ).2.2.2.2.2.1 gq.1.1 _ inf_le_left (hQ.inter (((cN.isCompact.image (φc.comp sc)).isClosed).preimage φc)) (sup_characterKernelMod_eq_of_characters_trivial hQ gq.1.2 inf_le_left fun f cf ef kf => ?_)
    obtain ⟨i, hi, -⟩ := (ba 1).2 f cf (by simpa using ef)
    choose α h1 h2 using fun a => sα a 1
    have h3 : ∀ g : G, ∏ a, κ a 1 (s g) ^ (i a).val = g • (∏ a, α a ^ (i a).val) / ∏ a, α a ^ (i a).val := fun g => by
      simp only [h2, Finset.smul_prod', smul_pow', div_pow, Finset.prod_div_distrib]
    obtain ⟨y, r, hy, hr, e⟩ := o5 (∏ a, α a ^ (i a).val : (Qb p)ˣ) (fun g m => by
      have := congrArg (· ^ p) (h3 ⟨g, m⟩)
      simp only [← Finset.prod_pow, pow_right_comm _ _ p, fun a y => (by simpa using (cr a 1).2 y : κ a 1 y ^ p = 1), one_pow, Finset.prod_const_one] at this
      rw [div_pow, eq_comm, div_eq_one, ← smul_pow'] at this
      exact congrArg Units.val this) (by
      rintro _ ⟨n, m, rfl⟩
      obtain ⟨u, hu, z, hz, e, e'⟩ := dec n m
      have := h3 n
      simp only [e, fun a => isCrossedMap_mul_of_mem_ker (cr a 1).1 hu, fun a => crossedMap_eq_one_of_mem_proPResidual (cr a 1).1 (by simpa using (cr a 1).2) hH hz, mul_one] at this
      rw [← hi ⟨u, hu⟩, kf _ ⟨hu, n, m, e'⟩, eq_comm, div_eq_one] at this
      exact congrArg Units.val this)
    have := fu (fun a => (i a).val) y r hy hr (by
      rw [← e]
      simp only [← h1, Units.coe_prod, Units.val_pow_eq_pow_val, ← Finset.prod_pow, pow_one, pow_right_comm _ p])
    intro u
    rw [hi]
    refine Finset.prod_eq_one fun a _ => ?_
    obtain ⟨c, e⟩ := this a
    rw [e, pow_mul, (by simpa using (cr a 1).2 u : κ a 1 u ^ p = 1), one_pow]
  obtain ⟨m, hm⟩ := ob p G oG D hD hW F S _ (φ.comp s) κ' (φc.comp sc) hΓ ba' (by
    rintro a n g _ ⟨u, hu, rfl⟩
    rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, hκ _ _ _ hu, hκ _ _ _ ((MonoidHom.normal_ker q).conj_mem u hu _), cr_apply_conj_of_mem_ker (cr a n).1 hu, sq]
    rfl) pj'
  obtain ⟨O, oO, eO⟩ := isOpen_induced_iff.1 (fg p E _ hQ gq.1 _ (f3_le _ _) gq.1.2 (p ^ 2) (pow_ne_zero _ hp.out.ne_zero))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oO.inter (isOpen_iInter_of_finite fun a => (cr a m).1.1.isOpen_fiber 1))
    ⟨(Set.ext_iff.1 eO 1).2 (one_mem _), Set.mem_iInter.2 fun a => isCrossedMap_one (cr a m).1⟩
  refine ⟨U, fun s' x' rs' hu hn => ?_⟩
  obtain ⟨sc', sq', sα'⟩ := (hR s' x').1 rs'
  have k : ∀ g, s' g * (s g)⁻¹ ∈ q.ker := fun g => by simp [MonoidHom.mem_ker, sq, sq']
  have k' : ∀ g, φ.comp s' g * (φ.comp s g)⁻¹ = φ (s' g * (s g)⁻¹) := fun g => by simp
  obtain ⟨β, hβ⟩ := hm (φ.comp s') (φc.comp sc') (fun g => by
    rw [k']
    refine ⟨map_mem_characterKernelMod₂ φ φc (map_mem_characterKernelMod₂ φ φc fun y m => mem_map_of_mem φ m) _ ((Set.ext_iff.1 eO ⟨_, k g⟩).1 (hU (hu g)).1), fun a => ?_⟩
    rw [hκ _ _ _ (k g)]
    exact Set.mem_iInter.1 (hU (hu g)).2 a) fun a n => by
    obtain ⟨α, h1, h2⟩ := sα a n
    obtain ⟨α', h1', h2'⟩ := sα' a n
    refine ⟨α' / α, ?_, fun g => ?_⟩
    · rw [Units.val_div_eq_div_val, div_pow, h1', h1]
      exact nm_div_eq_one_of_nm_eq oG (h1 ▸ pow_ne_zero _ α.ne_zero) (hn a)
    · have := isCrossedMap_mul_of_mem_ker (cr a n).1 (k g) (s g)
      rw [inv_mul_cancel_right, h2, h2'] at this
      rw [k', hκ _ _ _ (k g), smul_div', div_div_div_comm, this, mul_div_cancel_right]
  refine ⟨β, fun g => φk.le ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact (hβ g).1
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
