import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ConstantsActionLemmas

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
theorem closedFibresAreCurves_holds : ClosedFibresAreCurves := by
  rintro p _ P K _ hp hP sK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl cj ij cπ sπ hk ur 𝓘 gm m hm
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := .of_injective_continuous ij cj
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosure (adjoin K (A : Set Ω)) Ω := ⟨inferInstance, inferInstance⟩
  have sF : IsSubPadic p (adjoin K (A : Set Ω)) := OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K _ sK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  obtain ⟨η⟩ := (emb p Ω _ sF).1
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  obtain ⟨kp, cm⟩ := keeps_inertia_and_curve_action_of_model ij hκ gm
  obtain ⟨-, _, _, _, _, T₀, -, ty, -⟩ := exists_tower_placeStabilizers_eq curveTower_F0 hp hP ⟨η⟩ (cm (fun _ _ => False) fun _ _ => False.elim)
  obtain ⟨d, t, -, tb, n3, n4⟩ := m_no K K (algebraicClosure K Ω) Ω A fun _ => rfl
  obtain ⟨x, hx⟩ := (n4 m).1 hm
  obtain ⟨r, rc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom (algebraMap K (adjoin K (A : Set Ω))) (algebraMap (algebraicClosure K Ω) Ω) fun _ => rfl
  have l : ∀ z ∈ Algebra.adjoin K (A : Set Ω), z ∈ adjoin K (A : Set Ω) := fun c n => algebra_adjoin_le_adjoin _ _ n
  let D : Subgroup E :=
    { carrier := {e | ∀ y z : integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)}
      one_mem' := fun y z e => by rw [show z = y from Subtype.ext (by simpa using e)]
      mul_mem' := fun {a b} u v y z e => (u ⟨π b y, IsIntegral.map (R := Algebra.adjoin K (A : Set Ω))
        { (π b : Ω →+* Ω) with commutes' := fun c => (π b).commutes ⟨c, l c c.2⟩ : Ω →ₐ[Algebra.adjoin K (A : Set Ω)] Ω } y.2⟩ z (by simpa using e)).trans (v y _ rfl)
      inv_mem' := fun {a} u y z e => (u z y (by simp [e])).symm }
  have : CompactSpace D := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    rw [show (D : Set E) = ⋂ (y) (z), (fun e => π e y.1) ⁻¹' {w | z.1 = w → (z ∈ m ↔ y ∈ m)} by ext e; simp only [Set.mem_iInter]; rfl]
    exact isClosed_iInter fun y => isClosed_iInter fun z => ⟨((isLocallyConstant_algEquiv_apply₄ y.1).comp_continuous cπ) _ᶜ⟩))
  have pj : ∀ q, π (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  let j' : Q →* D := j.codRestrict D fun q y z e => D.one_mem y z (by rwa [map_one, ← pj q])
  have hκ' : ∀ e q, j' ((κ.comp D.subtype) e q) = e * j' q * e⁻¹ := fun e q => Subtype.ext (hκ _ _)
  obtain ⟨G, _, _, _, _, _, μ, ρ, c, g1, g2, g3, g4, g5, g6⟩ := exists_quotient_extension_with_action (fun a b e => ij (congrArg Subtype.val e)) hκ' (cj.subtype_mk _) (r := r.comp (π.comp D.subtype))
    (rc.comp (cπ.comp continuous_subtype_val)) (tg_top_and_center_trivial_of_ty ty).2 (fun q => (congrArg r (pj q)).trans (map_one r)) fun e o => by
      obtain ⟨e', a, b⟩ := ur m hm (π e) fun y z h => by
        rw [← neg_mem_iff, neg_sub]
        exact OpenSubgroupCriterionFalseCase.sub_mem_ideal_of_map_eq l n3 hx (π e) 1 id e.2 (fun w => (hr _ w).symm.trans (by rw [show r (π e) = 1 from o]; rfl)) (fun u v w => congrArg x (Subtype.ext w)) z y h.symm
      exact (exists_action_eq_conj_of_proj_eq ij hκ hk a.symm).imp fun q w y => (w y).trans (by rw [show κ e' y = y from ij (by rw [hκ, b, mul_inv_cancel_right])])
  have hc : ∀ e q, μ.comp j' (c e q) = e * μ.comp j' q * e⁻¹ := g2.forall.2 fun e q => by simp only [MonoidHom.comp_apply μ, (g6 e).2, hκ', map_mul, map_inv]
  have inn : ∀ g (e : D), (∀ y, (ρ g y : Ω) = π e y) → ρ g = ρ (μ e) := fun g e a => AlgEquiv.ext fun y => Subtype.ext ((a y).trans ((g6 e).1 ▸ (hr _ y).symm))
  obtain ⟨L, ρ', fL, e1, e2⟩ := NodalFibres.nodalOpenImage_holds p _ Q hp (emb p _ K sK).1 K G (μ.comp j') ρ c sK ⟨g1.comp (cj.subtype_mk _), g3, g4, by
      obtain ⟨_, _, _, C, -, -, -, o⟩ := OpenSubgroupCriterionThirdCase.oneFibre_NO_holds K Ω A m hm
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨C, fun σ a => ?_⟩)
      obtain ⟨s, s1, s2, -⟩ := o σ a
      obtain ⟨e, rfl⟩ := sπ s
      exact ⟨μ ⟨e, s1⟩, (g6 _).1.trans (AlgEquiv.ext fun y => Subtype.ext ((hr _ y).trans (s2 y).symm))⟩, g5, hc⟩ P 𝓘 _ Ω _ _ hP sF (constants_action_of_decomposition_group sK η A tb x) (fun _ => False.elim)
    (g2.forall.2 fun e => (g6 e).2 ▸ kp e) ⟨⊥, inferInstance, NodalFibres.nodalFibres_cb_holds p P Q _ Ω _ Ω 𝓘 (algebraMap _ _) (.refl Ω) (fun s a => ∃ g, (MovesPointTo₃ s (ρ g) x x ∧ ∀ y, (ρ g y : Ω) = s y) ∧ a = c g) _
      (fun _ => rfl) (fun σ σ' a b h => by rwa [show ⇑σ = σ' from funext b]) (cm _ (by
        rintro e _ ⟨g, ⟨a, b⟩, rfl⟩
        have := exists_action_eq_conj_of_proj_eq g3 hc g5 (inn g ⟨e, fun y z o => by
          rw [hx y ⟨y, (n3 _).2 y.2⟩ rfl, hx z ⟨z, (n3 _).2 z.2⟩ rfl, a ⟨y, (n3 _).2 y.2⟩ ⟨z, (n3 _).2 z.2⟩ o, map_eq_zero]⟩ b).symm
        rwa [(g6 _).2] at this))⟩
  refine ⟨L, fL, (keeps_inertia_and_curve_action_of_model g3 hc e2).2 _ fun g a ⟨e, u, v, w⟩ => ?_⟩
  have := exists_action_eq_conj_of_proj_eq g3 hc g5 (inn g ⟨e, u⟩ fun y => e1 g y ▸ v y)
  rwa [(g6 _).2, show ⇑((κ.comp D.subtype) ⟨e, u⟩) = a from funext fun q => ij ((hκ e q).trans (w q).symm)] at this
end ProPGrothendieck.MarkedSurfaceGroups
