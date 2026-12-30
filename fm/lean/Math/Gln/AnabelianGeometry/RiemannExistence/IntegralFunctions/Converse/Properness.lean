import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Converse.LocalHomeomorphism

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra A B] [Algebra ℂ B]
  [IsScalarTower ℂ A B]

theorem bound_eval (ψ : Pts B) (b : B) (p : Polynomial A) (hp : p.Monic)
    (hb : p.eval₂ (algebraMap A B) b = 0) :
    ‖ψ.hom b‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖PointRingHom (Pts.res ψ) (p.coeff i)‖ := by
  have hc : (ψ.hom : B →+* ℂ).comp (algebraMap A B) = PointRingHom (Pts.res ψ) := by
    ext a; rfl
  have h1 : (p.map (PointRingHom (Pts.res ψ))).eval (ψ.hom b) = 0 := by
    rw [eval_map]
    have := congrArg (ψ.hom : B →+* ℂ) hb
    rw [Polynomial.hom_eval₂, map_zero, hc] at this
    exact this
  have := norm_root_le_of_monic₂ _ (hp.map _) _ h1
  rw [hp.natDegree_map] at this
  simpa only [coeff_map] using this

theorem exists_le_nhds_of_tendsto_pts_res [Algebra.IsIntegral A B] (u : Ultrafilter (Pts B)) (φ0 : Pts A)
    (hu : Filter.Tendsto (Pts.res : Pts B → Pts A) (u : Filter (Pts B)) (nhds φ0)) :
    ∃ ψ : Pts B, Pts.res ψ = φ0 ∧ (u : Filter (Pts B)) ≤ nhds ψ := by
  have hR : ∀ b : B, ∃ c : ℂ,
      Filter.Tendsto (fun ψ : Pts B => ψ.hom b) (u : Filter (Pts B)) (nhds c) := by
    intro b
    obtain ⟨p, hpm, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    have hc : Continuous fun φ : Pts A =>
        1 + ∑ i ∈ Finset.range p.natDegree, ‖PointRingHom φ (p.coeff i)‖ :=
      continuous_const.add (continuous_finsetSum _ fun i _ => (pointRingHom_cont _).norm)
    have hev : ∀ᶠ ψ in (u : Filter (Pts B)), ψ.hom b ∈ Metric.closedBall (0 : ℂ)
        ((1 + ∑ i ∈ Finset.range p.natDegree, ‖PointRingHom φ0 (p.coeff i)‖) + 1) := by
      have h1 : ∀ᶠ φ in nhds φ0, (1 + ∑ i ∈ Finset.range p.natDegree, ‖PointRingHom φ (p.coeff i)‖) <
          (1 + ∑ i ∈ Finset.range p.natDegree, ‖PointRingHom φ0 (p.coeff i)‖) + 1 :=
        hc.continuousAt.eventually_lt continuousAt_const (by linarith)
      filter_upwards [hu.eventually h1] with ψ hψ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (bound_eval ψ b p hpm hpb).trans hψ.le
    obtain ⟨c, -, hc'⟩ := (isCompact_closedBall (0 : ℂ) _).ultrafilter_le_nhds
      (u.map fun ψ : Pts B => ψ.hom b)
      (by rw [Ultrafilter.coe_map, Filter.le_principal_iff]; exact hev)
    rw [Ultrafilter.coe_map] at hc'
    exact ⟨c, hc'⟩
  choose F hF using hR
  have huniq : ∀ {b : B} {c : ℂ},
      Filter.Tendsto (fun ψ : Pts B => ψ.hom b) (u : Filter (Pts B)) (nhds c) → F b = c :=
    fun h => tendsto_nhds_unique (hF _) h
  let ψs : Pts B :=
    ({ toFun := F
       map_one' := huniq (by simp only [map_one]; exact tendsto_const_nhds)
       map_mul' := fun b b' => huniq (by simp only [map_mul]; exact (hF b).mul (hF b'))
       map_zero' := huniq (by simp only [map_zero]; exact tendsto_const_nhds)
       map_add' := fun b b' => huniq (by simp only [map_add]; exact (hF b).add (hF b'))
       commutes' := fun c => huniq (by simp only [AlgHom.commutes]; exact tendsto_const_nhds) } :
      B →ₐ[ℂ] ℂ)
  refine ⟨ψs, ?_, ?_⟩
  · apply AlgHom.ext
    intro a
    show F (algebraMap A B a) = φ0.hom a
    exact huniq (((Pts.continuous_eval a).tendsto φ0).comp hu)
  · have : Filter.Tendsto id (u : Filter (Pts B)) (nhds ψs) := by
      rw [isInducing_pts_hom.tendsto_nhds_iff, tendsto_pi_nhds]
      intro b
      exact hF b
    rwa [Filter.Tendsto, Filter.map_id] at this

theorem exists_isOpen_preimage_pts_res_subset [Algebra.IsIntegral A B] (φ0 : Pts A) (W : Set (Pts B)) (hW : IsOpen W)
    (hF : ∀ ψ : Pts B, Pts.res ψ = φ0 → ψ ∈ W) :
    ∃ U : Set (Pts A), IsOpen U ∧ φ0 ∈ U ∧ ∀ ψ : Pts B, Pts.res ψ ∈ U → ψ ∈ W := by
  have hmem : W ∈ Filter.comap (Pts.res : Pts B → Pts A) (nhds φ0) := by
    rw [Filter.mem_iff_inf_principal_compl]
    by_contra hne
    haveI : (Filter.comap (Pts.res : Pts B → Pts A) (nhds φ0) ⊓ Filter.principal Wᶜ).NeBot := ⟨hne⟩
    let u := Ultrafilter.of (Filter.comap (Pts.res : Pts B → Pts A) (nhds φ0) ⊓ Filter.principal Wᶜ)
    have hle : (u : Filter (Pts B)) ≤
        Filter.comap (Pts.res : Pts B → Pts A) (nhds φ0) ⊓ Filter.principal Wᶜ := Ultrafilter.of_le _
    obtain ⟨ψ, hψ, hψu⟩ := exists_le_nhds_of_tendsto_pts_res u φ0 (Filter.tendsto_comap.mono_left (hle.trans inf_le_left))
    have h1 : W ∈ (u : Filter (Pts B)) := hψu (hW.mem_nhds (hF ψ hψ))
    have h2 : Wᶜ ∈ (u : Filter (Pts B)) :=
      hle (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    have h3 := Filter.inter_mem h1 h2
    rw [Set.inter_compl_self] at h3
    exact u.empty_notMem h3
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.1 hmem
  obtain ⟨U, hUV, hUo, hU0⟩ := mem_nhds_iff.1 hV
  exact ⟨U, hUo, hU0, fun ψ hψ => hVW (hUV hψ)⟩

theorem fibre_compact [Algebra.IsIntegral A B] (φ0 : Pts A) :
    IsCompact ((Pts.res : Pts B → Pts A) ⁻¹' {φ0}) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  have ht : Filter.Tendsto (Pts.res : Pts B → Pts A) (u : Filter (Pts B)) (nhds φ0) := by
    have : Filter.Tendsto (Pts.res : Pts B → Pts A) (u : Filter (Pts B)) (pure φ0) :=
      Filter.tendsto_pure.2 (by filter_upwards [Filter.le_principal_iff.1 hu] with ψ hψ using hψ)
    exact this.mono_right (pure_le_nhds φ0)
  obtain ⟨ψ, hψ, h⟩ := exists_le_nhds_of_tendsto_pts_res u φ0 ht
  exact ⟨ψ, hψ, h⟩

theorem t2Space_points : T2Space (Pts B) :=
  (Topology.IsEmbedding.mk isInducing_pts_hom (fun ψ ψ' h => AlgHom.ext fun b => congrFun h b)).t2Space

theorem finite_fibre_pts_res [Algebra.Etale A B] [Module.Finite A B] (φ0 : Pts A) :
    ((Pts.res : Pts B → Pts A) ⁻¹' {φ0}).Finite := by
  have hK := fibre_compact (A := A) (B := B) φ0
  have hW : ∀ ψ : Pts B, ∃ W : Set (Pts B), IsOpen W ∧ ψ ∈ W ∧
      ∀ ψ1 ∈ W, ∀ ψ2 ∈ W, (Pts.res ψ1 : Pts A) = Pts.res ψ2 → ψ1 = ψ2 := by
    intro ψ
    obtain ⟨W, hWo, hψ, U, -, σ, -, hWσ, -⟩ := exists_local_inverse_pts_res (A := A) ψ
    refine ⟨W, hWo, hψ, fun ψ1 h1 ψ2 h2 he => ?_⟩
    rw [← (hWσ ψ1 h1).2, ← (hWσ ψ2 h2).2, he]
  choose W hWo hψW hWinj using hW
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover W (fun ψ _ => (hWo ψ).mem_nhds (hψW ψ))
  refine t.finite_toSet.subset fun ψ hψ => ?_
  have h1 := hcov hψ
  simp only [Set.mem_iUnion] at h1
  obtain ⟨x, hx, hψx⟩ := h1
  have hxF := ht x hx
  have hψ' : (Pts.res ψ : Pts A) = φ0 := hψ
  have hx' : (Pts.res x : Pts A) = φ0 := hxF
  have : ψ = x := hWinj x ψ hψx x (hψW x) (by rw [hψ', hx'])
  rw [this]
  exact hx

theorem isCoveringMap_pts_res [Algebra.Etale A B] [Module.Finite A B] :
    IsCoveringMap (Pts.res : Pts B → Pts A) := by
  haveI : T2Space (Pts B) := t2Space_points
  intro φ0
  have hFfin := finite_fibre_pts_res (A := A) (B := B) φ0
  have hFres : ∀ q ∈ (Pts.res : Pts B → Pts A) ⁻¹' {φ0}, (Pts.res q : Pts A) = φ0 := fun q hq => hq
  choose W hWo hψW U hUo σ hσc hWσ hUσ using fun ψ : Pts B => exists_local_inverse_pts_res (A := A) ψ
  obtain ⟨O, hO, hOdisj⟩ := hFfin.t2_separation
  have hSo : ∀ q, IsOpen (W q ∩ O q) := fun q => (hWo q).inter (hO q).2
  have hU'o : ∀ q, IsOpen (U q ∩ σ q ⁻¹' O q) := fun q =>
    (hσc q).isOpen_inter_preimage (hUo q) (hO q).2
  obtain ⟨Up, hUpo, hφ0Up, hUp⟩ := exists_isOpen_preimage_pts_res_subset φ0
    (⋃ q ∈ (Pts.res : Pts B → Pts A) ⁻¹' {φ0}, (W q ∩ O q)) (isOpen_biUnion fun q _ => hSo q)
    (fun ψ hψ => Set.mem_biUnion hψ ⟨hψW ψ, (hO ψ).1⟩)
  let Uf : Set (Pts A) := Up ∩ ⋂ q ∈ (Pts.res : Pts B → Pts A) ⁻¹' {φ0}, (U q ∩ σ q ⁻¹' O q)
  have hUfo : IsOpen Uf := hUpo.inter (hFfin.isOpen_biInter fun q _ => hU'o q)
  have hUfU : ∀ φ ∈ Uf, ∀ q ∈ (Pts.res : Pts B → Pts A) ⁻¹' {φ0}, φ ∈ U q ∧ σ q φ ∈ O q :=
    fun φ hφ q hq => Set.mem_iInter₂.1 hφ.2 q hq
  have hφ0Uf : φ0 ∈ Uf := by
    refine ⟨hφ0Up, Set.mem_iInter₂.2 fun q hq => ⟨?_, ?_⟩⟩
    · rw [← hFres q hq]
      exact ((hWσ q) q (hψW q)).1
    · show σ q φ0 ∈ O q
      rw [← hFres q hq, ((hWσ q) q (hψW q)).2]
      exact (hO q).1
  have hcov : ∀ ψ : Pts B, Pts.res ψ ∈ Uf →
      ∃ q : ((Pts.res : Pts B → Pts A) ⁻¹' {φ0}), ψ ∈ W q ∩ O q := by
    intro ψ hψ
    have := hUp ψ hψ.1
    simp only [Set.mem_iUnion] at this
    obtain ⟨q, hq, h⟩ := this
    exact ⟨⟨q, hq⟩, h⟩
  choose qf hqf using hcov
  have huniq : ∀ (ψ : Pts B) (q q' : ((Pts.res : Pts B → Pts A) ⁻¹' {φ0})),
      ψ ∈ O q → ψ ∈ O q' → q = q' := by
    intro ψ q q' h h'
    by_contra hne
    have hne' : (q : Pts B) ≠ q' := fun h2 => hne (Subtype.ext h2)
    exact Set.disjoint_left.1 (hOdisj q.2 q'.2 hne') h h'
  haveI : Finite ((Pts.res : Pts B → Pts A) ⁻¹' {φ0}) := hFfin.to_subtype
  let en := Finite.equivFin ((Pts.res : Pts B → Pts A) ⁻¹' {φ0})
  have hinv : ∀ (p : Uf × Fin (Nat.card ((Pts.res : Pts B → Pts A) ⁻¹' {φ0}))),
      Pts.res (σ (en.symm p.2) p.1.1) ∈ Uf := by
    intro p
    rw [(hUσ _ _ (hUfU p.1.1 p.1.2 _ (en.symm p.2).2).1).2]
    exact p.1.2
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := Fin (Nat.card ((Pts.res : Pts B → Pts A) ⁻¹' {φ0})))
  refine ⟨inferInstance, Uf, hφ0Uf, hUfo, hUfo.preimage Pts.continuous_res, ?_⟩
  refine ⟨{ toFun := fun ψ => (⟨Pts.res ψ.1, ψ.2⟩, en (qf ψ.1 ψ.2))
            invFun := fun p => ⟨σ (en.symm p.2) p.1.1, hinv p⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun ψ => rfl⟩
  · intro ψ
    apply Subtype.ext
    show σ (en.symm (en (qf ψ.1 ψ.2))) (Pts.res ψ.1) = ψ.1
    rw [Equiv.symm_apply_apply]
    exact ((hWσ _) _ (hqf ψ.1 ψ.2).1).2
  · rintro ⟨φ, i⟩
    have h1 := hUfU φ.1 φ.2 _ (en.symm i).2
    have h2 : Pts.res (σ (en.symm i) φ.1) = φ.1 := (hUσ _ _ h1.1).2
    refine Prod.ext (Subtype.ext h2) ?_
    show en (qf (σ (en.symm i) φ.1) (hinv (φ, i))) = i
    rw [huniq _ _ _ (hqf _ _).2 h1.2, Equiv.apply_symm_apply]
  · refine Continuous.prodMk ((Pts.continuous_res.comp continuous_subtype_val).subtype_mk _) ?_
    rw [continuous_discrete_rng]
    intro i
    have hset : (fun ψ : ((Pts.res : Pts B → Pts A) ⁻¹' Uf) => en (qf ψ.1 ψ.2)) ⁻¹' {i} =
        {ψ | ψ.1 ∈ O (en.symm i)} := by
      ext ψ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        rw [← h, Equiv.symm_apply_apply]
        exact (hqf ψ.1 ψ.2).2
      · intro h
        rw [huniq _ _ _ (hqf ψ.1 ψ.2).2 h, Equiv.apply_symm_apply]
    rw [hset]
    exact (hO _).2.preimage continuous_subtype_val
  · rw [continuous_prod_of_discrete_right]
    intro i
    exact ((hσc _).comp_continuous continuous_subtype_val
      (fun φ => (hUfU φ.1 φ.2 _ (en.symm i).2).1)).subtype_mk _

end NonPolarizableAndCovers

end
