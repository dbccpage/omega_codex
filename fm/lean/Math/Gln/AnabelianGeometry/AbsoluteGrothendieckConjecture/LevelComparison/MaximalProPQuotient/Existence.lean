import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.Uniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.CyclotomicMarking

namespace AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
variable (p : ℕ) [Fact p.Prime]
theorem finiteOrbit_iff_of_proP_quotient {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1]
    [CompactSpace E1] [T2Space E1] [TotallyDisconnectedSpace E1] {π1 : E1 →* Γ1} {N : Subgroup π.ker} {EU : Subgroup E}
    {Q : EU →* E1} {q : N →* π1.ker} (hUp : Up_Cut) (hπ : Continuous π) (hN : IsOpen (N : Set π.ker))
    (hle : EU ≤ ExtensionNormaliser π N) (hQ : Quo p π N EU π1 Q q) (z : π1.ker) : HasFiniteNormaliserOrbit π q z ↔ HasFiniteConjClassOrbit π1 z := by
  classical
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
  have := TowerChain.as_cpt p hπ
  have := TowerChain.as_cpt p q4
  have hc : ∀ (e : EU) (u u' : N), (u' : π.ker) = MulAut.conjNormal (e : E) (u : π.ker) →
      (q u' : E1) = Q e * q u * (Q e)⁻¹ := fun e u u' h => by
    let u0 : EU := ⟨((u : π.ker) : E), (q2 _).2 u.2⟩
    rw [← q9 u' (e * u0 * e⁻¹) (by rw [h]; rfl), ← q9 u u0 rfl, map_mul, map_mul, map_inv]
  have hk : ∀ e ∈ ExtensionNormaliser π N, ∀ f : π.ker, MulAut.conjNormal e f ∈ N ↔ f ∈ N := fun e he f => by
    rw [← conjNormal_mem_cE_iff π e (X := N) (a := f), (mem_extNormaliser_iff_conj_eq π).1 he]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, fun γ c' h => ?_⟩
    obtain ⟨e, rfl⟩ := q7 γ
    obtain ⟨u, rfl⟩ := q10.2.1 z
    have h1 := hS e (hle e.2) u ⟨_, (hk e (hle e.2) u).2 u.2⟩ rfl rfl
    rwa [show q ⟨_, (hk e (hle e.2) u).2 u.2⟩ = c' from Subtype.ext ((hc e u _ rfl).trans h.symm)] at h1
  · rintro ⟨S, hS⟩
    obtain ⟨-, -, -, u4, -⟩ := (hUp p π.ker N hN).2 π1.ker q q10
    choose κ k1 k2 using fun e : ExtensionNormaliser π N => u4 (MulAut.conjNormal (e : E)) (TowerChain.as_cont p π _) (hk e e.2)
    have : Finite (E ⧸ EU) := EU.quotient_finite_of_isOpen q1
    have : EU.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have := Fintype.ofFinite (ExtensionNormaliser π N ⧸ EU.subgroupOf (ExtensionNormaliser π N))
    refine ⟨Finset.univ.biUnion fun c : ExtensionNormaliser π N ⧸ EU.subgroupOf (ExtensionNormaliser π N) => S.image (κ c.out), fun e he u u' h1 h2 => ?_⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (EU.subgroupOf (ExtensionNormaliser π N)) ⟨e, he⟩
    let w' : EU := ⟨((w : ExtensionNormaliser π N) : E), w.2⟩
    have h3 := (hk _ (hle (w'⁻¹).2) u).2 u.2
    obtain ⟨s, s1, s2⟩ := hS (Q w'⁻¹) (q ⟨_, h3⟩) (h1 ▸ hc w'⁻¹ u _ rfl)
    refine ⟨_, Finset.mem_biUnion.2 ⟨((⟨e, he⟩ : ExtensionNormaliser π N) : _ ⧸ _), Finset.mem_univ _, Finset.mem_image_of_mem _ s1⟩, ?_⟩
    rw [hw, k2 (⟨e, he⟩ * w) ⟨_, h3⟩ u' (by
      rw [h2]
      refine Subtype.ext ?_
      simp [w', mul_assoc])]
    exact conjProcyclic_map_mulEquiv (κ _) (k1 _) s2

theorem maximalProPQuotient_exists_of_type (hUp : Up_Cut) (hT : OpenSubgroupProPQuotientType p) (hZ : PuncturedLineInertia.ProPPadicPowers p) : Quo_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x ⟨hΓ, hπ, hs, h1, h3, hP, hMk, hW⟩ N hN
  have := TowerChain.as_cpt p hπ
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  obtain ⟨⟨F1, _, _, _, _, _, _, q0, hq0⟩, ⟨n1, cb, tb0, hL0⟩, t3⟩ := hT π.ker g n α β x N h1 h3 hP hN
  obtain ⟨hpro0, g1, α0, β0, y0, u, hL, hI0, hM0, -⟩ := t3 F1 q0 n1 cb tb0 hq0 hL0
  set tb : Fin n1 → π.ker := fun b => (u b : π.ker) * tb0 b
  let v : Fin n1 → N := fun b => ⟨cu N (tb b) (x (cb b)), cu_mem_of_isOpen hN _ _⟩
  have hv : ∀ b : Fin n1, q0 (v b) = y0 b := fun b => hI0 b _ rfl
  let K : Fin n1 → Set π.ker := fun b => Subtype.val '' (q0 ⁻¹' ((fun a : F1 × F1 => a.1 * a.2 * a.1⁻¹) ''
    (Set.univ ×ˢ (Cyc (y0 b) : Set F1))))
  have hK : ∀ b : Fin n1, IsClosed (K b) := fun b =>
    ((((isCompact_univ.prod (Subgroup.isClosed_topologicalClosure _).isCompact).image (by fun_prop)).isClosed.preimage
      hq0.1).isCompact.image continuous_subtype_val).isClosed
  have mK : ∀ (b : Fin n1) (w : N) (t : F1), q0 w ∈ Cyc (t * y0 b * t⁻¹) → (w : π.ker) ∈ K b := fun b w t h =>
    ⟨w, ⟨(t, _), ⟨trivial, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 h⟩, by simp [mul_assoc]⟩, rfl⟩
  let C : Set E := ⋃ b : Fin n1, ⋃ b' : Fin n1, ⋃ _ : b' ≠ b, {e : E | MulAut.conjNormal e (v b : π.ker) ∈ K b'}
  have hC : IsClosed C := by
    refine isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun b' => isClosed_iUnion_of_finite fun _ =>
      (hK b').preimage (continuous_induced_rng.2 ?_)
    change Continuous fun e : E => e * ((v b : π.ker) : E) * e⁻¹
    fun_prop
  obtain ⟨Ω, hΩ, eΩ⟩ := isOpen_induced_iff.1 hN
  obtain ⟨W0, hW0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hΩ.inter hC.isOpen_compl) ⟨by
      change (1 : π.ker) ∈ Subtype.val ⁻¹' Ω
      rw [eΩ]; exact N.one_mem, by
    simp only [C, Set.mem_compl_iff, Set.mem_iUnion]
    rintro ⟨b, b', hb, w, ⟨⟨t, c⟩, ⟨-, hc⟩, h⟩, e⟩
    rw [show w = v b from Subtype.ext (by simpa using e), hv] at h
    refine hb (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hpro0 hM0 b' b t 1 _ (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp hpro0 hM0 b).1
      ((mem_cyc_conj_iff_conj_mem_cyc _ _ _).2 ?_) (by simpa using self_mem_procyclic _)).1
    rw [← show t * c * t⁻¹ = y0 b from h]
    simpa [mul_assoc] using hc⟩
  have := W0.isNormal'
  have hWN : ∀ f : π.ker, (f : E) ∈ W0.toSubgroup → f ∈ N := fun f hf => by
    change f ∈ (N : Set π.ker)
    rw [← eΩ]; exact (hW0 hf).1
  refine ⟨Subgroup.isOpen_mono (normal_le_extensionNormaliser p hWN) W0.isOpen, ?_⟩
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hle, hQ, hd⟩ := exists_proP_quotient_extension p hΓ hπ hs hN W0.toSubgroup W0.isOpen hWN
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := id hQ
  have := TowerChain.as_cpt p q4
  obtain ⟨φ, f1, f2, f3⟩ := exists_mulEquiv_maximalProPQuotient p hN q10 hq0
  have hpro := ((hUp p π.ker N hN).2 π1.ker q q10).1
  have hI : Img x q cb tb fun b => φ.symm (y0 b) := fun b w hw => (MulEquiv.eq_symm_apply _).2 ((f3 w).trans (hI0 b w hw))
  refine ⟨EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, g1, n1, _, _, _, cb, tb,
    hle, hQ, hL, hI, ⟨q3, q4, q5, hpro, markedSystem_map_symm p φ f1 f2 hM0, fun b => ?_, WE_of_proP_quotient p hπ hN hQ hpro hW⟩,
    finiteOrbit_iff_of_proP_quotient p hUp hπ hN hle hQ⟩
  obtain ⟨uu, hu1, hu2⟩ := hZ π1.ker (φ.symm (y0 b)) hpro
  refine ⟨uu, hu1, hu2, fun h => ?_⟩
  obtain ⟨e, rfl⟩ := q7 h
  have hk : ∀ e ∈ ExtensionNormaliser π N, ∀ f ∈ N, MulAut.conjNormal e f ∈ N := fun e he f hf => by
    rw [← (mem_extNormaliser_iff_conj_eq π).1 he, conjNormal_mem_cE_iff]; exact hf
  have hκ : ∀ w w' : N, (w' : π.ker) = MulAut.conjNormal (e : E) (w : π.ker) →
      q w' = MulAut.conjNormal (Q e) (q w) := fun w w' h => Subtype.ext (by
    let u0 : EU := ⟨((w : π.ker) : E), (q2 _).2 w.2⟩
    rw [← q9 w' (e * u0 * e⁻¹) (by rw [h]; rfl), MulAut.conjNormal_apply, ← q9 w u0 rfl, map_mul, map_mul, map_inv])
  obtain ⟨t, ht⟩ := exists_conj_cusp_padicCyclotomicChar p hpro hMk hN q10.1 hL hI (e : E) (MulAut.conjNormal (Q e)) hκ (hk _ (hle e.2)) b
    (fun b' t ht => by
      by_contra hb
      obtain ⟨a, ha, w, hw, e1⟩ := hd e e.2
      refine (hW0 hw).2 ?_
      simp only [C, Set.mem_iUnion]
      have h4 := hk w (normal_le_extensionNormaliser p hWN hw) _ (v b).2
      refine ⟨b, b', hb, mK b' ⟨_, h4⟩ ((q0 ⟨a, ha⟩)⁻¹ * φ t) ?_⟩
      rw [← show q (v b) = φ.symm (y0 b) from hI b (v b) rfl, ← hκ (v b) (⟨a, ha⟩ * ⟨_, h4⟩ * ⟨a, ha⟩⁻¹) (Subtype.ext (by simp [e1, mul_assoc])),
        ← mulEquiv_mem_procyclic_iff φ f1, f3] at ht
      simp only [map_mul, map_inv, φ.apply_symm_apply, mem_cyc_conj_iff_conj_mem_cyc] at ht ⊢
      simpa [mul_assoc] using ht) uu hu1 hu2
  exact ⟨t, by rw [q8]; exact congrArg Subtype.val ht⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
