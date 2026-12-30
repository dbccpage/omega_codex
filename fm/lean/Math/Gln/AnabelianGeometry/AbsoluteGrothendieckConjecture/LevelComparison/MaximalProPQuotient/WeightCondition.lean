import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.ProPResidual

namespace AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
variable (p : ℕ) [Fact p.Prime]
theorem isOpen_map_of_continuous_surjective {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (φ : G →* H) (hc : Continuous φ)
    (hs : Function.Surjective φ) {A : Subgroup G} (hA : IsOpen (A : Set G)) : IsOpen (A.map φ : Set H) := by
  have : Finite (G ⧸ A) := A.quotient_finite_of_isOpen hA
  have : (A.map φ).FiniteIndex := ⟨fun h => A.index_ne_zero_of_finite (zero_dvd_iff.1 (h ▸ A.index_map_dvd hs))⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (((A.isClosed_of_isOpen hA).isCompact.image hc).isClosed)

theorem padicComplex_hom_eq_zero_of_mem_proPResidual {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {N V : Subgroup F}
    (hN : IsClosed (N : Set F)) (hV : IsOpen (V : Set F)) (k : ℕ) (h : ∀ g ∈ N, g ^ p ^ k ∈ V) (ψ : V → ℂ_[p])
    (hψ : isContinuousHomToCp p V ψ) (v : V) (hv : (v : F) ∈ Op p N) : ψ v = 0 := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  let χ : V →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd (ψ v)) fun a b => by
    rw [hψ.2]; rfl
  obtain ⟨C, hC⟩ := (isCompact_range hψ.1).isBounded.exists_norm_le
  by_contra h0
  have hε : 0 < ‖ψ v‖ := norm_pos_iff.2 h0
  let M : Subgroup V :=
    { carrier := {w | ‖ψ w‖ < ‖ψ v‖}
      one_mem' := by
        have : ψ 1 = 0 := map_one χ
        simpa [this] using h0
      mul_mem' := fun {a b} ha hb => by
        change ‖ψ (a * b)‖ < _
        rw [hψ.2]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      inv_mem' := fun {a} ha => by
        have : ψ a⁻¹ = - ψ a := map_inv χ a
        change ‖ψ a⁻¹‖ < _
        rwa [this, norm_neg] }
  have hM : IsOpen (M : Set V) := isOpen_lt hψ.1.norm continuous_const
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < |C| + 1 by positivity)) hp
  obtain ⟨w, hw, e⟩ := proPResidual_le_of_pow_mem (p := p) (M := M.map V.subtype) hN
    ((hV.isOpenEmbedding_subtypeVal.isOpenMap _ hM).preimage continuous_subtype_val) (k + c) (fun g hg =>
      ⟨⟨_, h g hg⟩ ^ p ^ c, by
        have e1 : ψ (⟨_, h g hg⟩ ^ p ^ c) = (p ^ c) • ψ ⟨_, h g hg⟩ := map_pow χ _ _
        change ‖ψ _‖ < _
        rw [e1, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
        rw [lt_div_iff₀ (by positivity)] at hc
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hc
        exact ((hC _ ⟨_, rfl⟩).trans (le_abs_self C)).trans (by linarith), by simp [pow_add, pow_mul]⟩) hv
  rw [show w = v from Subtype.ext e] at hw
  exact lt_irrefl ‖ψ v‖ hw

theorem WE_of_proP_quotient {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1]
    [CompactSpace E1] [T2Space E1] [TotallyDisconnectedSpace E1] {π1 : E1 →* Γ1} {N : Subgroup π.ker} {EU : Subgroup E}
    {Q : EU →* E1} {q : N →* π1.ker} (hπ : Continuous π) (hN : IsOpen (N : Set π.ker)) (hQ : Quo p π N EU π1 Q q)
    (hP : ProP p π1.ker) (k : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π1 := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hQ
  have := TowerChain.as_cpt p hπ
  have := TowerChain.as_cpt p q4
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen q1).isCompact
  intro V hV f hf
  let V0 : Subgroup π.ker := (V.comap q).map N.subtype
  have hV0 : IsOpen (V0 : Set π.ker) := hN.isOpenEmbedding_subtypeVal.isOpenMap _ (hV.preimage q10.1)
  have : CompactSpace V0 := isCompact_iff_compactSpace.1 (V0.isClosed_of_isOpen hV0).isCompact
  have hle : V0 ≤ N := Subgroup.map_subtype_le _
  let r : V0 →* V := (q.comp (Subgroup.inclusion hle)).codRestrict V fun v => by
    obtain ⟨_, w, hw, rfl⟩ := v; exact hw
  have hr : Continuous r := (q10.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hs : Function.Surjective r := fun v => by
    obtain ⟨u, hu⟩ := q10.2.1 v
    exact ⟨⟨u, u, by change q u ∈ V; rw [hu]; exact v.2, rfl⟩, Subtype.ext hu⟩
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV V.one_mem
  obtain ⟨a, ha⟩ := hP W.toSubgroup W.isOpen W.isNormal'
  have hWn := W.isNormal'
  have hpw : ∀ g ∈ N, g ^ p ^ a ∈ V0 := fun g hg => ⟨⟨g, hg⟩ ^ p ^ a, by
    change q _ ∈ V
    rw [map_pow, ← ha]
    exact hW (W.toSubgroup.pow_index_mem _), rfl⟩
  have h1 := k V0 hV0 (f ∘ r) ⟨hf.1.comp hr, fun u v => by rw [Function.comp_apply, map_mul, hf.2]; rfl⟩
  let L := LinearMap.funLeft ℂ_[p] ℂ_[p] r
  have hL : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ hs
  refine (Submodule.apply_mem_span_image_iff_mem_span hL).1 (Submodule.span_mono ?_ h1)
  rintro ψ ⟨p1, κ, U, p2, p3, p4⟩
  have e0 : ∀ v w : V0, r v = r w → ψ v = ψ w := fun v w h => by
    have h2 := padicComplex_hom_eq_zero_of_mem_proPResidual p (N.isClosed_of_isOpen hN) hV0 a hpw ψ p1 (w⁻¹ * v)
      ((mem_proPResidual_iff_map_eq_one q10 (Subgroup.inclusion hle (w⁻¹ * v))).2 (by
        have : r (w⁻¹ * v) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
        exact congrArg Subtype.val this))
    rw [← mul_inv_cancel_left w v, p1.2, h2, add_zero]
  have e1 : ∀ v : V0, ψ (Function.surjInv hs (r v)) = ψ v := fun v => e0 _ _ (Function.surjInv_eq hs _)
  refine ⟨ψ ∘ Function.surjInv hs, ⟨⟨?_, fun u v => ?_⟩, κ, (U.subgroupOf EU).map Q, p2,
    isOpen_map_of_continuous_surjective Q q6 q7 (p3.preimage continuous_subtype_val), ?_⟩, funext e1⟩
  · rw [(hr.isClosedMap.isQuotientMap hr hs).continuous_iff]
    exact p1.1.congr fun v => (e1 v).symm
  · obtain ⟨u, rfl⟩ := hs u
    obtain ⟨v, rfl⟩ := hs v
    simp only [Function.comp_apply, ← map_mul, e1, p1.2]
  · rintro _ ⟨e, he, rfl⟩ u y hy
    obtain ⟨u, rfl⟩ := hs u
    obtain ⟨t1, t2⟩ := p4 e he u (MulAut.conjNormal (e : E) (u : π.ker)) rfl
    let u0 : EU := ⟨((u : π.ker) : E), (q2 _).2 (hle u.2)⟩
    have e2 : (r ⟨_, t1⟩ : π1.ker) = y := Subtype.ext (by
      rw [hy, show (((r u : V) : π1.ker) : E1) = Q u0 from (q9 ⟨_, hle u.2⟩ u0 rfl).symm, ← map_inv, ← map_mul, ← map_mul]
      exact (q9 ⟨_, hle t1⟩ _ rfl).symm)
    subst e2
    refine ⟨(r _).2, ?_⟩
    rw [q8]
    simp only [Function.comp_apply, Subtype.coe_eta, e1]
    exact t2

end
end AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
