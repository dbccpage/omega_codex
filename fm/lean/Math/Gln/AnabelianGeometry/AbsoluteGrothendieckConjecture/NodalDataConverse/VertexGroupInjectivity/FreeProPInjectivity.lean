import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.ClosedSubgroupsProjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.FiniteLevels

namespace AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D]

theorem injective_of_characters_kill_ker (hP : ProP p F) (hF : IsFreeProP p (⊤ : Subgroup F)) (hPD : ProP p D) (hD : IsFreeProP p (⊤ : Subgroup D))
    (i : D →* F) (hi : Continuous i)
    (hk : ∀ χ : D →* Multiplicative (ZMod p), IsLocallyConstant χ → ∀ d, i d = 1 → χ d = 1) :
    Function.Injective i := by
  classical
  obtain ⟨m, a, ha⟩ := hD
  let r := i.rangeRestrict
  have hr : Continuous r := hi.subtype_mk _
  have hrs : Function.Surjective r := i.rangeRestrict_surjective
  let j : (⊤ : Subgroup D) →* D := Subgroup.subtype _
  have hj : Continuous j := continuous_subtype_val
  have hG := PuncturedLineInertia.ProPGroups.projective_freeness_holds p i.range m (fun l => r (a l)) (projective_subgroup_of_freeProP hP hF _) (fun χ hχ h1 => by
    have e := (ha _ (PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ p) fun _ => 1).unique (y₁ := χ.comp (r.comp j)) (y₂ := 1)
      ⟨hχ.comp_continuous (hr.comp hj), h1⟩ ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
    ext y
    obtain ⟨d, rfl⟩ := hrs y
    exact congrArg _ (DFunLike.congr_fun e ⟨d, trivial⟩)) (fun l => by
    obtain ⟨χ, ⟨h1, h2⟩, -⟩ := ha _ (PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ p) fun l' => Multiplicative.ofAdd (if l' = l then 1 else 0)
    let χ' := χ.comp (Subgroup.topEquiv.symm.toMonoidHom)
    have h3 : IsLocallyConstant χ' := PuncturedLineInertia.ProPGroups.lc_top χ h1
    have h4 : r.ker ≤ χ'.ker := fun d hd => hk χ' h3 d (congrArg Subtype.val hd)
    let ψ := r.liftOfRightInverse (Function.surjInv hrs) (Function.rightInverse_surjInv hrs) ⟨χ', h4⟩
    have h5 : ∀ d, ψ (r d) = χ' d := fun d => r.liftOfRightInverse_comp_apply _ _ _ d
    refine ⟨ψ, fun s => ?_, fun l' => (h5 _).trans (h2 l')⟩
    rw [← (hr.isClosedMap.isQuotientMap hr hrs).isOpen_preimage]
    have : r ⁻¹' (ψ ⁻¹' s) = χ' ⁻¹' s := by ext d; simp [h5]
    rw [this]
    exact h3 s)
  rw [injective_iff_map_eq_one]
  intro d hd
  by_contra hne
  obtain ⟨N, hNo, hNn, hdN⟩ := ProcyclicUniformWeights.MalnormalProcyclic.exists_open_normal_not_mem_of_ne_one hne
  obtain ⟨hfin, hQ⟩ := ProcyclicUniformWeights.MalnormalProcyclic.finite_and_isPGroup_quotient p hPD N hNo hNn
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := hG _ hQ fun l => QuotientGroup.mk' N (a l)
  let s' := s.comp (Subgroup.topEquiv.symm.toMonoidHom)
  have h3 : IsLocallyConstant s' := PuncturedLineInertia.ProPGroups.lc_top s s1
  have h4 : IsLocallyConstant (QuotientGroup.mk' N) :=
    PuncturedLineInertia.ProPGroups.isLocallyConstant_of_open_le_ker _ N hNo fun k hk => (QuotientGroup.eq_one_iff k).2 hk
  have e := (ha _ hQ fun l => QuotientGroup.mk' N (a l)).unique (y₁ := s'.comp (r.comp j))
    (y₂ := (QuotientGroup.mk' N).comp j) ⟨h3.comp_continuous (hr.comp hj), s2⟩ ⟨h4.comp_continuous hj, fun _ => rfl⟩
  have e2 : s' (r d) = QuotientGroup.mk' N d := DFunLike.congr_fun e ⟨d, trivial⟩
  rw [show r d = 1 from Subtype.ext hd, map_one] at e2
  exact hdN ((QuotientGroup.eq_one_iff d).1 e2.symm)

end
end AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
