import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.FreeProPInjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal.VertexGroupInjectivity₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D]

theorem projective_of_isClosed_of_not_isOpen {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (G : Subgroup F) (hc : IsClosed (G : Set F)) (ho : ¬ IsOpen (G : Set F)) : PuncturedLineInertia.Proj p G := by
  intro P Q _ _ q hq t ht
  obtain ⟨hf, hp, hs, hz, hk⟩ := hq
  obtain ⟨z, hz1⟩ := (isCyclic_of_prime_card hk).exists_generator
  have e : Subgroup.zpowers (z : P) = q.ker := by
    refine le_antisymm ((Subgroup.zpowers_le_of_mem z.2)) fun x hx => ?_
    obtain ⟨n, hn⟩ := hz1 ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  have : (Subgroup.zpowers (z : P)).Normal := by rw [e]; infer_instance
  let φ := QuotientGroup.liftEquiv _ hs e
  obtain ⟨s, s1, s2⟩ := ProPTreeDecomposition.FreeFundamentalGroup.exists_central_lift_of_infinite_index p hP hS G hc ho hp (z : P) (Subgroup.mem_center_iff.1 (hz z.2))
    (by rw [← hk]; exact congrArg Subtype.val (pow_card_eq_one' (x := z)))
    (φ.symm.toMonoidHom.comp t) (ht.comp φ.symm)
  refine ⟨s, s1, fun y => ?_⟩
  exact (congrArg φ (s2 y)).trans (φ.apply_symm_apply _)

theorem not_isOpen_range_of_rank_lt {g m : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g a b)
    {x : Fin m → (⊤ : Subgroup D)} (hx : FreeSys p ⊤ m x) (hm : m < 2 * g) (i : D →* F) (hi : Continuous i) :
    ¬ IsOpen (i.range : Set F) := by
  classical
  intro ho
  obtain ⟨π, h1, h2, -⟩ := exists_dual_homs p (gen_of_surf p hS)
  let N : (Fin g ⊕ Fin g → ℤ_[p]) →ₗ[ℤ_[p]] (Fin m → ℤ_[p]) :=
    { toFun := fun c j => ∑ s, c s * π s (i (x j))
      map_add' := fun c c' => funext fun j => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun u c => funext fun j => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hN : ¬ Function.Injective N := fun h => by
    have := LinearMap.finrank_le_finrank_of_injective h
    simp at this
    omega
  rw [injective_iff_map_eq_zero] at hN
  push Not at hN
  obtain ⟨c, hc, hc0⟩ := hN
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hc0
  have hl := isHom_comb p π h1 c
  have hk := isHom_ext_of_isAbelianPPowerBasis p (gen_of_free p hx) (lam := fun d => ∑ s, c s * π s (i d)) (lam' := fun _ => 0)
    ⟨hl.1.comp hi.continuousOn fun _ _ => trivial, fun d _ d' _ => by
      simp only [map_mul]
      exact hl.2 _ trivial _ trivial⟩ ⟨continuousOn_const, fun _ _ _ _ => (add_zero _).symm⟩ (congrFun hc)
  have := Subgroup.quotient_finite_of_isOpen _ ho
  obtain ⟨n, hn, -, d, hd⟩ := i.range.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite
    (Sum.elim a b s : (⊤ : Subgroup F))
  have h3 := isHom_map_pow₂ p hl (x := (Sum.elim a b s : (⊤ : Subgroup F))) trivial n
  rw [← hd] at h3
  have h4 := (hk d trivial).symm.trans h3
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h4
  rcases mul_eq_zero.1 h4.symm with h | h
  · exact hn.ne' (Nat.cast_eq_zero.1 h)
  · exact hs h

theorem injective_of_projective_range (hPD : ProP p D) (hD : IsFreeProP p (⊤ : Subgroup D))
    (i : D →* F) (hi : Continuous i) (hF : PuncturedLineInertia.Proj p i.range)
    (hk : ∀ χ : D →* Multiplicative (ZMod p), IsLocallyConstant χ → ∀ d, i d = 1 → χ d = 1) :
    Function.Injective i := by
  classical
  obtain ⟨m, a, ha⟩ := hD
  let r := i.rangeRestrict
  have hr : Continuous r := hi.subtype_mk _
  have hrs : Function.Surjective r := i.rangeRestrict_surjective
  let j : (⊤ : Subgroup D) →* D := Subgroup.subtype _
  have hj : Continuous j := continuous_subtype_val
  have hG := PuncturedLineInertia.ProPGroups.projective_freeness_holds p i.range m (fun l => r (a l)) hF (fun χ hχ h1 => by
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
end AbsoluteGrothendieck.ClosedProPSurfaceNodal.VertexGroupInjectivity₂
