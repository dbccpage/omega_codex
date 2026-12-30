import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.OpenSubgroupWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem fixesMaxProPUnramifiedOutside_iff₂ {k M : Type} [Field k] [Field M] [Algebra k M] (S : Finset (Place k M)) (γ : ClassGroupPTorsion.GaM M) :
    ClassGroupPTorsion.FixesMaxProPUnramifiedOutside p S γ ↔ FixesMaxProPUnramifiedExtension p S γ :=
  ⟨fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O hV hO δ hδ => h4 V O δ hV ⟨hO, hδ⟩,
    fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O δ hV hδ => h4 V O hV hδ.1 δ hδ.2⟩

theorem as_le (hB : as_B p) (hC : CoreStatement₂ p) : HomologyHodgeTateWeightsLeOne p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n x ha hX U hU
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, -, -, hS, hc, hs, hk, hcont, hσ, -, -⟩ := hX
  have hπ : Grp p S π := ⟨hc, hs, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have hUo : IsOpen ((U.comap π : Subgroup (ClassGroupPTorsion.GaM M)) : Set (ClassGroupPTorsion.GaM M)) := hU.preimage hc
  let L : IntermediateField M (AlgebraicClosure M) := IntermediateField.fixedField (U.comap π)
  have hL : L.fixingSubgroup = U.comap π :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U.comap π, Subgroup.isClosed_of_isOpen _ hUo⟩
  have : FiniteDimensional M L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hL]; exact hUo)
  have : IsScalarTower (Qb p) (RatFunc (Qb p)) L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) M L, IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M L,
      ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M]
  have : FiniteDimensional (RatFunc (Qb p)) L := Module.Finite.trans M L
  have : IsAlgClosure L (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  refine open_subgroup_weights_le_one hB hC hp a ha hπ hcont (fun σ => (hσ σ).1) (fun σ V hV => ?_) (fun σ => (hσ σ).2.2) U hU L fun γ => ?_
  · obtain ⟨c, rfl⟩ := (hS V).1 hV
    exact (hσ σ).2.1 c
  · rw [← Subgroup.mem_comap, ← hL, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h z => h z z.2, fun h z hz => h ⟨z, hz⟩⟩

theorem as_pre_conj {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (h : Pre p α β x) (u : F) :
    Pre p (fun i => u * α i * u⁻¹) (fun i => u * β i * u⁻¹) (fun c => u * x c * u⁻¹) := by
  have hc : ∀ v : F, Continuous (MulAut.conj v).toMonoidHom := fun v =>
    (continuous_const.mul continuous_id).mul continuous_const
  exact as_pre_cap (n := n) (r := 0) (MulAut.conj u).toMonoidHom (hc u) (MulAut.conj u).surjective h (fun c => c.elim0)
    fun P _ _ t _ ht _ => ⟨t.comp (MulAut.conj u⁻¹).toMonoidHom, ht.comp_continuous (hc _), fun y => by
      simp [mul_assoc]⟩

theorem as_curve_conj {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F} {g n : ℕ} {x x' : Fin n → F}
    (h : IsCurve1 p ρ1 x g) (hx : ∀ c : Fin n, IsConj (x c) (x' c)) : IsCurve1 p ρ1 x' g := by
  obtain ⟨M, i1, i2, i3, i4, i5, b, S, π, a, ε, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨M, i1, i2, i3, i4, i5, b, S, π, a, ε, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun c => ?_⟩
  obtain ⟨O, γ, a1, a2, a3, a4⟩ := h10 c
  exact ⟨O, γ, a1, a2, a3.trans (hx c), a4⟩

theorem as_marked {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F}
    {n : ℕ} {x : Fin n → F} (h : Ext p ρ1 ρ x) : IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ isJointlyContinuousAction p H0 F ρ ∧ Marked p ρ x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  let j : H0 → G1 := fun τ => ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (h3 τ).1 τ.2⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨?_, ?_, fun c => ?_⟩
  · have : (H0 : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G1 : Set (padicAbsGaloisGroup p)) := Set.ext h3
    rw [this]
    exact h1.preimage continuous_subtype_val
  · exact (h2.comp ((hj.comp continuous_fst).prodMk continuous_snd)).congr fun q => by
      rw [← h4 q.1 (j q.1) rfl]
      rfl
  · obtain ⟨e, he1, he2, he3⟩ := h5 c
    refine ⟨e, he1, he2, fun τ => ?_⟩
    obtain ⟨t, ht⟩ := he3 (j τ)
    exact ⟨t, by rw [← h4 τ (j τ) rfl]; exact ht⟩

theorem ext_of_act_of_isCurve1 (hI : In p) (hB : as_B p) {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {g n : ℕ} {x : Fin n → F} (ha : Act p ρ1 ρ)
    (hX : IsCurve1 p ρ1 x g) : Ext p ρ1 ρ x := by
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, -, -, hS, hc, hs, hk, hcont, hσ, hε, hν⟩ := hX
  have hπ : Grp p S π := ⟨hc, hs, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩
  have hP := ((hB.grp (Qb p) M (AlgebraicClosure M) S).2.2 F π hπ).1
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, fun c => ?_⟩
  obtain ⟨O, γ, a1, a2, a3, a4⟩ := hν c
  obtain ⟨v, hv⟩ := isConj_iff.1 a3
  obtain ⟨e, he1, he2⟩ := hI.zp F (π γ) hP
  refine ⟨(MulAut.conj v).toMonoidHom.comp e, (continuous_const.mul he1).mul continuous_const, by simp [he2, hv],
    fun σ => ?_⟩
  obtain ⟨h1, h2, T, hT1, hT2⟩ := hσ σ
  obtain ⟨γ', hγ'⟩ := as_conj (M := M) T (fun z => ⟨(a σ).symm z, by rw [hT1]; simp⟩) γ
  obtain ⟨t, ht, -⟩ := hB.mk' M (AlgebraicClosure M) F π ε (b c) O γ γ' σ (a σ) T e hP hc hε ⟨⟨a1, a2⟩, a4⟩ h1 (h2 c)
    hT1 hγ' he1 he2
  refine ⟨ρ1 σ v * t * v⁻¹, ?_⟩
  rw [← hv, map_mul, map_mul, ← hT2 γ γ' hγ', ht]
  simp [mul_assoc]

theorem as_g1 {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
    (h : ∀ U : Subgroup F, IsOpen (U : Set F) → HasHodgeTateWeightsLeOne p ρ U) : openSubgroupHomologyHodgeTate p H0 F ρ := by
  intro U hU
  obtain ⟨H, h1, h2, h3, h4⟩ := h U hU
  refine ⟨H, h1, h2, h3, fun φ hφ => ?_⟩
  obtain ⟨n, c, ψ, k, h5, h6⟩ := h4 φ hφ
  exact ⟨n, c, ψ, k, fun i => (h5 i).1, h6⟩

theorem freeP_of_markSys {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (h : MarkSys p α β x) : IsFreeProP p (⊤ : Subgroup F) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by have := h.1; omega⟩
  exact ⟨_, _, as_free (show Pre p α β x from h.2.2)⟩

theorem as_conv (hI : In p) (hB : as_B p) (hC : CoreStatement₂ p) : CurveGroupLocalTheoremConverse p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n x c0 h3 ha hX
  have hle := as_le hB hC hp G1 H0 F ρ1 ρ g n x ha hX
  have hX' := hX
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, rfl, hb, hS, hc, hs, hk, -, -, hε, hν⟩ := hX'
  have hπ : Grp p S π := ⟨hc, hs, fun γ => (hk γ).trans (fixesMaxProPUnramifiedOutside_iff₂ S γ)⟩
  obtain ⟨hP, α, β, x', h1, h2, -⟩ := curveGroupMarkedType_of_coreStatement hB hC hp M (AlgebraicClosure M) F π S ε n b x hπ hε ⟨hb, hS, fun c => by
    obtain ⟨O, γ, a1, a2, a3, a4⟩ := hν c
    exact ⟨γ, ⟨O, ⟨a1, a2⟩, a4⟩, a3⟩⟩
  obtain ⟨u, hu⟩ := isConj_iff.1 (h1 c0).symm
  have h4 := as_pre_conj h2 u
  have h5 : ∀ c : Fin n, IsConj (x c) (u * x' c * u⁻¹) := fun c => (h1 c).trans (isConj_iff.2 ⟨u, rfl⟩)
  have hM : MarkSys p _ _ _ := ⟨c0.pos, h3, h4.1, h4.2⟩
  have hX2 := as_curve_conj hX h5
  have hE := ext_of_act_of_isCurve1 hI hB ha hX2
  obtain ⟨k1, k2, k3⟩ := as_marked hE
  have hH : MarkedGaloisHypotheses p H0 F ρ _ _ _ := ⟨⟨hp, k1, hP, freeP_of_markSys hM, k2, as_g1 hle⟩, hM, k3⟩
  exact ⟨_, _, _, h5, hu, hH, hE, hI.lang G1 H0 F ρ1 ρ ha (as_fg F hP (freeP_of_markSys hM)) (as_g1 hle),
    hB.w01 H0 F ρ _ _ _ _ _ hH hle, hX2⟩

theorem as_iff (hI : In p) (hB : as_B p) (hC : CoreStatement₂ p) (hL : W83.LocalTheoremOpenSubgroup p) : LocalTheoremIff p := by
  intro hp G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hP hM hE hA hn hN
  have ha : Act p ρ1 ρ := ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k1, k2, k3⟩ := as_marked hE
    exact hL G1 H0 F ρ1 ρ g n α β x c0 ⟨⟨hp, k1, hP, freeP_of_markSys hM, k2, h1⟩, hM, k3⟩ h2 hE
      (hI.lang G1 H0 F ρ1 ρ ha (as_fg F hP (freeP_of_markSys hM)) h1) hA hn hN
  · intro hX
    obtain ⟨_, _, _, -, -, h1, -, -, h2, -⟩ := as_conv hI hB hC hp G1 H0 F ρ1 ρ g n x c0 hM.2.1 ha hX
    exact ⟨h1.1.2.2.2.2.2, h2⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
