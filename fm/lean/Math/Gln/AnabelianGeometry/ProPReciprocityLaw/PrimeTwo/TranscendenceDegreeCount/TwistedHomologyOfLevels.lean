import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnsAndPeriodBound
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.LocallyIrreducibleParts
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Filter Matrix Module AnabelianReciprocityLaw ProP.Motives ProP.Count ProP.Count.Members

variable {ι : ℂ ≃+* ℂ_[2]} {r : ℕ}

theorem exists_summand_two {V : Type} [AddCommGroup V] [Module (PadicAlgCl 2) V] [Nontrivial V]
    {S : Set (PadicAlgCl 2)} {R : (PadicAlgCl 2 ≃+* PadicAlgCl 2) → End (PadicAlgCl 2) V}
    (A : Part (embedding ι) S R) (rank : finrank (PadicAlgCl 2) V = r) :
    ∃ (T : Summand A.Ω r) (b : Basis (Fin r) (PadicAlgCl 2) V),
      (IsInflation ι (T.rep ι) fun σ => LinearMap.toMatrix b b (R σ)) ∧
      (A.IsOfPrymType → T.IsCyclotomic 2 ∧ T.HasBothWeights) := by
  obtain ⟨n, E, algebraic⟩ := exists_eigenbasis_isAlgebraic A.irreducible (aeval_eigenvalue A)
  obtain ⟨e, he⟩ := exists_coordinates A E
  obtain rfl : n = r := by simpa [e.finrank_eq] using rank
  refine ⟨summand A E algebraic, .ofEquivFun e, ?_,
    fun h => ⟨isCyclotomic_summand A E _ h, hasBothWeights_summand A E _ h⟩⟩
  filter_upwards [A.equivariant] with σ acts σ' above
  obtain ⟨γ, hγ, acts⟩ := acts σ' above
  rw [Summand.rep, Tate.tate_eq A.isPeriodMatrix hγ, block_summand]
  refine congrArg (Matrix.map · _) (ext_iff_mulVec.2 (e.surjective.forall.2 fun v => ?_))
  rw [← mulVec_mulVec, he, ← mulVec_mulVec, ← acts, ← he, mulVec_mulVec, E.proj_mul_incl, one_mulVec]
  exact (LinearMap.toMatrix_mulVec_repr (.ofEquivFun e) (.ofEquivFun e) (R σ) v).symm

theorem parts_agree_two (count : LocalMapsAreGlobalAtTwo ι) (hr : 3 ≤ r) {S : Finset (PadicAlgCl 2)}
    {τ : Gal(PadicAlgCl 2/ℚ_[2])} (inertial : ProP.Density.IsInertial τ.toRingEquiv) (fixes : ∀ c ∈ S, τ c = c)
    (roots : ∀ ζ, ζ ^ 32 = 1 → τ ζ = ζ) : ∃ e : ℕ, ∀ (V : Type) [AddCommGroup V] [Module (PadicAlgCl 2) V]
      (R W : (PadicAlgCl 2 ≃+* PadicAlgCl 2) → End (PadicAlgCl 2) V) (B : Part (embedding ι) S R),
      Part (embedding ι) ∅ W → finrank (PadicAlgCl 2) V = r → B.IsOfPrymType → R =ᶠ[localGalois 2] W →
      (∀ s ∈ localGalois 2, Submodule.span (PadicAlgCl 2) (R '' s) = ⊤) →
      (∀ s ∈ localGalois 2, Submodule.span (PadicAlgCl 2) (W '' s) = ⊤) →
      (∀ b : Basis (Fin r) (PadicAlgCl 2) V, letI ρ σ := LinearMap.toMatrix b b (R σ)
        IsFull (localGalois 2) ρ ∧ ∀ i ∈ Set.Ioc 0 e, ¬IsLinked (localGalois 2) ρ (shift τ.toRingEquiv i ρ)) →
      ∀ᶠ σ in globalGalois _, ∃ c : PadicAlgCl 2, W σ = c • R σ := by
  obtain ⟨e, count⟩ := count r S.card hr
  refine ⟨e, fun V _ _ R W B A rank prym eq spanR spanW dense => ?_⟩
  have : Nontrivial V := nontrivial_of_finrank_pos (R := PadicAlgCl 2) (by omega)
  obtain ⟨R', b, hR, weights⟩ := exists_summand_two B rank
  obtain ⟨W', a, hW, -⟩ := exists_summand_two A rank
  obtain ⟨τ', isLocal, above⟩ := exists_isLocal ι τ
  have hτ : IsInertialOver ι (S.image (embedding ι)) τ' := by
    refine ⟨above.isInertial isLocal inertial, fun ζ h => ?_, Finset.forall_mem_image.2 fun c hc =>
      ⟨(isAlgebraic_iff_mem_range ι).2 ⟨c, rfl⟩, (above c).trans (congrArg _ (fixes c hc))⟩⟩
    obtain ⟨c, rfl⟩ := (isAlgebraic_iff_mem_range ι (z := ζ)).1
      (.of_pow (n := 32) (by norm_num) (by rw [← map_pow, h, map_one]; exact isAlgebraic_one))
    exact (above c).trans (congrArg _ (roots c ((embedding ι).injective (by rwa [map_pow, map_one]))))
  have := a.invertibleToMatrix b
  obtain ⟨-, global⟩ := count _ _ A.Ω B.Ω W' R' τ' (S.image (embedding ι))
    ((a.toMatrix b).map (algebraMap _ ℂ_[2])) Finset.card_image_le
    (by simpa using isVarietyOver A) (by simpa using isVarietyOver B)
    (partsHaveGoodReduction ι _ _ V W A (apply_embedding ι) (by omega) spanW)
    (partsHaveGoodReduction ι _ _ V R B (apply_embedding ι) (by omega) spanR) hτ (weights prym).1 (weights prym).2
    ⟨hR.isFull (dense b).1, fun i pos le h => (dense b).2 i ⟨pos, le⟩ (hR.isLinked (hR.shift above i) h)⟩
    ((isUnit_of_invertible (a.toMatrix b)).map (algebraMap (PadicAlgCl 2) ℂ_[2]).mapMatrix)
    (hR.intertwines hW (eq.mono fun σ h => by simp [h]))
  filter_upwards [hR.eventually_eq_smul hW global] with σ ⟨c, hc⟩
  exact ⟨c, (LinearMap.toMatrix b a).injective (by simpa using hc)⟩

def CurveMembersAgreeAtTwo : Prop :=
  ∀ (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (K : Type) [Field K] [NumberField K] (X : Extension K) (m : Marking X P)
    (ι : AlgebraicClosure K →+* PadicAlgCl 2) (Y : Curve 2 (PadicAlgCl 2) P)
    (Ψ : (PadicAlgCl 2 ≃+* PadicAlgCl 2) → MulAut P), 3 ≤ g → IsProSurfaceGroup 2 g P → IsGeometricMarking 2 m →
    m.Induces ι (localGalois 2) Y.aut → m.Induces ι (globalGalois _) Ψ → ProP.Density.HasBigMonodromy Y →
    ∀ᶠ t in generic 2 P, AgreeProjectively t (globalGalois _) Y.aut Ψ

theorem curveMembersAgreeAtTwo_of (count : LocalMapsAreGlobalAtTwo ι) (curve : CurveMembersAreParts 2)
    (global : GlobalMembersAreParts 2) : CurveMembersAgreeAtTwo := by
  intro g P _ _ _ _ _ _ K _ _ X m θ Y Ψ hg hP geometric hY hΨ big
  have fixed (S : Finset (PadicAlgCl 2)) := S.eventually_all.2 fun c _ => eventually_localGalois_apply c
  obtain ⟨τ, ⟨inertial, unlinked⟩, fixes, roots⟩ := (frequently_map.1 <| big.not_linked.and_eventually <|
    (fixed Y.constants).and (fixed (Polynomial.nthRootsFinset 32 1))).exists
  obtain ⟨e, agree⟩ := parts_agree_two (r := 2 * g - 2) count (by omega) inertial fixes
    fun ζ h => roots ζ ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 h)
  filter_upwards [eventually_isOpen_ker, hP.eventually_ne_one (by omega), big.irreducible, big.full,
    (Set.finite_Ioc 0 e).eventually_all.2 fun i hi => unlinked i hi.1] with t ht ne irreducible full unlinked
  have rank := hP.finrank_member ht ne
  have eq := hY.eventually_memberAction_eq (hΨ.mono localGalois_le_globalGalois) ht
  obtain ⟨B, prym⟩ := curve g P Y t (embedding ι) hP (by omega) ht ne (by omega)
  obtain ⟨A⟩ := global g P K X m θ Ψ t (embedding ι) hP geometric hΨ ht (by omega)
    ((irreducible.congr eq).mono localGalois_le_globalGalois)
  have near : TendsToOne (globalGalois _) Y.aut :=
    ⟨.of_forall Y.continuous_aut, fun N => Y.eventually_inv_mul_aut_mem N.toOpenSubgroup⟩
  exact (near.agreeProjectively_iff hΨ.tendsToOne ht).2 <| agree _ _ _ B A rank prym eq
    irreducible (irreducible.congr eq) fun b => ⟨full _ b, fun i hi => unlinked i hi _ b⟩

def LevelsHaveBigMonodromy : Prop :=
  ∀ (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (Y : Curve 2 (PadicAlgCl 2) P), 2 ≤ g → IsProSurfaceGroup 2 g P →
    ∀ᶠ V : OpenNormalSubgroup P in atBot, ProP.Density.HasBigMonodromy (Y.restrict V.toOpenSubgroup)

theorem membersAgree_two_of [Forms.Rigidity.RiemannExistence] (agree : CurveMembersAgreeAtTwo)
    (density : LevelsHaveBigMonodromy) : Descent.MembersAgree 2 := by
  intro g K _ _ X ι Y Ψ hg hΔ geometric hY hΨ
  filter_upwards [ProP.Density.eventually_isDeep Y hg hΔ, density g _ Y hg hΔ] with V ⟨g', deep⟩ big
  have := Descent.Levels.compactSpace_openSubgroup V.toOpenSubgroup
  have marking : IsGeometricMarking 2 ((Marking.id X).restrict V.toSubgroup V.isOpen) :=
    ⟨center_eq_bot Y hg hΔ, geometric.1, fun θ =>
      (Descent.localCurveExists 2 g K X θ hΔ geometric).elim fun C hC =>
        ⟨C.restrict V.toOpenSubgroup, hC.restrict V.isOpen⟩⟩
  exact agree g' V.toSubgroup K X _ ι (Y.restrict V.toOpenSubgroup) _ (le_trans (by norm_num) deep.six_le)
    deep.surface marking (hY.restrict V.isOpen) (hΨ.restrict V.isOpen) big

end MainClauses.AnabelianReciprocity.ProP.Two.Count
