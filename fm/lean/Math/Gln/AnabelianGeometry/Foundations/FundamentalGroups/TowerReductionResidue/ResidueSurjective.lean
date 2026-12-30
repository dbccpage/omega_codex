import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueFieldExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueMapFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ReducedPlaceSet
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.UnramifiedTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem tower_mem_image_residue (hC : ConstantReductionRankOne) (hEx : ConstantGenericPlacesExist) (hUnr : TrivialInertiaIffUnramified)
    (hDir : TowerLayersDirected) (hUp : UnramifiedLTowerLifts)
    {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    {l : ℕ} (hb : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA)
    (hl : l.Prime) (hl0 : (l : k) ≠ 0) {S : Set (HPlace k L)} {z : HPlace k L}
    {O : ValuationSubring A} [Algebra (IsLocalRing.ResidueField O) L]
    (hO : O.comap (algebraMap L A) = z.1)
    (hc : ∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c)
    {G : GoodRed A O F L} (hG : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S)) (hRG : R.Gr = G)
    (B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)))
    (hB : B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A)
    (φκ : IsLocalRing.ResidueField B →+* A)
    (hφ : ∀ a : L, φκ (ResidueCompRingHom B _ (comp_algebraMap_mem_of_comap_eq B hB (fun a => (hG a).1)) a) =
      algebraMap L A a) :
    ∀ y : A, y ∈ twT k L A l (insert z S) → ∃ b : B, φκ (IsLocalRing.residue B b) = y := by
  classical
  intro y hy
  have hb0 := hb
  obtain ⟨hkc0, hLf, hAc, hLA, hkc, hli, hgen⟩ := hb
  obtain ⟨hset, hkO, hres⟩ := rank_one_over_place k L A hkc0 hLf hAc hLA O z hO
  have hlA : (l : A) ≠ 0 := by
    intro h; apply hl0
    have : algebraMap k A (l : k) = 0 := by rw [map_natCast]; exact h
    exact (map_eq_zero_iff _ (algebraMap k A).injective).1 this
  have hlR : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h; apply hl0
    have : algebraMap k L (l : k) = 0 := by
      rw [map_natCast, ← map_natCast (algebraMap (IsLocalRing.ResidueField O) L), h, map_zero]
    exact (map_eq_zero_iff _ (algebraMap k L).injective).1 this
  have hRS := reduction_constantGenericPlaces_set hC hEx hb0 S z O hO hc G hG R hRG
  obtain ⟨E', hE'fin, hE'gal, hE'deg, hE'unr, hyE⟩ :=
    hDir k L A l ⟨hkc0, hLf, hAc, hLA, hl, hl0⟩ (insert z S) {y} (fun x hx => by
      rw [Finset.mem_singleton] at hx; rw [hx]; exact hy)
  have hyE' : y ∈ E' := hyE _ (Finset.mem_singleton_self _)
  have := hE'fin
  have := hE'gal
  let _ : Algebra (IsLocalRing.ResidueField O) A :=
    ((algebraMap L A).comp (algebraMap (IsLocalRing.ResidueField O) L)).toAlgebra
  have : IsScalarTower (IsLocalRing.ResidueField O) L A :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hkK : ∀ c : k, ∃ b : IsLocalRing.ResidueField O,
      algebraMap k L c = algebraMap (IsLocalRing.ResidueField O) L b :=
    fun c => ⟨IsLocalRing.residue O ⟨_, hkO c⟩, (hc c (hkO c)).symm⟩
  have hw : twUnramOff (IsLocalRing.ResidueField O) L A R.redSet E' :=
    twUnramOff_of_places_subset hkK R.redSet (insert z S) (fun U hU => (hRS U).1 hU) E' hE'unr
  have hu : IsUnramifiedOffPlaces R.redSet E' :=
    (hUnr (IsLocalRing.ResidueField O) L A l hset.2.2.1 G.isFunField_reduction hl hlR R.redSet E'
      hE'fin hE'gal hE'deg).1 hw
  obtain ⟨F', _, _, _, _, hFfin, hFgal, hFrank, hFunr, R', hcomap, -, -, hcompat⟩ :=
    hUp A O F L (ConstantAndGenericPlaces k L A F S) l hset hl hlR R E' hE'deg hu
  have := hFfin
  have := hFgal
  have hTwoTorsionFieldDegreeLe : ∃ a : ℕ, Module.finrank F F' = l ^ a := by
    obtain ⟨a, ha⟩ := hE'deg
    exact ⟨a, hFrank.trans ha⟩
  let j0 : F' →ₐ[F] AA := IsAlgClosed.lift
  let e : F' ≃ₐ[F] j0.fieldRange := AlgEquiv.ofInjectiveField j0
  have hEfin : FiniteDimensional F j0.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hEgal : IsGalois F j0.fieldRange := IsGalois.of_algEquiv e
  have hEdeg : ∃ a : ℕ, Module.finrank F j0.fieldRange = l ^ a := by
    obtain ⟨a, ha⟩ := hTwoTorsionFieldDegreeLe
    exact ⟨a, (e.toLinearEquiv.finrank_eq).symm.trans ha⟩
  let _ : Algebra A AA := ((algebraMap F AA).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F AA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hEu : IsUnramifiedOffPlaces (ConstantAndGenericPlaces k L A F S) j0.fieldRange := by
    refine isUnramifiedOffPlaces_of_equiv _ e.toRingEquiv (fun a => e.commutes a) (fun c => ?_) hFunr
    apply Subtype.ext
    show j0 (algebraMap A F' c) = algebraMap A AA c
    rw [IsScalarTower.algebraMap_apply A F F', j0.commutes]
    rfl
  have hEw : twUnramOff A F AA (ConstantAndGenericPlaces k L A F S) j0.fieldRange :=
    (hUnr A F AA l hAc G.fun_F hl hlA _ _ hEfin hEgal hEdeg).2 hEu
  have hEM : j0.fieldRange ≤ twT A F AA l (ConstantAndGenericPlaces k L A F S) := by
    unfold twT
    exact le_iSup_of_le ⟨j0.fieldRange, hEfin, hEgal, hEdeg, hEw⟩ le_rfl
  let j : F' →+* twT A F AA l (ConstantAndGenericPlaces k L A F S) :=
    (IntermediateField.inclusion hEM).toRingHom.comp e.toRingEquiv.toRingHom
  have hjF : j.comp (algebraMap F F') = algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) := by
    ext a
    show j0 (algebraMap F F' a) = algebraMap F AA a
    exact j0.commutes a
  obtain ⟨Fb'', _, _, _, _, R'', -, -, -, huniq, -⟩ :=
    unramifiedTowerHasGoodReduction_holds A O F L (ConstantAndGenericPlaces k L A F S) l hset hl hlR R F' hTwoTorsionFieldDegreeLe hFunr
  have hCD : B.comap j = R'.Gr.A := by
    have h1 := huniq (B.comap j) (by rw [ValuationSubring.comap_comap, hjF, hB, hRG])
    have h2 := huniq R'.Gr.A hcomap
    rw [h1, h2]
  obtain ⟨ψ, hψ⟩ := exists_hom_residueField_comp_res R'.Gr.A B j hCD R'.Gr.res R'.Gr.res_surj R'.Gr.res_eq_zero
  have hψL : ∀ a : L, ψ (algebraMap L E' a) =
      ResidueCompRingHom B _ (comp_algebraMap_mem_of_comap_eq B hB (fun a => (hG a).1)) a := by
    intro a
    have hmem : algebraMap L F a ∈ R.Gr.A := by rw [hRG]; exact (hG a).1
    have hmem' : algebraMap F F' (algebraMap L F a) ∈ R'.Gr.A := by
      have : algebraMap L F a ∈ R'.Gr.A.comap (algebraMap F F') := hcomap ▸ hmem
      exact this
    have h1 := hcompat _ hmem
    have h2 : R.Gr.red (algebraMap L F a) = a := by
      rw [Defs_red_mem _ hmem]
      subst hRG
      exact (hG a).2
    rw [h2, Defs_red_mem _ hmem'] at h1
    rw [← h1, hψ]
    apply congrArg
    apply Subtype.ext
    apply Subtype.ext
    show j0 (algebraMap F F' (algebraMap L F a)) = algebraMap F AA (algebraMap L F a)
    exact j0.commutes _
  let φ' : E' →ₐ[L] A :=
    { toRingHom := φκ.comp ψ
      commutes' := fun a => by
        show φκ (ψ (algebraMap L E' a)) = algebraMap L A a
        rw [hψL, hφ] }
  have hrange : φ'.fieldRange = E' := AlgHom.fieldRange_of_normal φ'
  have hy' : y ∈ φ'.fieldRange := by rw [hrange]; exact hyE'
  obtain ⟨y', hy'⟩ := hy'
  obtain ⟨c, rfl⟩ := R'.Gr.res_surj y'
  refine ⟨⟨j c, map_coe_mem_of_comap_eq hCD c⟩, ?_⟩
  rw [← hy']
  show φκ _ = φκ (ψ (R'.Gr.res c))
  rw [hψ]

end G
end PadicSections
