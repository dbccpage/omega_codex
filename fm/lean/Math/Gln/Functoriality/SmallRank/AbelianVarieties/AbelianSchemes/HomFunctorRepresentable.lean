import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.HomomorphismDescent
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianHomSchemeHilbertPieces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionsRankTensorPower
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped MonoidalCategory
noncomputable section
namespace MiddleDegreeVanishing.AbelianHomFunctor
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md _root_.UnitaryShimuraModels.ShimuraModelAssembly
variable {R T T' : Type} [CommRing R] [CommRing T] [CommRing T'] {g g' d d' : ℕ}
section
variable {X : AbS R g} {Y : AbS R g'} {X' : AbS T g} {Y' : AbS T g'} {φ : R →+* T} {gA : X'.A ⟶ X.A}
  {gB : Y'.A ⟶ Y.A}
def bcHom (bh : HomBaseChange) (hX : IsBC φ X X' gA) (hY : IsBC φ Y Y' gB) : Hom X Y →+ Hom X' Y' :=
  (bh R T φ g g' X X' gA Y Y' gB hX hY).choose
theorem baseChangeHom_comm (bh : HomBaseChange) (hX : IsBC φ X X' gA) (hY : IsBC φ Y Y' gB) (u : Hom X Y) :
    Hom.m (bcHom bh hX hY u) ≫ gB = gA ≫ Hom.m u :=
  ((bh R T φ g g' X X' gA Y Y' gB hX hY).choose_spec u).1
theorem hom_ext (hY : IsBC φ Y Y' gB) {u v : Hom X' Y'} (h : Hom.m u ≫ gB = Hom.m v ≫ gB) : u = v :=
  Hom.ext' (hY.pb.hom_ext h ((Hom.over u).trans (Hom.over v).symm))
end
variable {S : SmallScheme₄}
def HomomorphismFunctor (bh : HomBaseChange) (Y : Sys S g d) (Y' : Sys S g' d') : Fn S where
  obj x := Hom (Y.X x) (Y'.X x)
  map ψ _ _ h := bcHom bh (Y.bc ψ h) (Y'.bc ψ h)
  map_id h a := hom_ext (Y'.bc _ h) (by rw [baseChangeHom_comm, Y.gm_id, Y'.gm_id]; simp)
  map_comp ψ ψ' _ _ _ h h' h'' a := hom_ext (Y'.bc _ h'') (by
    rw [baseChangeHom_comm, ← Y.gm_comp ψ ψ' h h' h'', ← Y'.gm_comp ψ ψ' h h' h'', ← Category.assoc, baseChangeHom_comm, Category.assoc,
      baseChangeHom_comm, Category.assoc])
def hZero {k : Type} [Field k] {X : AbS k g} {Y : AbS k g'} (L : X.A.Modules) (M : Y.A.Modules) (α : Hom X Y) : ℕ :=
  Scheme.Modules.geomFibreH0Finrank X.f (L ⊗ pb (Hom.m α) M) k (RingHom.id k)
theorem hh2_eq {k : Type} [Field k] {X : AbS R g} {Y : AbS R g'} {X' : AbS k g} {Y' : AbS k g'} {φ : R →+* k}
    {gA : X'.A ⟶ X.A} {gB : Y'.A ⟶ Y.A} (hb : IsBC φ X X' gA) {L : X.A.Modules} {L' : X'.A.Modules}
    {M : Y.A.Modules} {M' : Y'.A.Modules} (hL : Inv L) (hL' : Inv L') (hM : Inv M) (hM' : Inv M')
    (h : pbc gA (cl L hL) - cl L' hL' ∈ Loc X'.f) (h' : pbc gB (cl M hM) - cl M' hM' ∈ Loc Y'.f) (α : Hom X' Y')
    (K : Type) [Field K] (sk : k →+* K) :
    Scheme.Modules.geomFibreH0Finrank (pullback.snd X.f (spm φ))
      (pb (pullback.fst X.f (spm φ)) L ⊗ pb (toH hb gB α) M) K sk = hZero L' M' α := by
  have := X'.bundle.proper
  have hN := inv_tensor (invertible_pullback (pullback.fst X.f (spm φ)) hL) (invertible_pullback (toH hb gB α) hM)
  have hN' := inv_tensor hL' (invertible_pullback (Hom.m α) hM')
  have hp : IsPullback hb.pb.isoPullback.hom X'.f (pullback.snd X.f (spm φ)) (spm (RingHom.id k)) := by
    rw [specMap_ringHom_id₆]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  rw [hZero, ← Scheme.Modules.geomFibreH0Finrank_comp_eq X'.f _ hN' k K (RingHom.id k) sk, RingHom.comp_id]
  refine ((Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback _ _ _ _ hp _ _ (Iso.refl _) K sk).symm).trans
    (Scheme.Modules.geomFibreH0Finrank_eq_of_locIsoOnBase _ ?_ K sk)
  rw [locIso_iff _ (invertible_pullback _ hN) hN', cl_pullback₂ _ hN, cl_tensor (invertible_pullback _ hL) (invertible_pullback _ hM),
    cl_tensor hL' (invertible_pullback _ hM'), cl_pullback₂ _ hL, cl_pullback₂ _ hM, cl_pullback₂ _ hM', map_add, picPullback_comp, picPullback_comp,
    hb.pb.isoPullback_hom_fst, toH, Iso.hom_inv_id_assoc, ← picPullback_comp, add_sub_add_comm, ← map_sub]
  exact add_mem h (picPullback_mem_loc_of_mem_loc _ _ (𝟙 _) ((Hom.over _).trans (Category.comp_id _).symm) h')
theorem toH_baseChangeHom {T'' : Type} [CommRing T''] (bh : HomBaseChange) {X : AbS R g} {Z : AbS R g'} {X' : AbS T g}
    {Z' : AbS T g'} {X'' : AbS T'' g} {Z'' : AbS T'' g'} {φ : R →+* T} {ψ : T →+* T''} {φ'' : R →+* T''}
    {a : X'.A ⟶ X.A} {b : Z'.A ⟶ Z.A} {a' : X''.A ⟶ X'.A} {b' : Z''.A ⟶ Z'.A} {a'' : X''.A ⟶ X.A}
    {b'' : Z''.A ⟶ Z.A} (hX : IsBC φ X X' a) (hX' : IsBC ψ X' X'' a') (hZ' : IsBC ψ Z' Z'' b')
    (hX'' : IsBC φ'' X X'' a'') (e : a' ≫ a = a'') (e' : b' ≫ b = b'') (α : Hom X' Z') (w) :
    toH hX'' b'' (bcHom bh hX' hZ' α) =
      pullback.lift (pullback.fst X.f (spm φ'')) (pullback.snd X.f (spm φ'') ≫ spm ψ) w ≫ toH hX b α := by
  have : hX''.pb.isoPullback.hom ≫ pullback.lift (pullback.fst X.f (spm φ'')) (pullback.snd X.f (spm φ'') ≫ spm ψ) w
      = a' ≫ hX.pb.isoPullback.hom := by
    apply pullback.hom_ext
    · simp [pullback.lift_fst, e]
    · simp [pullback.lift_snd, hX'.pb.w]
  rw [← cancel_epi hX''.pb.isoPullback.hom, ← Category.assoc _ _ (toH hX b α), this, toH, toH,
    Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc a', ← baseChangeHom_comm bh hX' hZ',
    Category.assoc, e']
theorem hom_rep (bh : HomBaseChange) (Y : Sys (Sp R) g d) (Y' : Sys (Sp R) g' d') :
    ∃ (H : SmallScheme₄) (π : H ⟶ Sp R) (r : Rep (HomomorphismFunctor bh Y Y') π),
    IsSeparated π ∧ LocallyOfFiniteType π ∧ FormallyUnramified π ∧
    ∀ e : ℕ, ∃ U : H.Opens, IsClosed (U : Set H) ∧ QuasiCompact (U.ι ≫ π) ∧
      ∀ (k : Type) [Field k] (s : Sp k ⟶ Sp R) (α : Hom (Y.X s) (Y'.X s)), hZero (Y.L s) (Y'.L s) α = e →
        Set.range (r.pt (x := s) α).base ⊆ U := by
  let X := Y.X (𝟙 _)
  let Z := Y'.X (𝟙 _)
  obtain ⟨H, π, pt, hnat, hsurj, hinj, hsep, hlft, -, hfu, hpieces⟩ :=
    RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections
      R X.f Z.f X.L Z.L X.comm Z.comm X.bundle Z.bundle _ (Y.inv _) (Y.va _) _ (Y'.inv _) (Y'.va _)
  have cg : ∀ (T : Type) [CommRing T] (s) (F F') (h h'), F = F' → (pt T s F h).1 = (pt T s F' h').1 := by
    rintro T _ s F _ h h' rfl; rfl
  refine ⟨H, π, ⟨fun {T _ s} α => (pt T _ (toH (Y.b0 s) (Y'.g0 s) α) (pullbackHom_comp_structureMap (Y.b0 s) (Y'.b0 s) α)).1,
    fun α => ?_, fun {T T' _ _} ψ s s' h α => ?_, fun {T _ s} α β h => ?_, fun {T _ s} z hz => ?_⟩,
    hsep, hlft, hfu, fun e => ?_⟩
  · exact (pt _ _ _ _).2.trans (specMap_ringHomOfSpec _)
  · rw [← hnat T T' ψ _ (spm (rm s')) (by rw [specMap_ringHomOfSpec, specMap_ringHomOfSpec, h])]
    exact cg _ _ _ _ _ _ (toH_baseChangeHom bh _ _ _ _ (Y.g0_comp ψ h) (Y'.g0_comp ψ h) α _)
  · exact pullbackHom_injective (Y.b0 s) (Y'.b0 s)
      (hinj T _ _ _ _ _ (toH_hom (Y.b0 s) (Y'.b0 s) α) (toH_hom (Y.b0 s) (Y'.b0 s) β) (Subtype.ext h))
  · obtain ⟨F, hF, hh, e⟩ := hsurj T (spm (rm s)) ⟨z, hz.trans (specMap_ringHomOfSpec s).symm⟩
    obtain ⟨α, rfl⟩ := exists_pullbackHom_eq (Y.b0 s) (Y'.b0 s) F hF hh
    exact ⟨α, congrArg Subtype.val e⟩
  · obtain ⟨U, hUc, hUqc, hU⟩ := hpieces (Polynomial.C (e : ℚ) * Polynomial.X ^ g)
    refine ⟨U, hUc, hUqc, fun k _ s α he => (hU k _ _ _ (toH_hom (Y.b0 s) (Y'.b0 s) α)).2
      fun K _ _ sk => ⟨1, fun n hn => ?_⟩⟩
    rw [RelativeGroupLaw.geomFibreH0Finrank_tensorPow_eq_pow_mul_of_hom_of_closedImmersionBySections
      R X.f Z.f X.L Z.L X.comm Z.comm X.bundle Z.bundle _ (Y.inv _) (Y.va _) _ (Y'.inv _) (Y'.va _) g X.dim k _ _
      (pullbackHom_comp_structureMap (Y.b0 s) (Y'.b0 s) α) (toH_hom (Y.b0 s) (Y'.b0 s) α) K sk n hn]
    erw [hh2_eq (Y.b0 s) (Y.inv _) (Y.inv _) (Y'.inv _) (Y'.inv _) (Y.localIso _ _) (Y'.localIso _ _) α K sk]
    rw [he]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul,
      Nat.cast_pow]
    ring
theorem hom_fin (bh : HomBaseChange) [IsNoetherianRing R] (Y : Sys (Sp R) g d) (Y' : Sys (Sp R) g' d') (e : ℕ) :
    ∃ (P : ∀ {T : Type} [CommRing T] {s : Sp T ⟶ Sp R}, (HomomorphismFunctor bh Y Y').obj s → Prop) (hP : _),
      FinRep ((HomomorphismFunctor bh Y Y').sub P hP) ∧ ∀ {T : Type} [CommRing T] (s : Sp T ⟶ Sp R) (α : Hom (Y.X s) (Y'.X s)),
        (∀ (k : Type) [Field k] [IsAlgClosed k] (ψ : T →+* k),
          hZero (Y.L _) (Y'.L _) (bcHom bh (Y.bc ψ (rfl : spm ψ ≫ s = _)) (Y'.bc ψ (rfl : spm ψ ≫ s = _)) α) ≤ e) →
        P (s := s) α := by
  obtain ⟨H, π, r, hsep, hlft, hfu, hU⟩ := hom_rep bh Y Y'
  choose U hc hq hU using hU
  let V : H.Opens := ⨆ i : Fin (e + 1), U i
  have hVc : IsClosed (V : Set H) := by
    simp only [V, TopologicalSpace.Opens.coe_iSup]; exact isClosed_iUnion_of_finite fun i => hc i
  have hVq : QuasiCompact (V.ι ≫ π) := by
    rw [quasiCompact_iff_compactSpace]
    refine isCompact_iff_compactSpace.1 (show IsCompact (V : Set H) from ?_)
    simp only [V, TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i => isCompact_iff_compactSpace.2 ((quasiCompact_iff_compactSpace _).1 (hq i))
  have huc : UniversallyClosed (V.ι ≫ π) := by
    refine UnitaryShimuraModels.Hf.universallyClosed_of_hasDvrLifts _ fun S hS => ?_
    have w : (S.i₁ ≫ V.ι) ≫ π = spm (algebraMap S.R S.K) ≫ S.i₂ := by rw [Category.assoc]; exact S.commSq.w
    obtain ⟨α', hα'⟩ := r.surj _ w
    have hb := Y.bc (algebraMap S.R S.K) (x := S.i₂) rfl
    have hb' := Y'.bc (algebraMap S.R S.K) (x := S.i₂) rfl
    obtain ⟨α, hα⟩ := AbelianSchemeRigidity.neron_homExtendsOverDvr_holds S.R S.K g g' _ _ _ _ _ _ hb hb' α'
    have e1 : spm (algebraMap S.R S.K) ≫ r.pt (x := S.i₂) α = S.i₁ ≫ V.ι := by
      rw [← r.nat _ rfl, ← hα']; congr 1
      exact hom_ext hb' ((baseChangeHom_comm bh hb hb' α).trans hα.symm)
    have hr : Set.range (r.pt (x := S.i₂) α).base ⊆ Set.range V.ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      let q0 : Sp S.K := (⊥ : PrimeSpectrum S.K)
      have h0 : (r.pt (x := S.i₂) α).base ((spm (algebraMap S.R S.K)).base q0) ∈ (V : Set H) := by
        rw [← Scheme.Hom.comp_apply, e1]; exact (S.i₁.base q0).2
      have hs : (spm (algebraMap S.R S.K)).base q0 ⤳ q := by
        refine (PrimeSpectrum.le_iff_specializes _ _).1 fun a ha => ?_
        have : a = 0 := IsFractionRing.injective S.R S.K (ha.trans (map_zero _).symm)
        rw [this]; exact zero_mem _
      exact (hs.map (r.pt (x := S.i₂) α).continuous).mem_closed hVc h0
    refine ⟨⟨⟨IsOpenImmersion.lift V.ι _ hr, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac, e1]
    · rw [IsOpenImmersion.lift_fac_assoc, r.ovr]
  have hfin : IsFinite (V.ι ≫ π) := by
    generalize hζ : V.ι ≫ π = ζ at huc
    have hlft : LocallyOfFiniteType ζ := by rw [← hζ]; infer_instance
    have hfu : FormallyUnramified ζ := by rw [← hζ]; exact MorphismProperty.comp_mem _ _ _ inferInstance hfu
    have : IsSeparated ζ := by rw [← hζ]; infer_instance
    have : IsProper ζ := {}
    have : LocallyQuasiFinite ζ := by
      rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
      intro U V e
      have h1 := (HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)).mp hlft U V e
      have h2 := (HasRingHomProperty.iff_appLE (P := @FormallyUnramified)).mp hfu U V e
      algebraize [(ζ.appLE U V e).hom]
      rw [show (ζ.appLE (↑U) (↑V) e).hom = algebraMap _ _ from rfl, RingHom.quasiFinite_algebraMap]
      infer_instance
    exact IsFinite.of_isProper_of_locallyQuasiFinite ζ
  refine ⟨fun a => Set.range (r.pt a).base ⊆ V, fun ψ _ _ h a ha => ?_, ⟨_, _, hfin, ⟨r.opn V _⟩⟩,
    fun {T _} s α h => ?_⟩
  · change Set.range _ ⊆ _
    rw [r.nat]; rintro _ ⟨q, rfl⟩; exact ha ⟨_, rfl⟩
  · rintro _ ⟨q, rfl⟩
    let k := AlgebraicClosure q.asIdeal.ResidueField
    let ψ : T →+* k := (algebraMap _ k).comp (algebraMap T q.asIdeal.ResidueField)
    have h1 := hU _ k _ _ (rfl : hZero (Y.L _) (Y'.L _) (bcHom bh (Y.bc ψ (rfl : spm ψ ≫ s = _))
      (Y'.bc ψ (rfl : spm ψ ≫ s = _)) α) = _) ⟨(⊥ : PrimeSpectrum k), rfl⟩
    have h2 : (spm ψ).base (⊥ : PrimeSpectrum k) = q := by
      apply PrimeSpectrum.ext; ext a
      change ψ a = 0 ↔ _
      simp [ψ, Ideal.algebraMap_residueField_eq_zero]
    erw [r.nat ψ rfl α] at h1
    rw [Scheme.Hom.comp_apply, h2] at h1
    exact (le_iSup (fun i : Fin (e + 1) => U i) ⟨_, Nat.lt_succ_of_le (h k ψ)⟩) h1
end MiddleDegreeVanishing.AbelianHomFunctor
