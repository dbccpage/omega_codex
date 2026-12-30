import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {k k' G Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_tower_above_constantExtension {ι : k →+* k'} {T : BranchedGaloisCover k G} {U : BranchedGaloisCover k' G} {J : T.KK →+* U.KK} (h : T.Ext ι U J) (q : Q →* G) (W : BranchedGaloisCover k Q)
    (i : T.KK →ₐ[k] W.KK) (ie : ∀ v z, i (T.af (q v) z) = W.af v (i z)) (ir : ∀ y, y ∈ Set.range i ↔ ∀ v ∈ q.ker, W.af v y = y) :
    ∃ (W' : BranchedGaloisCover k' Q) (i' : U.KK →ₐ[k'] W'.KK), (∀ n, W.IsFreeOnPlacesWithGenus n → W'.IsFreeOnPlacesWithGenus n) ∧ (∀ v z, i' (U.af (q v) z) = W'.af v (i' z)) ∧
      ∀ y, y ∈ Set.range i' ↔ ∀ v ∈ q.ker, W'.af v y = y := by
  obtain ⟨W', J0, h0⟩ := bcx_holds k k' Q ι W
  have c0 := kex_holds k k' Q ι W W' J0 h0
  have km := fun τ hτ => constantExtension_map k k' ι _ _ J0 c0 ι _ _ J (kex_holds k k' G ι T U J h) rfl τ (RingEquiv.refl k) (RingEquiv.refl k') hτ
    fun _ => rfl
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := km i.toRingHom i.commutes
  let i' : U.KK →ₐ[k'] W'.KK := { t with commutes' := t2 }
  have t3 : ∀ z, i' (J z) = J0 (i z) := t1
  refine ⟨W', i', fun n => ((glu_holds₂ k k' Q ι W W W' W' J0 J0 h0 h0).2.2.2.2 n).1, fun v z => ?_, fun y => ?_⟩
  · have := (km ((W.af v).toRingHom.comp i.toRingHom) fun c => by
      show W.af v (i _) = _
      rw [i.commutes, W.lin.1]; rfl).unique (y₁ := i'.toRingHom.comp (U.af (q v)).toRingHom)
      (y₂ := (W'.af v).toRingHom.comp i'.toRingHom) ⟨fun z => by
        show i' (U.af _ _) = J0 (W.af v (i z))
        rw [← h.eqv, t3, ie], fun c => by
        show i' (U.af _ _) = _
        rw [U.lin.1, i'.commutes]; rfl⟩ ⟨fun z => by
        show W'.af v (i' _) = J0 (W.af v (i z))
        rw [t3, h0.eqv], fun c => by
        show W'.af v (i' _) = _
        rw [i'.commutes, W'.lin.1]; rfl⟩
    exact DFunLike.congr_fun this z
  · rw [← tower_mem_fixedField_iff, (constantExtensionFixedField_holds k k' Q ι _ _ J0 c0 W.af W'.af W.lin W'.lin.1 h0.eqv).2]
    have e : J0 '' fx k W.af q.ker = i' '' Set.range J := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, rfl⟩ := (ir x).2 ((tower_mem_fixedField_iff W _ x).1 hx)
        exact ⟨_, ⟨z, rfl⟩, t3 z⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨i z, (tower_mem_fixedField_iff W _ _).2 ((ir _).1 ⟨z, rfl⟩), (t3 z).symm⟩
    rw [e, ← adjoin_map, h.gen]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, trivial, hz⟩, fun ⟨z, _, hz⟩ => ⟨z, hz⟩⟩

section
variable {T : BranchedGaloisCover k G} {q : Q →* G} {W : BranchedGaloisCover k Q} {i : T.KK →ₐ[k] W.KK} (qc : Continuous q) (qs : Function.Surjective q)
  (ie : ∀ v z, i (T.af (q v) z) = W.af v (i z)) (ir : ∀ y, y ∈ Set.range i ↔ ∀ v ∈ q.ker, W.af v y = y) {n : ℕ} (hF : W.IsFreeOnPlacesWithGenus n)
include qs ie ir hF

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space Q] [TotallyDisconnectedSpace Q] in
include qc in
theorem Ful_of_quotient : T.IsFreeOnPlacesWithGenus n := by
  have hc : Continuous (q.comp (⊤ : Subgroup Q).subtype) := qc.comp continuous_subtype_val
  have hs : Function.Surjective (q.comp (⊤ : Subgroup Q).subtype) := fun y => (qs y).elim fun x hx => ⟨⟨x, trivial⟩, hx⟩
  have he : ∀ (v : (⊤ : Subgroup Q)) z, i (T.af (q.comp (⊤ : Subgroup Q).subtype v) z) = W.af v (i z) := fun v => ie v.1
  have hr : ∀ y, y ∈ Set.range i ↔ ∀ v ∈ (q.comp (⊤ : Subgroup Q).subtype).ker, W.af v y = y := fun y =>
    (ir y).trans ⟨fun h v hv => h v.1 hv, fun h v hv => h ⟨v, trivial⟩ hv⟩
  refine ⟨genus_fixedField_top_of_genus_fixedField hs he hr (gn_holds₂ k) hF.1, fun P d hP => ?_⟩
  obtain ⟨v, rfl⟩ := hs d
  obtain ⟨O, hO⟩ := (quo_orb hr isOpen_univ hc).1 P
  obtain ⟨w, hw, hwm⟩ := quo_up he hr isOpen_univ hc hO hO hP
  rw [← hw, show w = 1 from Subtype.ext (hF.2 O _ hwm), map_one]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem exists_representation_lift (hP : ProP p Q) (R : TowerInAlgebraicClosure₂ T) : ∃ π : GaM R.M →* Q, Continuous π ∧ Function.Surjective π ∧ (∀ γ, q (π γ) = R.π γ) ∧
    ∀ γ, CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p (∅ : Finset (Place k R.M)) γ → π γ = 1 := by
  have hx : ProfiniteSurfaceGroupLocal.Fix W.af (i.comp R.j) := fun z => ⟨fun h => by
    obtain ⟨y, rfl⟩ := (ir z).2 fun v _ => h v
    obtain ⟨m, rfl⟩ := (R.fix y).2 fun d => by
      obtain ⟨v, rfl⟩ := qs d
      exact i.injective ((ie v y).trans (h v))
    exact ⟨m, rfl⟩, by
    rintro ⟨m, rfl⟩ v
    exact (ie v _).symm.trans (congrArg i ((R.fix _).1 ⟨m, rfl⟩ _))⟩
  obtain ⟨ι, ρ, hc, hs, hj, h1, -, h3, h4⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.absoluteGalois_surjective_onto_group k R.M Q Q W.KK W.af _ (MonoidHom.id Q) W.lin hx
    continuous_id Function.surjective_id fun f hf => W.inj (hf.trans (map_one W.af).symm)
  have he : ∀ γ z, ι (W.af (ρ γ) z) = γ (ι z) := fun γ z => by
    obtain ⟨f, hf⟩ := h1 γ
    rw [h3 γ f hf]
    exact hf z
  let R' : TowerInAlgebraicClosure₂ W := ⟨R.M, i.comp R.j, ι, ρ, IntermediateField.ext fun z => ((tower_mem_fixedField_top_iff W z).trans (hx z)).symm, fun z => (hx z).symm,
    hj, hc, hs, he, fun w => ⟨by
      rintro ⟨z, rfl⟩ γ hγ
      rw [← he, hγ, map_one]
      rfl, fun h => h4 w fun γ hγ => h γ (h3 γ 1 fun z => by
      rw [map_one, hγ]
      rfl)⟩⟩
  have hk : ∀ γ, FixesMaxProPUnramifiedOutside p (∅ : Finset (Place k R.M)) γ → ρ γ = 1 := (((rep_of p k Q W).2 R' hP).2 n hF).2
  obtain ⟨δ, hδ⟩ : ∃ δ : GaM R.M, ∀ z, δ (R.ι z) = ι (i z) := by
    let := R.j.toRingHom.toAlgebra
    let := R.ι.toAlgebra
    have : IsScalarTower R.M T.KK (AlgebraicClosure R.M) := IsScalarTower.of_algebraMap_eq fun m => (R.ovr m).symm
    have : Algebra.IsAlgebraic T.KK (AlgebraicClosure R.M) := Algebra.IsAlgebraic.tower_top (K := R.M) T.KK
    obtain ⟨φ, hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := R.M) (L := T.KK) (M := AlgebraicClosure R.M)
      (E := AlgebraicClosure R.M) { ι.comp i.toRingHom with commutes' := hj }
    exact ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), fun z => DFunLike.congr_fun hφ z⟩
  refine ⟨(MulAut.conj (ρ δ)).toMonoidHom.comp ρ, (continuous_const.mul hc).mul continuous_const,
    (MulAut.conj (ρ δ)).surjective.comp hs, fun γ => T.inj (RingEquiv.ext fun z => R.ι.injective (δ.injective ?_)), fun γ hγ => ?_⟩
  · show δ (R.ι (T.af (q (ρ δ * ρ γ * (ρ δ)⁻¹)) z)) = _
    rw [hδ, ie, ← map_inv, ← map_mul, ← map_mul, he, R.eqv, ← hδ]
    show δ (γ (δ.symm (δ _))) = _
    rw [δ.symm_apply_apply]
  · show MulAut.conj (ρ δ) (ρ γ) = 1
    rw [hk γ fun N a b c d => hγ N a b c fun V O δ hV h => d V O hV h.1 δ h.2, map_one]
end

theorem secondDerived_comap_le {E F : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (φ : E →* F) (hc : Continuous φ) (V : Subgroup F) : D2 (V.comap φ) ≤ (D2 V).comap φ := by
  have h : ∀ (A : Subgroup E) (B : Subgroup F), A ≤ B.comap φ → ⁅A, A⁆.topologicalClosure ≤ ⁅B, B⁆.topologicalClosure.comap φ :=
    fun A B h => Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x hx y hy => Subgroup.le_topologicalClosure _ (by
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (h hx) (h hy))) ((Subgroup.isClosed_topologicalClosure _).preimage hc)
  exact h _ _ (h _ _ le_rfl)
end ProPGrothendieck.MetabelianQuotients
