import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.Part02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LayerMultiplicities.CompletionMapUnique
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.Isomorphism
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.layerMult
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par DworkFamily.St
open LocalCorrespondence (lf)

theorem smallF_cast {x : LocalCorrespondence.LF} {a b : ℕ} (h : a = b) (V : LocalCorrespondence.WD x a) (hV : SmallF V) :
    SmallF (h ▸ V : LocalCorrespondence.WD x b) := by
  subst h; exact hV

theorem chain_le {F L a b : Fld} (hc : Relation.ReflTransGen (IsPrimeIndexLayerStep F L) a b) : b ≤ a := by
  induction hc with
  | refl => exact le_rfl
  | tail _ hs ih => exact hs.1.trans ih

theorem relativeDecompositionGroup_anti {E E' : Fld} (hEE' : E ≤ E') {K : Fld} [NumberField K] {v : RamanujanSelberg.Pl K} (i : Qb →+* (lf v).Kb)
    (L : Fld) : RelativeDecompositionGroup E' i L ≤ RelativeDecompositionGroup E i L :=
  sup_le_sup_right (Subgroup.closure_mono fun _ hg => And.intro (IntermediateField.fixingSubgroup_antitone hEE' hg.1) hg.2) _

theorem relativeDecompositionGroup_le_gal {E L : Fld} (hEL : E ≤ L) {K : Fld} [NumberField K] {v : RamanujanSelberg.Pl K} (i : Qb →+* (lf v).Kb) :
    RelativeDecompositionGroup E i L ≤ Gal E :=
  sup_le ((Subgroup.closure_le _).2 fun _ hg => hg.1) (IntermediateField.fixingSubgroup_antitone hEL)

theorem dec_conj {F L : Fld} [NumberField F] [NumberField L] [FiniteDimensional ℚ L] (h : F ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois F L)
    {u : RamanujanSelberg.Pl F} (i : Qb →+* (lf u).Kb) (δ : AbsGaloisRat) (hδ : δ ∈ Gal F) :
    (IntermediateField.fixedField (RelativeDecompositionGroup F i L)).map ((δ⁻¹ : AbsGaloisRat) : Qb →ₐ[ℚ] Qb) =
      IntermediateField.fixedField (RelativeDecompositionGroup F (i.comp (δ : Qb →+* Qb)) L) := by
  have hLD : Gal L ≤ RelativeDecompositionGroup F i L := le_sup_right
  have hLD' : Gal L ≤ RelativeDecompositionGroup F (i.comp (δ : Qb →+* Qb)) L := le_sup_right
  have hδc : ∀ x, (δ : Qb →+* Qb) x = δ x := fun _ => rfl
  have hLF : Gal L ≤ Gal F := IntermediateField.fixingSubgroup_antitone h
  have hN := gal_normal h hg le_rfl h
  have hcL : ∀ c ∈ Gal F, ∀ g ∈ Gal L, c * g * c⁻¹ ∈ Gal L := fun c hc g hgL => by
    have := hN.conj_mem ⟨g, hLF hgL⟩ ((Subgroup.mem_subgroupOf).2 hgL) ⟨c, hc⟩
    exact (Subgroup.mem_subgroupOf).1 this
  have hD' : RelativeDecompositionGroup F (i.comp (δ : Qb →+* Qb)) L = (RelativeDecompositionGroup F i L).map (MulAut.conj δ⁻¹).toMonoidHom := by
    unfold RelativeDecompositionGroup
    rw [Subgroup.map_sup, MonoidHom.map_closure]
    congr 1
    · congr 1
      ext g
      simp only [Set.mem_image, Set.mem_setOf_eq, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      constructor
      · rintro ⟨hgF, t, ht⟩
        refine ⟨δ * g * δ⁻¹, ⟨mul_mem (mul_mem hδ hgF) (inv_mem hδ), t, fun z => ?_⟩, by group⟩
        have := ht (δ⁻¹ z)
        simp only [RingHom.coe_comp, Function.comp_apply, hδc] at this
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this]
        simp [AlgEquiv.aut_inv]
      · rintro ⟨g0, ⟨hg0F, t, ht⟩, rfl⟩
        refine ⟨mul_mem (mul_mem (inv_mem hδ) hg0F) hδ, t, fun z => ?_⟩
        simp only [RingHom.coe_comp, Function.comp_apply, hδc, AlgEquiv.mul_apply]
        rw [show δ (δ⁻¹ (g0 (δ z))) = g0 (δ z) by simp [AlgEquiv.aut_inv]]
        exact ht (δ z)
    · apply le_antisymm
      · intro g hgL
        refine ⟨δ * g * δ⁻¹, hcL δ hδ g hgL, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]; group
      · rintro _ ⟨g0, hg0, rfl⟩
        simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using hcL δ⁻¹ (inv_mem hδ) g0 hg0
  have hgal_map : ∀ (E : Fld) (σ g : AbsGaloisRat), g ∈ Gal (E.map (σ : Qb →ₐ[ℚ] Qb)) ↔ σ⁻¹ * g * σ ∈ Gal E := by
    intro E σ g
    simp only [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_map]
    constructor
    · intro hg' y hy
      have := hg' (σ y) ⟨y, hy, rfl⟩
      simp only [AlgEquiv.mul_apply]
      rw [this]; simp [AlgEquiv.aut_inv]
    · rintro hg' _ ⟨y, hy, rfl⟩
      have := hg' y hy
      simp only [AlgEquiv.mul_apply] at this
      have h2 := congrArg σ this
      simpa [AlgEquiv.aut_inv] using h2
  have hG : Gal ((IntermediateField.fixedField (RelativeDecompositionGroup F i L)).map ((δ⁻¹ : AbsGaloisRat) : Qb →ₐ[ℚ] Qb)) =
      Gal (IntermediateField.fixedField (RelativeDecompositionGroup F (i.comp (δ : Qb →+* Qb)) L)) := by
    ext g
    rw [hgal_map, gal_fixedField (L := L) _ hLD, gal_fixedField (L := L) _ hLD', hD', Subgroup.mem_map_equiv]
    simp [MulAut.conj_symm_apply]
  calc _ = IntermediateField.fixedField (Gal ((IntermediateField.fixedField (RelativeDecompositionGroup F i L)).map
          ((δ⁻¹ : AbsGaloisRat) : Qb →ₐ[ℚ] Qb))) := (InfiniteGalois.fixedField_fixingSubgroup _).symm
    _ = IntermediateField.fixedField (Gal (IntermediateField.fixedField (RelativeDecompositionGroup F (i.comp (δ : Qb →+* Qb)) L))) := by
          rw [hG]
    _ = _ := InfiniteGalois.fixedField_fixingSubgroup _

theorem stepC (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hRk : ArtinGalois.CharacterRestrictionTraces.RankEq) (hR : ArtinGalois.CharacterMultiplicity.ResMult) (hDec : ArtinGalois.CharacterRestrictionTraces.DecLayer)
    (hCM : ArtinGalois.CharacterRestrictionTraces.ConjMult) (hRC : ArtinGalois.CharacterRestrictionTraces.ResChar) (hPE : ArtinGalois.CharacterRestrictionTraces.PlaceEq) (hSF : ArtinGalois.CharacterRestrictionTraces.SameFamL)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {F L : Fld} [NumberField F] [NumberField L]
    (h : F ≤ L) (hfd : FiniteDimensional ℚ L) (hg : letI := ArtinGalois.alg h; IsGalois F L) {A : RamanujanSelberg.RealIsobaricSum F} (hA : IsSum A)
    {u : RamanujanSelberg.Pl F} (hu : ArtinGalois.BrauerParameterFamilies.UnrIn F L h u) {m : ℕ} (hm : A.rank = m) (X : LocalCorrespondence.WD (lf u) m)
    (i : Qb →+* (lf u).Kb) {E₀ : Fld} [NumberField E₀] (hFE₀ : F ≤ E₀) (hE₀l : ArtinGalois.FieldTowers.ALayer F L E₀)
    (w₀ : RamanujanSelberg.Pl E₀) (e₀ : LocalCorrespondence.Ext (lf u) (lf w₀)) (he₀ : letI := ArtinGalois.alg hFE₀; e₀.Over)
    (hsurj : Function.Surjective e₀.f) (hq : (lf u).q = (lf w₀).q)
    (hi₀ : RegularReciprocity.St.Over w₀ (e₀.b.toRingHom.comp i)) (SE₀ : RamanujanSelberg.RealIsobaricSum E₀) (hSE₀ : IsSum SE₀)
    (hAE₀ : letI := ArtinGalois.alg hFE₀; EqAtAlmostAllPlaces (isobaricSumDatum SE₀) (res E₀ (isobaricSumDatum A))) (ψ₀ : Fam E₀) (hψ₀ : OfSum r SE₀ ψ₀)
    (hn₀ : ψ₀.n = m) (hX : LocalCorrespondence.WD.IsRes e₀ X (hn₀ ▸ ψ₀.fin w₀ : LocalCorrespondence.WD (lf w₀) m))
    (iu : Qb →+* (lf u).Kb) (hiu : RegularReciprocity.St.Over u iu) (δ : AbsGaloisRat) (hδ : δ ∈ Gal F) (hδi : ∀ z, iu z = i (δ z))
    {E₀' : Fld} [NumberField E₀'] (hFE₀' : F ≤ E₀') (hE₀'l : ArtinGalois.FieldTowers.ALayer F L E₀')
    (hmap : E₀.map ((δ⁻¹ : AbsGaloisRat) : Qb →ₐ[ℚ] Qb) = E₀') (hGE₀' : Gal E₀' = RelativeDecompositionGroup F iu L) :
    Q r A X iu E₀' hFE₀' := by
  have hS : LocalCorrespondence.LocalDataNonempty := hM.llc.2.1
  intro SE' hSE' hAE' ψ' hψ' w' e' hw'u he' hie'
  obtain ⟨SE'', ψ'', hSE'', hAE'', hψ'', hnn, hC⟩ := hCM a ε r hL F L h hfd hg A hA u E₀ E₀' hFE₀ hFE₀' hE₀l hE₀'l
    (δ⁻¹) (inv_mem hδ) hmap SE₀ hSE₀ hAE₀ ψ₀ hψ₀
  obtain ⟨-, w₁, i₁, e₁, hi₁, ⟨-, he₁⟩, hsurj₁, hq₁, hi₁e⟩ := hDec F L h hfd hg u hu iu hiu E₀' hFE₀' hGE₀'
  have hw₁' : RegularReciprocity.St.Over w₁ (e₁.b.toRingHom.comp iu) := by
    have : e₁.b.toRingHom.comp iu = i₁ := RingHom.ext fun z => (hi₁e z).symm
    rw [this]; exact hi₁
  have hpl := hPE F E₀' hFE₀' u iu w' w₁ e' e₁ he' he₁ hie' hw₁'
  subst hpl
  letI := ArtinGalois.alg hFE₀'
  have hf : e'.f = e₁.f := over_f e' e₁ he' he₁
  have hon' : ∀ g : (lf u).W, ∃ g', e'.Im g' g := deg1_onto e' (hf ▸ hsurj₁) hq₁
  have hon₀ : ∀ g : (lf u).W, ∃ g', e₀.Im g' g := deg1_onto e₀ hsurj hq
  have hn' : ψ'.n = m := by
    rw [((hM.comp a ε r hL E₀' SE' hSE'.2).2 ψ' hψ').1, hRk F E₀' A SE' hA hSE' hAE', hm]
  obtain ⟨hsf, hiso⟩ := hSF a ε r hL E₀' SE' SE'' ψ' ψ'' hSE' hSE'' (ae_trans' hAE' (ae_symm' hAE'')) hψ' hψ''
  refine ⟨hn', fun U hU μ μ₂ hμ hμ₂ => ?_⟩
  obtain ⟨μ₁, -, hμ₁⟩ := hRC _ _ e₀ μ hμ
  have hconj : RegularReciprocity.St.Over w₀ (e₀.b.toRingHom.comp (iu.comp ((δ⁻¹ : AbsGaloisRat) : Qb →+* Qb))) := by
    have : iu.comp ((δ⁻¹ : AbsGaloisRat) : Qb →+* Qb) = i := RingHom.ext fun z => by
      show iu (δ⁻¹ z) = i z
      rw [hδi]
      simp [AlgEquiv.aut_inv]
    rw [this]; exact hi₀
  have h1 := hC w₀ w' e₀ e' iu he₀ he' hiu hconj hie' μ μ₁ μ₂ hμ hμ₁ hμ₂
  have h2 := ArtinGaloisProofs.a12.mult_iso (hiso w') μ₂
  have h3 := mult_onto hR e₀ hon₀ X _ hX μ μ₁ hμ hμ₁
  have h4 := mult_onto hR e' hon' X U hU μ μ₂ hμ hμ₂
  rw [mult_cast'] at h1 h2 h3 ⊢
  rw [h4, ← h3, h1, h2]

end ArtinGaloisProofs.layerMult
