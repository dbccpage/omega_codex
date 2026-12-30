import Gln.ArtinConjecture.GaloisFields.Topology.RightTranslation.ConjugateLevel
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelTranslationSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def zT (X Y : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (z : (lev X Y).Z) : X.Z := (z.1, qT X (lev X Y) b z.2)
def translatedVertex (X Y : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N) (z : X.Z) : (lev X Y).Z := (z.1, qS X (lev X Y) b z.2)

variable {X Y : Setup K N} {b : FiniteAdelicGeneralLinear₂ K N} (hb : ∀ u, u ∈ (lev X Y).U ↔ b⁻¹ * u * b ∈ X.U)
include hb

theorem zT_zS_cancel (z : X.Z) : zT X Y b (translatedVertex X Y b z) = z := Prod.ext rfl (qT_qS_cancel hb z.2)
theorem zS_zT_cancel (z : (lev X Y).Z) : translatedVertex X Y b (zT X Y b z) = z := Prod.ext rfl (qS_qT_cancel hb z.2)

theorem zS_injective : Function.Injective (translatedVertex X Y b) := fun z z' h => by
  rw [← zT_zS_cancel hb z, ← zT_zS_cancel hb z', h]

theorem zT_vact_comm (g : GL (Fin N) K) (z : (lev X Y).Z) : zT X Y b ((lev X Y).vertexAction₂ g z) = X.vertexAction₂ g (zT X Y b z) :=
  Prod.ext rfl (qT_smul_comm hb _ _)

theorem zS_vact_comm (g : GL (Fin N) K) (z : X.Z) : translatedVertex X Y b (X.vertexAction₂ g z) = (lev X Y).vertexAction₂ g (translatedVertex X Y b z) :=
  Prod.ext rfl (qS_smul_comm hb _ _)

variable (hX : X.Std)
include hX

omit hb hX in
theorem exists_out_quotientTranslate (q : FiniteAdelicGeneralLinear₂ K N ⧸ (lev X Y).U) : ∃ u ∈ X.U, (qT X (lev X Y) b q).out = q.out * b * u := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (q.out * b)
  exact ⟨u.1, u.2, hu⟩

theorem inLattice_out_quotientTranslate_iff (q : FiniteAdelicGeneralLinear₂ K N ⧸ (lev X Y).U) (v : Fin N → K) :
    Setup.InLat (qT X (lev X Y) b q).out v ↔ Setup.InLat (q.out * b) v := by
  obtain ⟨u, hu, e⟩ := exists_out_quotientTranslate q
  rw [e]
  exact inLattice_mul_maximalCompact_iff (hX u hu)

theorem adet_out_qT (q : FiniteAdelicGeneralLinear₂ K N ⧸ (lev X Y).U) : Setup.adet (qT X (lev X Y) b q).out = Setup.adet (q.out * b) := by
  obtain ⟨u, hu, e⟩ := exists_out_quotientTranslate q
  rw [e]
  exact adet_mul_of_mem_KO _ (hX u hu)

theorem scaleFreeLength_zT (z : (lev X Y).Z) (v : Fin N → K) : X.scaleFreeLength (zT X Y b z) v = twistedNormalizedLength (lev X Y) b z v := by
  unfold Setup.scaleFreeLength twistedNormalizedLength Setup.m
  rw [show (zT X Y b z).2 = qT X (lev X Y) b z.2 from rfl, adet_out_qT hb hX]
  rfl

theorem twistedNormalizedLength_zS (z : X.Z) (v : Fin N → K) : twistedNormalizedLength (lev X Y) b (translatedVertex X Y b z) v = X.scaleFreeLength z v := by
  rw [← scaleFreeLength_zT hb hX, zT_zS_cancel hb]

theorem inLattice_out_inverseTranslate_iff (z : X.Z) (v : Fin N → K) :
    Setup.InLat ((translatedVertex X Y b z).2.out * b) v ↔ Setup.InLat z.2.out v := by
  rw [← inLattice_out_quotientTranslate_iff hb hX]
  show Setup.InLat (qT X (lev X Y) b (qS X (lev X Y) b z.2)).out v ↔ _
  rw [qT_qS_cancel hb]

theorem adet_out_qS_mul (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Setup.adet ((qS X (lev X Y) b q).out * b) = Setup.adet q.out := by
  rw [← adet_out_qT hb hX, qT_qS_cancel hb]

omit hX

def eS : X.Z ≃ᵐ (lev X Y).Z where
  toFun := translatedVertex X Y b
  invFun := zT X Y b
  left_inv := fun z => zT_zS_cancel hb z
  right_inv := fun z => zS_zT_cancel hb z
  measurable_toFun := measurable_fst.prodMk ((Measurable.of_discrete (f := qS X (lev X Y) b)).comp measurable_snd)
  measurable_invFun := measurable_fst.prodMk ((Measurable.of_discrete (f := qT X (lev X Y) b)).comp measurable_snd)

theorem mp_S : MeasurePreserving (translatedVertex X Y b) X.μ (lev X Y).μ := by
  refine ⟨(eS hb).measurable, ?_⟩
  have h2 : (Measure.count : Measure (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)).map (qS X (lev X Y) b) =
      (Measure.count : Measure (FiniteAdelicGeneralLinear₂ K N ⧸ (lev X Y).U)) := by
    refine Measure.ext_of_singleton fun q => ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton q),
      show qS X (lev X Y) b ⁻¹' {q} = {qT X (lev X Y) b q} by
        ext p
        constructor
        · intro hp
          have hp' : qS X (lev X Y) b p = q := hp
          show p = qT X (lev X Y) b q
          rw [← hp', qT_qS_cancel hb]
        · intro hp
          have hp' : p = qT X (lev X Y) b q := hp
          show qS X (lev X Y) b p = q
          rw [hp', qS_qT_cancel hb],
      Measure.count_singleton, Measure.count_singleton]
  show X.μ.map (Prod.map id (qS X (lev X Y) b)) = _
  rw [Setup.μ, ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, h2]
  rfl

theorem int_S (s : Set (lev X Y).Z) (f : (lev X Y).Z → ℂ) :
    ∫ z in translatedVertex X Y b ⁻¹' s, f (translatedVertex X Y b z) ∂X.μ = ∫ z in s, f z ∂(lev X Y).μ :=
  (mp_S hb).setIntegral_preimage_emb (eS hb).measurableEmbedding f s

theorem isFundamentalDomain_preimage_inverseTranslate {D : Set (lev X Y).Z} (hD : (lev X Y).IsStrictFundamentalDomain D) : X.IsStrictFundamentalDomain (translatedVertex X Y b ⁻¹' D) := by
  refine ⟨hD.1.preimage (eS hb).measurable, fun z hz => hD.2.1 (translatedVertex X Y b z) hz, fun z hz => ?_⟩
  have e : ∀ g : GL (Fin N) K, ((X.act g z.1, iK K N g • z.2) ∈ translatedVertex X Y b ⁻¹' D ↔
      ((lev X Y).act g (translatedVertex X Y b z).1, iK K N g • (translatedVertex X Y b z).2) ∈ D) := by
    intro g
    show translatedVertex X Y b (X.vertexAction₂ g z) ∈ D ↔ _
    rw [zS_vact_comm hb]
    rfl
  exact (existsUnique_congr e).2 (hD.2.2 (translatedVertex X Y b z) hz)

end ArtinGaloisProofs.LabelTranslationSplit
