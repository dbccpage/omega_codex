import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.HeckeIwasawaMaps
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa
open DworkFamily.St (Fld Qb Zb Ql)

set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {e : DatumChange D} {c : Coef B}

theorem push_zero {A G H : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    (φ : G →ₜ* H) (V : OpenSubgroup H) : ∃ U : OpenSubgroup G, ∀ x : Iwasawa A G, proj U x = 0 → proj V (push A φ x) = 0 :=
  ⟨V.comap φ.toMonoidHom φ.continuous, fun x hx => by
    rw [proj_push φ (V.comap φ.toMonoidHom φ.continuous) V (fun _ h => h), hx, map_zero]⟩

theorem exists_openSubgroup_proj_iW_eq_zero (V : OpenSubgroup (WeightGroup D)) :
    ∃ U : OpenSubgroup (WeightGroup (d2 D e)), ∀ x : WeightIwasawaAlgebra (d2 D e) c, proj U x = 0 → proj V (iwasawaPushforward e c x) = 0 :=
  push_zero _ V

theorem evalWeight_comp_datumChange {χ : Arith D} {χ2 : Arith (d2 D e)} (hμ : χ.μ = 1) (hμ2 : χ2.μ = 1) (hδ : χ2.δ = χ.δ) {n : ℕ}
    {g : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (h : EvS χ n g) : EvS χ2 n (g.comp (iS e c n)) := by
  obtain ⟨⟨ha, hg, hk⟩, hd⟩ := h
  have key : ∀ a : WeightIwasawaAlgebra (d2 D e) c, iS e c n (algebraMap _ (LevelWeightDiamondAlgebra (d2 D e) c n) a) = algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (iwasawaPushforward e c a) :=
    fun a => MonoidAlgebra.mapRingHom_single _ _ _
  refine ⟨⟨fun o => ?_, fun w => ?_, fun k => ?_⟩, fun d => ?_⟩
  · show g (iS e c n _) = _
    rw [key, show iwasawaPushforward e c (algebraMap c.O _ o) = algebraMap c.O _ o from AlgHom.commutes _ _]
    exact ha o
  · show g (iS e c n (algebraMap (WeightIwasawaAlgebra (d2 D e) c) (LevelWeightDiamondAlgebra (d2 D e) c n) (of c.O w))) = _
    rw [key, show iwasawaPushforward e c (of c.O w) = of c.O (1 : WeightGroup D) from push_of _ _]
    refine (hg 1).trans ?_
    rw [hμ, hμ2]
    simp
  · obtain ⟨U, hU⟩ := hk k
    obtain ⟨U', hU'⟩ := exists_openSubgroup_proj_iW_eq_zero (e := e) (c := c) U
    refine ⟨U', fun x hx => ?_⟩
    have h1 := hU (iwasawaPushforward e c x) (hU' x hx)
    rw [RingHom.comp_apply] at h1 ⊢
    rw [RingHom.comp_apply, key]
    exact h1
  · show g (iS e c n _) = _
    rw [iS_of, hd, hδ]
    rfl

theorem eigensystem_comp_datumChange {χ : Arith D} {χ2 : Arith (d2 D e)} (hμ : χ.μ = 1) (hμ2 : χ2.μ = 1) (hδ : χ2.δ = χ.δ) {n : ℕ}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (h : EvF n χ φ f) : EvF n χ2 φ (f.comp (iT e c n)) := by
  refine ⟨?_, fun w i a hi hiN hs => ?_⟩
  · have : (f.comp (iT e c n)).comp (algebraMap (LevelWeightDiamondAlgebra (d2 D e) c n) (AbstractLevelHeckeAlgebra (d2 D e) c n))
        = (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))).comp (iS e c n) := RingHom.ext fun s => congrArg f (iT_algebraMap e c n s)
    rw [this]
    exact evalWeight_comp_datumChange hμ hμ2 hδ h.1
  · show f (iT e c n _) = _
    rw [iT_T_eq_T]
    exact h.2 w i a hi hiN hs

theorem exists_eigensystem_extension (hS : WeightRingProperties) {χ : Arith D} {χ2 : Arith (d2 D e)} (hμ : χ.μ = 1) (hμ2 : χ2.μ = 1) (hδ : χ2.δ = χ.δ)
    {n : ℕ} (hl : χ.Lev n) {φ : RamanujanSelberg.G D.K D.N → ℂ} {f2 : AbstractLevelHeckeAlgebra (d2 D e) c n →+* Ql B.p} (h : EvF n χ2 φ f2) :
    ∃ f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ φ f ∧ f.comp (iT e c n) = f2 := by
  obtain ⟨g, hg, -⟩ := ((hS B D c).2.2.1 χ).2 n hl |>.1
  have hl2 : χ2.Lev n := fun x => by rw [hδ]; exact hl x
  have eS : g.comp (iS e c n) = f2.comp (algebraMap _ _) :=
    ((((hS B (d2 D e) c).2.2.1 χ2).2 n hl2).1).unique (evalWeight_comp_datumChange hμ hμ2 hδ hg) h.1
  let X2 : Gen D n → Ql B.p := fun x => f2 (AbstractLevelHeckeAlgebra.mk (d2 D e) c (MvPolynomial.X x))
  let f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p := Ideal.Quotient.lift (heckeRelationIdeal D c n) (MvPolynomial.eval₂Hom g X2) (fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker _)).2 ?_ ha
    rintro _ ⟨w, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_X', map_one, X2]
    rw [← map_mul, ← map_one f2, ← map_sub]
    exact (congrArg f2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨w, rfl⟩))).trans (map_zero f2))
  refine ⟨f, ⟨?_, fun w i a hi hiN hs => ?_⟩, ?_⟩
  · have : f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g := RingHom.ext fun s => MvPolynomial.eval₂Hom_C _ _ _
    rw [this]
    exact hg
  · rw [← h.2 w i a hi hiN hs]
    unfold T
    rw [dif_pos ⟨hi, hiN⟩, dif_pos ⟨hi, hiN⟩]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  · refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun s => ?_) fun x => ?_)
    · show f (iT e c n (algebraMap (LevelWeightDiamondAlgebra (d2 D e) c n) (AbstractLevelHeckeAlgebra (d2 D e) c n) s)) = f2 (algebraMap _ _ s)
      rw [iT_algebraMap]
      exact (MvPolynomial.eval₂Hom_C _ _ _).trans (RingHom.congr_fun eS s)
    · show f (iT e c n (AbstractLevelHeckeAlgebra.mk (d2 D e) c (MvPolynomial.X x))) = _
      rw [show iT e c n (AbstractLevelHeckeAlgebra.mk (d2 D e) c (MvPolynomial.X x)) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X x) from
        MvPolynomial.eval₂Hom_X' _ _ _]
      exact MvPolynomial.eval₂Hom_X' _ _ _

theorem lim_d2 (hI : AutomorphicInputs) (hS : WeightRingProperties) (hOK : D.SatisfiesStandingConditions) {χ : Arith D} {χ2 : Arith (d2 D e)} (hμ : χ.μ = 1)
    (hμ2 : χ2.μ = 1) (hδ : χ2.δ = χ.δ) {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p}
    (hs : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ ∀ w, Toral w (Fs n)) (h : LimOf χ y Fs) :
    LimOf χ2 (y.comp (iBT e c)) Fs := by
  obtain ⟨f, hf, hl⟩ := h
  refine ⟨fun n => (f n).comp (iT e c n), ?_, fun t => hl (iBT e c t)⟩
  filter_upwards [hf, hs] with n h1 h2
  exact ⟨lev_d2 hI hS c e hOK hμ hμ2 hδ h1.1 h2.1 h2.2, eigensystem_comp_datumChange hμ hμ2 hδ h1.2⟩

end ArtinGaloisProofs.F9_germ
