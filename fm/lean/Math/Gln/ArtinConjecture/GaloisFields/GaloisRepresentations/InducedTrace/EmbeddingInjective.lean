import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.InducedCharacterFormula
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedCharacter
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedTraceFormula
open LocalCorrespondence (lf)
open CharactersWithLocalConditions

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

instance ext_fin (v : RamanujanSelberg.Pl F) : Finite (v.Extension (𝓞 K)) := by
  exact Extension.finite (𝓞 F) F K (𝓞 K) v

theorem exE (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) : ∃ e : LocalCorrespondence.Ext (lf v) (lf u.1), e.Over := by
  have := hL.2.1.2.2 F K u.1
  rwa [u.2] at this

def eE (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) : LocalCorrespondence.Ext (lf v) (lf u.1) := (exE hL u).choose
theorem over_eE (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) : (eE hL u).Over := (exE hL u).choose_spec

def ExtensionModel (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (lf v)) (u : v.Extension (𝓞 K)) : LocalCorrespondence.LocalFieldModel (lf u.1) :=
  (exists_up M (eE hL u)).choose
theorem point_le_extensionModel (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (lf v)) (u : v.Extension (𝓞 K)) :
    M.pt.IsLocalExtension (ExtensionModel hL M u).pt := (exists_up M (eE hL u)).choose_spec.1
theorem extensionModel_embedding_compat (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (lf v)) (u : v.Extension (𝓞 K)) (z : Qb) :
    (eE hL u).b (M.ι z) = (ExtensionModel hL M u).ι z := (exists_up M (eE hL u)).choose_spec.2 z

def σU (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) : K →+* (lf v).Kb :=
  (tau (eE hL u)).comp (algebraMap K (u.1.adicCompletion K))

theorem σU_def (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) (y : K) :
    (eE hL u).b (σU hL u y) = algebraMap (lf u.1).K (lf u.1).Kb (algebraMap K (lf u.1).K y) := by
  unfold σU tau
  simp

theorem fixes_placeEmbedding_iff_mem (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (lf v)) (u : v.Extension (𝓞 K)) (w : (lf v).W) :
    (∀ y, w.1.1 (σU hL u y) = σU hL u y) ↔ (M.θ w : G) ∈ (ExtensionModel hL M u).pt.W := by
  set e := eE hL u
  constructor
  · intro hfix
    apply W_of_fix e M (ExtensionModel hL M u) (point_le_extensionModel hL M u) (extensionModel_embedding_compat hL M u) w
    intro a
    let φ₁ : u.1.adicCompletion K →+* (lf u.1).Kb :=
      (e.b.toRingHom.comp (w.1.1.toRingEquiv.toRingHom.comp e.b.symm.toRingHom)).comp
        (algebraMap (lf u.1).K (lf u.1).Kb)
    have hφ := gen_ext u e (over_eE hL u) φ₁ (algebraMap (lf u.1).K (lf u.1).Kb) (fun y => ?_) (fun b => ?_)
    · exact congrArg (fun φ => φ a) hφ
    · show e.b (w.1.1 (e.b.symm (algebraMap _ _ (algebraMap K _ y)))) = _
      have h1 : e.b.symm (algebraMap (lf u.1).K (lf u.1).Kb (algebraMap K _ y)) = σU hL u y := by
        rw [← σU_def hL u y]; exact e.b.symm_apply_apply _
      rw [h1, hfix y, σU_def]
    · show e.b (w.1.1 (e.b.symm (algebraMap _ _ (e.f b)))) = _
      rw [← e.comm, RingEquiv.symm_apply_apply, AlgEquiv.commutes, e.comm]
  · intro h y
    obtain ⟨g', hg'⟩ := (im_iff e M (ExtensionModel hL M u) (point_le_extensionModel hL M u) (extensionModel_embedding_compat hL M u) w).2 h
    apply e.b.injective
    rw [hg', σU_def, AlgEquiv.commutes]

section emb
variable (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (lf v))

abbrev Quo (u : v.Extension (𝓞 K)) : Type := ↥M.pt.W ⧸ ((ExtensionModel hL M u).pt.W).subgroupOf M.pt.W

def wOf {u : v.Extension (𝓞 K)} (x : Quo hL M u) : (lf v).W := M.θ.symm x.out

theorem theta_wOf {u : v.Extension (𝓞 K)} (x : Quo hL M u) : M.θ (wOf hL M x) = x.out :=
  MulEquiv.apply_symm_apply _ _

def emb (p : Σ u : v.Extension (𝓞 K), Quo hL M u) : K →+* (lf v).Kb :=
  (wOf hL M p.2).1.1.toRingEquiv.toRingHom.comp (σU hL p.1)

theorem emb_apply (p : Σ u : v.Extension (𝓞 K), Quo hL M u) (y : K) :
    emb hL M p y = (wOf hL M p.2).1.1 (σU hL p.1 y) := rfl

theorem placeEmbedding_algebraMap {v : RamanujanSelberg.Pl F} (u : v.Extension (𝓞 K)) (a : F) :
    σU hL u (algebraMap F K a) = algebraMap (lf v).K (lf v).Kb (algebraMap F (lf v).K a) := by
  unfold σU
  rw [RingHom.comp_apply, ← over_eE hL u a]
  exact tau_f _ _

theorem cosetEmbedding_over_place (p : Σ u : v.Extension (𝓞 K), Quo hL M u) : ArtinGalois.InducedFamilyCharacter.IsEmbeddingOver v (emb hL M p) := by
  intro a
  rw [emb_apply, placeEmbedding_algebraMap, AlgEquiv.commutes]

theorem emb_fix_iff (p : Σ u : v.Extension (𝓞 K), Quo hL M u) (g : (lf v).W) :
    (∀ y, g.1.1 (emb hL M p y) = emb hL M p y) ↔
      ((p.2.out⁻¹ * M.θ g * p.2.out : ↥M.pt.W) : G) ∈ (ExtensionModel hL M p.1).pt.W := by
  have hθ : M.θ ((wOf hL M p.2)⁻¹ * g * wOf hL M p.2) = p.2.out⁻¹ * M.θ g * p.2.out := by
    rw [map_mul, map_mul, map_inv, theta_wOf]
  rw [← hθ, ← fixes_placeEmbedding_iff_mem hL M p.1]
  set w := wOf hL M p.2
  constructor
  · intro h y
    show w.1.1⁻¹ (g.1.1 (w.1.1 (σU hL p.1 y))) = _
    rw [← emb_apply, h y, emb_apply]
    exact w.1.1.symm_apply_apply _
  · intro h y
    have h2 : w.1.1 (w.1.1.symm (g.1.1 (w.1.1 (σU hL p.1 y)))) = w.1.1 (σU hL p.1 y) :=
      congrArg w.1.1 (h y)
    rw [AlgEquiv.apply_symm_apply] at h2
    rw [emb_apply]
    exact h2
end emb

def twist {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (w : x.W) : LocalCorrespondence.Ext x y where
  f := e.f
  cont := e.cont
  b := (w.1.1.symm.toRingEquiv).trans e.b
  comm a := by
    show e.b (w.1.1.symm (algebraMap _ _ a)) = _
    rw [AlgEquiv.commutes, e.comm]

theorem twist_b {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (w : x.W) (z : x.Kb) : (twist e w).b z = e.b (w.1.1.symm z) := rfl

theorem twist_im {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (w : x.W) (g' : y.W) (g : x.W) :
    (twist e w).Im g' g ↔ e.Im g' (w⁻¹ * g * w) := by
  constructor
  · intro h z
    have := h (w.1.1 z)
    rw [twist_b, twist_b, AlgEquiv.symm_apply_apply] at this
    exact this
  · intro h z
    have := h (w.1.1.symm z)
    rw [twist_b, twist_b]
    change e.b (w.1.1.symm (g.1.1 (w.1.1 (w.1.1.symm z)))) = _ at this
    rw [AlgEquiv.apply_symm_apply] at this
    exact this

section emb2
variable (hL : LocalCorrespondence.LLC) {v : RamanujanSelberg.Pl F} (M : LocalCorrespondence.LocalFieldModel (lf v))

theorem emb_def (p : Σ u : v.Extension (𝓞 K), Quo hL M u) (y : K) :
    (twist (eE hL p.1) (wOf hL M p.2)).b (emb hL M p y) =
      algebraMap (lf p.1.1).K (lf p.1.1).Kb (algebraMap K (lf p.1.1).K y) := by
  rw [twist_b, emb_apply, AlgEquiv.symm_apply_apply, σU_def]

theorem emb_inj : Function.Injective (emb hL M (K := K) (v := v)) := by
  rintro ⟨u₁, x₁⟩ ⟨u₂, x₂⟩ h
  have hu : u₁ = u₂ := place_unique u₁ u₂ (twist (eE hL u₁) (wOf hL M x₁)) (twist (eE hL u₂) (wOf hL M x₂))
    (over_eE hL u₁) (over_eE hL u₂) (emb hL M ⟨u₁, x₁⟩) (emb_def hL M ⟨u₁, x₁⟩)
    (by rw [h]; exact emb_def hL M ⟨u₂, x₂⟩)
  subst hu
  have hfix : ∀ y, ((wOf hL M x₂)⁻¹ * wOf hL M x₁).1.1 (σU hL u₁ y) = σU hL u₁ y := by
    intro y
    have := congrArg (fun φ : K →+* (lf v).Kb => (wOf hL M x₂).1.1.symm (φ y)) h
    simp only [emb_apply, AlgEquiv.symm_apply_apply] at this
    exact this
  have hm := (fixes_placeEmbedding_iff_mem hL M u₁ _).1 hfix
  rw [map_mul, map_inv, theta_wOf, theta_wOf] at hm
  have hq : (QuotientGroup.mk x₂.out : Quo hL M u₁) = QuotientGroup.mk x₁.out :=
    QuotientGroup.eq.2 hm
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hq
  rw [hq]
end emb2

end ArtinGaloisProofs.InducedTraceFormula
