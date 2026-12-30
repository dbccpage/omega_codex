import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Rigid
open Filter Topology IntermediateField ProPGrothendieck.MotivicMarkedExtensions.T1.E
open ProPGrothendieck.CurveTowers (ExtendsImageOnConstants ActsByRelation)

variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime] (Y : LocalCurve X p)

def Induces (γ : RingAut Y.Ω) (α : MulAut X.Δ) : Prop := ActsByRelation Y.h γ fun x y => y = α x

structure IsForm (T : Finset Y.Ω) : Prop where
  adjoin_eq : adjoin (PadicAlgCl p) (T : Set Y.Ω) = Y.M
  exists_lift : ∀ γ : RingAut Y.Ω, (∀ z ∈ padicSubfield p T, γ z = z) →
    ∃ e, ProPGrothendieck.CurveTowers.A.actsAsExtensionElement Y.ι Y.h X.Δ.subtype X.proj γ e

theorem exists_isForm : ∃ T, IsForm Y T := by
  obtain ⟨T, hT, hlift⟩ := ci_lo Y.group.1 X.Δ.range_subtype.symm Y.action
  exact ⟨T, hT, fun γ hγ => hlift γ (fun z hz => hγ z (Subfield.subset_closure (.inl hz)))
    fun c => hγ _ (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩

theorem apply_const (u : ProPGrothendieck.Ge Y.M) (c : PadicAlgCl p) :
    u.1 (algebraMap _ Y.Ω c) = algebraMap _ Y.Ω c :=
  u.1.commutes (algebraMap _ Y.M c)

def pairs (T : Finset Y.Ω) (Γ : Subgroup X.E) : Subgroup (RingAut Y.Ω × Γ) where
  carrier := {x | (∀ z ∈ T, x.1 z = z) ∧ ExtendsImageOnConstants Y.ι X.proj x.1 x.2.1}
  one_mem' := ⟨fun _ _ => rfl, 1, fun _ => rfl, fun y => by simp⟩
  mul_mem' := by
    rintro x y ⟨hT, g, hc, hι⟩ ⟨hT', g', hc', hι'⟩
    refine ⟨fun z hz => (congrArg x.1 (hT' z hz)).trans (hT z hz), g * g',
      fun z => (congrArg x.1 (hc' z)).trans (hc _), fun z => ?_⟩
    rw [Prod.snd_mul, Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply, hι, hι', RingAut.mul_apply]
  inv_mem' := by
    rintro x ⟨hT, g, hc, hι⟩
    refine ⟨fun z hz => x.1.symm_apply_eq.2 (hT z hz).symm, g.symm,
      fun z => x.1.symm_apply_eq.2 ?_, fun z => g.eq_symm_apply.2 ?_⟩
    · rw [hc, g.apply_symm_apply]
    · rw [← hι, ← AlgEquiv.mul_apply, ← map_mul]
      simp

variable {Y} {T : Finset Y.Ω}

theorem IsForm.exists_action (hT : IsForm Y T) {A : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (φ : A →* RingAut Y.Ω) (e : A → X.E) (hfix : ∀ a, ∀ z ∈ T, φ a z = z)
    (he : ∀ a, ExtendsImageOnConstants Y.ι X.proj (φ a) (e a)) (hφ : ∀ z, IsLocallyConstant (φ · z)) :
    ∃ (g : A →* RingAut (PadicAlgCl p)) (ρ : A →* MulAut X.Δ),
      (∀ a c, φ a (algebraMap _ Y.Ω c) = algebraMap _ Y.Ω (g a c)) ∧
      (∀ c, IsOpen {a | g a c = c}) ∧ (∀ a z, Y.ι (X.proj (e a) z) = g a (Y.ι z)) ∧
      (Continuous fun z : A × X.Δ => ρ z.1 z.2) ∧ ∀ a, Induces Y (φ a) (ρ a) := by
  replace hT := hT.adjoin_eq
  have hgroup := Y.group
  unfold Induces
  generalize Y.h = h at hgroup ⊢
  generalize Y.M = M at hT h hgroup ⊢
  subst hT
  obtain ⟨g, ρ, hg, hopen, hρ, hact⟩ :=
    ci_act hgroup φ hfix (fun a => (he a).imp fun _ => And.left) hφ
  refine ⟨g, ρ, hg, hopen, fun a z => ?_, hρ, fun a => (hact a _).2 fun _ => rfl⟩
  obtain ⟨g', hg', hι⟩ := he a
  exact (hι z).trans ((algebraMap _ Y.Ω).injective ((hg' _).symm.trans (hg a _)))

variable {L : Subfield Y.Ω}

theorem IsForm.isAlgebraic (hT : IsForm Y T) (hL : padicSubfield p T ≤ L) :
    Algebra.IsAlgebraic L Y.Ω := by
  have : Algebra.IsAlgebraic (adjoin (PadicAlgCl p) (T : Set Y.Ω)) Y.Ω :=
    hT.adjoin_eq ▸ Y.group.1.2.2.2.1
  exact ci_alg (p := p) (B := T) L (fun z hz => hL (Subfield.subset_closure (.inl hz)))
    fun c => hL (Subfield.subset_closure (.inr ⟨c, rfl⟩))

theorem IsForm.exists_hom (hT : IsForm Y T) (hL : padicSubfield p T ≤ L) :
    ∃ f : (Y.Ω ≃ₐ[L] Y.Ω) →* X.E, Continuous f ∧ (∀ γ, ExtendsImageOnConstants Y.ι X.proj γ.toRingEquiv (f γ)) ∧
      (∀ γ, Induces Y γ.toRingEquiv (MulAut.conjNormal (f γ))) ∧
      ∀ γ u, γ.toRingEquiv = u.1.toRingEquiv → f γ = Y.h u := by
  have := hT.isAlgebraic hL
  have hcentre (c : X.Δ) (hc : ∀ s, s * c = c * s) : c = 1 :=
    (ProPGrothendieck.MotivicMarkedExtensions.T1.t1e_sq_holds p Y.g Y.Ω X.Δ Y.M Y.h Y.ne_two Y.genus Y.group).1.le
      (Subgroup.mem_center_iff.2 hc)
  have hker : X.proj.ker = X.Δ.subtype.range := X.Δ.range_subtype.symm
  obtain ⟨f, hcont, hf⟩ : ∃ f : (Y.Ω ≃ₐ[L] Y.Ω) →* X.E, Continuous f ∧
      ∀ γ, ProPGrothendieck.CurveTowers.A.actsAsExtensionElement Y.ι Y.h X.Δ.subtype X.proj γ.toRingEquiv (f γ) := by
    obtain ⟨hM, hlift⟩ := hT
    have hgroup := Y.group
    generalize Y.h = h at hgroup hlift ⊢
    generalize Y.M = M at hM h hgroup hlift ⊢
    subst hM
    exact ci_loc hgroup continuous_subtype_val X.Δ.subtype_injective X.continuous hker hcentre L
      fun γ => ⟨fun z hz => γ.commutes ⟨z, hL (Subfield.subset_closure (.inl hz))⟩,
        hlift _ fun z hz => γ.commutes ⟨z, hL hz⟩⟩
  refine ⟨f, hcont, fun γ => (hf γ).1, fun γ u => ?_, fun γ u hu => ?_⟩
  · exact ((hf γ).2 u).imp fun v hv => ⟨hv.1, Subtype.ext hv.2⟩
  · exact ProPGrothendieck.CurveTowers.A.actsAsExtensionElement_unique X.Δ.subtype_injective hker hcentre Y.group.2.2.1 (hf γ)
      (hu ▸ ProPGrothendieck.CurveTowers.A.actsAsExtensionElement_galois hker u)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Rigid
