import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part06

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting.Kummer
open Function IntermediateField PadicSections.B ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.SectionDatumSenTheory (Au FinitePadicSubfield IsIsometryFixingField HoldsOnOpenSubgroup₂)
open PadicSections.G.LocalCurveModels (ConstantFieldWithResidueMap)
open PadicSections.G.ArtinSchreierPicard (Ac OnK)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

structure Constants (p : ℕ) [Fact p.Prime] where
  κ : Type
  [field : Field κ]
  base : ConstantFieldWithResidueMap p (PadicAlgCl p) κ
  extend : padicAbsGaloisGroup p →* Au p
  embedding_eq : base.j = algebraMap _ _
  extend_apply : ∀ σ c, extend σ c = σ • c
  isometry_iff : ∀ σ, PadicSections.G.SectionDatumSenTheory.Iso σ ↔ σ ∈ extend.range

attribute [instance] Constants.field

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {C : IntermediateField (PadicAlgCl p) F} (R : Constants p)

theorem fixes_bot (σ : padicAbsGaloisGroup p) : ∀ c ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)), σ c = c := by
  rintro _ ⟨c, rfl⟩
  exact σ.commutes c

namespace Constants

theorem nonempty [IsAlgClosed F] (hC : ProPGrothendieck.Cv C ∅) : Nonempty (Constants p) :=
  let ⟨κ, _, b, i, h₁, h₂, h₃⟩ := (constantsAndNormalCovering_holds p F C hC).1
  ⟨⟨κ, b, i, h₁, h₂, h₃⟩⟩

theorem extend_embedding (σ : padicAbsGaloisGroup p) (c : PadicAlgCl p) :
    R.extend σ (R.base.j c) = R.base.j (σ c) :=
  R.embedding_eq ▸ galois_apply_algebraMap_const R.extend_apply σ c

theorem liesOver {s : ConstantPreservingAut₃ (PadicAlgCl p) F} {σ : padicAbsGaloisGroup p} (h : OnK s σ.toRingEquiv) :
    AutLiesOver R.base s (R.extend σ) :=
  ⟨_, h, fun c => (R.extend_embedding σ c).symm⟩

theorem extend_inertia {σ : padicAbsGaloisGroup p} (h : ∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) :
    PadicSections.G.LocalCurveModels.IsInertiaElement₄ (fl ⊥) (R.extend σ) := by
  have norm_eq (c) : ‖R.base.j c‖ = ‖c‖ := R.embedding_eq ▸ PadicComplex.norm_extends p c
  have hσ := (gk_iff_fixes_intermediateField R.extend_apply R.isometry_iff ⊥ σ).2 (fixes_bot σ)
  refine ⟨hσ, ProPGrothendieck.CurveTowers.N.norm_sub_lt_one_of_forall_isAlgebraic hσ.1 fun c algebraic hc => ?_⟩
  obtain ⟨c, rfl⟩ := (R.base.ok.2.2.2 c).2 algebraic
  rw [extend_embedding, ← map_sub, norm_eq]
  exact h c (norm_eq c ▸ hc)

theorem eventually_extends [IsAlgClosed F] (hC : ProPGrothendieck.Cv C ∅) {k : FinitePadicSubfield p}
    {τ : Au p → ConstantPreservingAut₃ (PadicAlgCl p) C} (hτ : Ac R.base.j k τ) (J : Finset F) :
    HoldsOnOpenSubgroup₂ fun σ => ∀ σ₀, R.extend σ₀ = σ → ∃ a : ConstantPreservingAutomorphisms (PadicAlgCl p) F, a.1.2 = σ₀.toRingEquiv ∧
      (∀ z ∈ J, a.1.1 z = z) ∧ ∀ z : C, a.1.1 z = (τ σ).σ z := by
  obtain ⟨J', hJ'⟩ := (liftingStatement_holds p F C hC).1 J
  refine (ev_and ⟨k, fun _ h => h⟩ (ev_all J' hτ.smooth₅)).imp ?_
  rintro _ near _ hσ σ rfl
  obtain ⟨hk, fixes⟩ := near _ hσ
  obtain ⟨a, onConstants, onCurve⟩ := exists_extend_aut_of_onConstants hC (τ (R.extend σ)) (g := σ.toRingEquiv) fun c =>
    let ⟨c', h₁, h₂⟩ := hτ.cst _ hk c
    h₁.trans (congrArg _ (R.base.j.injective (h₂.trans (R.extend_embedding σ c))))
  obtain ⟨u, hu⟩ := hJ' a.1.1 fun z hz => (onCurve z).trans (congrArg _ (fixes z hz))
  let u' : ConstantPreservingAutomorphisms (PadicAlgCl p) F := ⟨(u.1.toRingEquiv, 1), fun c => u.1.commutes (algebraMap _ C c)⟩
  exact ⟨u' * a, (one_mul _).trans onConstants, hu,
    fun z => (congrArg u.1 (onCurve z)).trans (u.1.commutes _)⟩

end Constants

theorem isFunField [IsAlgClosed F] (hC : ProPGrothendieck.Cv C ∅) : IsFunField (PadicAlgCl p) C :=
  (curveKummerClass_of_freeValues ProPGrothendieck.AbsoluteGenusZero.completeCurveMapsFreeValues_holds p F C hC).1

variable {L : Subfield F} {π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p} {d : F ≃ₐ[L] F} {N n : ℕ}
  (h : IsCyclicCover C π d N)

def pair (γ : F ≃ₐ[L] F) : ConstantPreservingAutomorphisms (PadicAlgCl p) F :=
  ⟨(γ.toRingEquiv, (π γ).toRingEquiv), h.map_constant γ⟩

def restrict (γ : F ≃ₐ[L] F) : ConstantPreservingAut₃ (PadicAlgCl p) C :=
  (exists_restrict_aut_of_mapsTo (pair h γ) (h.map_mem γ) (h.map_mem γ⁻¹)).choose

theorem pair_apply (γ : F ≃ₐ[L] F) (z : C) : (pair h γ).1.1 z = (restrict h γ).σ z :=
  (exists_restrict_aut_of_mapsTo (pair h γ) (h.map_mem γ) (h.map_mem γ⁻¹)).choose_spec z

@[simp] theorem coe_restrict (γ : F ≃ₐ[L] F) (z : C) : ((restrict h γ).σ z : F) = γ z :=
  (pair_apply h γ z).symm

theorem restrict_mul (γ δ : F ≃ₐ[L] F) :
    (restrict h (γ * δ)).σ = (restrict h γ).σ * (restrict h δ).σ := by
  ext z
  simp

theorem coe_restrict_pow (a : ℕ) (z : C) : (((restrict h d).σ ^ a) z : F) = (d ^ a) z := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pow_succ', pow_succ', RingAut.mul_apply, coe_restrict, ih, AlgEquiv.mul_apply]

theorem restrict_commute (γ : F ≃ₐ[L] F) : Commute (restrict h γ).σ (restrict h d).σ :=
  RingEquiv.ext fun z => Subtype.ext (by simpa using h.commute γ z z.2)

theorem eventually_lifts [IsAlgClosed F] {k : FinitePadicSubfield p} {τ : Au p → ConstantPreservingAut₃ (PadicAlgCl p) C}
    (hτ : Ac R.base.j k τ) (J : Finset F) :
    HoldsOnOpenSubgroup₂ fun σ => ∃ γ, R.extend (π γ) = σ ∧ restrict h γ = τ σ ∧ ∀ z ∈ J, γ z = z := by
  classical
  obtain ⟨B, hB⟩ := h.form
  refine (R.eventually_extends h.curve hτ (J ∪ B)).imp fun _ near σ hσ => ?_
  obtain ⟨σ, rfl⟩ := (R.isometry_iff σ).1 hσ.1
  obtain ⟨a, ha, fixes, onCurve⟩ := near _ hσ σ rfl
  have onConstants (c) : a.1.1 (algebraMap _ F c) = algebraMap _ F (σ c) := by rw [a.2 c, ha]; rfl
  have fixesForm : L ≤ a.1.1.toRingHom.eqLocusField (.id F) := by
    refine hB.le.trans (Subfield.closure_le.2 ?_)
    rintro z (hz | ⟨c, rfl⟩)
    · exact fixes z (Finset.mem_union_right _ hz)
    · exact (onConstants _).trans (congrArg _ (σ.commutes c))
  refine ⟨{ a.1.1 with commutes' := fun z => fixesForm z.2 }, congrArg _ (AlgEquiv.ext fun c => ?_),
    lq_ext (RingEquiv.ext fun z => Subtype.ext ((coe_restrict h _ z).trans (onCurve z))),
    fun z hz => fixes z (Finset.mem_union_left _ hz)⟩
  exact (algebraMap _ F).injective ((h.map_constant _ c).symm.trans (onConstants c))

include h in
theorem exists_transcendental [IsAlgClosed F] :
    ∃ t : C, t.1 ∈ L ∧ Transcendental (PadicAlgCl p) t := by
  obtain ⟨y, hC, hy⟩ := h.root
  by_contra! none
  have algebraic (z) (hz : z ∈ L) : IsAlgebraic (PadicAlgCl p) z :=
    isAlgebraic_iff.1 (not_not.1 (none ⟨z, hC.ge (subset_adjoin _ _ (.inr hz))⟩ hz))
  have le : C ≤ algebraicClosure _ F := hC.le.trans (adjoin_le_iff.2 (Set.insert_subset
    (mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero h.ne_zero) (algebraic _ hy)))
    fun z hz => mem_algebraicClosure_iff.2 (algebraic z hz)))
  obtain ⟨z, hz, -⟩ := (isFunField h.curve).2.1
  exact hz (isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 (le z.2)))

theorem exists_curveAction [IsAlgClosed F] : ∃ (k₀ : FinitePadicSubfield p) (τ : _) (t : C), ∀ k : FinitePadicSubfield p,
    (∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ) →
    Ac R.base.j k τ ∧ IsCurveAction R.base k τ t (R.extend.comp π) (restrict h) d N := by
  obtain ⟨t, tL, ht⟩ := exists_transcendental h
  obtain ⟨k₁, τ, hτ⟩ := Pf.hA0 p _ R.κ C R.base (isFunField h.curve)
  obtain ⟨k₀, near⟩ := ev_and ⟨k₁, fun _ h => h⟩ (eventually_lifts R h hτ ∅)
  exact ⟨k₀, τ, t, fun k hk => ⟨galoisAction_mono_of_isCurveGroupOver hτ fun σ hσ => (near σ (hk σ hσ)).1,
    { transcendental := ht
      liesOver γ := R.liesOver (onConstants_of_restrict_eq (pair_apply h γ))
      fixes γ := Subtype.ext ((coe_restrict h γ t).trans (γ.commutes ⟨_, tL⟩))
      map_mul := restrict_mul h
      commute := restrict_commute h
      deck := (congrArg R.extend h.deck).trans (map_one _)
      pow_eq_one := RingEquiv.ext fun z =>
        Subtype.ext ((coe_restrict_pow h N z).trans (h.pow_apply z z.2))
      lifts σ hσ := (near σ (hk σ hσ)).2.imp fun _ hγ => ⟨hγ.1, hγ.2.1⟩ }⟩⟩

include h in
theorem exists_inertia {a : RingAut F} (ha : a ∈ inertialOver p L) :
    ∃ γ : F ≃ₐ[L] F, a = γ.toRingEquiv ∧ PadicSections.G.LocalCurveModels.IsInertiaElement₄ (fl ⊥) (R.extend (π γ)) := by
  let γ : F ≃ₐ[L] F := { a with commutes' := fun z => ha.1 z z.2 }
  refine ⟨γ, rfl, R.extend_inertia fun c hc => ?_⟩
  obtain ⟨c', image, close⟩ := ha.2 c hc
  rwa [(algebraMap (PadicAlgCl p) F).injective ((h.map_constant γ c).symm.trans image)]

theorem exists_tail (tails : Tails (inertialOver p L) C d.toRingEquiv N n) :
    ∃ (x w : C) (P : _), IsTail R.base (restrict h d).σ N x w P ∧
      ToldApart {γ | PadicSections.G.LocalCurveModels.IsInertiaElement₄ (fl ⊥) (R.extend.comp π γ)} d (p ^ N.factorization p) n
        fun δ => ProPGrothendieck.CurveTowers.L.AutomorphismPlaceCondition (restrict h δ) P := by
  obtain ⟨dvd, x, xC, w, wC, P, gauss, mem, equation, fixes, shifts, keeps, stabiliser, γ, apart⟩ :=
    tails
  have pow_apply (a : ℕ) (z) : (d.toRingEquiv ^ a) z = (d ^ a) z :=
    (DFunLike.congr_fun ((MulSemiringAction.toRingAut (F ≃ₐ[L] F) F).map_pow d a) z).symm
  have coe_pow (a : ℕ) (z : C) : (((restrict h d).σ ^ a) z : F) = (d.toRingEquiv ^ a) z := by
    rw [coe_restrict_pow, pow_apply]
  have lt_one (z : C) (hz : P.valuation z < 1) : (P.comap (algebraMap C F)).valuation z < 1 :=
    (ProPGrothendieck.FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (((ProPGrothendieck.FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 hz).imp Subtype.ext id)
  refine ⟨⟨x, xC⟩, ⟨w, wC⟩, P.comap (algebraMap C F),
    { dvd
      gauss := ProPGrothendieck.CurveTowers.L.Gs_comap_of_valuation_sub_eq_one R.embedding_eq gauss
      mem
      equation := lt_one _ equation
      fixes := Subtype.ext ((coe_restrict h d _).trans fixes)
      shifts := lt_one _ (by rw [← coe_pow _ ⟨w, wC⟩] at shifts; exact shifts)
      keeps z hz := Set.mem_of_eq_of_mem (s := (P : Set F)) (coe_pow _ z) (keeps z z.2 hz)
      stabiliser a ha := stabiliser a fun z zC hz => coe_pow a ⟨z, zC⟩ ▸ ha ⟨z, zC⟩ hz }, ?_⟩
  choose γ' hγ' inertia using fun i => exists_inertia R h (γ i).2
  refine ⟨fun i => ⟨γ' i, inertia i⟩, fun i k hik => ?_⟩
  obtain ⟨σ, hσ, a, differ, acts⟩ := apart i k hik
  obtain ⟨σ, rfl, inertial⟩ := exists_inertia R h hσ
  refine ⟨σ, inertial, a, differ, fun s z hz => lt_one _ ?_⟩
  have close := acts s z z.2 hz
  rw [hγ', RingAut.mul_apply, pow_apply] at close
  rw [AddSubgroupClass.coe_sub, coe_restrict]
  exact close

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting.Kummer
