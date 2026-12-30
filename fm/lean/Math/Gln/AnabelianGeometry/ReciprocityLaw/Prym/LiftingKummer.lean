import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingDescent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Function Module PadicSections.B ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.SectionDatumSenTheory (Au FinitePadicSubfield IsIsometryFixingField HoldsOnOpenSubgroup₂)
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

namespace Kummer
variable {p r : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[p] V]

section LinearAlgebra
variable {W X Y : Type} [AddCommGroup W] [Module ℚ_[p] W] [AddCommGroup X] [Module ℚ_[p] X]
  [AddCommGroup Y] [Module ℚ_[p] Y] (φ : W ≃ₗ[ℚ_[p]] V)

theorem map_cyclotomicPart {A : End ℚ_[p] W} {B : End ℚ_[p] V} (h : ∀ v, φ (A v) = B (φ v))
    (N : ℕ) : (cyclotomicPart A N).map φ.toLinearMap = cyclotomicPart B N := by
  ext v
  obtain ⟨v, rfl⟩ := φ.surjective v
  rw [Submodule.mem_map_equiv, φ.symm_apply_apply, mem_cyclotomicPart, ← φ.map_eq_zero_iff]
  exact (map_aeval φ.toLinearMap h _ v).congr_left

theorem exists_equiv_of_range_eq {f : W →ₗ[ℚ_[p]] X} {g : V →ₗ[ℚ_[p]] X} (hf : Injective f)
    (hg : Injective g) (h : f.range = g.range) : ∃ φ : W ≃ₗ[ℚ_[p]] V, ∀ v, g (φ v) = f v :=
  ⟨(LinearEquiv.ofInjective f hf).trans ((LinearEquiv.ofEq _ _ h).trans
    (LinearEquiv.ofInjective g hg).symm),
    fun _ => congrArg Subtype.val ((LinearEquiv.ofInjective g hg).apply_symm_apply _)⟩

theorem isSimple_of_twist {G : Type} [Group G] {g' : G →* End ℚ_[p] W} {g : G →* End ℚ_[p] V}
    {χ : G → ℚ_[p]} (twist : ∀ γ v, φ (g' γ v) = χ γ • g γ (φ v)) {d : G} (hd : χ d = 1)
    (simple : IsSimple g' d) : IsSimple g d := by
  refine ⟨fun U hU => ?_, fun f hf => ?_⟩
  · have injective := Submodule.comap_injective_of_surjective (f := φ.toLinearMap) φ.surjective
    refine (simple.1 (U.comap φ.toLinearMap) fun γ v hv => ?_).imp
      (fun h => injective (h.trans φ.ker.symm)) fun h => injective h
    exact show φ _ ∈ U from twist γ v ▸ U.smul_mem _ (hU γ _ hv)
  · let c := φ.symm.conjAlgEquiv ℚ_[p]
    have hc (γ) : g' γ = χ γ • c (g γ) := LinearMap.ext fun v =>
      (φ.eq_symm_apply.2 (twist γ v)).trans (map_smul _ _ _)
    have mem := simple.2 (c f) fun γ => hc γ ▸ ((hf γ).map c).smul_right _
    rw [hc, hd, one_smul] at mem
    obtain ⟨f', hf', eq⟩ := (c.toAlgHom.map_adjoin_singleton (g d)).ge mem
    exact c.injective eq ▸ hf'

variable (Θ : X →ₗ[ℚ_[p]] Y)

variable (r) in
def transport : (W →ₗ[ℚ_[p]] Fin r → X) →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] Fin r → Y where
  toFun ψ := Θ.compLeft _ ∘ₗ ψ ∘ₗ φ.symm.toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem transport_apply (ψ : W →ₗ[ℚ_[p]] Fin r → X) (v : W) (i : Fin r) :
    transport r φ Θ ψ (φ v) i = Θ (ψ v i) :=
  congrArg (fun v => Θ (ψ v i)) (φ.symm_apply_apply v)

theorem transport_comp {A : End ℚ_[p] W} {B : End ℚ_[p] V} (h : ∀ v, φ (A v) = B (φ v))
    (ψ : W →ₗ[ℚ_[p]] Fin r → X) : transport r φ Θ (ψ ∘ₗ A) = transport r φ Θ ψ ∘ₗ B := by
  ext v i
  obtain ⟨v, rfl⟩ := φ.surjective v
  simp only [LinearMap.comp_apply, ← h, transport_apply]

variable {Θ}

theorem transport_ne_zero (hΘ : Injective Θ) {ψ : W →ₗ[ℚ_[p]] Fin r → X} (hψ : ψ ≠ 0) :
    transport r φ Θ ψ ≠ 0 := by
  refine fun h => hψ (LinearMap.ext fun v => funext fun i => hΘ ?_)
  rw [← transport_apply φ, h]
  exact Θ.map_zero.symm

theorem exists_lift (hΘ : Injective Θ) (f : W →ₗ[ℚ_[p]] Y) (hf : ∀ v, f v ∈ Θ.range) :
    ∃ f' : W →ₗ[ℚ_[p]] X, ∀ v, Θ (f' v) = f v :=
  ⟨(LinearEquiv.ofInjective Θ hΘ).symm.toLinearMap ∘ₗ f.codRestrict _ hf,
    fun _ => congrArg Subtype.val ((LinearEquiv.ofInjective Θ hΘ).apply_symm_apply _)⟩

theorem exists_transport (hΘ : Injective Θ) {ψ : V →ₗ[ℚ_[p]] Fin r → Y}
    (hψ : ∀ v i, ψ v i ∈ Θ.range) : ∃ ψ', transport r φ Θ ψ' = ψ := by
  choose f hf using fun i => exists_lift hΘ (.proj i ∘ₗ ψ ∘ₗ φ.toLinearMap) fun v => hψ (φ v) i
  exact ⟨.pi f, LinearMap.ext (φ.surjective.forall.2 fun v => funext fun i =>
    (transport_apply φ Θ _ v i).trans (hf i v))⟩

variable {Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → Y)}

theorem comap_transport_ne_bot (hΘ : Injective Θ) (hΨ : ∀ ψ ∈ Ψ, ∀ v i, ψ v i ∈ Θ.range)
    (ne : Ψ ≠ ⊥) : Ψ.comap (transport r φ Θ) ≠ ⊥ := by
  obtain ⟨ψ, hψ, ne⟩ := Ψ.ne_bot_iff.1 ne
  obtain ⟨ψ, rfl⟩ := exists_transport φ hΘ (hΨ ψ hψ)
  exact (Submodule.ne_bot_iff _).2 ⟨ψ, hψ, fun h => ne (by rw [h, map_zero])⟩

theorem exists_mem_iSup_range (hΘ : Injective Θ) (hΨ : ∀ ψ ∈ Ψ, ∀ v i, ψ v i ∈ Θ.range)
    {y : Fin r → Y} (hy : y ∈ ⨆ ψ ∈ Ψ, ψ.range) :
    ∃ x ∈ ⨆ ψ ∈ Ψ.comap (transport r φ Θ), LinearMap.range ψ, ∀ i, Θ (x i) = y i := by
  have le : ⨆ ψ ∈ Ψ, ψ.range ≤
      (⨆ ψ ∈ Ψ.comap (transport r φ Θ), LinearMap.range ψ).map (Θ.compLeft _) := by
    refine iSup₂_le fun ψ hψ => ?_
    obtain ⟨ψ, rfl⟩ := exists_transport φ hΘ (hΨ ψ hψ)
    rintro _ ⟨v, rfl⟩
    exact ⟨_, Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hψ ⟨_, rfl⟩), rfl⟩
  obtain ⟨x, hx, rfl⟩ := le hy
  exact ⟨x, hx, fun _ => rfl⟩

def Intertwines {U : Submodule ℚ_[p] X} (ψ : U →ₗ[ℚ_[p]] Fin r → Y) (A : End ℚ_[p] X)
    (B : End ℚ_[p] Y) : Prop :=
  ∀ v v' : U, v'.1 = A v → ∀ i, ψ v' i = B (ψ v i)

theorem eventually_forall_intertwines [FiniteDimensional ℚ_[p] X] [FiniteDimensional ℚ_[p] Y]
    {U : Submodule ℚ_[p] X} (Ψ : Submodule ℚ_[p] (U →ₗ[ℚ_[p]] Fin r → Y)) {A : Au p → End ℚ_[p] X}
    {B : Au p → End ℚ_[p] Y} (h : ∀ ψ ∈ Ψ, HoldsOnOpenSubgroup₂ fun σ => Intertwines ψ (A σ) (B σ)) :
    HoldsOnOpenSubgroup₂ fun σ => ∀ ψ ∈ Ψ, Intertwines ψ (A σ) (B σ) := by
  obtain ⟨s, rfl⟩ : Ψ.FG := IsNoetherian.noetherian Ψ
  refine (ev_all Finset.univ fun ψ : s => h ψ (Submodule.subset_span ψ.2)).imp
    fun _ near σ hσ ψ hψ v v' hv i => ?_
  induction hψ using Submodule.span_induction with
  | mem ψ hψ => exact near σ hσ ⟨ψ, hψ⟩ (Finset.mem_univ _) v v' hv i
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul _ _ _ h₁ => simp [h₁]

end LinearAlgebra

variable {F Ω : Type} [Field F] [Algebra (PadicAlgCl p) F] [Field Ω] [Algebra (PadicAlgCl p) Ω]
  {C : IntermediateField (PadicAlgCl p) F} {X : IntermediateField (PadicAlgCl p) Ω}

variable (C) in
structure KummerMap where
  T : PicardTorsionBasis p (PadicAlgCl p) C
  toClass : (Fin T.w → ℚ_[p]) ≃ₗ[ℚ_[p]] PadicH1OfSubfield p C
  germ : (Fin T.w → ℚ_[p]) →ₗ[ℚ_[p]] PadicGermSpace p (PadicAlgCl p) F
  germ_injective : Injective germ
  range_germ : germ.range = GermSpanOfClasses p C
  correspondence : ∀ A ∈ RationalSpanOfAutomorphismsOver p id, ∀ B : End ℚ_[p] _, (∀ v, germ (B v) = A (germ v)) → IsRationalCorrespondence₂ T B
  germ_natural : ∀ {a : ConstantPreservingAutomorphisms (PadicAlgCl p) F} {s : ConstantPreservingAut₃ (PadicAlgCl p) C},
    (∀ z : C, a.1.1 z = s.σ z) → ∀ v, germ (ms T s v) = cq a.1.2 • ac p a (germ v)
  moves_iff : ∀ {a : ConstantPreservingAutomorphisms (PadicAlgCl p) F} {s : ConstantPreservingAut₃ (PadicAlgCl p) C}, (∀ z : C, a.1.1 z = s.σ z) →
    ∀ v v', CarriesFunctionTo a.1.1 (toClass v).1 (toClass v').1 ↔ cq a.1.2 • v' = ms T s v

theorem KummerMap.nonempty [IsAlgClosed F] (hC : ProPGrothendieck.Cv C ∅) : Nonempty (KummerMap C) := by
  obtain ⟨T, e, Θ, injective, range, correspondence, natural⟩ :=
    germ_map_cyclotomic_twist_equivariant hC ge_holds (curveKummerClass_of_freeValues ProPGrothendieck.AbsoluteGenusZero.completeCurveMapsFreeValues_holds) kummerMapNaturality_holds (automorphismSumsCorrespondences_of_germsNatural ge_holds (curveKummerClass_of_freeValues ProPGrothendieck.AbsoluteGenusZero.completeCurveMapsFreeValues_holds))
  exact ⟨⟨T, e, Θ, injective, range, correspondence, fun h v => (natural _ _ h v).1,
    fun h v => (natural _ _ h v).2⟩⟩

variable (R : Constants p) (K : KummerMap C) (K' : KummerMap X)

theorem KummerMap.exists_correspondence [IsAlgClosed Ω] (hX : ProPGrothendieck.Cv X ∅) {a : ConstantPreservingAutomorphisms (PadicAlgCl p) Ω}
    {s : ConstantPreservingAut₃ (PadicAlgCl p) X} (hs : ∀ z : X, a.1.1 z = s.σ z)
    {A : End ℚ_[p] (PadicGermSpace p (PadicAlgCl p) Ω)} (hA : A ∈ RationalSpanOfAutomorphismsOver p a.1.2)
    (keeps : ∀ v, A (K'.germ v) ∈ K'.germ.range) :
    ∃ B, IsRationalCorrespondence₂ K'.T B ∧ ∀ v, K'.germ (ms K'.T s (B v)) = cq a.1.2 • A (K'.germ v) := by
  obtain ⟨ac_one, ac_mul⟩ := (ge_holds p Ω X hX).1
  have hs' (z : X) : a⁻¹.1.1 z = s.inv.σ z :=
    a.1.1.symm_apply_eq.2 ((hs _).trans (congrArg _ (s.σ.apply_symm_apply z))).symm
  obtain ⟨B, hB⟩ := exists_lift K'.germ_injective (ac p a⁻¹ ∘ₗ A ∘ₗ K'.germ) fun v => by
    obtain ⟨u, hu⟩ := keeps v
    refine ⟨(cq a⁻¹.1.2)⁻¹ • ms K'.T s.inv u, ?_⟩
    rw [map_smul, K'.germ_natural hs', inv_smul_smul₀ (padicCyclotomicCharacter_ne_zero _), hu]
    rfl
  refine ⟨B, K'.correspondence (ac p a⁻¹ * A) ?_ B hB, fun v => ?_⟩
  · clear keeps hB
    induction hA using Submodule.span_induction with
    | mem _ hA =>
      obtain ⟨a', ha', rfl⟩ := hA
      exact Submodule.subset_span
        ⟨a⁻¹ * a', funext fun c => a.1.2.symm_apply_eq.2 (congrFun ha' c), ac_mul _ _⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul c _ _ h₁ => rw [Subfield.smul_def, mul_smul_comm]; exact Submodule.smul_mem _ c h₁
  · rw [K'.germ_natural hs, hB, LinearMap.comp_apply, ← End.mul_apply, ← ac_mul, mul_inv_cancel,
      ac_one]
    rfl

theorem actsByCorrespondences [IsAlgClosed Ω] (hX : ProPGrothendieck.Cv X ∅) {W : Type} [AddCommGroup W]
    [Module ℚ_[p] W] (φ : W ≃ₗ[ℚ_[p]] V) {σ : padicAbsGaloisGroup p} {f' : End ℚ_[p] W} {f : End ℚ_[p] V}
    (twist : ∀ v, φ (f' v) = cq σ.toRingEquiv • f (φ v)) {t : X}
    (lifts : ∃ (a : ConstantPreservingAutomorphisms (PadicAlgCl p) Ω) (s : ConstantPreservingAut₃ (PadicAlgCl p) X), a.1.2 = σ.toRingEquiv ∧
      s.σ t = t ∧ ∀ z : X, a.1.1 z = s.σ z)
    {Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (PadicAlgCl p) Ω)}
    (hΨ : ∀ ψ ∈ Ψ, ∀ v i, ψ v i ∈ K'.germ.range)
    (acts : ∃ A : Fin r → Fin r → RationalSpanOfAutomorphismsOver p σ, (∀ ψ ∈ Ψ, ∀ v i, ψ (f v) i = ∑ j, (A i j).1 (ψ v j)) ∧
      ∀ x ∈ GermSpanOfClasses p X, ∀ j, (fun i => (A i j).1 x) ∈ ⨆ ψ ∈ Ψ, ψ.range) :
    ActsByCorrespondences R.base K'.T t (Ψ.comap (transport r φ K'.germ)) (R.extend σ) f' := by
  obtain ⟨a, s, ha, fixes, hs⟩ := lifts
  obtain ⟨A, acts, image⟩ := acts
  choose x mem hx using fun v j =>
    exists_mem_iSup_range φ K'.germ_injective hΨ (image (K'.germ v) (K'.range_germ.le ⟨v, rfl⟩) j)
  choose B rational hB using fun i j => K'.exists_correspondence hX hs (A := (A i j).1)
    (by rw [ha]; exact (A i j).2) fun v => ⟨_, hx v j i⟩
  refine ⟨s, B, R.liesOver (ha ▸ onConstants_of_restrict_eq hs), fixes, rational,
    fun ψ hψ v i => K'.germ_injective ?_, fun v j => ?_⟩
  · rw [← transport_apply φ, twist, map_smul, Pi.smul_apply, acts _ hψ, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [transport_apply, hB, ha]
  · refine Set.mem_of_eq_of_mem (funext fun i => K'.germ_injective ?_)
      (Submodule.smul_mem _ (cq a.1.2) (mem v j))
    rw [hB, Pi.smul_apply, map_smul, hx]

theorem exists_finset_intertwines [IsAlgClosed F] [IsAlgClosed Ω] (hC : ProPGrothendieck.Cv C ∅)
    (hX : ProPGrothendieck.Cv X ∅) {T : PicardTorsionBasis p (PadicAlgCl p) C} {T' : PicardTorsionBasis p (PadicAlgCl p) X}
    {U : Submodule ℚ_[p] (Fin T.w → ℚ_[p])} {ψ : U →ₗ[ℚ_[p]] Fin r → Fin T'.w → ℚ_[p]}
    (hψ : ∀ i, ∃ f, ∃ m ≠ (0 : ℤ), PadicSections.G.LocalCurveModels.IsCorrespondence₂ f ∧ ∀ v : U, f (T.b v) = T'.b (m • ψ v i)) :
    ∃ (J : Finset C) (J' : Finset X), ∀ g s s', OnK s g → OnK s' g → (∀ z ∈ J, s.σ z = z) →
      (∀ z ∈ J', s'.σ z = z) → Intertwines ψ (ms T s) (ms T' s') := by
  classical
  choose f m hm correspondence hf using hψ
  choose J J' hJ using fun i => Pf.hCJ _ _ _ _ (isFunField hC) (isFunField hX) (correspondence i)
  refine ⟨Finset.univ.biUnion J, Finset.univ.biUnion J', fun g s s' hs hs' fix fix' v v' hv i => ?_⟩
  refine smul_right_injective _ (Int.cast_ne_zero (α := ℚ_[p]) |>.2 (hm i)) (tb_eq_of_forall_smul_eq T' fun c => ?_)
  have commute := hJ i g s s' hs hs'
    (fun z hz => fix z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))
    (fun z hz => fix' z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩)) (T.b (c • v).1)
  rw [PadicSections.G.EquivariantMatrixRingMap.spec, hf, PadicSections.G.EquivariantMatrixRingMap.spec, Submodule.coe_smul, map_smul, ← hv,
    ← Submodule.coe_smul, hf] at commute
  simpa only [map_smul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℚ_[p], smul_comm c] using commute

theorem exists_finset_restrict (hC : ProPGrothendieck.Cv C ∅) (J : Finset C) : ∃ J₀ : Finset F,
    ∀ a : ConstantPreservingAutomorphisms (PadicAlgCl p) F, (∀ z ∈ J₀, a.1.1 z = z) →
      ∃ s : ConstantPreservingAut₃ (PadicAlgCl p) C, (∀ z : C, a.1.1 z = s.σ z) ∧ ∀ z ∈ J, s.σ z = z := by
  classical
  obtain ⟨B, hB⟩ := hC.1
  refine ⟨B ∪ J.image Subtype.val, fun a ha => ?_⟩
  obtain ⟨s, hs⟩ := ProPGrothendieck.CurveTowers.L.exists_kAut_restrict_of_fix_generators hB a fun z hz => ha z (Finset.mem_union_left _ hz)
  exact ⟨s, hs, fun z hz => Subtype.ext
    ((hs z).symm.trans (ha _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))))⟩

variable {L : Subfield F} {π : (F ≃ₐ[L] F) →* padicAbsGaloisGroup p} {d : F ≃ₐ[L] F} {N : ℕ}
  (h : IsCyclicCover C π d N) {ι : V →ₗ[ℚ_[p]] ProPGrothendieck.Ge C → ℚ_[p]}

section Maps
variable {K} {U : Submodule ℚ_[p] (Fin K.T.w → ℚ_[p])} {φ : U ≃ₗ[ℚ_[p]] V}
  (hφ : ∀ v, ι (φ v) = (K.toClass v.1).1) {ψ : U →ₗ[ℚ_[p]] Fin r → Fin K'.T.w → ℚ_[p]}
include hφ

theorem intertwines_iff {a : ConstantPreservingAutomorphisms (PadicAlgCl p) F} {a' : ConstantPreservingAutomorphisms (PadicAlgCl p) Ω} (ha : a.1.2 = a'.1.2)
    {s : ConstantPreservingAut₃ (PadicAlgCl p) C} {s' : ConstantPreservingAut₃ (PadicAlgCl p) X} (hs : ∀ z : C, a.1.1 z = s.σ z)
    (hs' : ∀ z : X, a'.1.1 z = s'.σ z) :
    Intertwines ψ (ms K.T s) (ms K'.T s') ↔ ∀ v v' : V, CarriesFunctionTo a.1.1 (ι v) (ι v') →
      ∀ i, transport r φ K'.germ ψ v' i = ac p a' (transport r φ K'.germ ψ v i) := by
  have scale : Surjective fun v : U => cq a.1.2 • v :=
    fun v => ⟨(cq a.1.2)⁻¹ • v, smul_inv_smul₀ (padicCyclotomicCharacter_ne_zero _) v⟩
  rw [φ.surjective.forall₂]
  refine forall_congr' fun v => scale.forall.trans (forall_congr' fun v' =>
    imp_congr ?_ (forall_congr' fun i => ?_))
  · rw [hφ, hφ, K.moves_iff hs, Submodule.coe_smul]
  · rw [transport_apply, transport_apply, ← K'.germ_injective.eq_iff, K'.germ_natural hs', ← ha,
      map_smul, Pi.smul_apply, map_smul]
    exact (smul_right_injective _ (padicCyclotomicCharacter_ne_zero _)).eq_iff

variable [IsAlgClosed F] [IsAlgClosed Ω]

include h in
theorem eventually_intertwines (hX : ProPGrothendieck.Cv X ∅) {k k' : FinitePadicSubfield p} {τ : Au p → ConstantPreservingAut₃ (PadicAlgCl p) C}
    {τ' : Au p → ConstantPreservingAut₃ (PadicAlgCl p) X} (hτ : Ac R.base.j k τ) (hτ' : Ac R.base.j k' τ')
    (hψ : ProPGrothendieck.CurveTowers.N.GradedMapCondition ι {s | ∀ c ∈ L, s.1.1 c = c} (transport r φ K'.germ ψ)) :
    HoldsOnOpenSubgroup₂ fun σ => Intertwines ψ (ms K.T (τ σ)) (ms K'.T (τ' σ)) := by
  obtain ⟨J, J', hψ⟩ := hψ
  refine (ev_and (eventually_lifts R h hτ J) (R.eventually_extends hX hτ' J')).imp
    fun _ near σ hσ => ?_
  obtain ⟨⟨γ, hγ, restricts, fix⟩, extension⟩ := near σ hσ
  obtain ⟨a, ha, fix', hs'⟩ := extension _ hγ
  exact (intertwines_iff K' hφ (a := pair h γ) ha.symm (restricts ▸ pair_apply h γ) hs').2
    (hψ (pair h γ) (fun c hc => γ.commutes ⟨c, hc⟩) a ha.symm fix fix')

theorem commutes_of_correspondence (hC : ProPGrothendieck.Cv C ∅) (hX : ProPGrothendieck.Cv X ∅)
    (hψ : ∀ i, ∃ f, ∃ m ≠ (0 : ℤ), PadicSections.G.LocalCurveModels.IsCorrespondence₂ f ∧ ∀ v : U, f (K.T.b v) = K'.T.b (m • ψ v i)) :
    ProPGrothendieck.CurveTowers.N.GradedMapCondition ι Set.univ (transport r φ K'.germ ψ) := by
  obtain ⟨J, J', hψ⟩ := exists_finset_intertwines hC hX hψ
  obtain ⟨J₀, hJ⟩ := exists_finset_restrict hC J
  obtain ⟨J₀', hJ'⟩ := exists_finset_restrict hX J'
  refine ⟨J₀, J₀', fun a _ a' ha fix fix' => ?_⟩
  obtain ⟨s, hs, fix⟩ := hJ a fix
  obtain ⟨s', hs', fix'⟩ := hJ' a' fix'
  exact (intertwines_iff K' hφ ha hs hs').1 (hψ _ s s' (onConstants_of_restrict_eq hs) (ha ▸ onConstants_of_restrict_eq hs') fix fix')

end Maps

include h in
theorem cyclotomicCharacter_deck : cq (π d).toRingEquiv = 1 := by
  rw [h.deck]
  exact isRationalCorrespondence₂_one

theorem map_part {D : End ℚ_[p] (PadicH1OfSubfield p C)} (hD : ∀ l, CarriesFunctionTo d l.1 (D l).1) (M : ℕ) :
    (cyclotomicPart (ms K.T (restrict h d)) M).map K.toClass.toLinearMap = cyclotomicPart D M := by
  refine map_cyclotomicPart _ (fun v => ?_) M
  obtain ⟨v', hv'⟩ := K.toClass.surjective (D (K.toClass v))
  have eq : cq (π d).toRingEquiv • v' = _ := (K.moves_iff (pair_apply h d) v v').1 (hv' ▸ hD _)
  rw [← eq, cyclotomicCharacter_deck h, one_smul, hv']

theorem exists_twist {D : End ℚ_[p] (PadicH1OfSubfield p C)} (hD : ∀ l, CarriesFunctionTo d l.1 (D l).1) (hι : Injective ι)
    (range : ι.range = (cyclotomicPart D N).map (PadicH1OfSubfield p C).subtype) {g : (F ≃ₐ[L] F) →* End ℚ_[p] V}
    (hg : ∀ (γ : F ≃ₐ[L] F) v, CarriesFunctionTo γ (ι v) (ι (g γ v))) :
    ∃ (U : Submodule ℚ_[p] _) (φ : U ≃ₗ[ℚ_[p]] V) (g' : (F ≃ₐ[L] F) →* End ℚ_[p] U),
      U = cyclotomicPart (ms K.T (restrict h d)) N ∧ (∀ v, ι (φ v) = (K.toClass v.1).1) ∧
      (∀ γ v, (g' γ v).1 = ms K.T (restrict h γ) v) ∧
      ∀ γ v, φ (g' γ v) = cq (π γ).toRingEquiv • g γ (φ v) := by
  obtain ⟨φ, hφ⟩ := exists_equiv_of_range_eq (f := (PadicH1OfSubfield p C).subtype ∘ₗ K.toClass.toLinearMap ∘ₗ
      (cyclotomicPart (ms K.T (restrict h d)) N).subtype)
    (Subtype.val_injective.comp (K.toClass.injective.comp Subtype.val_injective)) hι
    (by rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, map_part K h hD,
      range])
  obtain ⟨g', hg'⟩ := exists_restrict_cyclotomicPart (A := ms K.T (restrict h d))
    { toFun γ := ms K.T (restrict h γ)
      map_one' := lq_one _ (RingEquiv.ext fun z => Subtype.ext (coe_restrict h 1 z))
      map_mul' γ δ := lq_mul _ (restrict_mul h γ δ) }
    (fun γ => (lq_mul _ (restrict_mul h γ d)).symm.trans
      (lq_mul _ ((restrict_mul h γ d).trans (restrict_commute h γ)))) N
  refine ⟨_, φ, g', rfl, hφ, hg', fun γ v => ?_⟩
  obtain ⟨v', hv'⟩ := φ.surjective (g γ (φ v))
  have moves := hg γ (φ v)
  rw [← hv', hφ, hφ] at moves
  rw [← hv', ← map_smul]
  exact congrArg φ (Subtype.ext ((hg' γ v).trans ((K.moves_iff (pair_apply h γ) _ _).1 moves).symm))

end Kummer

open Kummer in
theorem cohomologyRigidity (rigidity : TateRigidity) : CohomologyRigidity := by
  intro p _ F _ _ _ L C π d N n D odd h irreducible hD bounded tails V _ _ ι g hι range hg
  obtain ⟨R⟩ := Constants.nonempty h.curve
  obtain ⟨K⟩ := KummerMap.nonempty h.curve
  have := R.base.ok.1.2.1
  obtain ⟨a, ε, supersingular⟩ :=
    Pf.hE4 p R.κ Fact.out odd ((Pf.hM0 p (PadicAlgCl p) F).2 R.κ R.base).1
  obtain ⟨k₀, τ, t, action⟩ := exists_curveAction R h
  obtain ⟨x, w, P, tail, apart⟩ := exists_tail R h tails
  obtain ⟨U, φ, g', hU, hφ, hg', twist⟩ := exists_twist K h hD hι range hg
  have bounded' : PartsBounded (ms K.T (Kummer.restrict h d)) N n := fun M hM hM' => by
    rw [← K.toClass.finrank_map_eq, map_part K h hD]
    exact bounded M hM hM'
  have rigid := fun k hk => rigidity p _ R.κ C R.base a ε k τ K.T odd supersingular (action k hk).1
    _ _ _ _ d N n t x w P U g' (action k hk).2 irreducible hU hg' bounded' tail apart
  refine ⟨isSimple_of_twist φ twist (cyclotomicCharacter_deck h) (rigid k₀ fun _ hσ => hσ).1, ?_⟩
  intro Ω _ _ _ r Ψ ⟨ne, ⟨X₀, hX₀, values⟩, hΨ, acts⟩
  obtain ⟨X, t', le, hX, ht', lifts⟩ := (constantsAndNormalCovering_holds p Ω X₀ hX₀).2 ⊥ inferInstance
  obtain ⟨K'⟩ := KummerMap.nonempty hX
  replace values : ∀ ψ ∈ Ψ, ∀ v i, ψ v i ∈ K'.germ.range := fun ψ hψ v i =>
    K'.range_germ.ge (j1_le ge_holds hX₀ hX le (values ψ hψ v i))
  obtain ⟨k', τ', hτ'⟩ := Pf.hA0 p _ R.κ X R.base (isFunField hX)
  obtain ⟨k, near⟩ := ev_and (ev_and ⟨k₀, fun _ hσ => hσ⟩ ⟨k', fun _ hσ => hσ⟩)
    (eventually_forall_intertwines (Ψ.comap (transport r φ K'.germ)) fun ψ hψ =>
      eventually_intertwines R K' h hφ hX (action k₀ fun _ hσ => hσ).1 hτ' (hΨ _ hψ).2)
  have deck (v) : φ (g' d v) = g d (φ v) := by rw [twist, cyclotomicCharacter_deck h, one_smul]
  obtain ⟨ψ, hψ, ne, correspondence⟩ := (rigid k fun σ hσ => (near σ hσ).1.1).2 X τ' K'.T t' r
    (Ψ.comap (transport r φ K'.germ)) (galoisAction_mono_of_isCurveGroupOver hτ' fun σ hσ => (near σ hσ).1.2) ht'
    (comap_transport_ne_bot φ K'.germ_injective values ne)
    (fun ψ hψ => by rw [Submodule.mem_comap, transport_comp φ _ deck]; exact (hΨ _ hψ).1)
    (fun ψ hψ γ hγ eq v => (near _ hγ).2 ψ hψ v _ (eq ▸ hg' γ v))
    fun γ => actsByCorrespondences R K' hX φ (twist γ) (lifts _ (fixes_bot (π γ))) values
      (acts X hX γ)
  exact ⟨_, hψ, transport_ne_zero φ K'.germ_injective ne,
    commutes_of_correspondence K' hφ h.curve hX correspondence⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
