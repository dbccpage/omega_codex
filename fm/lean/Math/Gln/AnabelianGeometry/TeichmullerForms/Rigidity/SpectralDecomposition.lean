import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.BoundedFunctionals
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Descent
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Hilbert90
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Translates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open Filter Topology MarkedCurve Submodule

variable {p g k : ℕ} {P : ProfiniteGrp.{0}} {X Y : MarkedCurve g P} {α : P ≃ₜ* P} {σ : Qbar ≃+* Qbar}
  {Λ : Functional g P k}

namespace SpectralDecompositionProof

variable (g P) in
abbrev Point := Quotient ⟨_, Isomorphic.equivalence (g := g) (P := P)⟩

theorem isomorphic_out (X : MarkedCurve g P) : X.Isomorphic (⟦X⟧ : Point g P).out :=
  Quotient.mk_eq_iff_out.1 (rfl : (⟦X⟧ : Point g P) = ⟦X⟧)

variable (k) in
def delta (hg : 2 ≤ g) (x : Point g P) : Functional g P k :=
  evaluation k x.out (x.out.nonempty_frame hg).some

theorem evaluation_mem_span (hg : 2 ≤ g) (q : X.Frame) {S : Set (Point g P)} (h : ⟦X⟧ ∈ S) :
    evaluation k X q ∈ span Qbar (delta k hg '' S) :=
  span_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ h))
    ((isomorphic_out X).evaluation_mem_span q _)

theorem linearIndependent_delta (hg : 2 ≤ g) (hE : EvaluationsSpan g P k) :
    LinearIndependent Qbar (delta (P := P) k hg) :=
  linearIndependent_iff_finset_linearIndependent.2 fun s => (linearIndependent_equiv s.equivFin.symm).1 <|
    hE.independent _ (fun i => (s.equivFin.symm i).1.out) _ fun _ _ h =>
      s.equivFin.symm.injective (Subtype.ext (Quotient.out_equiv_out.1 h))

theorem evaluation_ne_zero (hE : EvaluationsSpan g P k) (q : X.Frame) : evaluation k X q ≠ 0 :=
  (hE.independent 1 (fun _ => X) (fun _ => q) fun _ _ _ => Subsingleton.elim _ _).ne_zero 0

theorem exists_linearCombination (hg : 2 ≤ g) (hE : EvaluationsSpan g P k) (h : Λ.IsBounded) :
    ∃ a, Finsupp.linearCombination Qbar (delta k hg) a = Λ := by
  rw [← LinearMap.mem_range, Finsupp.range_linearCombination, ← Set.image_univ]
  exact span_le.2 (by rintro _ ⟨X, q, rfl⟩; exact evaluation_mem_span hg q trivial)
    (hE.mem_span Λ (hasFiniteHeight_of_isBounded h))

theorem evaluation_mem_summand (q : X.Frame) : evaluation k X q ∈ summand P k (Quot.mk _ X.toCurve) :=
  subset_span ⟨X, q, rfl, rfl⟩

theorem summand_le_boundedDual (hN : FormsAreNormed g P k) (C : CurveClass g) :
    summand P k C ≤ boundedDual g P k :=
  span_le.2 (by rintro _ ⟨X, q, -, rfl⟩; exact hN.isBounded X q)

theorem mem_iSup_summand (hE : EvaluationsSpan g P k) (h : Λ.HasFiniteHeight) :
    Λ ∈ ⨆ C, summand P k C :=
  span_le.2 (by rintro _ ⟨X, q, rfl⟩; exact mem_iSup_of_mem _ (evaluation_mem_summand q))
    (hE.mem_span Λ h)

theorem iSupIndep_summand (hg : 2 ≤ g) (hE : EvaluationsSpan g P k) :
    iSupIndep fun C : CurveClass g => summand P k C := by
  let c (x : Point g P) : CurveClass g := Quot.mk _ x.out.toCurve
  have h (S : Set (CurveClass g)) (C) (hC : C ∈ S) : summand P k C ≤ span Qbar (delta k hg '' (c ⁻¹' S)) := by
    refine span_le.2 ?_
    rintro _ ⟨X, q, rfl, rfl⟩
    exact evaluation_mem_span hg q <|
      Set.mem_of_eq_of_mem (s := S) (Quot.sound ⟨(isomorphic_out X).choose.symm⟩) hC
  exact fun C => ((linearIndependent_delta hg hE).disjoint_span_image
    (disjoint_compl_right.preimage c)).mono (h {C} C rfl) (iSup₂_le (h {C}ᶜ))

theorem exists_mem_support_induces (hg : 2 ≤ g) (hE : EvaluationsSpan g P k) {a : Point g P →₀ Qbar}
    (ha : Finsupp.linearCombination Qbar (delta k hg) a = Λ) (h : Λ.TranslatesTo α σ Λ) {y : Point g P}
    (hy : y ∈ a.support) : ∃ x ∈ a.support, ∃ e, x.out.Induces y.out e α σ := by
  choose Y e he using fun x : Point g P => x.out.exists_twist α σ
  have : Λ ∈ span Qbar (delta k hg '' {y | ∃ x ∈ a.support, ∃ e, x.out.Induces y.out e α σ}) := by
    subst ha
    rw [h.unique (.sum fun x _ => (evaluation_translatesTo (he x) _).smul (a x))]
    exact sum_mem fun x hx => smul_mem _ _ <|
      evaluation_mem_span hg _ ⟨x, hx, _, (he x).trans (isomorphic_out (Y x)).choose_spec⟩
  obtain ⟨b, hb, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination Qbar).1 this
  exact hb (linearIndependent_delta hg hE ha ▸ hy)

variable (P) in
def nearOne : Filter ((P ≃ₜ* P) × (Qbar ≃+* Qbar)) :=
  ⨅ i : OpenNormalSubgroup P × Finset Qbar,
    𝓟 {x | (∃ δ : P, ∀ γ, (δ * γ * δ⁻¹)⁻¹ * x.1 γ ∈ i.1) ∧ ∀ c ∈ i.2, x.2 c = c}

theorem eventually_nearOne {R : (P ≃ₜ* P) × (Qbar ≃+* Qbar) → Prop} :
    (∀ᶠ x in nearOne P, R x) ↔ ∃ (N : OpenNormalSubgroup P) (t : Finset Qbar),
      ∀ (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) (δ : P), (∀ γ, (δ * γ * δ⁻¹)⁻¹ * α γ ∈ N) →
        (∀ c ∈ t, σ c = c) → R (α, σ) := by
  classical
  have : Nonempty (OpenNormalSubgroup P) := ⟨⟨⊤, Subgroup.normal_of_characteristic ⊤⟩⟩
  rw [nearOne, (hasBasis_iInf_principal _).eventually_iff]
  · simp
  · exact fun i j => ⟨(i.1 ⊓ j.1, i.2 ∪ j.2),
      fun _ ⟨⟨δ, h⟩, h'⟩ => ⟨⟨δ, fun γ => (h γ).1⟩, (Finset.forall_mem_union.1 h').1⟩,
      fun _ ⟨⟨δ, h⟩, h'⟩ => ⟨⟨δ, fun γ => (h γ).2⟩, (Finset.forall_mem_union.1 h').2⟩⟩

def HasSmallLifts (R : (P ≃ₜ* P) → (Qbar ≃+* Qbar) → Prop) : Prop :=
  ∀ U ∈ nearOne P, ∃ t : Finset Qbar, ∀ σ : Qbar ≃+* Qbar, (∀ c ∈ t, σ c = c) → ∃ α, (α, σ) ∈ U ∧ R α σ

theorem HasSmallLifts.of_forall {R : (P ≃ₜ* P) → (Qbar ≃+* Qbar) → Prop}
    (h : ∀ N : OpenNormalSubgroup P, ∃ t : Finset Qbar, ∀ σ : Qbar ≃+* Qbar, (∀ c ∈ t, σ c = c) →
      ∃ α, R α σ ∧ ∃ δ : P, ∀ γ, (δ * γ * δ⁻¹)⁻¹ * α γ ∈ N) : HasSmallLifts R := fun U hU => by
  classical
  obtain ⟨N, s, hs⟩ := (eventually_nearOne (R := (· ∈ U))).1 hU
  obtain ⟨t, ht⟩ := h N
  refine ⟨s ∪ t, fun σ hσ => ?_⟩
  rw [Finset.forall_mem_union] at hσ
  obtain ⟨α, hR, δ, hδ⟩ := ht σ hσ.2
  exact ⟨α, hs α σ δ hδ hσ.1, hR⟩

theorem HasSmallLifts.of_outerAction {K : Type} [Field K] [NumberField K] [Algebra K Qbar]
    (Φ : OuterAction P K) {R : (P ≃ₜ* P) → (Qbar ≃+* Qbar) → Prop}
    (h : ∀ σ, R (Φ.toFun σ) σ.toRingEquiv) : HasSmallLifts R := .of_forall fun N => by
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff K Qbar _).1 (Φ.continuous N)
  have : NumberField L := .of_module_finite K L
  let b := Field.powerBasisOfFiniteOfSeparable ℚ L
  refine ⟨{b.gen.1}, fun σ hσ => ?_⟩
  have hσL : ∀ y : L, σ y = y := AlgHom.congr_fun <| b.algHom_ext
    (f := (σ.toRingHom.comp L.val.toRingHom).toRatAlgHom) (g := L.val.toRingHom.toRatAlgHom)
    (hσ _ (Finset.mem_singleton_self _))
  let τ : Qbar ≃ₐ[K] Qbar := .ofRingEquiv (f := σ) fun c => hσL (algebraMap K L c)
  exact ⟨Φ.toFun τ, h τ, hL (a := τ) hσL⟩

theorem exists_fixed_evaluation (hg : 2 ≤ g) (hE : EvaluationsSpan g P k) {K : Type} [Field K]
    [Algebra K Qbar] [Normal K Qbar] {Φ : OuterAction P K} (hΦ : Φ.IsCurve g) :
    ∃ (X : MarkedCurve g P) (q : X.Frame) (b : Qbar), b ≠ 0 ∧ ∀ σ,
      (∃ e, X.Induces X e (Φ.toFun σ) σ.toRingEquiv) ∧
      (b • evaluation k X q).TranslatesTo (Φ.toFun σ) σ.toRingEquiv (b • evaluation k X q) := by
  obtain ⟨X, F₀, -, hF, h⟩ := hΦ
  obtain ⟨q⟩ := X.nonempty_frame hg
  choose e he₀ he using h
  have hfix (y : X.F) : ∀ᶠ σ in 𝓝 1, e σ y = y := by
    induction hF.ge (IntermediateField.mem_top (x := y)) using IntermediateField.adjoin_induction with
    | mem y hy => exact .of_forall fun σ => he₀ σ y hy
    | algebraMap c =>
      filter_upwards [(stabilizer_isOpen_of_isIntegral (K := K) c).mem_nhds (one_mem _)] with σ hσ
      exact ((he σ).1 c).trans (congrArg _ hσ)
    | add _ _ _ _ h h' | mul _ _ _ _ h h' => filter_upwards [h, h'] with σ h h' using by simp [h, h']
    | inv _ _ h => filter_upwards [h] with σ h using by simp [h]
  choose c _ hc using fun σ => (Isomorphic.equivalence.refl X).exists_evaluation_eq (k := k) (q.map (e σ)) q
  have hT (σ) (b : Qbar) : (b • evaluation k X q).TranslatesTo (Φ.toFun σ) σ.toRingEquiv
      ((σ b * c σ) • evaluation k X q) := by
    rw [mul_smul, ← hc]
    exact (evaluation_translatesTo (he σ) q).smul b
  have hinj := smul_left_injective Qbar (evaluation_ne_zero hE q)
  obtain ⟨b, hb, h⟩ := exists_coboundary c
    (fun σ τ => by simpa using hinj ((hT (σ * τ) 1).unique (((hT τ 1).trans (hT σ _)).conj (Φ.mul σ τ))))
    (by
      filter_upwards [hfix q.x, eventually_all.2 fun i => hfix (q.u i)] with σ hx hu
      exact hinj (by simp only [← hc, one_smul, show q.map (e σ) = q from Curve.Frame.ext hx (funext hu)]))
  exact ⟨X, q, b, hb, fun σ => ⟨⟨_, he σ⟩, by simpa only [h] using hT σ b⟩⟩

variable [RiemannExistence] [Fact p.Prime] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hg hP

theorem eventually_isomorphic (X Y : MarkedCurve g P) :
    ∀ᶠ x in nearOne P, ∀ e, X.Induces Y e x.1 x.2 → X.Isomorphic Y := by
  obtain ⟨N, hN⟩ := exists_separating_level hg hP X Y
  obtain ⟨t, ht⟩ := exists_induces_fixing hP X N ∅
  refine eventually_nearOne.2 ⟨N, t, fun α σ δ hα hσ e he => ?_⟩
  obtain ⟨e₀, β, he₀, -, hβ⟩ := ht σ hσ
  let κ : P ≃ₜ* P := ⟨MulAut.conj δ⁻¹, IsTopologicalGroup.continuous_conj δ⁻¹,
    (continuous_const.mul continuous_id).mul continuous_const⟩
  have h := he₀.symm.trans ((he.induces_iff (β := α.trans κ)).2 ⟨rfl, δ⁻¹, fun _ => rfl⟩)
  rw [σ.symm_trans_self] at h
  refine ⟨_, hN _ _ h (β.surjective.forall.2 fun γ => ?_)⟩
  convert mul_mem (inv_mem (hβ γ)) (N.isNormal'.conj_mem' _ (hα γ) δ) using 1
  change _ * (δ⁻¹ * α (β.symm (β γ)) * δ⁻¹⁻¹) = _
  simp [mul_assoc]

variable (hE : EvaluationsSpan g P k)
include hE

theorem eventually_induces {a : Point g P →₀ Qbar} (ha : Finsupp.linearCombination Qbar (delta k hg) a = Λ)
    {y : Point g P} (hy : y ∈ a.support) :
    ∀ᶠ x in nearOne P, Λ.TranslatesTo x.1 x.2 Λ → ∃ e, y.out.Induces y.out e x.1 x.2 := by
  filter_upwards [a.support.eventually_all.2 fun x _ => eventually_isomorphic hg hP x.out y.out] with _ h hΛ
  obtain ⟨x, hx, e, he⟩ := exists_mem_support_induces hg hE ha hΛ hy
  obtain rfl : x = y := Quotient.out_equiv_out.1 (h x hx e he)
  exact ⟨e, he⟩

variable (hM : MochizukiProPIsomorphism p)
include hM

theorem mem_span_evaluation (hΛ : Λ.IsBounded) (q : X.Frame)
    (h : HasSmallLifts fun α σ => (∃ e, X.Induces X e α σ) ∧ Λ.TranslatesTo α σ Λ) :
    Λ ∈ Qbar ∙ evaluation k X q := by
  obtain ⟨a, rfl⟩ := exists_linearCombination hg hE hΛ
  refine sum_mem fun y hy => smul_mem _ _ <| (hM g P hg hP y.out X ?_).evaluation_mem_span _ q
  refine (h _ (eventually_induces hg hP hE rfl hy)).imp fun t ht σ hσ => ?_
  obtain ⟨α, hy, hX, hΛ⟩ := ht σ hσ
  exact ⟨α, (hy hΛ).imp fun _ he => hX.imp fun _ => .intro he⟩

theorem isCurve_of_mem_forms {K : Type} [Field K] [NumberField K] [Algebra K Qbar] {Φ : OuterAction P K}
    (hΛ : Λ ∈ Φ.forms g k) (h₀ : Λ ≠ 0) : Φ.IsCurve g := by
  obtain ⟨a, ha⟩ := exists_linearCombination hg hE hΛ.1
  obtain ⟨y, hy⟩ : a.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => h₀ (by simp [← ha, h])
  refine (Φ.isCurve_iff hg hP).2 ⟨y.out, fun σ => ?_⟩
  obtain ⟨x, hx, h⟩ := exists_mem_support_induces hg hE ha (hΛ.2 σ) hy
  suffices x = y by subst this; exact h
  obtain ⟨t, ht⟩ := HasSmallLifts.of_outerAction Φ (R := fun α σ => Λ.TranslatesTo α σ Λ) hΛ.2 _
    ((eventually_induces hg hP hE ha hx).and (eventually_induces hg hP hE ha hy))
  refine Quotient.out_equiv_out.1 (hM g P hg hP _ _ ⟨t, fun τ hτ => ?_⟩)
  obtain ⟨α, ⟨hx, hy⟩, hα⟩ := ht τ hτ
  exact ⟨α, (hx hα).imp fun _ he => (hy hα).imp fun _ => .intro he⟩

variable (hN : FormsAreNormed g P k)
include hN

theorem exists_forms_eq_range {K : Type} [Field K] [NumberField K] [Algebra K Qbar] {Φ : OuterAction P K}
    (hΦ : Φ.IsCurve g) :
    ∃ Λ : Functional g P k, Λ ≠ 0 ∧ Φ.forms g k = Set.range fun c : K => algebraMap K Qbar c • Λ := by
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  have : IsGalois K Qbar := .tower_top_of_isGalois ℚ K Qbar
  obtain ⟨X, q, b, hb, h⟩ := exists_fixed_evaluation hg hE hΦ
  have h₀ := smul_ne_zero hb (evaluation_ne_zero hE q)
  refine ⟨_, h₀, subset_antisymm (fun Λ hΛ => ?_) (Set.range_subset_iff.2 fun c => ⟨?_, fun σ => ?_⟩)⟩
  · have := mem_span_evaluation hg hP hE hM hΛ.1 q (.of_outerAction Φ fun σ => ⟨(h σ).1, hΛ.2 σ⟩)
    rw [← span_singleton_smul_eq hb.isUnit, mem_span_singleton] at this
    obtain ⟨c, rfl⟩ := this
    obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) c).2 fun σ =>
      smul_left_injective Qbar h₀ (((h σ).2.smul c).unique (hΛ.2 σ))
    exact ⟨c, rfl⟩
  · exact (boundedDual g P k).smul_mem _ (smul_mem _ b (hN.isBounded X q))
  · convert (h σ).2.smul (algebraMap K Qbar c) using 2
    exact (σ.commutes c).symm

theorem eq_zero_of_equivariant {C C' : CurveClass g} (T : summand P k C →ₗ[Qbar] summand P k C')
    (hC : C ≠ C')
    (hT : ∀ α σ (Λ Λ' : summand P k C), Λ.1.TranslatesTo α σ Λ'.1 → (T Λ).1.TranslatesTo α σ (T Λ').1) :
    T = 0 := by
  classical
  refine LinearMap.ext_on span_span_coe_preimage fun (Λ : summand P k C) ⟨X, q, _, hΛ⟩ => ?_
  suffices (T Λ).1 ∈ Qbar ∙ Λ.1 from Subtype.ext <| disjoint_def.1
    ((iSupIndep_summand hg hE).pairwiseDisjoint hC) _ ((span_singleton_le_iff_mem _ _).2 Λ.2 this) (T Λ).2
  rw [show Λ.1 = _ from hΛ]
  refine mem_span_evaluation hg hP hE hM (summand_le_boundedDual hN C' (T Λ).2) q (.of_forall fun N => ?_)
  refine (exists_induces_fixing hP X N (insert q.x (Finset.univ.image q.u))).imp fun t ht σ hσ => ?_
  obtain ⟨e, α, he, hq, hα⟩ := ht σ hσ
  refine ⟨α, ⟨⟨e, he⟩, hT α σ Λ Λ ?_⟩, 1, by simpa using hα⟩
  have hq : q.map e = q := by ext <;> exact hq _ (by simp)
  simpa only [hq, ← hΛ] using evaluation_translatesTo (k := k) he q

end SpectralDecompositionProof

open SpectralDecompositionProof in
theorem decomposition [RiemannExistence] [Fact p.Prime] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
    (hM : MochizukiProPIsomorphism p) (hN : FormsAreNormed g P k) (hE : EvaluationsSpan g P k) : Decomposition g P k where
  bounded_iff _ := ⟨fun h => mem_iSup_summand hE (hasFiniteHeight_of_isBounded h),
    fun h => iSup_le (summand_le_boundedDual hN) h⟩
  finiteHeight_iff _ :=
    ⟨fun h => iSup_le (summand_le_boundedDual hN) (mem_iSup_summand hE h), hasFiniteHeight_of_isBounded⟩
  direct := iSupIndep_summand hg hE
  occurs := by
    rintro ⟨C⟩
    obtain ⟨X, rfl⟩ := C.exists_marking hP
    obtain ⟨q⟩ := X.nonempty_frame hg
    exact (Submodule.ne_bot_iff _).2 ⟨_, evaluation_mem_summand q, evaluation_ne_zero hE q⟩
  disjoint _ _ := eq_zero_of_equivariant hg hP hE hM hN
  sameLine _ _ q q' h := (Isomorphic.equivalence.symm h).evaluation_mem_span q' q
  moves X q α σ :=
    let ⟨Y, e, h⟩ := X.exists_twist α σ
    ⟨Y, e, _, h, evaluation_translatesTo h q⟩
  independent := hE.independent
  transitive X Y e :=
    let ⟨α, σ, h⟩ := exists_induces hP X Y e
    ⟨α, σ, fun _ => ⟨fun h' => h'.unique hg hP h, fun h' => h' ▸ h⟩⟩
  line _ _ _ _ _ := exists_forms_eq_range hg hP hE hM hN
  zero _ _ _ _ _ hΦ := Set.eq_singleton_iff_unique_mem.2 ⟨⟨(boundedDual g P k).zero_mem, fun _ => .zero⟩,
    fun _ h => by_contra fun h₀ => hΦ (isCurve_of_mem_forms hg hP hE hM h h₀)⟩
  cuspForm := hN.cuspForm
  translate := existsUnique_isTranslate

end MainClauses.AnabelianReciprocity.Forms.Rigidity
