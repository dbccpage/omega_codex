import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Basic
import Gln.AnabelianGeometry.PadicSection.Basic.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Assembly.Part02

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms ProPGrothendieck.MotivicMarkedExtensions.T1
open scoped Pointwise IntermediateField

variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_primeClosure_iff {κ R : Type} [Field κ] [IsAlgClosed κ] [Field R] (j : κ →+* R)
    (hκ : ∀ c : κ, ∃ n ≠ 0, c ^ p ^ n = c) (a : R) : a ∈ primeClosure R ↔ ∃ c, j c = a := by
  rw [mem_algebraicClosure_iff]
  constructor
  · intro ha
    have : IsAlgClosed j.fieldRange := .of_ringEquiv _ _ j.rangeRestrictFieldEquiv
    have hb : IsAlgebraic j.fieldRange a :=
      ha.ringHom_of_comp_eq (Subfield.inclusion bot_le) (RingHom.id R) (RingHom.injective _) rfl
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hb.isIntegral))
    exact c.2
  · rintro ⟨c, rfl⟩
    obtain ⟨n, hn, hc⟩ := hκ c
    refine ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero (⊥ : Subfield R) hn hp.out.one_lt, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, ← map_pow, hc, sub_self]

section Reduction
variable {Ω κ E : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [Field κ] [Field E] [Algebra κ E]
  {w : AbsoluteValue Ω ℝ} {D : Derivation (PadicAlgCl p) Ω Ω} {L : IntermediateField (PadicAlgCl p) Ω}
  {ρ : PadicAlgCl p → κ} {d : Derivation κ E E} {r : Ω → E} {x : Ω} {g : ℕ}
  (hw : IsNonarchimedean w) (hc : ∀ c : PadicAlgCl p, w (algebraMap _ Ω c) = ‖c‖)
include hw hc

theorem exists_reduction_of_ringEquiv {R : Type} [Field R] (hρ : CurvesPositiveChar.IsConstantResidueMap ρ) (hr : CurvesPositiveChar.IsResidueFieldOf w D L ρ d r)
    (hD : ∀ a ∈ L, D a ∈ L ∧ w (D a) ≤ w a) (e : E ≃+* R) {r' : Ω → R}
    (he : ∀ a ∈ L, w a ≤ 1 → r' a = e (r a)) :
    ∃ (ρ' : PadicAlgCl p → primeClosure R) (d' : _), CurvesPositiveChar.IsConstantResidueMap ρ' ∧ CurvesPositiveChar.IsResidueFieldOf w D L ρ' d' r' := by
  obtain ⟨_, -, hκ⟩ := (CurvesPositiveChar.rc_holds p).2 κ ρ hρ
  let j : κ →+* R := (e : E →+* R).comp (algebraMap κ E)
  let ε : κ →+* primeClosure R := j.codRestrict _ fun c => (mem_primeClosure_iff j hκ _).2 ⟨c, rfl⟩
  have hε : Function.Surjective ε := fun a =>
    ((mem_primeClosure_iff j hκ _).1 a.2).imp fun _ h => Subtype.ext h
  let d' : Derivation (primeClosure R) R R := Derivation.mk'
    { toFun a := e (d (e.symm a))
      map_add' a b := by simp
      map_smul' := hε.forall.2 fun c a => by
        show e (d (e.symm (e (algebraMap κ E c) * a))) = e (algebraMap κ E c) * _
        simp }
    fun a b => by simp
  refine ⟨fun c => ε (ρ c), d', ⟨fun a b ha hb => ?_, hε.forall.2 fun c => ?_⟩,
    fun a ha b hb ha' hb' => ?_, fun c h => ?_, e.surjective.forall.2 fun z => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hρ.1 a b ha hb
    exact ⟨(congrArg ε h₁).trans (ε.map_add _ _), (congrArg ε h₂).trans (ε.map_mul _ _),
      (map_eq_zero ε).trans h₃⟩
  · exact (hρ.2 c).imp fun a h => ⟨h.1, congrArg ε h.2⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hr.1 a ha b hb ha' hb'
    rw [he a ha ha', he b hb hb', he _ (add_mem ha hb) ((hw a b).trans (max_le ha' hb')),
      he _ (mul_mem ha hb) (by rw [map_mul]; exact mul_le_one₀ ha' (w.nonneg b) hb'),
      he _ (hD a ha).1 ((hD a ha).2.trans ha'), h₁, h₂, ← h₃, ← h₄]
    exact ⟨e.map_add _ _, e.map_mul _ _, e.map_eq_zero_iff,
      congrArg (fun z => e (d z)) (e.symm_apply_apply _)⟩
  · rw [he _ (L.algebraMap_mem c) ((hc c).trans_le h), hr.2.1 c h]
    rfl
  · obtain ⟨a, ha, ha', rfl⟩ := hr.2.2 z
    exact ⟨a, ha, ha', he a ha ha'⟩

theorem isCurve_of_reduction (hρ : CurvesPositiveChar.IsConstantResidueMap ρ) (hr : CurvesPositiveChar.IsResidueFieldOf w D L ρ d r) (hg : ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) L g)
    (hx : ProPGrothendieck.CurveTowers.F.ResidueNotPthPower w L x) (hD : D x = 1) : IsCurve κ E := by
  obtain ⟨_, -⟩ := (CurvesPositiveChar.rc_holds p).2 κ ρ hρ
  have const (a : E) (ha : IsAlgebraic κ a) : a ∈ (algebraMap κ E).range :=
    minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))
  obtain ⟨A, π, hA, hπ, hπr⟩ := CurvesPositiveChar.exists_surjective_residue_ringHom hr hw hc
  refine ⟨⟨π ⟨x, (hA x).2 ⟨hx.1, hx.2.1⟩⟩, fun h => ?_,
    CurvesPositiveChar.finiteDimensional_adjoin_residue_of_surjective hw hc hA (fun a => ?_) (fun a c h => ⟨ρ c, ?_⟩) (CurvesPositiveChar.u0_x hx) hg hπ⟩, const⟩
  · obtain ⟨c, h⟩ := const _ h
    have := (hr.1 x hx.1 x hx.1 hx.2.1 hx.2.1).2.2.2
    rw [hD, CurvesPositiveChar.residue_map_one hr, ← h.trans (hπr _), d.map_algebraMap] at this
    exact zero_ne_one this
  · rw [hπr]
    exact CurvesPositiveChar.residue_map_eq_zero_iff_lt_one hr ((hA _).1 a.2).1 ((hA _).1 a.2).2
  · rw [hπr, h]
    exact hr.2.1 c (by rw [← hc, ← h]; exact ((hA _).1 a.2).2)

theorem genus_of_reduction (coordinate : CoordinateStep) (canonical : CanonicalStep) (h2 : p ≠ 2)
    (hρ : CurvesPositiveChar.IsConstantResidueMap ρ) (hr : CurvesPositiveChar.IsResidueFieldOf w D L ρ d r) (hg : ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) L g) (hL : IsGalois L Ω)
    (hx : ProPGrothendieck.CurveTowers.G.Gd w D L x) (hD : D x = 1) : genus κ E = g := by
  obtain ⟨_, _, -⟩ := (CurvesPositiveChar.rc_holds p).2 κ ρ hρ
  obtain ⟨_, _, _, -⟩ := coordinate κ E (isCurve_of_reduction hw hc hρ hr hg hx.1.1 hD)
  obtain ⟨hxL, hx1, -⟩ := hx.1.1
  obtain ⟨K, hK⟩ := (CurvesPositiveChar.hs_holds p κ { F := E } d (r x)
    (by rw [(hr.1 x hxL x hxL hx1 hx1).2.2.2, hD, CurvesPositiveChar.residue_map_one hr])).2.1
  obtain ⟨g', h₁, h₂⟩ := (canonical p κ { F := E }).2.1
  obtain rfl : g' = g := Int.natCast_inj.1 (AbsoluteGrothendieck.ClassGroupPTorsion.C.isGenus_unique h₂
    (CurvesPositiveChar.reductionDivisorsAndGenus_holds p Ω w D L h2 hw hc g x hg hL hD hx κ ρ { F := E } d r K hρ hr hK).1)
  exact h₁

end Reduction

namespace Frame
variable {X : Curve p} {v : ValuationSubring X.Ω} [Algebra (PadicAlgCl p) X.Ω] (Φ : Frame X v)
  {Y : X.Cover}

def integralPolynomials : Subring X.Ω :=
  Subring.closure (insert Φ.x (algebraMap (PadicAlgCl p) X.Ω '' {c | ‖c‖ ≤ 1}))

theorem integralPolynomials_le {S : Subring X.Ω} (hx : Φ.x ∈ S)
    (hc : ∀ c : PadicAlgCl p, ‖c‖ ≤ 1 → algebraMap _ X.Ω c ∈ S) : Φ.integralPolynomials ≤ S :=
  Subring.closure_le.2 (Set.insert_subset hx (Set.image_subset_iff.2 hc))

theorem isAlgebraic_integralPolynomials [Algebra.IsAlgebraic (PadicAlgCl p)⟮Φ.x⟯ X.Ω] (f : X.Ω) :
    IsAlgebraic Φ.integralPolynomials f := by
  have le : Φ.integralPolynomials ≤ (PadicAlgCl p)⟮Φ.x⟯.toSubring :=
    Φ.integralPolynomials_le (IntermediateField.mem_adjoin_simple_self _ _)
      fun c _ => IntermediateField.algebraMap_mem _ c
  have gen {a : X.Ω} (h : a ∈ Φ.integralPolynomials) : IsAlgebraic Φ.integralPolynomials a :=
    isAlgebraic_algebraMap (⟨a, h⟩ : Φ.integralPolynomials)
  have key {a : X.Ω} (h : a ∈ (PadicAlgCl p)⟮Φ.x⟯) : IsAlgebraic Φ.integralPolynomials a := by
    induction h using IntermediateField.adjoin_induction with
    | mem a h => exact gen (Subring.subset_closure (.inl h))
    | algebraMap c =>
      rcases le_total ‖c‖ 1 with h | h
      · exact gen (Subring.subset_closure (.inr ⟨c, h, rfl⟩))
      · exact IsAlgebraic.inv_iff.1 (gen (Subring.subset_closure
          (.inr ⟨c⁻¹, (norm_inv c).trans_le (inv_le_one_of_one_le₀ h), map_inv₀ _ _⟩)))
    | add a b _ _ ha hb => exact ha.add hb
    | inv a _ ha => exact ha.inv
    | mul a b _ _ ha hb => exact ha.mul hb
  let _ : Algebra Φ.integralPolynomials (PadicAlgCl p)⟮Φ.x⟯ := (Subring.inclusion le).toAlgebra
  have : IsScalarTower Φ.integralPolynomials (PadicAlgCl p)⟮Φ.x⟯ X.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic Φ.integralPolynomials (PadicAlgCl p)⟮Φ.x⟯ :=
    ⟨fun a => (isAlgebraic_algebraMap_iff (algebraMap (PadicAlgCl p)⟮Φ.x⟯ X.Ω).injective).1 (key a.2)⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := (PadicAlgCl p)⟮Φ.x⟯) f).restrictScalars _

variable {Φ}

theorem IsSmooth.abs_apply (generic : GenericFibreStep) (hY : Φ.IsSmooth Y) {σ : X.Galois}
    (hσ : σ ∈ X.geometric.fixingSubgroup) {f : X.Ω} (hf : f ∈ Y ⊔ X.geometric) :
    Φ.abs (σ f) = Φ.abs f := by
  obtain ⟨_, g, -, -, hg, -⟩ := generic p X v Φ Y hY.isEtale
  have C := CurvesPositiveChar.u0_C Φ.isNonarchimedean Φ.abs_algebraMap hg hY.good
  have := C.alg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have const (c : PadicAlgCl p) : algebraMap _ X.Ω c ∈ X.geometric :=
    Curve.mem_geometric_of_isAlgebraic ((Φ.isAlgebraic_iff _).2 ⟨c, rfl⟩)
  have hL : Φ.integralPolynomials ≤ X.geometric.toSubring :=
    Φ.integralPolynomials_le Φ.x_mem fun c _ => const c
  have hv : Φ.integralPolynomials ≤ v.toSubring :=
    Φ.integralPolynomials_le ((Φ.mem_iff _).2 hY.good.1.1.2.1)
      fun c h => (Φ.mem_iff _).2 ((Φ.abs_algebraMap c).trans_le h)
  have chart {a : X.Ω} (ha : a ∈ Φ.field Y) (hi : IsIntegral Φ.integralPolynomials a) :
      Φ.abs (σ a) ≤ Φ.abs a := by
    rcases eq_or_ne a 0 with rfl | h0
    · simp
    obtain ⟨c, hc, hac⟩ := CurvesPositiveChar.u0_val C h0
    have h₁ : IsIntegral Φ.integralPolynomials (c⁻¹ • a) := (hY.good.2.1 _ (.inl rfl) a ⟨ha, hi⟩ c⁻¹
      (by rw [Algebra.smul_def, map_mul, Φ.abs_algebraMap, hac, norm_inv]; exact inv_mul_le_one)).2
    have h₂ : IsIntegral v (σ (c⁻¹ • a)) := h₁.map_of_comp_eq (T := v) (Subring.inclusion hv)
      (σ : X.Ω →+* X.Ω) (RingHom.ext fun s => (hσ _ (hL s.2)).symm)
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 h₂
    have h₃ : Φ.abs (σ (c⁻¹ • a)) ≤ 1 := hb ▸ (Φ.mem_iff _).1 b.2
    rwa [Algebra.smul_def, map_mul, map_mul, hσ _ (const _), Φ.abs_algebraMap, norm_inv,
      inv_mul_le_one₀ (norm_pos_iff.2 hc), ← hac] at h₃
  have le {a : X.Ω} (ha : a ∈ Φ.field Y) : Φ.abs (σ a) ≤ Φ.abs a := by
    obtain ⟨s, h0, hs⟩ := (Φ.isAlgebraic_integralPolynomials a).exists_integral_multiple
    have h := chart (a := s * a)
      (mul_mem ((le_sup_right : X.geometric ≤ Y ⊔ X.geometric) (hL s.2)) ha) hs
    rw [map_mul, map_mul, map_mul, hσ _ (hL s.2)] at h
    exact le_of_mul_le_mul_left h (Φ.abs.pos fun h => h0 (Subtype.ext h))
  rcases eq_or_ne f 0 with rfl | h0
  · simp
  have h := le (inv_mem (show f ∈ Φ.field Y from hf))
  rw [map_inv₀, map_inv₀, map_inv₀,
    inv_le_inv₀ (Φ.abs.pos ((map_ne_zero σ).2 h0)) (Φ.abs.pos h0)] at h
  exact (le hf).antisymm h

end Frame

theorem specialFibreStep_of (generic : GenericFibreStep) : SpecialFibreStep := by
  intro p _ X v _ Φ Y hY
  obtain ⟨-, g, -, -, hg, -⟩ := generic p X v Φ Y hY.isEtale
  obtain ⟨κ, _, ρ, hρ⟩ := (CurvesPositiveChar.rc_holds p).1
  obtain ⟨C, d, r, hr⟩ := CurvesPositiveChar.field_statement_holds p X.Ω Φ.abs Φ.D (Φ.field Y) Φ.ne_two Φ.isNonarchimedean
    Φ.abs_algebraMap g Φ.x hg Φ.D_x hY.good.1 κ ρ hρ
  obtain ⟨A, π, hA, hπ, hπr⟩ := CurvesPositiveChar.exists_surjective_residue_ringHom hr Φ.isNonarchimedean Φ.abs_algebraMap
  let φ : integers X Y v →+* C.F := π.comp
    ((algebraMap ↥(Y ⊔ X.geometric) X.Ω).restrict (integers X Y v) A
      fun a h => (hA _).2 ⟨a.2, (Φ.mem_iff _).1 h⟩)
  have hφ : Function.Surjective φ := hπ.forall.2 fun a =>
    ⟨⟨⟨a, ((hA _).1 a.2).1⟩, (Φ.mem_iff _).2 ((hA _).1 a.2).2⟩, rfl⟩
  have : IsLocalHom φ := .of_surjective φ hφ
  let e : SpecialFibre X Y v ≃+* C.F := .ofBijective (ResidueField.lift φ)
    ⟨RingHom.injective _, hφ.forall.2 fun a => ⟨residue _ a, rfl⟩⟩
  obtain ⟨ρ', d', hρ', hr'⟩ := exists_reduction_of_ringEquiv Φ.isNonarchimedean Φ.abs_algebraMap hρ hr
    (by simpa only [Φ.D_x, map_one, mul_one] using hY.good.1.2.2.2.2) e.symm (r' := reduce X Y v)
    fun a ha h => by
      rw [e.eq_symm_apply, reduce_eq (Y := Y) ha ((Φ.mem_iff _).2 h)]
      exact hπr ⟨a, (hA a).2 ⟨ha, h⟩⟩
  exact ⟨isCurve_of_reduction Φ.isNonarchimedean Φ.abs_algebraMap hρ' hr' hg hY.good.1.1 Φ.D_x,
    ρ', d', hρ', hr'⟩

theorem goodAtStep_of (generic : GenericFibreStep) (coordinate : CoordinateStep)
    (canonical : CanonicalStep) : GoodAtStep := by
  rintro p _ X v Y ⟨_, Φ, hY⟩
  obtain ⟨hL, g, h2, hgen, hg, -⟩ := generic p X v Φ Y hY.isEtale
  obtain ⟨hC, ρ, d, hρ, hr⟩ := specialFibreStep_of generic p X v Φ Y hY
  obtain ⟨hclosed, hchar, -⟩ := (CurvesPositiveChar.rc_holds p).2 _ ρ hρ
  refine ⟨hclosed, hchar, g, h2, hY.isEtale, Φ.isTypeTwo, hgen,
    genus_of_reduction Φ.isNonarchimedean Φ.abs_algebraMap coordinate canonical Φ.ne_two hρ hr hg hL
      hY.good Φ.D_x, hC, fun σ f hf => ?_⟩
  obtain ⟨τ, hτ, h⟩ := Curve.mem_fibre_iff_smul.1 (Φ.smul_mem_fibre σ)
  rw [← h, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, Φ.mem_iff, Φ.mem_iff,
    AlgEquiv.smul_def, hY.abs_apply generic (inv_mem hτ) hf]

end MainClauses.AnabelianReciprocity.PadicSection.Covers
