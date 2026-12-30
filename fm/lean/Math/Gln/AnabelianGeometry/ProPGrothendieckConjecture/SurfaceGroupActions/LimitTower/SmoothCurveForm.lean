import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelFormDegrees
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.PrimitiveCombinations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.RegularPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.ExampleStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticInvolution

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField Matrix
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem mc_hom {k J : Type} [Field k] {r : ℕ} {G : MvPolynomial (J ⊕ J) k} (h : NodalCurveReduction.IsSymmetricBihomogeneous r G) : G.IsHomogeneous (r + r) := fun d hd => by
  have h1 := congrArg (AddMonoidHom.fst ℕ ℕ + AddMonoidHom.snd ℕ ℕ) (h.2.1 hd)
  rw [Finsupp.weight_apply, map_finsuppSum] at h1
  rw [Finsupp.weight_apply]
  refine Eq.trans (Finsupp.sum_congr fun i _ => ?_) h1
  cases i <;> simp

theorem form_eq_zero_iff_exists_common_zero_place (H : NodalCurveReduction.ChowFormExists₂) {h : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ gen k F) (w : Fin h → F) (hw : LinearIndependent k w)
    (hs : Submodule.span k (Set.range w) = FormSubspaceOfDivisor 0) : ∃ G : MvPolynomial (Fin h ⊕ Fin h) k, G.IsHomogeneous (4 * h - 4) ∧ ∀ a b, eval (Sum.elim a b) G = 0 ↔
      ∃ V : Place k F, (∑ j, a j • w j = 0 ∨ 1 ≤ formOrder₂ V (∑ j, a j • w j)) ∧ (∑ j, b j • w j = 0 ∨ 1 ≤ formOrder₂ V (∑ j, b j • w j)) := by
  let X : NodalCurveReduction.NodalCurve k := { V := Unit, H := Empty, C := fun _ => { F := F }, nd := Empty.elim, inj := fun a => a.elim, ι := id, inv := fun a => a.elim }
  have hl : ∀ (f : X.Fn) (z : X.Pt), NodalCurveReduction.NodalCurve.lo f z = formOrder₂ (F := F) z.2 (f z.1) := fun f z => by
    unfold NodalCurveReduction.NodalCurve.lo
    rw [if_neg (fun ⟨a, _⟩ => a.elim), add_zero]
  have he : ∀ (a : Fin h → k) (v : Unit), (∑ j, a j • (fun _ => w j : X.Fn)) v = ∑ j, a j • w j := fun a v => Finset.sum_apply _ _ _
  obtain ⟨G, h1, h2, -⟩ := H k X h (fun j _ => w j) ⟨⟨()⟩, fun _ _ _ _ e => e⟩ (fun _ _ _ _ _ _ e => e) hh
    ⟨Fintype.linearIndependent_iff.2 fun a e => Fintype.linearIndependent_iff.1 hw a ((he a ()).symm.trans (congrFun e ())), Set.ext fun f => by
      have : f ∈ Submodule.span k (Set.range fun j => (fun _ => w j : X.Fn)) ↔ f () ∈ Submodule.span k (Set.range w) := by
        simp only [Submodule.mem_span_range_iff_exists_fun]
        exact exists_congr fun a => ⟨fun e => (he a ()).symm.trans (congrFun e ()), fun e => funext fun v => (he a v).trans e⟩
      refine this.trans ?_
      rw [hs]
      refine (mem_formSubspaceOfDivisor_iff (F := F) 0 _).trans ⟨fun e => ⟨fun z => e.imp id fun e => (hl f z).symm ▸ e z.2, fun a => a.elim⟩, fun e => ?_⟩
      by_cases h0 : f () = 0
      · exact Or.inl h0
      · exact Or.inr fun V => hl f ⟨(), V⟩ ▸ (e.1 ⟨(), V⟩).resolve_left h0⟩ (fun v => by
      show (0 : ℤ) ≤ 2 * (gen k F : ℤ) - 2 + (_ : ℕ)
      omega)
  refine ⟨G, (show 2 * h - 2 + (2 * h - 2) = 4 * h - 4 by omega) ▸ mc_hom h1, fun a b => (h2 a b).trans ?_⟩
  unfold NodalCurveReduction.NodalCurve.NodalVanishesAt
  simp only [hl]
  exact ⟨fun ⟨z, e⟩ => ⟨z.2, he a () ▸ he b () ▸ e⟩, fun ⟨V, e⟩ => ⟨⟨(), V⟩, (he a ()).symm ▸ (he b ()).symm ▸ e⟩⟩

variable {L : Type} [Field L] [Algebra k L]

omit [CharZero k] [IsAlgClosed k] in
theorem mc_le {n : ℕ} {P : Place k L} {ω : Fin n → L} {z z' : L} {y y' : Fin n → k} (h0 : y ≠ 0) (h : ∀ i, hasValueAtPlace₂ P (z * ω i) (y i))
    (h' : ∀ i, hasValueAtPlace₂ P (z' * ω i) (y' i)) : P.1.valuation z' ≤ P.1.valuation z := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have h1 := valuation_eq_one_of_hasValueAtPlace (h j) hj
  have h2 := valuation_le_one_of_hasValueAtPlace (h' j)
  rw [← mul_one (P.1.valuation z'), ← h1, map_mul, mul_left_comm, ← map_mul]
  exact mul_le_of_le_one_right' h2

omit [CharZero k] [IsAlgClosed k] in
theorem mc_dot {n : ℕ} {P : Place k L} {ω : Fin n → L} {z : L} {y : Fin n → k} (h : ∀ i, hasValueAtPlace₂ P (z * ω i) (y i)) (a : Fin n → k) :
    a ⬝ᵥ y = 0 ↔ P.1.valuation z * P.1.valuation (∑ j, a j • ω j) < 1 := by
  rw [← map_mul, Finset.mul_sum]
  simp only [Algebra.smul_def, mul_left_comm z]
  exact value_eq_zero_iff_valuation_lt_one (hasValueAtPlace_sum _ fun i => hasValueAtPlace_mul (cg_c _) (h i))

variable [Algebra F L] [IsScalarTower k F L]

theorem mc_der [Algebra.IsAlgebraic F L] : ∃ (t : F) (D : Derivation k L L), D (algebraMap F L t) = 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := Algebra.FormallyEtale.of_isSeparable F L
  let φ : Ω[L⁄k] →ₗ[L] L := (Algebra.linearMap F L ∘ₗ (dx k F).liftKaehlerDifferential).liftBaseChange L ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F L).symm.toLinearMap
  refine ⟨algebraMap (RatFunc k) F RatFunc.X, φ.compDer (KaehlerDifferential.D k L), ?_⟩
  have hx : dx k F (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
    rw [extendsRatFuncDeriv_dx, ratDeriv_X_eq_one, map_one]
  simp [φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, hx]

theorem mc_pt {h : ℕ} (hg : 1 ≤ gen k F) (w : Fin h → F) (hs : Submodule.span k (Set.range w) = FormSubspaceOfDivisor 0) {u : F} (hu : u ≠ 0)
    (P : Place k L) (V : Place k F) (hV : P.1.comap (algebraMap F L) = V.1) : ∃ (y : Fin h → k) (z : L), y ≠ 0 ∧ (∀ i, hasValueAtPlace₂ P (z * algebraMap F L (w i / u)) (y i)) ∧
      ∀ a : Fin h → k, a ⬝ᵥ y = 0 ↔ (∑ j, a j • w j = 0 ∨ 1 ≤ formOrder₂ V (∑ j, a j • w j)) := by
  obtain ⟨s, hs'⟩ := exists_isUnif_thm V
  have h0 := dx_ne_zero_of_uniformiser V hs'
  have h1 : ∀ i, ∃ c : k, hasValueAtPlace₂ V ((dx k F s)⁻¹ * w i) c := fun i => exists_value_thm V (by
    rw [mem_iff_ord, ← div_eq_inv_mul, ← ordw_eq_ord_div_dx_uniformizer V hs']
    rcases (mem_formSubspaceOfDivisor_iff 0 _).1 (hs ▸ Submodule.subset_span ⟨i, rfl⟩ : w i ∈ FormSubspaceOfDivisor (0 : Dv k F)) with e | e
    · rw [e, ordw_zero_eq_zero]
    · exact e V)
  choose y hy using h1
  have h2 : ∀ a : Fin h → k, a ⬝ᵥ y = 0 ↔ (∑ j, a j • w j = 0 ∨ 1 ≤ formOrder₂ V (∑ j, a j • w j)) := fun a => by
    rw [mc_dot hy, ← map_mul, val_lt_one_iff, ← div_eq_inv_mul, ← ordw_eq_ord_div_dx_uniformizer V hs', div_eq_zero_iff, or_iff_left h0]
  refine ⟨y, algebraMap F L (u / dx k F s), fun e => ?_, fun i => ?_, h2⟩
  · have h3 := (sep hg).1 V
    have h4 : WW (Finsupp.single V 1) = WW (0 : Dv k F) := Set.ext fun f => ⟨fun e => e.imp id fun e W => le_trans (Finsupp.single_nonneg.2 zero_le_one W) (e W), fun hf => by
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hs ▸ Submodule.subset_span hf : f ∈ Submodule.span k (Set.range w))
      rcases (h2 a).1 (by simp [e]) with h5 | h5
      · exact Or.inl h5
      · refine hf.imp id fun hf W => ?_
        by_cases h6 : W = V
        · rwa [h6, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne h6]
          exact hf W⟩
    rw [h4] at h3
    exact Nat.succ_ne_self _ h3
  · have := hy i
    unfold hasValueAtPlace₂ at this ⊢
    rw [← map_mul, IsScalarTower.algebraMap_apply k F L, ← map_sub, show u / dx k F s * (w i / u) = (dx k F s)⁻¹ * w i by field_simp]
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₁₁] at this ⊢
    rw [← map_inv₀ (algebraMap F L), map_eq_zero]
    rwa [← hV] at this

section
variable {k Q G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Group G] (T : BranchedGaloisCover k Q) (r : Q →* G)

theorem mc_sum (q : Q) {h : ℕ} (ω : Fin h → T.KK) (a : Fin h → k) : T.af q (∑ j, a j • ω j) = ∑ j, a j • T.af q (ω j) := by
  simp only [map_sum, Algebra.smul_def, map_mul, T.lin.1]

theorem mc_rep (hr : Function.Surjective r) {h : ℕ} (ω : Fin h → T.KK) (hl : LinearIndependent k ω) (h1 : ∀ i, ω i ∈ fx k T.af r.ker)
    (h2 : ∀ q i, T.af q (ω i) ∈ Submodule.span k (Set.range ω)) : ∃ ρ : G →* Matrix (Fin h) (Fin h) k, ∀ q i, T.af q (ω i) = ∑ j, ρ (r q) j i • ω j := by
  choose c hc using fun q i => (Submodule.mem_span_range_iff_exists_fun k).1 (h2 q i)
  choose s hs using hr
  let A : G → Matrix (Fin h) (Fin h) k := fun γ => Matrix.of fun j i => c (s γ) i j
  have hA : ∀ q i, T.af q (ω i) = ∑ j, A (r q) j i • ω j := fun q i => by
    refine Eq.trans ?_ (hc (s (r q)) i).symm
    have := (tower_mem_fixedField_iff T _ _).1 (h1 i) (q⁻¹ * s (r q)) (by simp [MonoidHom.mem_ker, hs])
    conv_lhs => rw [← this]
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  have hu : ∀ M M' : Matrix (Fin h) (Fin h) k, (∀ i, ∑ j, M j i • ω j = ∑ j, M' j i • ω j) → M = M' := fun M M' e =>
    Matrix.ext fun j i => Fintype.linearIndependent_iffₛ.1 hl _ _ (e i) j
  refine ⟨⟨⟨A, hu _ _ fun i => ?_⟩, fun x y => hu _ _ fun i => ?_⟩, hA⟩
  · rw [← map_one r, ← hA]
    simp [Matrix.one_apply]
  · rw [← hs x, ← hs y, ← map_mul, ← hA, map_mul, RingAut.mul_apply, hA, mc_sum]
    simp only [hA, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]

variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mc_lev (H : NodalCurveReduction.ChowFormExists₂) {g : ℕ} (hT : T.IsFreeOnPlacesWithGenus g) (hg : 2 ≤ g) (hr : Function.Surjective r) (ho : IsOpen (r.ker : Set Q)) {t : T.KK} (ht : t ∈ fx k T.af ⊤)
    (D : Derivation k T.KK T.KK) (hD : D t = 1) : ∃ (h : ℕ) (ρ : G →* Matrix (Fin h) (Fin h) k) (F : _) (ω : Fin h → T.KK), SpansRegularForms T r ω t ∧ IsLinearSystemWithForm T r ω ρ F ∧
      2 ≤ h ∧ F.IsHomogeneous (4 * h - 4) := by
  obtain ⟨_, _, _, hn⟩ := mem_lev T hT hg _ ho
  have hh : 2 ≤ gen k (fx k T.af r.ker) := by
    have : Finite (Q ⧸ r.ker) := Subgroup.quotient_finite_of_isOpen _ ho
    have := Nat.mul_pos (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := r.ker))) (show 0 < g - 1 by omega)
    omega
  have := finiteDimensional_WS (0 : Dv k (fx k T.af r.ker))
  obtain ⟨w, hw, hs⟩ : ∃ w : Fin (gen k (fx k T.af r.ker)) → fx k T.af r.ker, LinearIndependent k w ∧ Submodule.span k (Set.range w) = FormSubspaceOfDivisor 0 := by
    let e := Module.finBasis k (FormSubspaceOfDivisor (0 : Dv k (fx k T.af r.ker)))
    refine ⟨(FormSubspaceOfDivisor 0).subtype ∘ e, e.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    erw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_subtype_top]
  generalize hd : gen k (fx k T.af r.ker) = h at w hw hs
  let t' : fx k T.af r.ker := ⟨t, tower_fixedField_top_le T _ ht⟩
  have h0 := (derivation_eq_differential_div_of_apply_eq_one D (t := t') hD 0).1
  have := isAlgebraic_level_tower T r.ker
  obtain ⟨h3, h4⟩ := exists_place_above_and_below_level T r.ker ho
  let ω : Fin h → T.KK := fun i => algebraMap _ T.KK (w i / dx k _ t')
  have h5 : ∀ a : Fin h → k, ∑ j, a j • ω j = ((∑ j, a j • w j) / dx k _ t').1 := fun a => by
    simp only [ω, Finset.sum_div, smul_div_assoc]
    simp
  have h6 : ∀ f : fx k T.af r.ker, f.1 ∈ Submodule.span k (Set.range ω) ↔ f * dx k _ t' ∈ WW (0 : Dv k (fx k T.af r.ker)) := fun f => by
    refine Iff.trans ?_ (mem_formSubspaceOfDivisor_iff 0 _)
    rw [← hs]
    simp only [Submodule.mem_span_range_iff_exists_fun, h5]
    exact exists_congr fun a => Subtype.val_inj.trans (div_eq_iff h0)
  have h7 : LinearIndependent k ω := Fintype.linearIndependent_iff.2 fun a e => Fintype.linearIndependent_iff.1 hw a (by
    rw [h5] at e
    exact (div_eq_zero_iff.1 (Subtype.ext e)).resolve_right h0)
  obtain ⟨ρ, hρ⟩ := mc_rep T r hr ω h7 (fun i => (w i / dx k _ t').2) fun q i => by
    have st := ((mem_fam T hT hg).2 ⟨⟨r.ker, ho⟩, r.normal_ker⟩).1
    let σ : fx k T.af r.ker ≃ₐ[k] fx k T.af r.ker :=
      { toFun := fun z => ⟨T.af q z, st _ _ z.2⟩
        invFun := fun z => ⟨T.af q⁻¹ z, st _ _ z.2⟩
        left_inv := fun z => Subtype.ext (by simp)
        right_inv := fun z => Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (map_mul (T.af q) x.1 y.1)
        map_add' := fun x y => Subtype.ext (map_add (T.af q) x.1 y.1)
        commutes' := fun c => Subtype.ext (T.lin.1 q c) }
    have := (invo σ).1 _ _ ((h6 (w i / dx k _ t')).1 (Submodule.subset_span ⟨i, rfl⟩))
    rw [show σ t' = t' from Subtype.ext ((tower_mem_fixedField_top_iff T t).1 ht q)] at this
    exact (h6 _).2 this
  obtain ⟨F, hF, h8⟩ := form_eq_zero_iff_exists_common_zero_place H (hd ▸ hh) (by omega) w hw hs
  refine ⟨h, ρ, F, ω, ⟨ht, D, hD, fun f => ⟨fun e => ?_, fun e => (h6 ⟨f, e.1⟩).2 (Or.inr fun V => ?_)⟩⟩, ⟨h7, hρ, fun a b => (h8 a b).trans
    ⟨fun ⟨V, e⟩ => ?_, fun ⟨P, y, ⟨e0, z, e1⟩, e⟩ => ?_⟩⟩, hd ▸ hh, hF⟩
  · have h9 : f ∈ fx k T.af r.ker := by
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 e
      exact h5 a ▸ Subtype.property _
    refine ⟨h9, fun P => ?_⟩
    obtain ⟨V, hV⟩ := h4 P
    refine (exists_eq_mul_derivation_iff_order_nonneg D (t := t') hD ⟨f, h9⟩ P V hV).2 ?_
    rcases (h6 ⟨f, h9⟩).1 e with e | e
    · rw [e, ordw_zero_eq_zero]
    · exact e V
  · obtain ⟨O, hO⟩ := h3 V
    have := (exists_eq_mul_derivation_iff_order_nonneg D (t := t') hD ⟨f, e.1⟩ O V hO).1 (e.2 O)
    rw [Finsupp.zero_apply]
    exact this
  · obtain ⟨P, hP⟩ := h3 V
    obtain ⟨y, z, a1, a2, a3⟩ := mc_pt (by omega) w hs h0 P V hP
    exact ⟨P, y, ⟨a1, z, a2⟩, (a3 a).2 e.1, (a3 b).2 e.2⟩
  · obtain ⟨V, hP⟩ := h4 P
    obtain ⟨y', z', a1, a2, a3⟩ := mc_pt (by omega) w hs h0 P V hP
    have a4 : ∀ a, a ⬝ᵥ y = 0 → a ⬝ᵥ y' = 0 := fun a e => (mc_dot (ω := ω) a2 a).2
      ((mul_le_mul_left (mc_le (ω := ω) e0 e1 a2) _).trans_lt ((mc_dot (ω := ω) e1 a).1 e))
    exact ⟨V, (a3 a).1 (a4 a e.1), (a3 b).1 (a4 b e.2)⟩
end

theorem mc_of : ProPGrothendieck.NodalCurveReduction.ChowFormExists₂ → allTowerSecondProperty → allTowerFirstProperty₂ → allTowerExample := by
  intro H _ hZ p _ k _ _ _ Q _ _ _ _ _ _ g a b hS T G _ _ r hT hr
  obtain ⟨_, _, _, -⟩ := hT.1
  have := isAlgebraic_level_tower T ⊤
  obtain ⟨t, D, hD⟩ := mc_der (k := k) (F := fx k T.af ⊤) (L := T.KK)
  choose h ρ F ω h1 h2 h3 h4 using fun l => mc_lev T (r l) H hT hS.2.2.1 (hr.1 l).1 (hr.1 l).2 t.2 D hD
  exact ⟨h, ρ, F, ⟨T, t, hT, fun l => ⟨ω l, h1 l, h2 l⟩⟩, fun l => ⟨h3 l, (hZ k Q T _ (r l) _ _ _ _ (h3 l) (h2 l)).2.1 _ (h4 l)⟩⟩
end ProPGrothendieck.SurfaceActionLimitTower.C
