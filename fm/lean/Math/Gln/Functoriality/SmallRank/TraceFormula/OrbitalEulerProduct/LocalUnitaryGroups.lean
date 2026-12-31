import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace OrbitalEulerProduct
open UnitaryTraceFormula
theorem relIndex_prod {G ι : Type} [Group G] [Fintype ι] {H : ι → Type} [∀ i, Group (H i)]
    (T L : Subgroup G) (p : ∀ i, G →* H i) (Ti Li : ∀ i, Subgroup (H i))
    (a : ∀ t ∈ T, ∀ i, p i t ∈ Ti i) (b : ∀ t ∈ T, (∀ i, p i t ∈ Li i) → t ∈ L)
    (c : ∀ t ∈ T, t ∈ L → ∀ i, p i t ∈ Li i)
    (d : ∀ y : ∀ i, H i, (∀ i, y i ∈ Ti i) → ∃ t ∈ T, ∀ i, p i t = y i) :
    L.relIndex T = ∏ i, (Li i).relIndex (Ti i) := by
  have key : Nat.card (T ⧸ L.subgroupOf T) = Nat.card (∀ i, Ti i ⧸ (Li i).subgroupOf (Ti i)) := by
    let f : T ⧸ L.subgroupOf T → ∀ i, Ti i ⧸ (Li i).subgroupOf (Ti i) := fun q i =>
      Quotient.liftOn' q (fun t => QuotientGroup.mk (⟨p i t.1, a t.1 t.2 i⟩ : Ti i)) fun x y h => by
        rw [QuotientGroup.eq]
        have h' := QuotientGroup.leftRel_apply.1 h
        rw [Subgroup.mem_subgroupOf] at h' ⊢
        simpa using c _ (mul_mem (inv_mem x.2) y.2) h' i
    refine Nat.card_congr (Equiv.ofBijective f ⟨fun x y => ?_, fun y => ?_⟩)
    · induction x using QuotientGroup.induction_on with | H x => ?_
      induction y using QuotientGroup.induction_on with | H y => ?_
      intro h
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      refine b _ (mul_mem (inv_mem x.2) y.2) fun i => ?_
      have := QuotientGroup.eq.1 (congrFun h i)
      rw [Subgroup.mem_subgroupOf] at this
      simpa using this
    · choose z hz using fun i => QuotientGroup.mk_surjective (y i)
      obtain ⟨t, ht, e⟩ := d (fun i => (z i).1) fun i => (z i).2
      refine ⟨QuotientGroup.mk ⟨t, ht⟩, funext fun i => ?_⟩
      rw [← hz i]
      show QuotientGroup.mk _ = _
      congr 1
      exact Subtype.ext (e i)
  rw [Subgroup.relIndex, Subgroup.index, key, Nat.card_pi]
  rfl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
def ConjugateTransposeInverse {w u : Pl E} (h : cP w = u) : GLv (Fin N) w →* GLv (Fin N) u where
  toFun x := ⟨((x⁻¹).val.map (UnitaryLift.cL h))ᵀ, (x.val.map (UnitaryLift.cL h))ᵀ,
    by rw [← Matrix.transpose_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, Units.mul_inv, map_one,
      Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, Units.inv_mul, map_one,
      Matrix.transpose_one]⟩
  map_one' := by
    apply Units.ext
    show (((1 : GLv (Fin N) w)⁻¹).val.map (UnitaryLift.cL h))ᵀ = 1
    rw [inv_one, Units.val_one, ← RingHom.mapMatrix_apply, map_one, Matrix.transpose_one]
  map_mul' x y := by
    apply Units.ext
    show (((x * y)⁻¹).val.map (UnitaryLift.cL h))ᵀ = ((x⁻¹).val.map (UnitaryLift.cL h))ᵀ * ((y⁻¹).val.map (UnitaryLift.cL h))ᵀ
    rw [← Matrix.transpose_mul, _root_.mul_inv_rev, Units.val_mul, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, map_mul]
theorem val_conjugateTransposeInverse {w u : Pl E} (h : cP w = u) (x : GLv (Fin N) w) : (ConjugateTransposeInverse h x).val = ((x⁻¹).val.map (UnitaryLift.cL h))ᵀ := rfl
theorem val_inv_Jm_eq_transpose_map {w u : Pl E} (h : cP w = u) (x : GLv (Fin N) w) :
    ((ConjugateTransposeInverse h x)⁻¹).val = (x.val.map (UnitaryLift.cL h))ᵀ := rfl
theorem cL_cL' {w u : Pl E} (h : cP w = u) (h' : cP u = w) (a : Fv E w) : UnitaryLift.cL h' (UnitaryLift.cL h a) = a :=
  DefiniteUnitaryGroup.localConj_localConj₂ _ h h' a
theorem Jm_Jm_eq_self {w u : Pl E} (h : cP w = u) (h' : cP u = w) (x : GLv (Fin N) w) : ConjugateTransposeInverse h' (ConjugateTransposeInverse h x) = x := by
  apply Units.ext
  rw [val_conjugateTransposeInverse, val_inv_Jm_eq_transpose_map]
  refine Matrix.ext fun i j => ?_
  exact cL_cL' h h' _
theorem finiteAdelicGL_ext₂ {g g' : SimpleTraceFormula.GF E N} (h : ∀ v, cp v g = cp v g') : g = g' := by
  refine Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun v => ?_)
  have e := Units.ext_iff.1 (h v)
  exact congrFun (congrFun e i) j
theorem localComponent_star {w u : Pl E} (h : cP w = u) (g : SimpleTraceFormula.GF E N) : cp u (star g) = (ConjugateTransposeInverse h (cp w g))⁻¹ := by
  apply Units.ext
  rw [val_inv_Jm_eq_transpose_map]
  refine Matrix.ext fun i j => ?_
  exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h _
theorem mem_finiteAdelicUnitary_iff_localComponent {g : SimpleTraceFormula.GF E N} : g ∈ FiniteAdelicUnitaryGroup₂ E N ↔ ∀ (w u : Pl E) (h : cP w = u), cp u g = ConjugateTransposeInverse h (cp w g) := by
  constructor
  · intro hg w u h
    have e : star g * g = 1 := hg
    have := congrArg (cp u) e
    rw [map_mul, localComponent_star h, map_one, inv_mul_eq_one] at this
    exact this.symm
  · intro hg
    show star g * g = 1
    refine finiteAdelicGL_ext₂ fun u => ?_
    rw [map_mul, localComponent_star (AutomorphyLiftingStatement.cPl_cPl u), map_one, inv_mul_eq_one]
    exact (hg _ _ _).symm
theorem conjugateTransposeInverse_mem_maximalCompact {w u : Pl E} (h : cP w = u) {x : GLv (Fin N) w} (hx : x ∈ Kw w N) : ConjugateTransposeInverse h x ∈ Kw u N := by
  have : Kw w N ≤ (Kw u N).comap (ConjugateTransposeInverse h) := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [val_conjugateTransposeInverse]
      exact (UnitaryConverseTheorem.norm_cL h _).le.trans (hg.2 j i)
    · rw [val_inv_Jm_eq_transpose_map]
      exact (UnitaryConverseTheorem.norm_cL h _).le.trans (hg.1 j i)
  exact this hx
theorem charpoly_Jm_eq_map_charpoly_inv {w u : Pl E} (h : cP w = u) (x : GLv (Fin N) w) :
    (ConjugateTransposeInverse h x).val.charpoly = ((x⁻¹).val.charpoly).map (UnitaryLift.cL h) := by
  rw [val_conjugateTransposeInverse, Matrix.charpoly_transpose, Matrix.charpoly_map]
theorem norm_det_conjugateTransposeInverse {w u : Pl E} (h : cP w = u) (x : GLv (Fin N) w) : ‖(ConjugateTransposeInverse h x).val.det‖ = ‖x.val.det‖⁻¹ := by
  have e : (ConjugateTransposeInverse h x).val.det = UnitaryLift.cL h (x⁻¹).val.det := by
    rw [val_conjugateTransposeInverse, Matrix.det_transpose, RingHom.map_det]; rfl
  have e2 : (x⁻¹).val.det * x.val.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  rw [e, UnitaryConverseTheorem.norm_cL]
  exact eq_inv_of_mul_eq_one_left (by rw [← norm_mul, e2, norm_one])
theorem lin_rev {z : ℂ} (hz : ‖z‖ = 1) : ((X - C z : ℂ[X]).reverse).map (starRingEnd ℂ) =
    C (star ((X - C z : ℂ[X]).coeff 0)) * (X - C z) := by
  have zz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; simp
  ext n
  rcases n with _ | _ | n
  · simp [coeff_reverse, revAt]
    exact zz.symm
  · simp [coeff_reverse, revAt]
  · simp [coeff_reverse, revAt, coeff_X]
theorem circ (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ = 1) : ((s.map fun z => (X - C z : ℂ[X])).prod.reverse).map (starRingEnd ℂ) =
    C (star ((s.map fun z => (X - C z : ℂ[X])).prod.coeff 0)) * (s.map fun z => (X - C z : ℂ[X])).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    have : (1 : ℂ[X]).reverse = 1 := by simpa using reverse_C (1 : ℂ)
    simp [this]
  | cons a s ih =>
    have h1 := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have h2 := lin_rev (hs a (Multiset.mem_cons_self a s))
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, Polynomial.map_mul, h1, h2, mul_coeff_zero, star_mul', C_mul]
    ring
theorem phi_star (φ : E →+* ℂ) (x : E) : φ (star x) = star (φ x) := IsCMField.complexEmbedding_complexConj E φ x
theorem rev_map {K L : Type} [Field K] [Field L] (f : K →+* L) (p : K[X]) : (p.map f).reverse = p.reverse.map f := by
  rw [reverse, reverse, natDegree_map, reflect_map]
theorem symP {P : E[X]} (hP : IsUnitCircleSeparable N P) : P.reverse.map (starRingEnd E) = C (star (P.coeff 0)) * P := by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  apply Polynomial.map_injective φ φ.injective
  have s : (P.map φ).Splits := IsAlgClosed.splits _
  have m : (P.map φ).Monic := hP.1.map φ
  have e := s.eq_prod_roots_of_monic m
  have r : ∀ z ∈ (P.map φ).roots, ‖z‖ = 1 := fun z hz => hP.2.2.2 φ z (isRoot_of_mem_roots hz)
  have := circ _ r
  rw [← e] at this
  rw [Polynomial.map_map, show φ.comp (starRingEnd E) = (starRingEnd ℂ).comp φ from RingHom.ext fun x => phi_star φ x,
    ← Polynomial.map_map, ← rev_map, this, Polynomial.map_mul, map_C, coeff_map, phi_star]
theorem P_sym {w u : Pl E} (h : cP w = u) {P : E[X]} (hP : IsUnitCircleSeparable N P) {x : GLv (Fin N) w}
    (hx : x.val.charpoly = Pw w P) : (ConjugateTransposeInverse h x).val.charpoly = Pw u P := by
  have e3 : (UnitaryLift.cL h).comp (algebraMap E (Fv E w)) = (algebraMap E (Fv E u)).comp (starRingEnd E) :=
    RingHom.ext fun a => DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h a
  have e1 : ∃ t : Fv E u, (ConjugateTransposeInverse h x).val.charpoly = C t * Pw u P := by
    rw [charpoly_Jm_eq_map_charpoly_inv, Matrix.coe_units_inv, Matrix.charpoly_inv _ x.isUnit, ← Matrix.reverse_charpoly, hx, Pw, rev_map,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map, e3, ← Polynomial.map_map, symP hP, Polynomial.map_mul, map_C,
      Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, map_C]
    refine ⟨(-1) ^ Fintype.card (Fin N) * UnitaryLift.cL h (Ring.inverse x.val.det) * algebraMap E _ (star (P.coeff 0)), ?_⟩
    simp only [C_mul, C_pow, C_neg, C_1, mul_assoc]
  obtain ⟨t, e⟩ := e1
  have m2 : (Pw u P).Monic := hP.1.map _
  have l := congrArg leadingCoeff e
  rw [(Matrix.charpoly_monic _).leadingCoeff, leadingCoeff_mul, m2.leadingCoeff, leadingCoeff_C, mul_one] at l
  rw [e, ← l, C_1, one_mul]
def IsInertOrChosenSplit (W : UnitaryTraceComparison.Half E) (w : Pl E) : Prop := cP w = w ∨ w ∈ W.W
theorem W_ne (W : UnitaryTraceComparison.Half E) {w : Pl E} (h : w ∈ W.W) : cP w ≠ w := fun e => W.disj w h (by
  have e' : AutomorphyLiftingStatement.conjPlace E w = w := e
  rw [e']; exact h)
theorem conjPlace_mem_of_not_isInertOrChosenSplit (W : UnitaryTraceComparison.Half E) {w : Pl E} (h : ¬ IsInertOrChosenSplit W w) : cP w ∈ W.W := by
  have h1 : cP w ≠ w := fun e => h (Or.inl e)
  rcases (W.spec w).1 h1 with e | e
  · exact absurd (Or.inr e) h
  · exact e
theorem not_isInertOrChosenSplit_conjPlace (W : UnitaryTraceComparison.Half E) {w : Pl E} (h : w ∈ W.W) : ¬ IsInertOrChosenSplit W (cP w) := by
  rintro (e | e)
  · exact W_ne W h (DefiniteUnitaryGroup.cPl_inj e)
  · exact W.disj w h e
def ExtendByConjugateInverse (W : UnitaryTraceComparison.Half E) (z : ∀ w : Pl E, GLv (Fin N) w) (w : Pl E) : GLv (Fin N) w :=
  if IsInertOrChosenSplit W w then z w else ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl w) (z (cP w))
theorem Zf_eq_self_of_Yp (W : UnitaryTraceComparison.Half E) (z : ∀ w : Pl E, GLv (Fin N) w) {w : Pl E} (h : IsInertOrChosenSplit W w) : ExtendByConjugateInverse W z w = z w := if_pos h
theorem Zf_eq_Jm_of_not_Yp (W : UnitaryTraceComparison.Half E) (z : ∀ w : Pl E, GLv (Fin N) w) {w : Pl E} (h : ¬ IsInertOrChosenSplit W w) :
    ExtendByConjugateInverse W z w = ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl w) (z (cP w)) := if_neg h
theorem Jm_apply_congr_place (z : ∀ w : Pl E, GLv (Fin N) w) {w w' u : Pl E} (e : w = w') (h : cP w = u) (h' : cP w' = u) :
    ConjugateTransposeInverse h (z w) = ConjugateTransposeInverse h' (z w') := by subst e; rfl
theorem Zf_conjugate_place_eq_Jm (W : UnitaryTraceComparison.Half E) (z : ∀ w : Pl E, GLv (Fin N) w) (hz : ∀ w (h : cP w = w), ConjugateTransposeInverse h (z w) = z w)
    (w u : Pl E) (h : cP w = u) : ExtendByConjugateInverse W z u = ConjugateTransposeInverse h (ExtendByConjugateInverse W z w) := by
  by_cases hw : IsInertOrChosenSplit W w
  · rcases hw with h0 | hW
    · obtain rfl : u = w := h.symm.trans h0
      rw [Zf_eq_self_of_Yp W z (Or.inl h0), hz]
    · subst h
      rw [Zf_eq_Jm_of_not_Yp W z (not_isInertOrChosenSplit_conjPlace W hW), Zf_eq_self_of_Yp W z (Or.inr hW)]
      exact Jm_apply_congr_place z (AutomorphyLiftingStatement.cPl_cPl w) _ _
  · subst h
    have := conjPlace_mem_of_not_isInertOrChosenSplit W hw
    rw [Zf_eq_self_of_Yp W z (Or.inr this), Zf_eq_Jm_of_not_Yp W z hw, Jm_Jm_eq_self]
theorem exists_unitary_localComponent_eq (hS : SimpleTraceFormula.Soft E N) (W : UnitaryTraceComparison.Half E) (z : ∀ w : Pl E, GLv (Fin N) w) (hz : ∀ w (h : cP w = w), ConjugateTransposeInverse h (z w) = z w)
    (hK : ∀ᶠ w in cofinite, z w ∈ Kw w N) : ∃ g ∈ FiniteAdelicUnitaryGroup₂ E N, ∀ w, IsInertOrChosenSplit W w → cp w g = z w := by
  have hK' : ∀ᶠ w in cofinite, z (cP w) ∈ Kw (cP w) N :=
    (Function.Injective.tendsto_cofinite DefiniteUnitaryGroup.cPl_inj).eventually hK
  have a : ∀ᶠ w in cofinite, ExtendByConjugateInverse W z w ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
    filter_upwards [hK, hK'] with w h1 h2
    by_cases hy : IsInertOrChosenSplit W w
    · rw [Zf_eq_self_of_Yp W z hy]; exact h1
    · rw [Zf_eq_Jm_of_not_Yp W z hy]; exact conjugateTransposeInverse_mem_maximalCompact _ h2
  obtain ⟨g, hg⟩ := hS.glue _ a
  refine ⟨g, mem_finiteAdelicUnitary_iff_localComponent.2 fun w u h => ?_, fun w hw => ?_⟩
  · rw [hg, hg]; exact Zf_conjugate_place_eq_Jm W z hz w u h
  · rw [hg, Zf_eq_self_of_Yp W z hw]
theorem unitary_ext_of_isInertOrChosenSplit (W : UnitaryTraceComparison.Half E) {g g' : SimpleTraceFormula.GF E N} (hg : g ∈ FiniteAdelicUnitaryGroup₂ E N) (hg' : g' ∈ FiniteAdelicUnitaryGroup₂ E N) (h : ∀ w, IsInertOrChosenSplit W w → cp w g = cp w g') :
    g = g' := by
  refine finiteAdelicGL_ext₂ fun v => ?_
  by_cases hv : IsInertOrChosenSplit W v
  · exact h v hv
  · rw [mem_finiteAdelicUnitary_iff_localComponent.1 hg _ _ (AutomorphyLiftingStatement.cPl_cPl v), mem_finiteAdelicUnitary_iff_localComponent.1 hg' _ _ (AutomorphyLiftingStatement.cPl_cPl v), h _ (Or.inr (conjPlace_mem_of_not_isInertOrChosenSplit W hv))]
end OrbitalEulerProduct
