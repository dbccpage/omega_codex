import Gln.AnabelianGeometry.TeichmullerForms.Moduli.KodairaSpencer.Pairing
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Local
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.MarkedCurves
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SliceExistence
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SlicePullback
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Specialization

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity Series Slices KodairaSpencer

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [CharZero K] {g n : ℕ} {G : Type} [Group G]
  [Fintype G] {C : GaloisCurve K g G} {x u : C.F}

open Classical Nodal in
theorem KodairaSpencer.poles {W : Cover G n K} (j : C.Presentation W) (hn : 0 < n) (hx : j.expand x = coord) :
    Function.Injective j.expand ∧ Transcendental K x ∧ (∀ v : Place K C.F, x ∉ v.ring → v.ord x = -1) ∧
      ∀ f, residue (j.expand f) = ∑ᶠ v : Place K C.F, if x ∈ v.ring then v.residue x f else 0 := by
  have := (sheet (G := G) (A := K) (1, ⟨0, hn⟩)).domain_nontrivial
  have hj : Function.Injective j.expand := j.expand.toRingHom.injective
  obtain ⟨J, hJ⟩ := W.exists_coordinate j.expand hj j.expand_smul j.range_eq
  obtain rfl : J.x = x := hj (by rw [hx, ← hJ, J.expand_x])
  let P (v : Place K C.F) := Point.ofPlace (.id K C.F) Function.surjective_id v
  have hv (v f) : (P v).valuation f = v.valuation f := Point.valuation_ofPlace ..
  have hm (v f) : f ∈ (P v).stalk 0 ↔ f ∈ v.ring := by rw [Point.mem_stalk, hv]; exact v.valuation_le_one_iff
  have hr (v f) : (P v).residue J.x f = v.residue J.x f := Point.residue_ofPlace ..
  have hP : Function.Bijective P := ⟨fun v v' h => by ext; rw [← hm, h, hm], fun Q => Q.exists_ofPlace_eq
    (Component.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm))⟩
  refine ⟨hj, fun h => J.isNonconstant (J.pole (1, ⟨0, hn⟩)).component (h.algHom _), fun v h => ?_, fun f => ?_⟩
  · obtain ⟨i, hi⟩ := J.exists_pole (P v) (by rwa [hm])
    rw [Place.ord, ← hv, ← hi, J.valuation_pole]; rfl
  · let s := (finite_residue_ne_zero K J.x f).toFinset
    rw [← hJ, J.residue_expand f ((s.filter (J.x ∈ ·.ring)).map ⟨P, hP.1⟩) (hP.2.forall.2 (by simp [hm]))
      (hP.2.forall.2 fun v => by simp [hm, hr, s]; tauto), Finset.sum_map, Finset.sum_filter,
      finsum_eq_sum_of_support_subset (s := s) _ fun v => by simp [s]]
    simp [hr]

theorem GaloisCurve.Presentation.kodairaSpencer_eq {W : Cover G n K} (j : C.Presentation W) (hW : W.IsSmooth g)
    (hx : j.expand x = coord) (hu : u ∈ sections (2 • canonicalDivisor K x)) {δ : Derivation k K K}
    {ξ : Series G n K} (h : W.Lifts (.id K) δ.toLinearMap.toAddMonoidHom ξ) :
    kodairaSpencer δ x u = residue (ξ * j.expand u) := by
  classical
  obtain ⟨-, ht, hp, hr⟩ := poles j hW.choose_spec.1.pos hx
  obtain ⟨z, rfl⟩ : ∃ z, j.expand z = ξ := j.range_eq.ge ⟨1, Polynomial.monic_one, by simpa using mem_of_lifts h⟩
  obtain ⟨D, hD, rfl⟩ := exists_derivation_apply_eq δ ht z
  obtain ⟨D₀, hD₀, h₀⟩ := exists_derivation_apply_eq δ ht 0
  rw [← map_mul j.expand, hr, Moduli.kodairaSpencer_eq hu (D := fun v => if x ∈ v.ring then D else D₀) fun v => ?_]
  · exact finsum_congr fun v => by split_ifs <;> simp [h₀]
  split_ifs with hv
  swap
  · exact .of_mem (t := x⁻¹) hD₀ (by simp [hp v hv]) (by simp [Derivation.leibniz_inv, h₀])
  obtain ⟨w, hw⟩ := Place.exists_notMem ht
  have hne (v : Place K C.F) (hv : x ∈ v.ring) : w ≠ v := fun h => hw (h ▸ hv)
  obtain ⟨t, h₁, h₂⟩ := exists_mem_sections_valuation_eq (D := .single w (2 * genus K C.F + 1) - .single v 1)
    (by simp [-Finsupp.single_mul]) v
  refine .of_mem (t := t) hD (by simp [Place.ord, h₂, hne v hv]) ((hW.mem_ring j hx).1 ?_ v hv)
  have e := expand_eq j.expand.toRingHom j.expand.commutes hD ht (m := -1) (by simp [hx]) t
  have e' := derivation_map j.expand.toRingHom Series.deriv.toAddMonoidHom Series.deriv_mul
    (by simp [Algebra.algebraMap_eq_smul_one, deriv_one_eq]) ht t
  simp [hx, deriv_coord] at e e'
  simpa [e, e'] using h (j.expand t) ((hW.mem_ring j hx).2 fun v' hv' => v'.valuation_le_one_iff.1
    ((h₁ v').trans ((WithZero.exp_le_exp (b := 0)).2 (by simp [hne v' hv', Finsupp.single_apply]; positivity))))

theorem Slice.kodairaSpencer_frame [CharZero k] (S : Slice k g G) {η : S.A →ₐ[k] K}
    (hη : η S.boundary ≠ 0) (j : C.Presentation (S.fibre η)) (hx : j.expand x = coord) {i}
    (hu : j.expand u = Series.map (η : S.A →+* K) (S.frame i)) (δ : Derivation k K K) :
    Moduli.kodairaSpencer δ x u = Fintype.card G * (δ (η (S.coordinate i)) / η (S.logFactor i)) := by
  have hW := (S.isSmooth_fibre η).2 hη.isUnit
  obtain ⟨u', hu', e⟩ := (hW.differentials_eq j hx one_le_two).le (S.map_frame_mem_quadratic η i).1
  obtain rfl := (poles j S.chart.isStable.pos hx).1 (e.trans hu.symm)
  have h : IsFlow (S.fibre η) δ _ := (isFlow_map_iff _).2 (lifts_sum S.isFlow _ _ (S.tangent_eq_sum (t := η)
    ((IsTangent.derivation δ).comp η) fun i => (div_mul_cancel₀ _ (S.map_logFactor_ne_zero hη i)).symm))
  rw [j.kodairaSpencer_eq hW hx hu' h, hu]
  exact S.pairing_sum_frame η _ i

open scoped Pointwise in
theorem KodairaSpencer.quotient {F : Type} [Field F] [Algebra K F] [IsFunctionField K F] (φ : F →ₐ[K] C.F)
    (h₁ : ∀ (γ : G) y, γ • φ y = φ y) (h₂ : ∀ f, (∀ γ : G, γ • f = f) → ∃ y, φ y = f) {x : F} (hx : Transcendental K x) (u : F) :
    (φ u ∈ sections (2 • canonicalDivisor K (φ x)) ↔ u ∈ sections (2 • canonicalDivisor K x)) ∧
      (u ∈ sections (2 • canonicalDivisor K x) →
        ∀ δ : Derivation k K K, kodairaSpencer δ (φ x) (φ u) = Fintype.card G * kodairaSpencer δ x u) := by
  algebraize [φ.toRingHom]
  have : IsGaloisGroup G F C.F := ⟨faithfulSMul_iff.2 fun γ h => C.free (Classical.arbitrary _) γ
    (by ext; simp [ValuationSubring.mem_smul_pointwise_iff_exists, h]),
    ⟨fun γ y f => (smul_mul' γ (φ y) f).trans (by rw [h₁]; rfl)⟩, ⟨h₂⟩⟩
  have h (w : Place K C.F) : w.ramificationIndex (IsScalarTower.toAlgHom K F C.F) = 1 := by
    rw [ramificationIndex_eq_card_stabilizer G, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
    exact C.free w
  rw [← Nat.card_eq_fintype_card, IsGaloisGroup.card_eq_finrank G F C.F]
  exact ⟨algebraMap_mem_sections h hx, fun hu δ => kodairaSpencer_algebraMap δ h hx hu⟩

end

namespace GenericCurve.LocalModel
variable {g : ℕ} {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N N' : OpenNormalSubgroup P}
  (M : 𝒳.LocalModel N) (M' : 𝒳.LocalModel N')

def HasExpansion (y : 𝒳.curve.E) (s : Series (Deck N) M.n M.A) : Prop :=
  ∃ f, 𝒳.curve.inclusion N f = y ∧ M.presentation.expand f = Series.map (M.embed : M.A →+* 𝒳.K) s

private theorem exists_expansion : ∃ (e : 𝒳.curve.base →ₗ[𝒳.K] Series (Deck N) M.n 𝒳.K) (x : 𝒳.curve.base),
    Function.Injective e ∧ (∀ (y : 𝒳.curve.base) s, M.HasExpansion y s ↔ e y = Series.map (M.embed : M.A →+* 𝒳.K) s) ∧
    e x = coord ∧ Transcendental 𝒳.K x ∧ (sections (2 • canonicalDivisor 𝒳.K x)).map e = (M.fibre M.embed).quadratic ∧
    ∀ u ∈ sections (2 • canonicalDivisor 𝒳.K x), ∀ i, e u = Series.map (M.embed : M.A →+* 𝒳.K) (M.frame i) →
      ∀ δ : Derivation Qbar 𝒳.K 𝒳.K, Moduli.kodairaSpencer δ x u = δ (M.embed (M.coordinate i)) / M.embed (M.logFactor i) := by
  have hi : Function.Injective (𝒳.curve.inclusion N) := (𝒳.curve.inclusion N).injective
  obtain ⟨φ, hφ⟩ := exists_algHom_comp_eq (θ := 𝒳.curve.base.val) hi fun y => (𝒳.curve.mem_range_inclusion N).2 fun γ _ => y.2 γ
  replace hφ (y) : 𝒳.curve.inclusion N (φ y) = y := congr($hφ y)
  have h₁ (γ : Deck N) (y) : γ • φ y = φ y := by
    obtain ⟨γ, rfl⟩ : ∃ γ', Deck.mk N γ' = γ := QuotientGroup.mk_surjective γ
    exact hi (by rw [ProCurve.inclusion_smul, hφ]; exact y.2 γ)
  have h₂ (f) (h : ∀ γ : Deck N, γ • f = f) : ∃ y, φ y = f :=
    ⟨⟨𝒳.curve.inclusion N f, fun γ => by rw [← ProCurve.inclusion_smul, h]⟩, hi (hφ _)⟩
  have hb := (map_ne_zero_iff _ M.injective).2 M.boundary_ne_zero
  obtain ⟨x, hx⟩ : ∃ x, M.presentation.expand x = coord :=
    M.presentation.range_eq.ge ⟨1, Polynomial.monic_one, by simpa using Cover.coord_mem _⟩
  obtain ⟨hj, ht, -⟩ := poles M.presentation M.chart.isStable.pos hx
  obtain ⟨x, rfl⟩ := h₂ x fun γ => hj (by rw [M.presentation.expand_smul, hx, smul_coord])
  replace ht : Transcendental 𝒳.K x := fun h => ht (h.algHom φ)
  have H := quotient (k := Qbar) φ h₁ h₂ ht
  refine ⟨(M.presentation.expand.comp φ).toLinearMap, x, hj.comp φ.injective, fun y s => ?_, hx, ht, ?_, fun u hu i e δ => ?_⟩
  · simp [HasExpansion, ← hφ, hi.eq_iff]
  · rw [Cover.quadratic, ((M.isSmooth_fibre _).2 hb.isUnit).differentials_eq M.presentation hx one_le_two]
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨φ u, (H u).1.2 hu, rfl⟩, fun γ => (M.presentation.expand_smul γ (φ u)).symm.trans (by rw [h₁]; rfl)⟩
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      obtain ⟨u, rfl⟩ := h₂ u fun γ => hj ((M.presentation.expand_smul γ u).trans (h γ))
      exact ⟨u, (H u).1.1 hu, rfl⟩
  · exact mul_left_cancel₀ (by simp) (((H u).2 hu δ).symm.trans (M.kodairaSpencer_frame hb M.presentation hx e δ))

theorem exists_x : ∃ y : 𝒳.curve.base, M.HasExpansion y coord := by
  obtain ⟨e, x, -, he, hx, -⟩ := M.exists_expansion
  exact ⟨x, by rw [he, hx, map_coord]⟩

theorem exists_u (i) : ∃ y : 𝒳.curve.base, M.HasExpansion y (M.frame i) := by
  obtain ⟨e, x, -, he, -, -, h, -⟩ := M.exists_expansion
  exact (h.ge (M.map_frame_mem_quadratic _ i)).imp fun u hu => (he _ _).2 hu.2

def x : 𝒳.curve.base := M.exists_x.choose

def u (i : Fin (3 * g - 3)) : 𝒳.curve.base := (M.exists_u i).choose

theorem hasExpansion_x : M.HasExpansion M.x coord := M.exists_x.choose_spec

theorem hasExpansion_u (i) : M.HasExpansion (M.u i) (M.frame i) := (M.exists_u i).choose_spec

theorem transcendental_x : Transcendental 𝒳.K M.x := by
  obtain ⟨e, x, hi, he, hx, h, -, -⟩ := M.exists_expansion
  obtain rfl : M.x = x := hi (by rw [(he _ _).1 M.hasExpansion_x, hx, map_coord])
  exact h

theorem span_u : .span 𝒳.K (Set.range M.u) = sections (2 • canonicalDivisor 𝒳.K M.x) := by
  obtain ⟨e, x, hi, he, hx, -, h, -⟩ := M.exists_expansion
  obtain rfl : M.x = x := hi (by rw [(he _ _).1 M.hasExpansion_x, hx, map_coord])
  refine Submodule.map_injective_of_injective hi ?_
  rw [h, ← M.span_range_map_frame, Submodule.map_span, ← Set.range_comp]
  exact congr(Submodule.span _ (Set.range $(funext fun i => (he _ _).1 (M.hasExpansion_u i))))

theorem isTranscendenceBasis : IsTranscendenceBasis Qbar (M.embed ∘ M.coordinate) :=
  (M.isGeneric_iff_isTranscendenceBasis ((map_ne_zero_iff _ M.injective).2 M.boundary_ne_zero) M.presentation).1
    ((𝒳.curve.isGeneric_level_iff N Qbar).2 𝒳.isGeneric)

theorem isAlgebraic : Algebra.IsAlgebraic M.embed.range 𝒳.K :=
  (M.isCoordinates_coordinate.isTranscendenceBasis_iff.1 M.isTranscendenceBasis).2

def dlog (δ : Derivation Qbar 𝒳.K 𝒳.K) (i : Fin (3 * g - 3)) : 𝒳.K :=
  δ (M.embed (M.coordinate i)) / M.embed (M.logFactor i)

theorem kodairaSpencer_u (δ : Derivation Qbar 𝒳.K 𝒳.K) (i) : Moduli.kodairaSpencer δ M.x (M.u i) = M.dlog δ i := by
  obtain ⟨e, x, hi, he, hx, -, -, h⟩ := M.exists_expansion
  obtain rfl : M.x = x := hi (by rw [(he _ _).1 M.hasExpansion_x, hx, map_coord])
  exact h _ (M.span_u.le (Submodule.subset_span ⟨i, rfl⟩)) i ((he _ _).1 (M.hasExpansion_u i)) δ

theorem exists_dlog_eq (i) : ∃ δ, ∀ j, M.dlog δ j = if i = j then 1 else 0 := by
  obtain ⟨δ, hδ⟩ := exists_derivation_of_mapsTo (K := Qbar) (M.embed : M.A →+* 𝒳.K) (M.flow i)
    (fun a ha => by simp [(map_eq_zero_iff _ M.injective).1 ha]) fun c => ⟨_, M.embed.commutes c, by simp⟩
  refine ⟨δ, fun j => ?_⟩
  simp only [RingHom.coe_coe] at hδ
  rw [dlog, hδ, M.flow_coordinate]
  split_ifs with h <;> simp [h, M.map_logFactor_ne_zero ((map_ne_zero_iff _ M.injective).2 M.boundary_ne_zero)]

theorem linearIndependent_u : LinearIndependent 𝒳.K M.u := Fintype.linearIndependent_iff.2 fun c h i => by
  obtain ⟨δ, hδ⟩ := M.exists_dlog_eq i
  simpa [kodairaSpencer_u, hδ] using congrArg (Moduli.kodairaSpencer δ M.x) h

variable {M} in
theorem kodairaSpencer_eq_sum {y v : 𝒳.curve.base} {c : Fin (3 * g - 3) → 𝒳.K}
    (h : v * derivative 𝒳.K M.x y ^ 2 = ∑ j, c j • M.u j) (δ) : Moduli.kodairaSpencer δ y v = ∑ j, c j * M.dlog δ j := by
  simp [kodairaSpencer_change δ M.transcendental_x y, h, kodairaSpencer_u]

theorem exists_matrix : ∃ J : Matrix _ _ 𝒳.K, ∀ i, M'.u i * derivative 𝒳.K M.x M'.x ^ 2 = ∑ j, J i j • M.u j := by
  choose J h using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (M.span_u.ge
    ((mul_derivative_pow_mem_sections M.transcendental_x M'.transcendental_x).2 (M'.span_u.le (Submodule.subset_span ⟨i, rfl⟩))))
  exact ⟨J, fun i => (h i).symm⟩

variable {M M'} in
theorem dlog_eq_sum {J : Matrix _ _ 𝒳.K} (h : ∀ i, M'.u i * derivative 𝒳.K M.x M'.x ^ 2 = ∑ j, J i j • M.u j)
    (δ i) : M'.dlog δ i = ∑ j, J i j * M.dlog δ j := (M'.kodairaSpencer_u δ i).symm.trans (kodairaSpencer_eq_sum (h i) δ)

variable (C : Transfer.Coordinates 𝒳.K (3 * g - 3))

theorem logForm_eq_det : M.logForm C = (Matrix.of fun i j => M.dlog (C.D i) j).det := by
  rw [logForm, ← M.prod_logFactor, map_prod, div_eq_inv_mul, ← Finset.prod_inv_distrib, Transfer.Coordinates.jacobian,
    ← Matrix.det_mul_row]
  simp [dlog, div_eq_inv_mul]

theorem logForm_ne_zero : M.logForm C ≠ 0 := by
  choose δ hδ using M.exists_dlog_eq
  rw [logForm_eq_det]
  refine Matrix.det_ne_zero_of_left_inverse (B := .of fun i l => δ i (C.x l)) (Matrix.ext fun i j => ?_)
  have e (a) : δ i a = ∑ l, δ i (C.x l) * C.D l a := by
    simpa [sub_eq_zero] using derivation_eq_zero C.isAlgebraic ((δ i - ∑ l, δ i (C.x l) • C.D l).restrictScalars ℤ)
      (by simp) (by simp [C.D_x]) a
  rw [Matrix.one_apply, ← hδ, dlog, e]
  simp [Matrix.mul_apply, dlog, Finset.sum_div, mul_div_assoc]

variable {M} in
theorem det_kodairaSpencer {y : 𝒳.curve.base} {v : Fin (3 * g - 3) → 𝒳.curve.base} {J : Matrix _ _ 𝒳.K}
    (h : ∀ i, v i * derivative 𝒳.K M.x y ^ 2 = ∑ j, J i j • M.u j) :
    (Matrix.of fun i j => Moduli.kodairaSpencer (C.D i) y (v j)).det = J.det * M.logForm C := by
  rw [logForm_eq_det, mul_comm J.det, ← J.det_transpose, ← Matrix.det_mul]
  exact congrArg _ (Matrix.ext fun i j => (kodairaSpencer_eq_sum (h j) _).trans (by simp [Matrix.mul_apply, mul_comm]))

variable {M M'} in
theorem logForm_eq_det_mul {J : Matrix _ _ 𝒳.K}
    (h : ∀ i, M'.u i * derivative 𝒳.K M.x M'.x ^ 2 = ∑ j, J i j • M.u j) : M'.logForm C = J.det * M.logForm C := by
  simp only [← det_kodairaSpencer C h, kodairaSpencer_u, M'.logForm_eq_det]

end GenericCurve.LocalModel

end MainClauses.AnabelianReciprocity.Forms.Moduli
