import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.TriangularSystem
import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.Iwasawa
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeRelations.Dimension
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {I : Type} [Fintype I]

theorem exists_local_addChar_frame [Finite ka] [CharZero Om] (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {ψ : AddChar ka Om} (hψ : ψ ≠ 1) (V : P ka K) (t : Kˣ)
    (ht : B.IsUnif V (t : K)) : ∃ ψ' : AddChar K Om, Lo.Fr V.1 t ψ' := by
  have hn : ((t : K))⁻¹ ∉ V.ring := fun e => by
    have e : ((t : K))⁻¹ ∈ V.1 := e
    rw [← V.1.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht))] at e
    exact absurd ht.1 (not_lt.2 e)
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
  refine ⟨ψ.compAddMonoidHom ((c / f (t : K)⁻¹) • f).toAddMonoidHom, ?_, ht.1, fun x hx => ?_, inferInstance, fun x hx => ?_, 1, one_mem _, ?_⟩
  · have := (hB.2.2.2.2.2.2.1 V).2
    exact Nat.finite_of_card_ne_zero (this.trans_ne (pow_ne_zero _ Nat.card_pos.ne'))
  · obtain ⟨D, hD⟩ := hB.2.2.2.2.1 x hx
    exact ⟨_, hD V t ht⟩
  · have : f x = 0 := f2 (show x ∈ V.ring from hx)
    simp [this]
  · simpa [f1] using hc

theorem exists_eq_map_mul_diagonal_pow_mul_map {O : ValuationSubring K} {t : Kˣ} {ψ : AddChar K Om} (F : Lo.Fr O t ψ) (g g' : Matrix I I K) (hg : g * g' = 1) :
    ∃ (a : I → ℤ) (h h₁ p p₁ : Matrix I I O), h₁ * h = 1 ∧ p₁ * p = 1 ∧
      g = h.map O.subtype * diagonal (fun i => (t : K) ^ a i) * p.map O.subtype ∧
      ((∀ i j, g i j ∈ O ∧ g' i j ∈ O) → a = 0) := by
  by_cases q : ∀ i j, g i j ∈ O ∧ g' i j ∈ O
  · refine ⟨0, Matrix.of fun i j => ⟨g i j, (q i j).1⟩, Matrix.of fun i j => ⟨g' i j, (q i j).2⟩, 1, 1, ?_, one_mul _, ?_, fun _ => rfl⟩
    · apply Matrix.map_injective (f := O.subtype) Subtype.val_injective
      simp only [Matrix.map_mul, Matrix.map_one O.subtype (map_zero _) (map_one _)]
      exact mul_eq_one_comm.1 hg
    · simp only [Matrix.map_one O.subtype (map_zero _) (map_one _), Pi.zero_apply, zpow_zero, diagonal_one, mul_one]
      rfl
  · let e := Fintype.equivFin I
    let G : GL (Fin (Fintype.card I)) K := ⟨g.submatrix e.symm e.symm, g'.submatrix e.symm e.symm,
      by rw [submatrix_mul_equiv, hg, submatrix_one_equiv], by rw [submatrix_mul_equiv, mul_eq_one_comm.1 hg, submatrix_one_equiv]⟩
    obtain ⟨a, _, ⟨h, rfl⟩, _, ⟨p, rfl⟩, -, E⟩ := (Lo.iwasawa_holds K O t Om ψ _ F G).2
    have inv : ∀ h : GL (Fin (Fintype.card I)) O, h⁻¹.val.submatrix e e * h.val.submatrix e e = 1 := fun h => by
      rw [submatrix_mul_equiv, ← Units.val_mul, inv_mul_cancel, Units.val_one, submatrix_one_equiv]
    refine ⟨a ∘ e, _, _, _, _, inv h, inv p, ?_, fun x => absurd x q⟩
    have E : g.submatrix e.symm e.symm = h.val.map O.subtype * diagonal (fun i => (t : K) ^ a i) * p.val.map O.subtype :=
      congrArg Units.val E
    have E := congrArg (fun M => M.submatrix e e) E
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at E
    rw [E, ← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e, submatrix_diagonal_equiv]
    rfl

theorem valuation_det_eq_one_of_mul_eq_one {O : ValuationSubring K} {h h₁ : Matrix I I O} (e : h₁ * h = 1) : O.valuation (h.map O.subtype).det = 1 := by
  have := (O.valuation_eq_one_iff _).1 (isUnit_det_of_left_inverse e)
  rw [← this]
  exact congrArg _ (O.subtype.map_det h).symm

theorem adelic_mulVec_apply (g : P ka K → Matrix I I K) (u : PlaceIndexedVector ka K I) (i V) : mv g u i V = (g V *ᵥ fun j => u j V) i := rfl
theorem mv_mv_eq_mv_mul₂ (g h : P ka K → Matrix I I K) (u : PlaceIndexedVector ka K I) : mv g (mv h u) = mv (fun V => g V * h V) u := by
  funext i V
  rw [adelic_mulVec_apply, adelic_mulVec_apply, ← mulVec_mulVec]
  rfl
theorem adelic_mulVec_mulVec_of_mul_eq_one {g h : P ka K → Matrix I I K} (e : ∀ V, g V * h V = 1) (u : PlaceIndexedVector ka K I) : mv g (mv h u) = u := by
  funext i V
  rw [mv_mv_eq_mv_mul₂, adelic_mulVec_apply, e, one_mulVec]
def AdelicMulVecMap (g : P ka K → Matrix I I K) : PlaceIndexedVector ka K I →ₗ[ka] PlaceIndexedVector ka K I where
  toFun := mv g
  map_add' u v := by funext i V; simp [mv, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by funext i V; simp [mv, Finset.smul_sum]
theorem integral_mulVec_mem_adelicLattice (h : (V : P ka K) → Matrix I I V.1) {E : B.HDiv ka K} {u : PlaceIndexedVector ka K I} (hu : InV E u) :
    InV E (mv (fun V => (h V).map V.1.subtype) u) := fun i V t ht =>
  Valuation.map_sum_le _ fun j _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (V.1.valuation_le_one (h V i j))).trans (hu j V t ht)
theorem map_subtype_mul_map_subtype_eq_one {h h₁ : (V : P ka K) → Matrix I I V.1} (e : ∀ V, h₁ V * h V = 1) (V) :
    (h₁ V).map V.1.subtype * (h V).map V.1.subtype = 1 := by
  rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
theorem integral_mulVec_mem_adelicLattice_iff {h h₁ : (V : P ka K) → Matrix I I V.1} (e : ∀ V, h₁ V * h V = 1) {E : B.HDiv ka K} {u : PlaceIndexedVector ka K I} :
    InV E (mv (fun V => (h V).map V.1.subtype) u) ↔ InV E u :=
  ⟨fun q => by simpa only [adelic_mulVec_mulVec_of_mul_eq_one (map_subtype_mul_map_subtype_eq_one e)] using integral_mulVec_mem_adelicLattice h₁ q, integral_mulVec_mem_adelicLattice h⟩

theorem finite_nonintegral_places_of_adele (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {x : P ka K → K} (hx : x ∈ PadicSections.K.RepartitionSpace ka K) : {V | x V ∉ V.1}.Finite := by
  obtain ⟨D, hD⟩ := exists_mem_repartitionSpace hB.2.2.2.2.1 x hx
  refine D.support.finite_toSet.subset fun V hV => ?_
  by_contra q
  obtain ⟨t, ht⟩ := hB.1 V
  have := hD V t ht
  rw [Finsupp.notMem_support_iff.1 q, neg_zero, zpow_zero] at this
  exact hV ((V.1.valuation_le_one_iff _).1 this)

theorem exists_adelic_elementary_divisors [Finite ka] [CharZero Om] (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {ψ : AddChar ka Om} (hψ : ψ ≠ 1) {g g' : P ka K → Matrix I I K} {D : B.HDiv ka K}
    (hg : ∀ V, g V * g' V = 1) (ha : ∀ i, AdV (fun j V => g V i j) ∧ AdV fun j V => g' V i j)
    (hd : ∀ V t, B.IsUnif V t → V.1.valuation (g V).det = V.1.valuation t ^ D V) :
    ∃ (a : I → B.HDiv ka K) (T : PlaceIndexedVector ka K I →ₗ[ka] PlaceIndexedVector ka K I), ∑ i, a i = D ∧ Function.Surjective T ∧ (∀ E u, InV E (T u) ↔ InV E u) ∧
      ∀ E u, InV E (mv g u) ↔ ∀ i, T u i ∈ PadicSections.K.RrA (E + a i) := by
  choose t ht using hB.1
  let π : P ka K → Kˣ := fun V => Units.mk0 (t V) fun e => B.Voc_unif_ne_zero V (ht V) (by rw [e, map_zero])
  choose ψ' F using fun V => exists_local_addChar_frame hB hψ V (π V) (ht V)
  choose a h h₁ p p₁ e1 e2 e3 e4 using fun V => exists_eq_map_mul_diagonal_pow_mul_map (F V) (g V) (g' V) (hg V)
  have fin : ∀ i, (Function.support fun V => a V i).Finite := fun i => by
    refine (Set.finite_iUnion fun x : I × I => (finite_nonintegral_places_of_adele hB ((ha x.1).1 x.2)).union (finite_nonintegral_places_of_adele hB ((ha x.1).2 x.2))).subset fun V hV => ?_
    by_contra q
    refine hV (congrFun (e4 V fun i j => ?_) i)
    by_contra q'
    exact q (Set.mem_iUnion.2 ⟨(i, j), not_and_or.1 q'⟩)
  refine ⟨fun i => Finsupp.ofSupportFinite _ (fin i), AdelicMulVecMap fun V => (p V).map V.1.subtype, ?_, fun u => ?_, fun E u => integral_mulVec_mem_adelicLattice_iff e2, fun E u => ?_⟩
  · ext V
    have := hd V _ (ht V)
    rw [e3 V, det_mul, det_mul, map_mul, map_mul, valuation_det_eq_one_of_mul_eq_one (e1 V), valuation_det_eq_one_of_mul_eq_one (e2 V), det_diagonal, one_mul, mul_one,
      show ∏ i, (π V : K) ^ a V i = (π V : K) ^ ∑ i, a V i by
        exact Finset.induction_on Finset.univ (by simp) fun i s hi ih => by
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (π V).ne_zero], map_zpow₀] at this
    rw [Finsupp.finsetSum_apply]
    exact (FunctionFieldLFunctionRoots.valuation_unif_zpow_inj₃ (ht V) _ _).1 this
  · exact ⟨_, adelic_mulVec_mulVec_of_mul_eq_one (map_subtype_mul_map_subtype_eq_one fun V => mul_eq_one_comm.1 (e2 V)) u⟩
  · have : g = fun V => (h V).map V.1.subtype * (diagonal (fun i => (π V : K) ^ a V i) * (p V).map V.1.subtype) :=
      funext fun V => (e3 V).trans (mul_assoc _ _ _)
    rw [this, ← mv_mv_eq_mv_mul₂, integral_mulVec_mem_adelicLattice_iff e1, ← mv_mv_eq_mv_mul₂]
    refine forall_congr' fun i => Iff.trans ?_ (mul_mem_adeleLattice_iff (c := fun V => t V ^ a V i) fun V s hs => ?_)
    · refine Iff.of_eq (congrArg (· ∈ _) (funext fun V => ?_))
      rw [adelic_mulVec_apply, mulVec_diagonal]
      rfl
    · rw [map_zpow₀, FunctionFieldLFunctionRoots₂.valuation_eq_valuation_of_uniformizers (ht V) hs]
      rfl
end PadicSections.G.FunctionFieldLanglands.B2
