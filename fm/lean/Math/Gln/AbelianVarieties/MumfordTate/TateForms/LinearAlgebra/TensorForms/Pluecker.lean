import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section lmC67

variable {S : Type} [Field S] {r : ℕ}

def plueckerCoordinates (p : Fin r → Fin n → S) : Ten S (Fin r) n :=
  fun i => (of fun a b => p a (i b)).det

theorem eval_plueckerCoordinates (p : Fin r → Fin n → S) (R : Mat S n) :
    ev (plueckerCoordinates p) R = plueckerCoordinates (fun a => p a ᵥ* R) := by
  funext I
  simp only [ev, plueckerCoordinates, det_apply, vecMul, dotProduct, of_apply]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.smul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_mul_assoc _ _ _

theorem plueckerCoordinates_linear_combination (p : Fin r → Fin n → S) (C : Fin r → Fin r → S) :
    plueckerCoordinates (fun a => ∑ b, C a b • p b) = (of C).det • plueckerCoordinates p := by
  funext i
  simp only [plueckerCoordinates, Pi.smul_apply, smul_eq_mul]
  rw [← det_mul]
  congr 1
  ext a b
  simp [mul_apply, Finset.sum_apply]

theorem ev_smul_fin_tensor (w : Ten S (Fin r) n) (c : S) (R : Mat S n) :
    ev (c • w) R = c • ev w R := by
  funext I
  simp [ev, Finset.mul_sum, mul_assoc]

theorem exists_plueckerCoordinates_ne_zero (p : Fin r → Fin n → S) (hp : LinearIndependent S p) :
    ∃ j : Fin r → Fin n, Function.Injective j ∧ plueckerCoordinates p j ≠ 0 := by
  classical
  let A : Matrix (Fin r) (Fin n) S := of p
  have hrow : A.rank = r := by
    rw [rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hp).trans (Fintype.card_fin r)
  have hcol : Submodule.span S (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrow, Module.finrank_fin_fun]
  obtain ⟨κ, k, hk, hspan, hli⟩ := exists_linearIndependent' (K := S) A.col
  have : Finite κ := Finite.of_injective k hk
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli, hspan, hcol, finrank_top, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨k ∘ e, hk.comp e.injective, ?_⟩
  have hli' : LinearIndependent S (of fun a b => p a ((k ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hli')).ne_zero

theorem exists_isUnit_det_extending_rows (p : Fin r → Fin n → S) (j : Fin r → Fin n) (hj : Function.Injective j)
    (hd : plueckerCoordinates p j ≠ 0) : ∃ R0 : Mat S n, IsUnit R0.det ∧ ∀ a, R0 (j a) = p a := by
  classical
  let R0 : Mat S n := of fun m k =>
    if h : ∃ a, j a = m then p h.choose k else (1 : Mat S n) m k
  have hrow : ∀ a, R0 (j a) = p a := by
    intro a
    funext k
    have h : ∃ b, j b = j a := ⟨a, rfl⟩
    simp only [R0, of_apply]
    rw [dif_pos h, hj h.choose_spec]
  have hoff : ∀ m k, ¬ (∃ a, j a = m) → R0 m k = (1 : Mat S n) m k := by
    intro m k h
    simp only [R0, of_apply]
    rw [dif_neg h]
  refine ⟨R0, ?_, hrow⟩
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
  intro c hc
  have hcol : ∀ k, ∑ m, c m * R0 m k = 0 := by
    intro k
    have := congrFun hc k
    simpa [Finset.sum_apply] using this
  have hj0 : ∀ a, c (j a) = 0 := by
    have hv : (fun a => c (j a)) ᵥ* (of fun a b => p a (j b)) = 0 := by
      funext b
      rw [Pi.zero_apply, ← hcol (j b)]
      simp only [vecMul, dotProduct, of_apply]
      refine Fintype.sum_of_injective j hj _ _ ?_ ?_
      · intro m hm
        rw [hoff m (j b) (by simpa using hm), one_apply_ne (fun h => hm ⟨b, h.symm⟩), mul_zero]
      · intro a
        rw [hrow a]
    exact fun a => congrFun (eq_zero_of_vecMul_eq_zero hd hv) a
  intro m
  by_cases hm : ∃ a, j a = m
  · obtain ⟨a, rfl⟩ := hm
    exact hj0 a
  · have := hcol m
    rw [Finset.sum_eq_single m] at this
    · rwa [hoff m m hm, one_apply_eq, mul_one] at this
    · intro m' _ hm'
      by_cases h' : ∃ a, j a = m'
      · obtain ⟨a, rfl⟩ := h'
        rw [hj0 a, zero_mul]
      · rw [hoff m' m h', one_apply_ne hm', mul_zero]
    · simp

theorem vecMul_mem_span_rows_of_vanishing_off_range (p : Fin r → Fin n → S) (j : Fin r → Fin n) (hj : Function.Injective j)
    (R0 : Mat S n) (hR : ∀ a, R0 (j a) = p a) (X Y : Mat S n) (h : R0 * X = Y * R0)
    (hY : ∀ s k, k ∉ Set.range j → Y (j s) k = 0) :
    ∀ v ∈ Submodule.span S (Set.range p), v ᵥ* X ∈ Submodule.span S (Set.range p) := by
  have key : ∀ s, p s ᵥ* X = ∑ b, Y (j s) (j b) • p b := by
    intro s
    have h1 : p s ᵥ* X = (R0 * X) (j s) := by
      rw [← hR s]
      funext k
      simp [vecMul, dotProduct, mul_apply]
    rw [h1, h]
    funext k
    simp only [mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    symm
    refine Fintype.sum_of_injective j hj _ _ ?_ ?_
    · intro m hm
      rw [hY s m hm, zero_mul]
    · intro b
      rw [hR b]
  have hle : Submodule.span S (Set.range p) ≤
      (Submodule.span S (Set.range p)).comap (Matrix.vecMulLinear X) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    show p s ᵥ* X ∈ Submodule.span S (Set.range p)
    rw [key]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  exact fun v hv => hle hv

theorem plueckerCoordinates_basis_eq_zero_of_notMem_range (j : Fin r → Fin n) (i : Fin r → Fin n) (s : Fin r) (hs : i s ∉ Set.range j) :
    plueckerCoordinates (fun a => (1 : Mat S n) (j a)) i = 0 := by
  refine det_eq_zero_of_column_eq_zero s fun a => ?_
  simp only [of_apply]
  exact one_apply_ne fun h => hs ⟨a, h⟩

theorem plueckerCoordinates_basis_of_repeated_index (j : Fin r → Fin n) (i : Fin r → Fin n) (s t : Fin r) (hst : s ≠ t)
    (h : i s = i t) : plueckerCoordinates (fun a => (1 : Mat S n) (j a)) i = 0 := by
  refine det_zero_of_column_eq hst fun a => ?_
  simp only [of_apply]
  rw [h]

theorem plueckerCoordinates_basis_self_eq_one (j : Fin r → Fin n) (hj : Function.Injective j) :
    plueckerCoordinates (fun a => (1 : Mat S n) (j a)) j = 1 := by
  have : (of fun a b => (1 : Mat S n) (j a) (j b)) = (1 : Matrix (Fin r) (Fin r) S) := by
    ext a b
    simp [one_apply, hj.eq_iff]
  simp only [plueckerCoordinates, this, det_one]

theorem ev_plueckerCoordinates_basis (j : Fin r → Fin n) (Z : Mat S n) :
    ev (plueckerCoordinates (fun a => (1 : Mat S n) (j a))) Z = plueckerCoordinates (fun a => Z (j a)) := by
  rw [eval_plueckerCoordinates]
  congr 1
  funext a k
  simp [vecMul, dotProduct, one_apply]

theorem of_ev_plueckerCoordinates_basis (j : Fin r → Fin n) (hj : Function.Injective j) (Z : Mat S n) (c : S)
    (hc : c ≠ 0) (h : ev (plueckerCoordinates (fun a => (1 : Mat S n) (j a))) Z =
      c • plueckerCoordinates (fun a => (1 : Mat S n) (j a))) :
    ∀ s k, k ∉ Set.range j → Z (j s) k = 0 := by
  classical
  rw [ev_plueckerCoordinates_basis] at h
  intro s k hk
  let M : Matrix (Fin r) (Fin r) S := of fun a b => Z (j a) (j b)
  have hM : M.det = c := by
    have := congrFun h j
    rw [Pi.smul_apply, plueckerCoordinates_basis_self_eq_one j hj, smul_eq_mul, mul_one] at this
    exact this
  let z : Fin r → S := fun a => Z (j a) k
  have hcr : cramer M z = 0 := by
    funext t
    rw [cramer_apply]
    have hmat : M.updateCol t z = of fun a b => Z (j a) (Function.update j t k b) := by
      ext a b
      by_cases hb : b = t
      · subst hb
        simp [M, z, updateCol_apply]
      · simp [M, z, updateCol_apply, hb, Function.update_of_ne hb]
    have := congrFun h (Function.update j t k)
    rw [Pi.smul_apply, plueckerCoordinates_basis_eq_zero_of_notMem_range j _ t (by simpa using hk), smul_zero] at this
    rw [hmat]
    exact this
  have := mulVec_cramer M z
  rw [hcr, mulVec_zero, hM] at this
  have hz := (smul_eq_zero.1 this.symm).resolve_left hc
  exact congrFun hz s

theorem der_plueckerCoordinates_basis (j : Fin r → Fin n) (hj : Function.Injective j) (Y : Mat S n) (c : S)
    (h : der Y (plueckerCoordinates (fun a => (1 : Mat S n) (j a))) =
      c • plueckerCoordinates (fun a => (1 : Mat S n) (j a))) :
    ∀ s k, k ∉ Set.range j → Y (j s) k = 0 := by
  classical
  intro s k hk
  have h1 := congrFun h (Function.update j s k)
  rw [Pi.smul_apply, plueckerCoordinates_basis_eq_zero_of_notMem_range j _ s (by simpa using hk), smul_zero] at h1
  rw [← h1]
  unfold der
  rw [Finset.sum_eq_single s]
  · simp_rw [Function.update_idem, Function.update_self]
    rw [Finset.sum_eq_single (j s)]
    · rw [Function.update_eq_self, plueckerCoordinates_basis_self_eq_one j hj, one_mul]
    · intro m _ hm
      by_cases hr : m ∈ Set.range j
      · obtain ⟨t, rfl⟩ := hr
        have hts : t ≠ s := fun h => hm (h ▸ rfl)
        rw [plueckerCoordinates_basis_of_repeated_index j _ s t hts.symm (by simp [Function.update_of_ne hts]), zero_mul]
      · rw [plueckerCoordinates_basis_eq_zero_of_notMem_range j _ s (by simpa using hr), zero_mul]
    · simp
  · intro t _ hts
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [plueckerCoordinates_basis_eq_zero_of_notMem_range j _ s (by simpa [Function.update_of_ne (Ne.symm hts)] using hk), zero_mul]
  · simp

end lmC67

theorem pluecker {S : Type} [Field S] {r : ℕ} (p : Fin r → Fin n → S) (hp : LinearIndependent S p) :
    let d : Ten S (Fin r) n := fun i => (of fun a b => p a (i b)).det
    let L := Submodule.span S (Set.range p)
    d ≠ 0 ∧ (∀ R : Mat S n, (∀ v ∈ L, v ᵥ* R ∈ L) → ∃ c : S, ev d R = c • d) ∧
      (∀ (R : Mat S n) (c : S), c ≠ 0 → ev d R = c • d → ∀ v ∈ L, v ᵥ* R ∈ L) ∧
      ∀ (X : Mat S n) (c : S), der X d = c • d → ∀ v ∈ L, v ᵥ* X ∈ L := by
  intro d L
  have hd : d = plueckerCoordinates p := rfl
  have hL : L = Submodule.span S (Set.range p) := rfl
  clear_value d L
  subst hd hL
  obtain ⟨j, hj, hdj⟩ := exists_plueckerCoordinates_ne_zero p hp
  obtain ⟨R0, hR0u, hR0⟩ := exists_isUnit_det_extending_rows p j hj hdj
  have hdE : ev (plueckerCoordinates (fun a => (1 : Mat S n) (j a))) R0 = plueckerCoordinates p := by
    rw [ev_plueckerCoordinates_basis]
    simp only [hR0]
  have hinv : R0⁻¹ * R0 = 1 := nonsing_inv_mul R0 hR0u
  have hinj : ∀ w w' : Ten S (Fin r) n, ev w R0 = ev w' R0 → w = w' := by
    intro w w' h
    have := congrArg (fun u => ev u R0⁻¹) h
    simpa only [ev_mul, mul_nonsing_inv R0 hR0u, ev_one] using this
  have hconj : ∀ X : Mat S n, R0 * X = R0 * X * R0⁻¹ * R0 := fun X => by
    rw [mul_assoc, hinv, mul_one]
  refine ⟨fun h => hdj (by simpa using congrFun h j), ?_, ?_, ?_⟩
  · intro R hR
    have : ∀ a, ∃ C : Fin r → S, ∑ b, C b • p b = p a ᵥ* R := fun a =>
      (Submodule.mem_span_range_iff_exists_fun S).1 (hR _ (Submodule.subset_span ⟨a, rfl⟩))
    choose C hC using this
    refine ⟨(of C).det, ?_⟩
    rw [eval_plueckerCoordinates, ← plueckerCoordinates_linear_combination]
    exact congrArg plueckerCoordinates (funext fun a => (hC a).symm)
  · intro R c hc h
    refine vecMul_mem_span_rows_of_vanishing_off_range p j hj R0 hR0 R (R0 * R * R0⁻¹) (hconj R) ?_
    refine of_ev_plueckerCoordinates_basis j hj _ c hc (hinj _ _ ?_)
    rw [ev_mul, ← hconj R, ← ev_mul, hdE, h, ← hdE, ev_smul_fin_tensor]
  · intro X c h
    refine vecMul_mem_span_rows_of_vanishing_off_range p j hj R0 hR0 X (R0 * X * R0⁻¹) (hconj X) ?_
    refine der_plueckerCoordinates_basis j hj _ c (hinj _ _ ?_)
    rw [← der_ev (hconj X), hdE, h, ← hdE, ev_smul_fin_tensor]

end MumfordTateTateForms
