import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
set_option autoImplicit false
open Matrix Module

namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants

theorem det_factor {A : Type} [CommRing A] {r : ℕ} (P : Matrix (Fin (r + 1)) (Fin r) A)
    (U : Matrix (Fin r) (Fin (r + 1)) A) : (P * U).det = 0 := by
  let P' : Matrix (Fin (r + 1)) (Fin (r + 1)) A := Matrix.of fun i j => if h : (j : ℕ) < r then P i ⟨j, h⟩ else 0
  let U' : Matrix (Fin (r + 1)) (Fin (r + 1)) A := Matrix.of fun i j => if h : (i : ℕ) < r then U ⟨i, h⟩ j else 0
  have e : P * U = P' * U' := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [P', U']
  have hU : U'.det = 0 := det_eq_zero_of_row_eq_zero (Fin.last r) (fun j => by simp [U'])
  rw [e, det_mul, hU, mul_zero]

theorem pick {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : ι → V) (r : ℕ)
    (h : r ≤ finrank K (Submodule.span K (Set.range f))) : ∃ c : Fin r → ι, LinearIndependent K (f ∘ c) := by
  obtain ⟨κ, a, -, hs, hli⟩ := exists_linearIndependent' K f
  have : Finite κ := hli.finite
  let _ := Fintype.ofFinite κ
  have hc : Fintype.card κ = finrank K (Submodule.span K (Set.range f)) := by
    rw [← hs, finrank_span_eq_card hli]
  have hr : r ≤ Fintype.card κ := hc ▸ h
  let e : Fin r ↪ κ := (Fin.castLEEmb hr).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

theorem span_r {A E K : Type} [CommRing A] [Field E] [Field K] [Algebra E A] [FiniteDimensional E A]
    (π : A →+* K) (hπ : ∀ a, π a ≠ 0 → IsUnit a) {m r : ℕ} (N : Submodule A (Fin m → A))
    (h1 : r ≤ finrank K (Submodule.span K (Set.range fun v : N => fun i => π ((v : Fin m → A) i))))
    (h2 : finrank E A * (m - r) ≤ finrank E ((Fin m → A) ⧸ N)) :
    ∃ P : Matrix (Fin m) (Fin r) A, ∀ v ∈ N, ∃ u, v = P *ᵥ u := by
  obtain ⟨c, hc⟩ := pick (fun v : N => fun i => π ((v : Fin m → A) i)) r h1
  let v : Fin r → (Fin m → A) := fun j => (c j : Fin m → A)
  let MK : Matrix (Fin m) (Fin r) K := Matrix.of fun a j => π (v j a)
  have hcol : LinearIndependent K MK.col := hc
  have hrm : r ≤ m := by
    have := hc.fintype_card_le_finrank
    simpa using this
  have hrow : r ≤ finrank K (Submodule.span K (Set.range MK.row)) := by
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol,
      Fintype.card_fin]
  obtain ⟨R, hR⟩ := pick MK.row r hrow
  let Q : Matrix (Fin r) (Fin r) A := Matrix.of fun i j => v j (R i)
  have hQK : IsUnit (Q.map π) := by
    rw [← linearIndependent_rows_iff_isUnit]
    exact hR
  have hQ : IsUnit Q.det := by
    apply hπ
    rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hQK).ne_zero
  let P : Matrix (Fin m) (Fin r) A := Matrix.of fun a j => v j a
  have hPQ : ∀ u, (fun i => (P *ᵥ u) (R i)) = Q *ᵥ u := fun u => by
    ext i; simp [Matrix.mulVec, dotProduct, P, Q]
  have hsum : ∀ u, P *ᵥ u = ∑ j, u j • v j := fun u => by
    ext a; simp [Matrix.mulVec, dotProduct, P, Finset.sum_apply, mul_comm]
  let f : (Fin r → A) →ₗ[E] (Fin m → A) := (P.mulVecLin).restrictScalars E
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h0 : Q *ᵥ u = 0 := by
      rw [← hPQ]; change (fun i => (P *ᵥ u) (R i)) = 0
      have : P *ᵥ u = 0 := hu
      rw [this]; rfl
    calc u = (Q⁻¹ * Q) *ᵥ u := by rw [Matrix.nonsing_inv_mul Q hQ, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hle : LinearMap.range f ≤ N.restrictScalars E := by
    rintro _ ⟨u, rfl⟩
    change P *ᵥ u ∈ N
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => N.smul_mem _ (c j).2
  have hf : finrank E (LinearMap.range f) = r * finrank E A := by
    rw [LinearMap.finrank_range_of_inj finj, Module.finrank_pi_fintype]
    simp
  have hq := Submodule.finrank_quotient_add_finrank (N.restrictScalars E)
  rw [(Submodule.Quotient.restrictScalarsEquiv E N).finrank_eq, Module.finrank_pi_fintype] at hq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hq
  have hs : finrank E (N.restrictScalars E) ≤ finrank E (LinearMap.range f) := by
    rw [hf]
    have e1 : finrank E A * (m - r) + finrank E A * r = m * finrank E A := by
      rw [← mul_add, Nat.sub_add_cancel hrm, mul_comm]
    nlinarith
  have heq := Submodule.eq_of_le_of_finrank_le hle hs
  refine ⟨P, fun w hw => ?_⟩
  have : w ∈ LinearMap.range f := heq ▸ hw
  obtain ⟨u, hu⟩ := this
  exact ⟨u, hu.symm⟩

theorem minors_zero {A : Type} [CommRing A] {m r : ℕ} (N : Submodule A (Fin m → A)) (P : Matrix (Fin m) (Fin r) A)
    (hP : ∀ v ∈ N, ∃ u, v = P *ᵥ u) (w : Fin (r + 1) → (Fin m → A)) (hw : ∀ t, w t ∈ N)
    (row : Fin (r + 1) → Fin m) : (Matrix.of fun a t => w t (row a)).det = 0 := by
  choose u hu using fun t => hP (w t) (hw t)
  have e : (Matrix.of fun a t => w t (row a)) = P.submatrix row id * Matrix.of (fun j t => u t j) := by
    ext a t
    simp only [Matrix.of_apply]
    rw [hu t]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e]
  exact det_factor _ _

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
