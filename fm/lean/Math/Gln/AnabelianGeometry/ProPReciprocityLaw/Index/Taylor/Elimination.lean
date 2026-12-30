import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Size

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Taylor
open Polynomial ProP.Bound Bound.Approximate

variable {σ τ L L' : Type} [CommRing L] [CommRing L'] {v : σ → L} {D D' : ℕ} {f f' w : L} {E F : L[X]}

def HasSize (v : σ → L) (D : ℕ) (f : L) : Prop :=
  ∃ P : MvPolynomial σ ℤ, SizeLE D P ∧ MvPolynomial.eval₂Hom (Int.castRingHom L) v P = f

def withVariable (v : σ → L) (o : Option σ) : L[X] := o.elim X fun i => C (v i)

theorem eval₂Hom_withVariable (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom _) (withVariable v) P =
      (MvPolynomial.optionEquivLeft ℤ σ P).map (MvPolynomial.eval₂Hom (Int.castRingHom L) v) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [eq_intCast, map_intCast, map_intCast, Polynomial.map_intCast]
  | add P Q hP hQ => simp only [map_add, Polynomial.map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.map_mul, hP]
    cases i <;> simp [withVariable]

theorem map_eval₂Hom_int (φ : L →+* L') {v' : σ → L'} (h : ∀ i, φ (v i) = v' i)
    (P : MvPolynomial σ ℤ) : φ (MvPolynomial.eval₂Hom (Int.castRingHom L) v P) =
      MvPolynomial.eval₂Hom (Int.castRingHom L') v' P := by
  rw [MvPolynomial.map_eval₂Hom, RingHom.eq_intCast' (φ.comp _), funext h]

theorem eval_withVariable (P : MvPolynomial (Option σ) ℤ) :
    (MvPolynomial.eval₂Hom (Int.castRingHom _) (withVariable v) P).eval w =
      MvPolynomial.eval₂Hom (Int.castRingHom L) (fun o : Option σ => o.elim w v) P :=
  map_eval₂Hom_int (evalRingHom w) (by rintro (_ | i) <;> simp [withVariable]) P

namespace HasSize

theorem mono (h : HasSize v D f) (hD : D ≤ D') : HasSize v D' f :=
  h.imp fun _ hP => ⟨sizeLE_mono hP.1 hD, hP.2⟩

theorem zero : HasSize v D 0 := ⟨0, sizeLE_zero, map_zero _⟩

theorem sub (h : HasSize v D f) (h' : HasSize v D f') : HasSize v (D + 1) (f - f') := by
  obtain ⟨P, hP, rfl⟩ := h
  obtain ⟨Q, hQ, rfl⟩ := h'
  exact ⟨_, sizeLE_sub hP hQ, map_sub _ _ _⟩

theorem rename (h : HasSize v D f) {v' : τ → L} (e : σ → τ) (he : e.Injective)
    (hv : ∀ i, v' (e i) = v i) : HasSize v' D f := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨_, sizeLE_rename hP he, by rw [MvPolynomial.eval₂Hom_rename, ← funext hv]; rfl⟩

theorem const (h : HasSize v D f) : HasSize (withVariable v) D (C f) := by
  obtain ⟨P, hP, rfl⟩ := h
  exact rename ⟨P, hP, (map_eval₂Hom_int C (fun _ => rfl) P).symm⟩ some (Option.some_injective _)
    fun _ => rfl

theorem coeff (h : HasSize (withVariable v) D F) (k : ℕ) : HasSize v D (F.coeff k) := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨_, sizeLE_coeff hP k, by rw [eval₂Hom_withVariable, coeff_map]⟩

theorem natDegree_le (h : HasSize (withVariable v) D F) : F.natDegree ≤ D := by
  obtain ⟨P, hP, rfl⟩ := h
  rw [eval₂Hom_withVariable]
  refine natDegree_map_le.trans ?_
  rw [MvPolynomial.natDegree_optionEquivLeft]
  exact (MvPolynomial.degreeOf_le_totalDegree P none).trans hP.1

end HasSize

variable [Fintype σ]

theorem hasSize_resultant (hE : ∀ k, HasSize v D (E.coeff k)) (hF : ∀ k, HasSize v D (F.coeff k))
    (d e : ℕ) :
    HasSize v ((d + e) * ((Fintype.card σ + 1) * D) + (d + e) * (d + e)) (E.resultant F d e) := by
  have h i j : HasSize v D (E.sylvester F d e i j) := by
    induction j using Fin.addCases <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs
    exacts [hF _, .zero, hE _, .zero]
  choose M hM hv using h
  exact ⟨_, sizeLE_det (M := .of M) hM, (RingHom.map_det _ _).trans (congrArg _ (Matrix.ext hv))⟩

theorem exists_dvd_of_isRoot [IsDomain L] (hD : 2 ≤ D) (h0 : E ≠ 0) (hs : E.Splits) (hw : E.IsRoot w)
    (hd : E.natDegree ≤ D) (hE : ∀ k, HasSize v D (E.coeff k)) (hf0 : f ≠ 0)
    (hf : HasSize (fun o : Option σ => o.elim w v) D f) :
    ∃ f' ≠ 0, f ∣ f' ∧ HasSize v (D ^ (4 * Fintype.card σ + 12 + 2)) f' := by
  obtain ⟨F, hF, rfl⟩ : ∃ F, HasSize (withVariable v) D F ∧ F.eval w = f :=
    let ⟨P, hP, e⟩ := hf; ⟨_, ⟨P, hP, rfl⟩, (eval_withVariable P).trans e⟩
  let R : L[X] := (E.map C).resultant (C X - F.map C) (E.map C).natDegree D
  have hR : R = (E.map C).leadingCoeff ^ D * (E.roots.map fun r => X - C (F.eval r)).prod := by
    refine (resultant_eq_prod_eval _ _ _ ((natDegree_sub_le _ _).trans
      (max_le (by simp) (natDegree_map_le.trans hF.natDegree_le))) (hs.map C)).trans ?_
    rw [hs.roots_map_of_injective C_injective, Multiset.map_map]
    simp only [Function.comp_def, eval_sub, eval_C, eval_map_apply]
  refine ⟨R.trailingCoeff, trailingCoeff_nonzero_iff_nonzero.2 ?_, ?_, HasSize.coeff ?_ _⟩
  · rw [hR]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2
      ((Polynomial.map_ne_zero_iff C_injective).2 h0)))
      (monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
  · obtain ⟨Q, hQ⟩ : X - C (F.eval w) ∣ R := hR ▸ (Multiset.dvd_prod
      (Multiset.mem_map_of_mem (fun r => X - C (F.eval r)) ((mem_roots h0).2 hw))).mul_left _
    rw [hQ, trailingCoeff_mul, trailingCoeff_eq_coeff_zero (by simpa using hf0)]
    simp
  refine (hasSize_resultant (D := D + 1) (fun k => ?_) (fun k => ?_) _ _).mono ?_
  · rw [coeff_map]
    exact (hE k).const.mono D.le_succ
  · rw [coeff_sub, coeff_map, coeff_C]
    refine .sub ?_ (hF.coeff k).const
    split_ifs
    exacts [⟨_, sizeLE_mono (sizeLE_X none) (by omega), MvPolynomial.eval₂Hom_X' _ _ _⟩, .zero]
  have := (natDegree_map_le (f := C)).trans hd
  have : 1 ≤ D := by omega
  calc _ ≤ (D + D) * ((Fintype.card (Option σ) + 1) * (D + D)) + (D + D) * (D + D) := by gcongr
    _ = (4 * Fintype.card σ + 12) * D ^ 2 := by rw [Fintype.card_option]; ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.lt_pow_self hD).le).trans (pow_add D _ 2).ge

def IsRootOfSize (v : σ → L) (D : ℕ) (w : L) : Prop :=
  ∃ E : L[X], E ≠ 0 ∧ HasSize (withVariable v) D E ∧ E.IsRoot w

variable {k : Type} [Field k] [IsAlgClosed k]

theorem exists_dvd_of_isRootOfSize (t : σ → k) (n : ℕ) : ∃ c : ℕ, ∀ (D : ℕ) (w : Fin n → k) (F : k[X]),
    2 ≤ D → (∀ i, IsRootOfSize t D (w i)) → F ≠ 0 →
    HasSize (Sum.elim (withVariable t) fun i => C (w i)) D F →
    ∃ F' ≠ 0, F ∣ F' ∧ HasSize (withVariable t) (D ^ c) F' := by
  induction n with
  | zero =>
    refine ⟨1, fun D w F _ _ h0 hF => ⟨F, h0, dvd_rfl, ?_⟩⟩
    rw [pow_one]
    exact hF.rename _ (Equiv.sumEmpty _ _).injective (by simp)
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(4 * Fintype.card (Option σ ⊕ Fin n) + 12 + 2) * c, fun D w F hD hw h0 hF => ?_⟩
    obtain ⟨E, hE0, hE, hEw⟩ := hw 0
    obtain ⟨F₁, h1, hdvd, hF₁⟩ := exists_dvd_of_isRoot
      (v := Sum.elim (withVariable t) fun i : Fin n => C (w i.succ)) hD
      ((Polynomial.map_ne_zero_iff C_injective).2 hE0) ((IsAlgClosed.splits E).map C) hEw.map
      (natDegree_map_le.trans hE.natDegree_le)
      (fun i => by rw [coeff_map]; exact (hE.coeff i).const.rename _ Sum.inl_injective fun _ => rfl) h0
      (hF.rename (Sum.elim (some ∘ .inl) (Fin.cons none (some ∘ .inr)))
        (by simp [Function.Injective, Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ]))
    have hle : D ≤ D ^ (4 * Fintype.card (Option σ ⊕ Fin n) + 12 + 2) := Nat.le_self_pow (by omega) _
    obtain ⟨F', h', hdvd', hF'⟩ := hc _ _ F₁ (hD.trans hle)
      (fun i => (hw i.succ).imp fun _ h => ⟨h.1, h.2.1.mono hle, h.2.2⟩) h1 hF₁
    exact ⟨F', h', hdvd.trans hdvd', by rwa [pow_mul]⟩

theorem exists_isRootOfSize_trans (t : σ → k) (n : ℕ) : ∃ c : ℕ, ∀ (D : ℕ) (w : Fin n → k) (y : k),
    2 ≤ D → (∀ i, IsRootOfSize t D (w i)) → IsRootOfSize w D y → IsRootOfSize t (D ^ c) y := by
  refine (exists_dvd_of_isRootOfSize t n).imp fun c hc D w y hD hw ⟨F, h0, hF, hy⟩ => ?_
  obtain ⟨F', h', hdvd, hF'⟩ := hc D w F hD hw h0 (hF.rename (fun o => o.elim (.inl none) .inr)
    (by simp [Function.Injective, Option.forall]) (by rintro (_ | _) <;> rfl))
  exact ⟨F', h', hF', hy.dvd hdvd⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Taylor
