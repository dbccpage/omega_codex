import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.LevelAgreement
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.Trace

noncomputable section

namespace PadicSections
namespace G
namespace PeriodicCornerMatrix

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel CornerMapPowers StreamAgreement

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

def phi (X : Src K) (om : TeichmullerMapData X.k p) : WittRingOfSource X om →+* PadicAlgCl p := (TeichmullerWittSubring X.k om (qq X)).subtype

theorem muLe_pow (Mv : Model W0 (p : W0) (SiV X)) (ev gv : TargetLatticeEndFamily X Mv) (j : Fin X.J) (κ c : ℕ)
    (hid : ev j κ * ev j κ = ev j κ) (hl : ev j κ * gv j κ = gv j κ)
    (h : MuLe Mv ev gv j κ c) (i : ℕ) : MuLe Mv ev (fun j κ => gv j κ ^ i) j κ (i * c) := by
  obtain ⟨t, ht, hx⟩ := h
  have hee : ∀ x, ev j κ (ev j κ x) = ev j κ x := fun x => by
    have := congrArg (fun f => f x) hid; simpa using this
  have hge : ∀ x, gv j κ (ev j κ x) = (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) • ev j κ x := by
    intro x
    have h1 := congrArg (fun f => f (ev j κ x)) hl
    simp only [Module.End.mul_apply] at h1
    rw [← h1, ← hx x]
  have hpow : ∀ i x, (gv j κ ^ i) (ev j κ x) =
      ((Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ}) t : PowerQuotientRing W0 (p : W0) κ) ^ i) • ev j κ x := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih => intro x; rw [pow_succ', Module.End.mul_apply, ih, map_smul, hge, smul_smul, pow_succ]
  refine ⟨t ^ i, ?_, fun x => ?_⟩
  · rw [SubmonoidClass.coe_pow, norm_pow, pow_mul', norm_pow]
    rw [← norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ht i
  · show ev j κ ((gv j κ ^ i) (ev j κ x)) = _
    rw [hpow, map_smul, hee, map_pow]

end PeriodicCornerMatrix
end G
end PadicSections

namespace PadicSections
namespace G
namespace PeriodicCornerMatrix

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel CornerMapPowers StreamAgreement

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem src_id {M : Type} [Monoid M] (e ep : M) (h1 : e * e = e) (h2 : e * ep * e = ep) :
    e * ep = ep ∧ ep * e = ep := by
  constructor
  · calc e * ep = e * (e * ep * e) := by rw [h2]
      _ = (e * e) * ep * e := by simp only [mul_assoc]
      _ = ep := by rw [h1, h2]
  · calc ep * e = (e * ep * e) * e := by rw [h2]
      _ = e * ep * (e * e) := by simp only [mul_assoc]
      _ = ep := by rw [h1, h2]

theorem toMatrix_cornerMap_eq_map_mul (Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (κ : ℕ) {n : ℕ}
    (e g' ep : Md.L κ →ₗ[PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ] Md.L κ)
    (b : Module.Basis (Fin n) (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (LinearMap.range e)) (he : e * e = e) (hep : e * ep = ep)
    (R' Rep : Matrix (Fin n) (Fin n) (WittRingOfSource X om))
    (hR' : LinearMap.toMatrix b b (IdempotentCornerMaps.cornerMap Md κ e g' e) = R'.map (Ideal.Quotient.mk _))
    (hRep : LinearMap.toMatrix b b (IdempotentCornerMaps.cornerMap Md κ e ep e) = Rep.map (Ideal.Quotient.mk _)) :
    LinearMap.toMatrix b b (IdempotentCornerMaps.cornerMap Md κ e (e * g' * ep) e) = (R' * Rep).map (Ideal.Quotient.mk _) := by
  have hl : IdempotentCornerMaps.cornerMap Md κ e (e * g') e = IdempotentCornerMaps.cornerMap Md κ e g' e := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    rw [cornerMap_coe, cornerMap_coe, Module.End.mul_apply]
    have := congrArg (fun f => f (g' x)) he; simpa using this
  rw [cornerMap_mul Md κ e (e * g') ep hep, hl, LinearMap.toMatrix_mul, hR', hRep, Matrix.map_mul]

end PeriodicCornerMatrix
end G
end PadicSections

namespace PadicSections
namespace G
namespace PeriodicCornerMatrix

open KummerReductionSourceData HE DigitBackgroundSet WordOperatorStatements TruncatedWittModel CornerMapPowers StreamAgreement

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

set_option maxHeartbeats 1000000 in
theorem perG (Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
    (h1 : Md.IsNonemptyWordModel) (h2 : Mv.IsNonemptyWordModel)
    (hflW : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) ∧ IsLocalRing (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ))
    (hfl0 : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ))
    (hnorm0 : ∀ (κ : ℕ) (x : W0), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x)
    {c0 : ℕ} {e ep : SourceLatticeEndFamily Md} {ev exponentialPolynomialValue : TargetLatticeEndFamily X Mv} (hMD : MinData Md Mv e ep ev exponentialPolynomialValue c0)
    {n : ℕ} (b : ∀ κ, Module.Basis (Fin n) (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (LinearMap.range (e κ)))
    {rh : ℕ} (hRh : IsMinimalRank Md Mv e ep ev n b rh)
    (Rep : Matrix (Fin n) (Fin n) (WittRingOfSource X om))
    (hRep : ∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (ep κ) (e κ)) =
      Rep.map (Ideal.Quotient.mk _))
    (hRepr : (Rep.map (fun x : WittRingOfSource X om => (x : PadicAlgCl p))).rank = rh)
    (g' : SourceLatticeEndFamily Md) (g'v : TargetLatticeEndFamily X Mv) (hg' : FFm Md Mv Set.univ g' g'v)
    (R' : Matrix (Fin n) (Fin n) (WittRingOfSource X om))
    (hR' : ∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (g' κ) (e κ)) =
      R'.map (Ideal.Quotient.mk _))
    (κ c' : ℕ) (hκ : c' < κ)
    (hmu : ∀ j, MuLe Mv ev (fun j κ => ev j κ * g'v j κ * exponentialPolynomialValue j κ) j κ c') :
    (∀ i, 1 ≤ i → (((R' * Rep).map (phi X om)) ^ i).rank = rh) ∧
    ∀ κ', 1 ≤ κ' → ∀ m', 1 ≤ m' → LinearMap.trace _ _ ((e κ' * g' κ' * ep κ') ^ m') =
      Ideal.Quotient.mk _ ((R' * Rep) ^ m').trace := by
  have hid : ∀ κ, e κ * e κ = e κ := fun κ => (hMD.2.2.1 κ).1
  have hep : ∀ κ, e κ * ep κ = ep κ ∧ ep κ * e κ = ep κ :=
    fun κ => src_id (e κ) (ep κ) (hMD.2.2.1 κ).1 (hMD.2.2.1 κ).2
  have hGl : ∀ κ, e κ * (e κ * g' κ * ep κ) = e κ * g' κ * ep κ := fun κ => by
    rw [← mul_assoc, ← mul_assoc, hid]
  have hGr : ∀ κ, (e κ * g' κ * ep κ) * e κ = e κ * g' κ * ep κ := fun κ => by
    rw [mul_assoc, (hep κ).2]
  have hG : ∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (e κ * g' κ * ep κ) (e κ)) =
      (R' * Rep).map (Ideal.Quotient.mk _) := fun κ =>
    toMatrix_cornerMap_eq_map_mul Md κ (e κ) (g' κ) (ep κ) (b κ) (hid κ) (hep κ).1 R' Rep (hR' κ) (hRep κ)
  have hGp : ∀ κ i, LinearMap.toMatrix (b κ) (b κ)
      (IdempotentCornerMaps.cornerMap Md κ (e κ) ((e κ * g' κ * ep κ) ^ i) (e κ)) =
      ((R' * Rep) ^ i).map (Ideal.Quotient.mk _) := fun κ i => by
    rw [cornerMap_pow Md κ (e κ) _ (hid κ) (hGl κ), ← LinearMap.toMatrix_pow, hG κ, Matrix.map_pow]
  have hphi : (fun x : WittRingOfSource X om => (x : PadicAlgCl p)) = phi X om := rfl
  refine ⟨fun i hi => le_antisymm ?_ ?_, fun κ' hκ' m' hm' => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ]
    refine le_trans (Matrix.rank_mul_le_right _ _) ?_
    rw [Matrix.map_mul]
    refine le_trans (Matrix.rank_mul_le_right _ _) ?_
    rw [← hphi, hRepr]
  · have hF : FFm Md Mv Set.univ (fun κ => (e κ * g' κ * ep κ) ^ i)
        (fun j κ => (ev j κ * g'v j κ * exponentialPolynomialValue j κ) ^ i) :=
      wordFamily_pow (family_mul₂ (family_mul₂ (wordFamily_mono (Set.subset_univ _) hMD.1) hg') hMD.2.1) i hi
    have hF1 : FFm Md Mv Set.univ (fun κ => e κ * g' κ * ep κ)
        (fun j κ => ev j κ * g'v j κ * exponentialPolynomialValue j κ) :=
      family_mul₂ (family_mul₂ (wordFamily_mono (Set.subset_univ _) hMD.1) hg') hMD.2.1
    have hmu' : ∀ j, ∃ κ c, c < κ ∧
        MuLe Mv ev (fun j κ => (ev j κ * g'v j κ * exponentialPolynomialValue j κ) ^ i) j κ c := by
      intro j
      have hci : c' ≤ i * c' := Nat.le_mul_of_pos_left c' hi
      have hm2 := muLe_move Mv h2 hfl0 hnorm0 ev (fun j κ => ev j κ * g'v j κ * exponentialPolynomialValue j κ) j
        (stream_agree_of_word_family hMD.1 j) (stream_agree_of_word_family hF1 j) (fun κ => (hMD.2.2.2.1 j κ).1)
        (hMD.2.2.2.2.1 j) c' κ (i * c' + 1) hκ (by omega) (hmu j)
      refine ⟨i * c' + 1, i * c', by omega, ?_⟩
      have hl : ev j (i * c' + 1) * (ev j (i * c' + 1) * g'v j (i * c' + 1) * exponentialPolynomialValue j (i * c' + 1)) =
          ev j (i * c' + 1) * g'v j (i * c' + 1) * exponentialPolynomialValue j (i * c' + 1) := by
        rw [← mul_assoc, ← mul_assoc, (hMD.2.2.2.1 j (i * c' + 1)).1]
      exact muLe_pow Mv ev _ j (i * c' + 1) c' (hMD.2.2.2.1 j (i * c' + 1)).1 hl hm2 i
    have := hRh.2.2 _ _ hF hmu' ((R' * Rep) ^ i) (fun κ => hGp κ i)
    rw [hphi, Matrix.map_pow] at this
    exact this
  · have hL : ∀ k : ℕ, e κ' * (e κ' * g' κ' * ep κ') ^ (k + 1) = (e κ' * g' κ' * ep κ') ^ (k + 1) := by
      intro k; rw [pow_succ', ← mul_assoc, hGl]
    have hR : ∀ k : ℕ, (e κ' * g' κ' * ep κ') ^ (k + 1) * e κ' = (e κ' * g' κ' * ep κ') ^ (k + 1) := by
      intro k; rw [pow_succ, mul_assoc, hGr]
    obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
    have htr := CornerMapTrace.cornerTraceEqMatrixTrace_holds (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X) Md h1 κ' hκ' (hflW κ' hκ').2 (e κ')
      ((e κ' * g' κ' * ep κ') ^ (k + 1)) (hid κ') n (b κ')
    rw [mul_assoc, hR, hL, hGp] at htr
    rw [htr, AddMonoidHom.map_trace]

end PeriodicCornerMatrix
end G
end PadicSections
