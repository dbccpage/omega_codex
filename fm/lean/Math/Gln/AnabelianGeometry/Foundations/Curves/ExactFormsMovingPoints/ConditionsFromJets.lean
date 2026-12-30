import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.JetStatement
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.KernelMinors
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.BihomogeneousConditions
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.LocalLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.MovingDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.FormsSubspace
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Assembly
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem movingJetMinorCondition_of_hasseDerivativeJets (p : ℕ) (K₁ : Type) [Field K₁] [Algebra k K₁] (hJet : ExistsHasseDerivativeJets k F p) :
    MovingJetMinorCondition k F p K₁ := by
  classical
  intro hk hp hpr hF Cr hC G hfd e f r r' a b N z zP hzP rr t
  have := hk
  have := hp
  have hDI : DerivIntegralOfIntegralOn k F := PadicSections.Y.derivIntegralOfIntegral_holds p k F hpr hF
  have hDt : DUniformizerNeZeroOn k F := PadicSections.Y.uniformizer_differential_ne_zero_universe_zero p k F hpr hF
  by_cases hcase : dd (k := k) t = 0 ∧ N ≠ 0
  · refine ⟨∅, by simp, fun P hP => ?_⟩
    exfalso
    obtain ⟨-, -, hu⟩ := hP
    obtain ⟨c, hc⟩ := hu ⟨0, Nat.pos_of_ne_zero hcase.2⟩
    exact hDt _ _ hc (by rw [differential_sub_algebraMap]; exact hcase.1)
  obtain ⟨J, hJ⟩ : ∃ J : (j : Fin N) → Fin (rr j) → (F →ₗ[k] F), ∀ j (V : HPlace k F) (c : k),
      IsUnif V (t - algebraMap k F c) → ∀ g : F, g ∈ V.1 → (∀ i, J j i g ∈ V.1) ∧
        ∃ a : Fin (rr j) → k, (∀ i, V.1.valuation (J j i g - algebraMap k F (a i)) < 1) ∧
          V.1.valuation (g - ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) ≤
            V.1.valuation (t - algebraMap k F c) ^ (rr j) := by
    by_cases hN : N = 0
    · subst hN; exact ⟨fun j => j.elim0, fun j => j.elim0⟩
    · have hdt : dd (k := k) t ≠ 0 := fun h => hcase ⟨h, hN⟩
      choose J hJ using fun j : Fin N => hJet hk hp hpr hF t hdt (rr j)
      exact ⟨J, hJ⟩
  set H := BoundedPoleForms k F (-G) with hHdef
  have : FiniteDimensional k H := hfd
  set n := Module.finrank k H
  let bas := Module.finBasis k H
  let w : Fin n → KaehlerDifferential k F := fun m => (bas m : KaehlerDifferential k F)
  obtain ⟨L, Q, hQh, hQ⟩ := cartier_eq_zero_iff_bihomogeneous_rows hk hp hpr Cr hC w e f r r' a b
  let hm : Fin n → F := fun m =>
    if hx : ∃ h : F, w m = h • dd (k := k) t then hx.choose else 0
  let Mp : Matrix ((Σ j : Fin N, Fin (rr j)) ⊕ Fin L) (Fin n) (MvPolynomial (Fin r ⊕ Fin r') K₁) :=
    fun i m => Sum.elim (fun ji : Σ j : Fin N, Fin (rr j) =>
        MvPolynomial.C (z ji.1 (J ji.1 ji.2 (hm m))))
      (fun l => MvPolynomial.map (algebraMap k K₁) (Q l m)) i
  have hmap : ∀ (q : MvPolynomial (Fin r ⊕ Fin r') k) (wt : Fin r ⊕ Fin r' → ℕ) (d : ℕ),
      q.IsWeightedHomogeneous wt d →
        (MvPolynomial.map (algebraMap k K₁) q).IsWeightedHomogeneous wt d := by
    intro q wt d hq d' hd'
    exact hq (fun h0 => hd' (by rw [MvPolynomial.coeff_map, h0, map_zero]))
  have hMh1 : ∀ i m, (Mp i m).IsWeightedHomogeneous (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0))
      (Sum.elim (fun _ => 0) (fun _ => e) i) := by
    intro i m
    rcases i with ji | l
    · exact MvPolynomial.isWeightedHomogeneous_C _ _
    · exact hmap _ _ _ (hQh l m).1
  have hMh2 : ∀ i m, (Mp i m).IsWeightedHomogeneous (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1))
      (Sum.elim (fun _ => 0) (fun _ => f) i) := by
    intro i m
    rcases i with ji | l
    · exact MvPolynomial.isWeightedHomogeneous_C _ _
    · exact hmap _ _ _ (hQh l m).2
  refine ⟨Finset.univ.image (fun σ : Fin n ↪ ((Σ j : Fin N, Fin (rr j)) ⊕ Fin L) =>
    (Mp.submatrix σ id).det), ?_, ?_⟩
  · intro h hh
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hh
    exact ⟨_, _, isWeightedHomogeneous_det_of_rows _ _ _ fun i m => hMh1 (σ i) m,
      isWeightedHomogeneous_det_of_rows _ _ _ fun i m => hMh2 (σ i) m⟩
  intro P hP
  obtain ⟨hinj, hG, hu⟩ := hP
  choose cs hcs using hu
  have hdt' : ∀ j : Fin N, dd (k := k) t ≠ 0 := fun j => by
    rw [← differential_sub_algebraMap t (cs j)]; exact hDt _ _ (hcs j)
  have hFw : ∀ m, FormIn (-G) (w m) := fun m => (j0PolA_mem_iff (-G) _).1 (bas m).2
  have hwm : ∀ m (j : Fin N), w m = hm m • dd (k := k) t ∧ hm m ∈ (zP j P).1 := by
    intro m j
    obtain ⟨h1, e1, hv1⟩ := hFw m (zP j P) _ (hcs j)
    rw [differential_sub_algebraMap] at e1
    have hex : ∃ h : F, w m = h • dd (k := k) t := ⟨h1, e1⟩
    have hspec : w m = hm m • dd (k := k) t := by
      simp only [hm, dif_pos hex]; exact hex.choose_spec
    refine ⟨hspec, ?_⟩
    rw [BOrdRegOutA_coef (hdt' j) hspec e1]
    have ex : -((-G) (zP j P)) = 0 := by simp [hG j]
    rw [ex, zpow_zero] at hv1
    exact ((zP j P).1.valuation_le_one_iff _).1 hv1
  have hres : ∀ (ji : Σ j : Fin N, Fin (rr j)) (m : Fin n), ∃ c : k,
      (zP ji.1 P).1.valuation (J ji.1 ji.2 (hm m) - algebraMap k F c) < 1 ∧
        J ji.1 ji.2 (hm m) ∈ (zP ji.1 P).1 := by
    intro ji m
    obtain ⟨hmem, a', ha', -⟩ := hJ ji.1 _ _ (hcs ji.1) (hm m) (hwm m ji.1).2
    exact ⟨a' ji.2, ha' ji.2, hmem ji.2⟩
  choose Ares hAres hJmem using hres
  have hzmem : ∀ (j : Fin N) (g : F), g ∈ (zP j P).1 → z j g ∈ P.1 := by
    intro j g hg; rw [hzP j P] at hg; exact hg
  have hzlt : ∀ (j : Fin N) (g : F), (zP j P).1.valuation g < 1 → P.1.valuation (z j g) < 1 := by
    intro j g hg; rw [hzP j P, comap_valuation_lt_one_iff₁₁] at hg; exact hg
  refine ⟨?_, ?_⟩
  · have hent : ∀ i m, ∃ q : MvPolynomial (Fin r ⊕ Fin r') P.1,
        MvPolynomial.map P.1.subtype q = Mp i m := by
      intro i m
      rcases i with ji | l
      · refine ⟨MvPolynomial.C ⟨z ji.1 (J ji.1 ji.2 (hm m)), hzmem _ _ (hJmem ji m)⟩, ?_⟩
        rw [MvPolynomial.map_C]; rfl
      · refine ⟨MvPolynomial.map ((algebraMap k K₁).codRestrict P.1 P.2.1) (Q l m), ?_⟩
        rw [MvPolynomial.map_map]; rfl
    choose q hq using hent
    intro h hh c hc
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hh
    have hdet : (Mp.submatrix σ id).det =
        MvPolynomial.map P.1.subtype ((Matrix.of fun i m => q (σ i) m).det) := by
      rw [RingHom.map_det]
      congr 1
      ext i m : 1
      simp [RingHom.mapMatrix_apply, hq]
    rw [hdet] at hc
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    rw [MvPolynomial.coeff_map]
    exact Subtype.prop _
  intro s s'
  let A : Matrix ((Σ j : Fin N, Fin (rr j)) ⊕ Fin L) (Fin n) k := fun i m =>
    Sum.elim (fun ji => Ares ji m) (fun l => MvPolynomial.eval (Sum.elim s s') (Q l m)) i
  have hev : ∀ q' : MvPolynomial (Fin r ⊕ Fin r') k,
      MvPolynomial.eval (fun x => algebraMap k K₁ (Sum.elim s s' x))
        (MvPolynomial.map (algebraMap k K₁) q') =
        algebraMap k K₁ (MvPolynomial.eval (Sum.elim s s') q') := by
    intro q'
    have := MvPolynomial.eval₂_comp_left (algebraMap k K₁) (RingHom.id k) (Sum.elim s s') q'
    rw [RingHom.comp_id] at this
    rw [MvPolynomial.eval_map]; exact this.symm
  have step3 : ∀ σ : Fin n ↪ ((Σ j : Fin N, Fin (rr j)) ⊕ Fin L),
      JRedZero P (Mp.submatrix σ id).det s s' ↔ (A.submatrix σ id).det = 0 := by
    intro σ
    unfold JRedZero
    rw [RingHom.map_det]
    apply valuation_det_lt_one_iff_det_eq_zero
    · intro i m
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id]
      generalize σ i = i'
      rcases i' with ji | l
      · simp only [Mp, Sum.elim_inl, MvPolynomial.eval_C]
        exact hzmem _ _ (hJmem ji m)
      · simp only [Mp, Sum.elim_inr]
        rw [hev]; exact P.2.1 _
    · intro i m
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id]
      generalize σ i = i'
      rcases i' with ji | l
      · simp only [Mp, A, Sum.elim_inl, MvPolynomial.eval_C]
        rw [← (z ji.1).commutes, ← map_sub]
        exact hzlt _ _ (hAres ji m)
      · simp only [Mp, A, Sum.elim_inr]
        rw [hev, sub_self, map_zero]; exact zero_lt_one
  have hAx : ∀ x : Fin n → k, A.mulVec x = 0 ↔
      (∀ ji : Σ j : Fin N, Fin (rr j), ∑ m, Ares ji m * x m = 0) ∧
        ∀ l, ∑ m, MvPolynomial.eval (Sum.elim s s') (Q l m) * x m = 0 := by
    intro x
    rw [funext_iff, Sum.forall]
    simp [Matrix.mulVec, dotProduct, A]
  let g : (Fin n → k) → F := fun x => ∑ m, algebraMap k F (x m) * hm m
  let ηx : (Fin n → k) → KaehlerDifferential k F := fun x => ∑ m, x m • w m
  have hηH : ∀ x, ηx x ∈ H := fun x =>
    Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (bas m).2
  have hFI : ∀ x, FormIn (-(G + MovingPointsDivisor zP rr P)) (ηx x) ↔
      ∀ ji : Σ j : Fin N, Fin (rr j), ∑ m, Ares ji m * x m = 0 := by
    intro x
    by_cases hN : N = 0
    · subst hN
      have h0 : MovingPointsDivisor zP rr P = 0 := by simp [MovingPointsDivisor]
      rw [h0, add_zero]
      exact ⟨fun _ ji => ji.1.elim0, fun _ => (j0PolA_mem_iff _ _).1 (hηH x)⟩
    · have j0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
      have hh : ηx x = g x • dd (k := k) t := by
        simp only [ηx, g, Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [(hwm m j0).1, ← algebraMap_smul F (x m), smul_smul]
      rw [formIn_movingPointsDivisor hDI hDt zP G rr t P hinj hG cs hcs (hdt' j0) (ηx x)
        ((j0PolA_mem_iff _ _).1 (hηH x)) (g x) hh, Sigma.forall]
      refine forall_congr' fun j => ?_
      exact valuation_sum_le_pow_iff_jets_eq_zero (hcs j) (J j) (hJ j _ _ (hcs j)) hm (fun m => (hwm m j).2)
        (fun i m => Ares ⟨j, i⟩ m) (fun i m => hAres ⟨j, i⟩ m) x
  have step1 : (∃ η : KaehlerDifferential k F, η ≠ 0 ∧ FormIn (-(G + MovingPointsDivisor zP rr P)) η ∧
      Cr ((LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f) • η) = 0) ↔
        ∃ x : Fin n → k, x ≠ 0 ∧ A.mulVec x = 0 := by
    constructor
    · rintro ⟨η, hne, hF', hC'⟩
      have hF0 : FormIn (-G) η :=
        formIn_neg_mono (le_add_of_nonneg_right (movingPointsDivisor_nonneg zP rr P)) hF'
      have hmH : η ∈ H := (j0PolA_mem_iff _ _).2 hF0
      have hx : ηx (bas.repr ⟨η, hmH⟩) = η := by
        calc ηx (bas.repr ⟨η, hmH⟩) =
            ((∑ m, bas.repr ⟨η, hmH⟩ m • bas m : H) : KaehlerDifferential k F) := by
              simp only [ηx, w, Submodule.coe_sum, Submodule.coe_smul]; rfl
          _ = η := by rw [bas.sum_repr]
      refine ⟨bas.repr ⟨η, hmH⟩, ?_, ?_⟩
      · intro h0; apply hne; rw [← hx, h0]; simp [ηx]
      · rw [hAx]
        refine ⟨(hFI _).1 (by rw [hx]; exact hF'), (hQ s s' _).1 (by
          change Cr ((LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f) • ηx (bas.repr ⟨η, hmH⟩)) = 0
          rw [hx]; exact hC')⟩
    · rintro ⟨x, hx0, hAx0⟩
      obtain ⟨h1, h2⟩ := (hAx x).1 hAx0
      refine ⟨ηx x, ?_, (hFI x).2 h1, (hQ s s' x).2 h2⟩
      intro h0
      apply hx0
      have hs : ∑ m, x m • bas m = 0 := by
        apply Subtype.ext; simpa [ηx, w, Submodule.coe_sum] using h0
      funext m
      exact Fintype.linearIndependent_iff.1 bas.linearIndependent x hs m
  rw [step1, exists_mulVec_eq_zero_iff_minors_eq_zero]
  constructor
  · intro h q' hq'
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hq'
    exact (step3 σ).2 (h σ)
  · intro h σ
    exact (step3 σ).1 (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))

end G
end PadicSections
