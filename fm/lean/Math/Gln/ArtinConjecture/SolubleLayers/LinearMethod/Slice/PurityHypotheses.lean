import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.PurityHypotheses.ArtinFactorReduction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FullFamily
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AuxiliaryFields
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

theorem Meas.Laws.exists_seen (hM : M.Laws) (am : M.Ample) {L L₁ N : D.Layer} (h : IsAux Q L L₁ N) (s : L.Splits Q)
    (en : G.enough (rk D.toR D.K) ≤ Q.card) {Wω : ι → PlaceAboveAuxiliaryPrime D} {W : κ → PlaceAboveAuxiliaryPrime D} {π : κ → Q} {πω : κ → ι}
    (o : Above D.K N.U (lnK Q) W π) (oω : Above D.Kω N.U Wω W πω) : ∃ T : SliceModulus D,
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Uncountable Ω] (x : Pt X Ω), T ≤ x.T → x.IsFull Q →
      Purity₂.Seen (rk D.toR D.K) π πω (M.BaseFieldPolynomials false x Q)
        fun t J => M.A t false (.of (lay h.safe)) x 1 W J / ∏ i ∈ J, (deg D.K N.U (W i).w : Ω) := by
  have le : N.U ≤ L.U := le_trans h.le h.leL
  have sf : L.Safe := fun g m => (h.safe g m).imp fun _ => And.imp_left (le ·)
  have s : (lay sf).Splits Q := ⟨s.1, s.2⟩
  have top := Can.splits_top s
  have nt : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_coe]; rw [G.enough] at en; omega)
  obtain ⟨i, j, ne⟩ := exists_pair_ne Q
  obtain ⟨S, T, big⟩ := eventually_big.1 <| (hM.eventually_reg am).and <| (hM.eventually_universal am top).and
    (SlicePurityHypotheses.eventually_simple hM am top ne (lay h.safe).is (lay h.safe).is κ W π o)
  obtain ⟨T₁, sub, un⟩ := exists_sliceModulus_unramOutside S (lay h.safe)
  obtain ⟨T₂, diag⟩ := hM.eventually_diag am top
  refine ⟨T ⊔ (T₁ ⊔ T₂), fun Ω _ _ _ _ x l full => ?_⟩
  simp only [sup_le_iff] at l
  have l₁ : T₁.S ⊆ x.T.S := l.2.1
  replace un : UnramOutside D.K N.U x.T.S := fun w n => un w fun m => n (l₁ m)
  generalize eA : (fun t J => M.A t false (.of (lay h.safe)) x 1 W J / ∏ i ∈ J, (deg D.K N.U (W i).w : Ω)) = A
  have n2 (w) : A true {i | πω i = w} ≠ 0 ∧ ∀ u, ∃ t, G.ev (A t) (fun i => if i ∈ ({i | πω i = w} : Finset κ) then u else 0) ≠ 0 := by
    obtain ⟨V, x, rfl, inj, ax, reg, d⟩ := diag Ω x l.2.2 full
    have m (w) : (Wω w).1 ∈ Q := by obtain ⟨a, rfl⟩ := SlicePurityHypotheses.surj oω N.le_Kω w; rw [← oω.fst, o.fst]; exact (π a).2
    have two := Gen.two_ne ⟨Ω, V, x, inj, ax⟩
    subst eA
    exact SlicePurityHypotheses.top_free V.red V.isUnit_iff (fun t J => M.A t false (.of (lay h.safe)) (x.map V.inc) 1 W J / ∏ i ∈ J, (deg D.K N.U (W i).w : Ω)) _
      (fun t => V.red (∑ b, M.BaseFieldPolynomials b x Q t {⟨_, m w⟩}) / 2) (div_ne_zero (d _).1 two) (mt (div_left_inj' two).1 (d _).2)
      (SlicePurityHypotheses.Ok.central (y := ⟨Ω, V, x, inj, ax⟩) (N := lay h.safe) (L := lay sf) ⟨hM, reg, fun q m => Subtype.ext (full.thru q m), top, un⟩ le L.le_Kω s h.comm m oω w)
  obtain ⟨V, x, inj, ax, rfl, cov⟩ := exists_gen x (sub.trans l₁) (full.covers _)
  obtain ⟨reg, uni, sim⟩ := big _ cov l.1
  have k : SlicePurityHypotheses.Ok M Q (lay h.safe) ⟨Ω, V, x, inj, ax⟩ := ⟨hM, reg, fun q m => Subtype.ext (full.thru q m), top, un⟩
  have two := Gen.two_ne ⟨Ω, V, x, inj, ax⟩
  have aN := k.atN o.upper fun a => o.fst a ▸ (π a).2
  have one (t) : (V.inc ∘ M.BaseFieldPolynomials false x Q t) ∅ = 1 := congrArg V.inc (k.one (k.atK false) t)
  have sp (H) (sk) := (Spec.of_inj V.inc Subtype.val_injective V.red _).trans (Can.full (uni k.thru) false H sk)
  have cp {i j} := SlicePurityHypotheses.coupled (a := V.inc ∘ M.BaseFieldPolynomials false x Q true) (i := i) (j := j)
    (fun N sk => (sp (fun _ => N) ⟨fun _ => sk, by simp [G.diff]⟩).comp (Prod.mk true)) two
  rw [show M.BaseFieldPolynomials false (x.map V.inc) Q = fun t => V.inc ∘ M.BaseFieldPolynomials false x Q t from funext (k.map (k.atK false))]
  simp only [k.map aN] at eA
  refine ⟨nt, fun t => (one t).trans_ne one_ne_zero, fun t => by simp [← eA, k.one aN], ?_, fun w => (n2 w).1, fun w => by simpa using (n2 w).2,
    fun i j n => by rw [one, one_mul]; exact (cp n).2.1, fun g e => ?_⟩
  · obtain ⟨P, P0, hP⟩ := sim k.thru (one true) (cp ne).2.1
    obtain ⟨v, d, F, z, F1, hF⟩ := SlicePurityHypotheses.exists_simple (one true) ne (cp ne).2.1 P0
    refine ⟨v, d, F, z, F1, fun u => ?_⟩
    rw [← hF, ← hP, ← eA]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => by rw [SlicePurityHypotheses.deg_placeAboveAuxiliaryPrime (lay h.safe), o.fst]; rfl)
  obtain ⟨U, hU⟩ := G.exists_univ two (c := (id : Q → Q)) (fun _ => rfl) (rk D.toR D.K)
  simp only [one, one_mul] at e
  refine (hU.general two (fun _ => rfl) (G.even_rk le_rfl) (by simpa using en)).le_rank ?_
  convert sp U hU.toSkewPair using 1; exact funext fun k => (e k.1 k.2).symm

end ArtinSoluble.L.SliceTheory
