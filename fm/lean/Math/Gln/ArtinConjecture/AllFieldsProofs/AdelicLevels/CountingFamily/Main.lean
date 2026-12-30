import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.ConjugatePlaceMultiplicity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFieldsProofs.CountingFamily
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount.Count
open scoped Classical UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem one_le_residueCard {k : Type} [Field k] [NumberField k] (w : AdelicSymplecticBasics.Pl k) : 1 ≤ SymplecticTransfer.qv w := by
  have h : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : 1 ≤ Ideal.absNorm w.asIdeal := Nat.one_le_iff_ne_zero.2 h
  unfold SymplecticTransfer.qv
  exact_mod_cast h1

theorem congruenceSubgroup_le_of_le₂ {k : Type} [Field k] [NumberField k] (w : AdelicSymplecticBasics.Pl k) (N : ℕ) {a b : ℕ} (h : a ≤ b) :
    UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a := by
  have h1 := one_le_residueCard w
  refine Subgroup.closure_mono fun g hg => ⟨hg.1, fun i j => (hg.2 i j).trans ?_⟩
  exact pow_le_pow_of_le_one (inv_nonneg.2 (zero_le_one.trans h1)) (inv_le_one_of_one_le₀ h1) h

theorem family_holds : FamilyH := by
  intro hL2 hDC hTh hE1 hSC hPl hTo hFm hTr hGr hCg p _ C k _ _ w ι hG hb hN hw
  obtain ⟨P, hP⟩ := hPl p C k hG hb hN
  obtain ⟨W, hW⟩ := hTo p C k w ι P hG hb hN hw hP
  obtain ⟨F, hF⟩ := hFm p C k P W
  have hb1 : 1 ≤ C.b := le_trans (by norm_num) C.two_le
  have : NeZero C.N := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨N₀, σ₀, hU0, hS0, hA0, hFx0, hsplit, hW0⟩ := hL2 k C.b P.unr P.so p ι C.κ W.l F.M F.i P.w₁ P.W₀
    hb1 hF.af hF.hm hb hN C.κ_pos C.dvd_κ hP.pw hP.unit hW.cong hW.w0 hP.pw₁ hP.w₁W.1 hP.w₁W.2 hP.W₀p hP.tors
  obtain ⟨c, hc⟩ := hDC k C.b P.unr P.so p ι C.κ W.l F.M F.i P.w₁ P.W₀ N₀ σ₀ hb1 hF.af hF.hm C.κ_pos hW.w0
    (fun v hv => (hP.pw v hv).1) hP.pw₁ hP.w₁W.1 hP.w₁W.2 (fun v hv => (hP.W₀p v hv).1) hP.tors hU0 hS0 hA0 hFx0
  obtain ⟨cG, hcG⟩ := hGr p C k w ι P W F hP hW hF
  obtain ⟨c1, C', -, hC', hE⟩ := hE1 C.N (Nat.succ_pos _) (LocalCorrespondence.lf P.w₁)
  obtain ⟨⟨ϖ, hϖ⟩, ⟨ψ₀, hψ⟩, ⟨β, hβ⟩⟩ := ArtinGaloisProofs.B3low.exists_choices P.w₁ C.N
  obtain ⟨hne, hq, -⟩ := hP.pw P.w₁ hP.pw₁
  have hT : ∀ e : ℕ, W.Tower₅.T e = SymplecticTransfer.qv P.w₁ ^ e * SymplecticTransfer.qv P.w₁ ^ e := by
    intro e
    show ∏ v ∈ W.Tower₅.Sd, RamanujanSelberg.q v ^ e = _
    rw [hW.sd, Finset.prod_pair (Ne.symm hne)]
    have h2 : RamanujanSelberg.q (UnitaryLift.cP P.w₁) = SymplecticTransfer.qv P.w₁ := by
      unfold RamanujanSelberg.q SymplecticTransfer.qv
      rw [ArtinGaloisProofs.B3low.absNorm_conj (ArtinGaloisProofs.ConjugatePlaceMultiplicity.conjPl_cPl P.w₁)]
    rw [h2]
    rfl
  refine ⟨W.Tower₅, P.g₁, hW.tw, SymplecticTransfer.qv P.w₁, lt_of_lt_of_le one_pos (one_le_residueCard _), hT, cG,
    c * (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ P.w₁ C.N 2).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ P.w₁ C.N 1), C', hC',
    (Filter.eventually_ge_atTop 3).mono fun e he => ⟨by omega, ?_⟩⟩
  obtain ⟨θ, hθm, hθ1, hθmult, hidx⟩ := hTh k P.w₁ C.N e ϖ ψ₀ β (by omega) hϖ
  obtain ⟨r, Ny, σ, hind, hy, hcount⟩ := hc (e - 1) e θ (by omega) (by omega) hθm hθ1
  have hX := fun y => hTr p C k w ι P W F hP hW hF e ϖ ψ₀ β θ (Ny y) (σ y) he hϖ hψ hβ hθm hθ1 hθmult
    (hy y).1 (hy y).2.1 (hy y).2.2.1 (fun v h1 h2 h3 => ((hy y).2.2.2.1 v h1 h2 h3).1)
  choose φ hφ σ' t Pi hprop using hX
  have hmult : ∀ y, ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ' y) = ArtinGalois.UnitaryFormCount.mlt (e - 1) θ (σ y P.w₁) := fun y => by
    rw [hθmult]
    exact ArtinGaloisProofs.ConjugatePlaceMultiplicity.multiplicity_eq_of_iso _ _ (hprop y).2.2.2.2.2.2.1
  refine ⟨Fin r, inferInstance, fun y v => t y v.1, fun y => ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ' y),
    fun y => ?_, fun y₀ => ?_, ?_, fun y => ?_⟩
  · obtain ⟨hRel, hSc, hPol, hSph, hWt, hLoc, -, hEl, hEl', hSat⟩ := hprop y
    have hell : ∀ v ∈ W.Tower₅.Sd, ArtinGalois.FieldTowers.Elliptic e v ⟨C.N, Nat.succ_pos _, φ y, hφ y⟩ := by
      intro v hv
      rw [hW.sd] at hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hEl
      · rw [Finset.mem_singleton] at hv
        subst hv
        exact hEl'
    refine ⟨⟨C.N, Nat.succ_pos _, φ y, hφ y⟩, hW.tw,
      ⟨⟨hW.tw.rank.symm, W.Tower₅.odd, hPol⟩, hWt, fun v => (hSat v.1 v.2).1, hell, fun v hv => ?_⟩,
      fun v hv => hSC k _ e v hSph (hell v hv), ?_⟩
    · rw [hW.tw.sf] at hv
      exact absurd hv (Finset.notMem_empty v)
    · exact hCg p C k w ι P W hP hW σ₀ (σ y) (φ y) (hφ y) (t y) hsplit hW0 (hy y).2.2.2.1 (hy y).2.2.2.2
        fun v hv => ⟨(hSat v hv).1, (hSat v hv).2.2.2⟩
  · refine le_trans (Finset.card_le_card fun y hy' => ?_)
      (hcG r Ny σ Pi hind (fun y => ⟨(hy y).1, (hy y).2.1, (hprop y).2.1, (hprop y).1⟩) y₀)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    intro v hv
    rw [((hprop y).2.2.2.2.2.2.2.2.2 v hv).2.2.1, ((hprop y₀).2.2.2.2.2.2.2.2.2 v hv).2.2.1]
    exact congrFun hy' ⟨v, hv⟩
  · refine hidx.trans ?_
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ (congruenceSubgroup_le_of_le₂ P.w₁ C.N (show 2 ≤ e - 1 by omega))
      (congruenceSubgroup_le_of_le₂ P.w₁ C.N (show 1 ≤ 2 by omega))]
    simp only [hmult]
    have h := Nat.mul_le_mul_right ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ P.w₁ C.N 2).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ P.w₁ C.N 1)) hcount
    rw [Nat.mul_right_comm c] at h
    exact_mod_cast h
  · rcases Nat.eq_zero_or_pos (ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (σ' y)) with h0 | h0
    · exact absurd ((hmult y).symm.trans h0) (hy y).2.2.1
    · have hell := ArtinGaloisProofs.B3low.ell_of_mult (x := LocalCorrespondence.lf P.w₁) (σ := σ' y) (by omega : 2 ≤ e) hϖ hψ hβ h0.ne'
      rcases (hE.1 e (σ' y) hell).2 ϖ ψ₀ β hϖ hψ hβ with h | ⟨-, hle⟩
      · exact absurd h h0.ne'
      · exact hle

end ArtinAllFieldsProofs.CountingFamily
