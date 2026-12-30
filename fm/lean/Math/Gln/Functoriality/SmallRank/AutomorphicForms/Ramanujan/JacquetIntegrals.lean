import Gln.Functoriality.SmallRank.LFunctions.SplitPlaceEntireness.BlockProduct
open NumberField Filter Matrix MeasureTheory
open scoped Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.JacquetIntegralLines
open UnitaryWhittaker.SplitPlaceEntireness
open AutomorphicRepresentationsGL WeilDeligneTheory UnitaryLift.LPolynomialDegreeBound
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red (du th rv rπ)
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs lR GG mN QuotientZetaIntegral Cv)
open SymplecticTransfer.E2 (nd)
set_option backward.isDefEq.respectTransparency false
variable {x : Pt} {ψ : AddChar x.K Circle} {N n : ℕ}
theorem mem_jacquetSpace_mul_entire {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {c : ℂ} {P g : ℂ → ℂ} {f : GG n v → ℂ}
    (h : f ∈ EntireIntegralFunctions c P) (hg : Differentiable ℂ g) : f ∈ EntireIntegralFunctions c fun s => P s * g s := by
  obtain ⟨hc, e, d, h⟩ := h
  exact ⟨hc, fun s => e s * g s, d.mul hg, h.mono fun s ⟨a, b⟩ => ⟨a, by rw [← mul_assoc, b]⟩⟩
theorem exists_dual_factor_dvd_prod (G : GoodPsi x ψ) (hN : 0 < N) (hn : 0 < n) {ρ : Rp (GG N x.v)} (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ) {θ}
    (hF : UnitaryLift.FamBd ρ θ) (𝔣 : SymplecticTransfer.Fam n x.v) (z : 𝔣.Z) (l : Fin 𝔣.β.r → SymplecticTransfer.LF)
    (hl : ∀ j, UnitaryLift.IsRankinSelbergLocalFactor ρ ψ (𝔣.δ j) (l j)) :
    ∃ Pd R, WhittakerTypeLFactors.LL (th ρ) (th (Sig 𝔣 z)) ψ Pd ∧ ∀ s, ∏ j, evq x.v (l j).Pd (s - z j) = evq x.v Pd s * evq x.v R s := by
  obtain ⟨𝔤, s, sa, -, -, iso⟩ := hF
  have Δg := goodBlocks_tw G 𝔤 fun i => s i
  have πg := goodBlocks_tw G 𝔣 z
  obtain ⟨P, Pd, ε, L⟩ := WhittakerTypeLFactors.exists_LE hN hn (wt_good G.1 G.2 g w) (πg.wt G)
  obtain ⟨Λ, S⟩ := πg.wt G
  have lPd := (lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 S.a.1 L).2
  have i1 := fam_iso 𝔤 s iso
  have c1 := fun χ => (unitaryFlagCoordinates_eq_of_iso (good_th g) (rIso_th_of_rIso i1) χ).trans (whittakerModel_induced_reverse χ)
  have TΔ : ∀ i, SatisfiesTemperedBound (rπ (fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (s i)) i) (-s i.rev) := fun i => by
    exact (tempered_twist_squareIntegrableRep 𝔤 (fun i => s i) i.rev).du.rx _
  have Tz : ∀ j, SatisfiesTemperedBound (rπ (fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i)) j) (-(z j.rev).re) := fun j =>
    (tempered_twist_squareIntegrableRep 𝔣 z j.rev).du.rx _
  choose Q Qd q qd using exists_isReindexedLPolynomial_and_dual G Δg (goodBlocks_sq G 𝔣)
  choose _ Q2 _ q2 using exists_isReindexedLPolynomial_and_dual G Δg.rv πg.rv
  have q' : ∀ k j, IsReindexedLPolynomial (rπ (fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (s i)) k) (rπ (fun i => (AutomorphicComparison.squareIntegrableRep (𝔣.δ i)).tw (z i)) j) ψ
      (Ld.sh x.v (0 + -z j.rev) (Qd k.rev j.rev)) := fun k j => localFactor_reindex _ _ (by
    have := (qd k.rev j.rev).tw G (Red.good_dual₂ (Δg _).1) (Red.good_dual₂ (AutomorphicComparison.sq_good _)) 0 (-z j.rev)
    rwa [tw_zero, ← Red.du_tw_eq_tw_neg] at this)
  obtain ⟨R, hR⟩ := ub j31 G hN hn Δg.rv πg.rv TΔ Tz q' q2 ((LL_congr_of_Wh_eq c1 whittakerModel_induced_reverse).1 lPd)
  have sa' : Antitone fun i : Fin 𝔤.β.r => -s i.rev := fun i j e => neg_le_neg (sa (Fin.rev_le_rev.2 e))
  have e' : ∀ j, (l j).Pd = ∏ k : Fin 𝔤.β.r, Qd k.rev j := fun j => by
    have hm := card_B j
    have g' : (reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ j))).Good := Lc.good_reidx _ (AutomorphicComparison.sq_good _)
    have : Nonempty (𝔣.β.B j) := Fintype.card_pos_iff.1 hm
    have π1g : HasIrreducibleGenericBlocks (fun j' => reidx (Ld.e1 hm j') (reindexToFin (AutomorphicComparison.squareIntegrableRep (𝔣.δ j)))) ψ := fun _ =>
      ⟨Lc.good_reidx _ g', generic_fin_reindex _ (.refl _) (by rw [reindex_refl_rep]; exact gen_sq G _)⟩
    have o1 := Ld.one_iso hm g'
    have go := AutomorphicRepresentationsGL.CM.good_iso o1 g'
    have := inducedLFactorMultiplicative_of_gamma j31 G _ N _ (rv 𝔤.β) (rv (Ld.β1 hm)) _ _ (fun i => -s i.rev) (fun _ => -0) (fun k _ => Qd k.rev j) _ rfl hN hm
      Δg.rv π1g.rv sa' antitone_const TΔ (fun _ => (((tempered_squareIntegrableRep _).rx _).rx _).du.rx _)
      (fun k j' => localFactor_reindex _ _ (by
        have := localFactor_reindex (.refl _) ((Ld.e1 hm j'.rev).trans (Fintype.equivFin _).symm) (qd k.rev j)
        exact this))
      ((LL_congr_of_Wh_eq c1 fun χ => (unitaryFlagCoordinates_eq_of_iso (good_th go) (rIso_th_of_rIso o1) χ).symm.trans (whittakerModel_induced_reverse χ)).1
        (lPolynomial_of_lEpsilonFactors G.1 G.2 g.1 g'.1 (hl j)).2)
    rw [this]
    exact Finset.prod_congr rfl fun k _ => Fin.prod_univ_one _
  refine ⟨Pd, R, lPd, fun t => ?_⟩
  have f : evq x.v (∏ k : Fin (rv 𝔤.β).r, ∏ j : Fin (rv 𝔣.β).r, Ld.sh x.v (0 + -z j.rev) (Qd k.rev j.rev)) t = ∏ j, evq x.v (l j).Pd (t - z j) := by
    simp only [e', evq, eval_prod]
    rw [Finset.prod_comm, ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
    refine (Ld.evalQPowNeg_shift _ _ _).trans ?_
    simp [evq, sub_eq_add_neg]
  rw [← f, hR]
  simp [evq]
theorem jpL (G : GoodPsi x ψ) (hN : n < N) (hn : 0 < n) {ρ : Rp (GG N x.v)} (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ)
    (𝔣 : SymplecticTransfer.Fam n x.v) (z : 𝔣.Z) {Pd} (L : WhittakerTypeLFactors.LL (th ρ) (th (Sig 𝔣 z)) ψ Pd)
    {A} (hA : A ∈ Wh (th ρ) ψ⁻¹) {B} (hB : B ∈ 𝔣.FamilyWhittakerModel ψ z) :
    (fun h => A (MirabolicRankinSelberg.emb hN.le h) * B (SymplecticTransfer.dSign n _ * SymplecticTransfer.starGL h)) ∈
      EntireIntegralFunctions (((N : ℂ) + n) / 2 - n) fun s => evq x.v Pd s := by
  induction hB using Submodule.span_induction with
  | zero => convert Submodule.zero_mem _ using 1; funext h; simp
  | add a b _ _ h h' => convert add_mem h h' using 1; funext h; simp [mul_add]
  | smul r a _ h => convert Submodule.smul_mem _ r h using 1; funext h; simp [mul_left_comm]
  | mem B hB =>
  obtain ⟨Λ, a, ξ, hξ, rfl⟩ := hB
  have E := Lc.induced_twist_zero_eq (fun i => AutomorphicComparison.squareIntegrableRep (𝔣.δ i)) z
  have b1 : (fun g => Λ (SymplecticTransfer.rt g ξ)) ∈ Wh (Sig 𝔣 z) ψ :=
    ⟨Λ ∘ₗ Submodule.subtype _, fun u hu y => a u hu y.1 (E.le y.2), ⟨ξ, E.ge hξ⟩, rfl⟩
  have b2 : (fun h => Λ (SymplecticTransfer.rt (SymplecticTransfer.dSign n _ * SymplecticTransfer.starGL h) ξ)) ∈ Wh (th (Sig 𝔣 z)) ψ⁻¹⁻¹ := by
    obtain ⟨Λ', a', y, e'⟩ := whittakerModel_signDiagonal_mem_inv b1
    exact ⟨Λ', Ld.whittakerFunctional_transposeInverse_iff.2 a', y, funext fun h => congrFun e' _⟩
  obtain ⟨_, S⟩ := (wt_good G.1 G.2 g w).th.flip
  obtain ⟨_, S'⟩ := ((goodBlocks_tw G 𝔣 z).wt G).th.flip.flip
  have L' := LL_inv_character_iff.2 L
  rw [WhittakerTypeLFactors.LL, min_eq_right hN.le, ← setOf_PsiJ_eq_FK_of_lt S.c S.c1 S.a.1 hN] at L'
  obtain ⟨q, lq, x0, hq⟩ := L'.2.1 _ ⟨_, hA, _, b2, rfl⟩
  rw [rankinSelbergIntegral_zero_eq_zetaIntegral _ hN.le] at hq
  have cv : Cv fun h => A (MirabolicRankinSelberg.emb hN.le h) * Λ (SymplecticTransfer.rt (SymplecticTransfer.dSign n _ * SymplecticTransfer.starGL h) ξ) := by
    obtain ⟨y, rfl⟩ := S.wh.1 hA
    obtain ⟨y', e'⟩ := S'.wh.1 b2
    have := convergent_f0 S S' hN (y, y')
    unfold MirabolicRankinSelberg.f0 at this
    rwa [← e'] at this
  refine ⟨cv.1, q, (LocalFactorsTheory.laurentEntire _ _ (SymplecticTransfer.one_lt_residueCard₇ _) lq).1,
    ((cv.int _).and ((cv.rt (((N : ℂ) + n) / 2 - n)).and (MirabolicRankinSelberg.ev_lR.2 ⟨x0, hq⟩))).mono fun s ⟨a, b, c⟩ => ⟨a, ?_⟩⟩
  rw [← b, c]; rfl
theorem differentiable_eval_qpow (P : ℂ[X]) : Differentiable ℂ fun s => evq x.v P s :=
  P.differentiable.comp (Differentiable.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ x.v).ne')))
theorem jp (G : GoodPsi x ψ) (hN : n < N) (hn : 0 < n) {ρ : Rp (GG N x.v)} (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ) {θ}
    (hF : UnitaryLift.FamBd ρ θ) (𝔣 : SymplecticTransfer.Fam n x.v) (z : 𝔣.Z) (l : Fin 𝔣.β.r → SymplecticTransfer.LF)
    (hl : ∀ j, UnitaryLift.IsRankinSelbergLocalFactor ρ ψ (𝔣.δ j) (l j)) {A} (hA : A ∈ Wh (th ρ) ψ⁻¹) {B} (hB : B ∈ 𝔣.FamilyWhittakerModel ψ z) :
    (fun h => A (MirabolicRankinSelberg.emb hN.le h) * B (SymplecticTransfer.dSign n _ * SymplecticTransfer.starGL h)) ∈
      EntireIntegralFunctions (((N : ℂ) + n) / 2 - n) fun s => ∏ j, evq x.v (l j).Pd (s - z j) := by
  obtain ⟨Pd, R, L, e⟩ := exists_dual_factor_dvd_prod G (hn.trans hN) hn g w hF 𝔣 z l hl
  have := mem_jacquetSpace_mul_entire (jpL G hN hn g w 𝔣 z L hA hB) (differentiable_eval_qpow (x := x) R)
  rwa [show (fun s => ∏ j, evq x.v (l j).Pd (s - z j)) = fun s => evq x.v Pd s * evq x.v R s from funext e]
end CyclicBaseChange.JacquetIntegralLines
