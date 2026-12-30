import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.BinomialNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Estimates

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma

open Polynomial

universe u v

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
  [CharZero F] {L : Type v} [Field L] [Algebra F L] [IsAlgClosed L] [Algebra.IsAlgebraic F L]

theorem normal_of_algebraicallyClosed_algebraic : Normal F L :=
  normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩

theorem axLemma_spectralNorm_mul (a b : L) : spectralNorm F L (a * b) = spectralNorm F L a * spectralNorm F L b :=
  spectralAlgNorm_mul a b

theorem axLemma_spectralNorm_neg (a : L) : spectralNorm F L (-a) = spectralNorm F L a :=
  spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic a)

theorem axLemma_spectralNorm_add_le_max (a b : L) :
    spectralNorm F L (a + b) ≤ max (spectralNorm F L a) (spectralNorm F L b) :=
  isNonarchimedean_spectralNorm a b

theorem axLemma_spectralNorm_sub_comm (a b : L) : spectralNorm F L (a - b) = spectralNorm F L (b - a) := by
  rw [← neg_sub, axLemma_spectralNorm_neg]

theorem axLemma_spectralNorm_multiset_prod (t : Multiset L) :
    spectralNorm F L t.prod = (t.map (spectralNorm F L)).prod := by
  induction t using Multiset.induction_on with
  | empty => simp [spectralNorm_one]
  | cons a t ih => rw [Multiset.prod_cons, axLemma_spectralNorm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

theorem hasseDeriv_map_algebraMap (f : F[X]) (q : ℕ) :
    hasseDeriv q (f.map (algebraMap F L)) = (hasseDeriv q f).map (algebraMap F L) := by
  ext i
  simp [hasseDeriv_coeff, coeff_map]

theorem ax_exists_root_hasseDeriv_minpoly (x : L) {q : ℕ} (hq : q < (minpoly F x).natDegree) {ε : ℝ}
    (hε : ∀ τ : L ≃ₐ[F] L, spectralNorm F L (τ x - x) ≤ ε) :
    ∃ z : L, aeval z (hasseDeriv q (minpoly F x)) = 0 ∧
      ‖(Nat.choose (minpoly F x).natDegree q : F)‖ *
        spectralNorm F L (x - z) ^ ((minpoly F x).natDegree - q) ≤
        ε ^ ((minpoly F x).natDegree - q) := by
  classical
  have hN := normal_of_algebraicallyClosed_algebraic (F := F) (L := L)
  set f := minpoly F x with hf
  set n := f.natDegree with hn
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hmon : f.Monic := minpoly.monic hint
  have hε0 : 0 ≤ ε := by
    have := hε (AlgEquiv.refl)
    simpa [spectralNorm_zero] using this
  set fL := f.map (algebraMap F L) with hfL
  have hmonL : fL.Monic := hmon.map _
  have hdegL : fL.natDegree = n := natDegree_map _
  have hcardL : Multiset.card fL.roots = fL.natDegree := IsAlgClosed.card_roots_eq_natDegree
  set r := fL.roots with hr
  have hprod : (r.map fun a => X - C a).prod = fL :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonL hcardL
  have hroots : ∀ a ∈ r, spectralNorm F L (a - x) ≤ ε := by
    intro a ha
    rw [hr, mem_roots_map hmon.ne_zero] at ha
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := F) (Algebra.IsAlgebraic.isAlgebraic x)
      (x := a) (y := x) (by rw [aeval_def]; exact ha)
    rw [← hσ]; exact hε σ
  have htay : taylor x fL = ((r.map fun a => a - x).map fun b => X - C b).prod := by
    conv_lhs => rw [← hprod]
    rw [show (taylor x) ((r.map fun a => X - C a).prod) =
        (taylorAlgHom x) ((r.map fun a => X - C a).prod) by simp,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp only [Function.comp_apply, map_sub]
    change (taylor x) X - (taylor x) (C a) = _
    rw [taylor_X, taylor_C]
    ring
  have hcoef : spectralNorm F L ((taylor x fL).coeff q) ≤ ε ^ (n - q) := by
    rw [htay]
    have := norm_coeff_prod_X_sub_C_le_pow (spectralNorm F L) spectralNorm_zero spectralNorm_one.le axLemma_spectralNorm_neg
      (fun a b => (axLemma_spectralNorm_mul a b).le) axLemma_spectralNorm_add_le_max spectralNorm_nonneg hε0
      (r.map fun a => a - x) (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
        exact hroots a ha) q
    rwa [Multiset.card_map, hr, hcardL, hdegL] at this
  set h := hasseDeriv q f with hh
  have hhdeg : h.natDegree = n - q := natDegree_hasseDeriv f q
  have hhlead : h.leadingCoeff = (Nat.choose n q : F) := by
    rw [leadingCoeff, hhdeg, hh, hasseDeriv_coeff, Nat.sub_add_cancel hq.le]
    have : f.coeff n = 1 := hmon.coeff_natDegree
    rw [this, mul_one]
  have hch0 : (Nat.choose n q : F) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hq.le).ne'
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hhlead; exact hch0 hhlead.symm
  set hL := h.map (algebraMap F L) with hhL
  have hLdeg : hL.natDegree = n - q := by rw [hhL, natDegree_map, hhdeg]
  have hLlead : hL.leadingCoeff = algebraMap F L (Nat.choose n q : F) := by
    rw [hhL, leadingCoeff_map, hhlead]
  have hLcard : Multiset.card hL.roots = hL.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hLprod : C hL.leadingCoeff * (hL.roots.map fun a => X - C a).prod = hL :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C hLcard
  have heval : hL.eval x = (taylor x fL).coeff q := by
    rw [taylor_coeff, hfL, hasseDeriv_map_algebraMap]
  have heval2 : spectralNorm F L (hL.eval x) =
      ‖(Nat.choose n q : F)‖ * (hL.roots.map fun z => spectralNorm F L (x - z)).prod := by
    conv_lhs => rw [← hLprod]
    rw [eval_mul, eval_C, eval_multiset_prod, axLemma_spectralNorm_mul, hLlead, spectralNorm_extends,
      axLemma_spectralNorm_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hne : hL.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    have := hLcard
    rw [h0, Multiset.card_zero, hLdeg] at this
    omega
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ (fun z => spectralNorm F L (x - z)) hne
  rw [Multiset.mem_toFinset] at hz
  refine ⟨z, ?_, ?_⟩
  · rw [mem_roots (by rw [hhL]; exact (Polynomial.map_ne_zero hh0)), IsRoot, hhL, eval_map,
      ← aeval_def] at hz
    exact hz
  · have hpc := pow_card_le_multiset_prod_map hL.roots (fun z => spectralNorm F L (x - z))
      (spectralNorm_nonneg _) (fun w hw => hmin w (Multiset.mem_toFinset.2 hw))
    rw [hLcard, hLdeg] at hpc
    calc ‖(Nat.choose n q : F)‖ * spectralNorm F L (x - z) ^ (n - q)
        ≤ ‖(Nat.choose n q : F)‖ * (hL.roots.map fun z => spectralNorm F L (x - z)).prod :=
          mul_le_mul_of_nonneg_left hpc (norm_nonneg _)
      _ = spectralNorm F L (hL.eval x) := heval2.symm
      _ ≤ ε ^ (n - q) := by rw [heval]; exact hcoef

end AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma
