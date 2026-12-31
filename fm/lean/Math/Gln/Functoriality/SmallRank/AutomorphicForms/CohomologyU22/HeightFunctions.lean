import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Duality
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConditionalContinuation
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.UnimodularityFromLattice
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SmoothExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.SplitPairComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.EvenRankIsobaricSums
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.LatticeDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.ExpansionComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.QuotientDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.HarmonicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BelowMiddleDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.FixedPointsInvolution
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.TwistedOrbitalIntegrals
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
section
open NumberField Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LinePlaneHeights
open TwistedTraceFormula.C
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev SubspaceOfFourSpace (E : Type) [Field E] := Submodule E (Fin 4 → E)
structure Ok (D : SubspaceOfFourSpace E → ℝ) : Prop where
  bot : D ⊥ = 0
  sub : ∀ W W', D W + D W' ≤ D (W ⊓ W') + D (W ⊔ W')
  fin : ∀ (k : ℕ) (c : ℝ), {W : SubspaceOfFourSpace E | finrank E W = k ∧ c ≤ D W}.Finite
  dual : ∀ W, D (antidiagonalPerp W) = D W
def A2 (D : SubspaceOfFourSpace E → ℝ) (L : SubspaceOfFourSpace E) : ℝ := sSup (D '' {U | L ≤ U ∧ finrank E U = 2})
def A1 (D : SubspaceOfFourSpace E → ℝ) (W : SubspaceOfFourSpace E) : ℝ := sSup (D '' {U | U ≤ W ∧ finrank E U = 1})
def F0 (D : SubspaceOfFourSpace E → ℝ) (L : SubspaceOfFourSpace E) : ℝ := min (D L) (2 * D L - A2 D L)
def F1 (D : SubspaceOfFourSpace E → ℝ) (W : SubspaceOfFourSpace E) : ℝ := min (D W / 2) (D W - A1 D W)
variable {D : SubspaceOfFourSpace E → ℝ}
theorem bdd (h : Ok D) (k : ℕ) (S : Set (SubspaceOfFourSpace E)) (hS : ∀ U ∈ S, finrank E U = k) : BddAbove (D '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨U0, hU0⟩
  · simp
  obtain ⟨M, hM⟩ := ((h.fin k (D U0)).image D).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  rcases le_total (D U0) (D U) with e | e
  · exact hM ⟨U, ⟨hS U hU, e⟩, rfl⟩
  · exact e.trans (hM ⟨U0, ⟨hS U0 hU0, le_rfl⟩, rfl⟩)
theorem le_A2 (h : Ok D) {L U : SubspaceOfFourSpace E} (hL : L ≤ U) (hU : finrank E U = 2) : D U ≤ A2 D L :=
  le_csSup (bdd h 2 _ fun _ x => x.2) ⟨U, ⟨hL, hU⟩, rfl⟩
theorem le_A1 (h : Ok D) {W U : SubspaceOfFourSpace E} (hL : U ≤ W) (hU : finrank E U = 1) : D U ≤ A1 D W :=
  le_csSup (bdd h 1 _ fun _ x => x.2) ⟨U, ⟨hL, hU⟩, rfl⟩
theorem F0_pos (h : Ok D) {L : SubspaceOfFourSpace E} (p : 0 < F0 D L) : 0 < D L ∧ ∀ U, L ≤ U → finrank E U = 2 → D U < 2 * D L := by
  have := lt_min_iff.1 p
  exact ⟨this.1, fun U a b => by linarith [le_A2 h a b, this.2]⟩
theorem F1_pos (h : Ok D) {W : SubspaceOfFourSpace E} (p : 0 < F1 D W) : 0 < D W ∧ ∀ U, U ≤ W → finrank E U = 1 → D U < D W := by
  have := lt_min_iff.1 p
  exact ⟨by linarith [this.1], fun U a b => by linarith [le_A1 h a b, this.2]⟩
theorem F0_le {L : SubspaceOfFourSpace E} : F0 D L ≤ D L := min_le_left _ _
theorem F1_le {L : SubspaceOfFourSpace E} : F1 D L ≤ D L / 2 := min_le_left _ _
theorem F0_mono {D' : SubspaceOfFourSpace E → ℝ} (h : Ok D) {L : SubspaceOfFourSpace E} (s r : ℝ) (hs : D L + s ≤ D' L)
    (hne : ∃ U, L ≤ U ∧ finrank E U = 2) (hr : ∀ U, L ≤ U → finrank E U = 2 → D' U ≤ D U + r) :
    F0 D L + min s (2 * s - r) ≤ F0 D' L := by
  have e : A2 D' L ≤ A2 D L + r := by
    refine csSup_le ?_ ?_
    · obtain ⟨U, a, b⟩ := hne; exact ⟨_, U, ⟨a, b⟩, rfl⟩
    · rintro _ ⟨U, ⟨a, b⟩, rfl⟩; linarith [hr U a b, le_A2 h a b]
  refine le_min ?_ ?_
  · linarith [min_le_left s (2 * s - r), (F0_le : F0 D L ≤ D L)]
  · have : F0 D L ≤ 2 * D L - A2 D L := min_le_right _ _
    linarith [min_le_right s (2 * s - r)]
theorem F1_mono {D' : SubspaceOfFourSpace E → ℝ} (h : Ok D) {W : SubspaceOfFourSpace E} (s r : ℝ) (hs : D W + s ≤ D' W)
    (hne : ∃ U, U ≤ W ∧ finrank E U = 1) (hr : ∀ U, U ≤ W → finrank E U = 1 → D' U ≤ D U + r) :
    F1 D W + min (s / 2) (s - r) ≤ F1 D' W := by
  have e : A1 D' W ≤ A1 D W + r := by
    refine csSup_le ?_ ?_
    · obtain ⟨U, a, b⟩ := hne; exact ⟨_, U, ⟨a, b⟩, rfl⟩
    · rintro _ ⟨U, ⟨a, b⟩, rfl⟩; linarith [hr U a b, le_A1 h a b]
  refine le_min ?_ ?_
  · linarith [min_le_left (s / 2) (s - r), (F1_le : F1 D W ≤ D W / 2)]
  · have : F1 D W ≤ D W - A1 D W := min_le_right _ _
    linarith [min_le_right (s / 2) (s - r)]
theorem F0_map (e : (Fin 4 → E) ≃ₗ[E] (Fin 4 → E)) (L : SubspaceOfFourSpace E) :
    F0 (fun U => D (U.map e.toLinearMap)) L = F0 D (L.map e.toLinearMap) := by
  have : A2 (fun U => D (U.map e.toLinearMap)) L = A2 D (L.map e.toLinearMap) := by
    unfold A2; congr 1; ext y; constructor
    · rintro ⟨U, ⟨a, b⟩, rfl⟩
      exact ⟨_, ⟨Submodule.map_mono a, (LinearEquiv.finrank_map_eq e U).trans b⟩, rfl⟩
    · rintro ⟨U, ⟨a, b⟩, rfl⟩
      refine ⟨U.map e.symm.toLinearMap, ⟨?_, (LinearEquiv.finrank_map_eq e.symm U).trans b⟩, ?_⟩
      · intro x hx
        exact ⟨e x, a ⟨x, hx, rfl⟩, by simp⟩
      · show D ((U.map e.symm.toLinearMap).map e.toLinearMap) = D U
        congr 1; ext x; simp [Submodule.mem_map]
  simp only [F0, this]
theorem F1_map (e : (Fin 4 → E) ≃ₗ[E] (Fin 4 → E)) (L : SubspaceOfFourSpace E) :
    F1 (fun U => D (U.map e.toLinearMap)) L = F1 D (L.map e.toLinearMap) := by
  have : A1 (fun U => D (U.map e.toLinearMap)) L = A1 D (L.map e.toLinearMap) := by
    unfold A1; congr 1; ext y; constructor
    · rintro ⟨U, ⟨a, b⟩, rfl⟩
      exact ⟨_, ⟨Submodule.map_mono a, (LinearEquiv.finrank_map_eq e U).trans b⟩, rfl⟩
    · rintro ⟨U, ⟨a, b⟩, rfl⟩
      refine ⟨U.map e.symm.toLinearMap, ⟨?_, (LinearEquiv.finrank_map_eq e.symm U).trans b⟩, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := a hx
        simpa using hy
      · show D ((U.map e.symm.toLinearMap).map e.toLinearMap) = D U
        congr 1; ext x; simp [Submodule.mem_map]
  simp only [F1, this]
theorem perp_sup (A B : SubspaceOfFourSpace E) : antidiagonalPerp (A ⊔ B) = antidiagonalPerp A ⊓ antidiagonalPerp B := by
  refine le_antisymm (le_inf (AntidiagonalForm.antidiagonalPerp_antitone le_sup_left) (AntidiagonalForm.antidiagonalPerp_antitone le_sup_right)) ?_
  rintro v ⟨ha, hb⟩ w hw
  obtain ⟨a, ma, b, mb, rfl⟩ := Submodule.mem_sup.1 hw
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha a ma, hb b mb, add_zero]
theorem fr4 : finrank E (Fin 4 → E) = 4 := by simp
theorem le_fr (U : SubspaceOfFourSpace E) : finrank E U ≤ 4 := (Submodule.finrank_le U).trans_eq fr4
theorem eq_of (A B : SubspaceOfFourSpace E) (h : A ≤ B) (e : finrank E B ≤ finrank E A) : A = B :=
  Submodule.eq_of_le_of_finrank_le h e
theorem le_of_finrank_eq_one_of_inf_ne_bot {l m : SubspaceOfFourSpace E} (hl : finrank E l = 1) (h : l ⊓ m ≠ ⊥) : l ≤ m := by
  have h1 : finrank E ↥(l ⊓ m) ≠ 0 := fun e => h (Submodule.finrank_eq_zero.1 e)
  have := eq_of (l ⊓ m) l inf_le_left (by omega)
  exact this ▸ inf_le_right
theorem sup_inf_fr (A B : SubspaceOfFourSpace E) : finrank E ↥(A ⊔ B) + finrank E ↥(A ⊓ B) = finrank E A + finrank E B :=
  Submodule.finrank_sup_add_finrank_inf_eq A B
theorem u0 (h : Ok D) {l l' : SubspaceOfFourSpace E} (r : finrank E l = 1) (r' : finrank E l' = 1)
    (p : 0 < F0 D l) (p' : 0 < F0 D l') : l = l' := by
  by_contra ne
  have i : l ⊓ l' = ⊥ := by
    by_contra hb
    exact ne (eq_of _ _ (le_of_finrank_eq_one_of_inf_ne_bot r hb) (by omega))
  have s := sup_inf_fr l l'
  rw [i, finrank_bot, r, r'] at s
  have a := (F0_pos h p).2 (l ⊔ l') le_sup_left s
  have b := (F0_pos h p').2 (l ⊔ l') le_sup_right s
  have c := h.sub l l'
  rw [i, h.bot] at c
  linarith
theorem u1 (h : Ok D) {W W' : SubspaceOfFourSpace E} (r : finrank E W = 2) (r' : finrank E W' = 2) (q : antidiagonalPerp W = W) (q' : antidiagonalPerp W' = W')
    (p : 0 < F1 D W) (p' : 0 < F1 D W') : W = W' := by
  by_contra ne
  have P := AntidiagonalForm.finrank_antidiagonalPerp_add_finrank (W ⊔ W')
  rw [perp_sup, q, q', fr4] at P
  have s := sup_inf_fr W W'
  have d := h.dual (W ⊔ W')
  rw [perp_sup, q, q'] at d
  have c := h.sub W W'
  have a := F1_pos h p
  have b := F1_pos h p'
  have lt : finrank E ↥(W ⊓ W') < 2 := by
    by_contra hh
    have : W ⊓ W' = W := eq_of _ _ inf_le_left (by omega)
    have : W ⊓ W' = W' := eq_of _ _ inf_le_right (by omega)
    exact ne (by simp_all)
  rcases Nat.lt_or_ge (finrank E ↥(W ⊓ W')) 1 with z | z
  · have : W ⊓ W' = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [this, h.bot] at d c
    linarith [a.1, b.1]
  · have e1 : finrank E ↥(W ⊓ W') = 1 := by omega
    have := a.2 _ inf_le_left e1
    have := b.2 _ inf_le_right e1
    linarith
theorem cW (h : Ok D) {l W : SubspaceOfFourSpace E} (r : finrank E l = 1) (rW : finrank E W = 2) (q : antidiagonalPerp W = W)
    (p : 0 < F0 D l) (p' : 0 < F1 D W) : l ≤ W := by
  by_contra ne
  have a := F0_pos h p
  have b := F1_pos h p'
  have Pr := AntidiagonalForm.finrank_antidiagonalPerp_add_finrank l
  rw [fr4, r] at Pr
  have nW : ¬ W ≤ antidiagonalPerp l := fun e => ne (by
    have := AntidiagonalForm.antidiagonalPerp_antitone e
    rwa [q, AntidiagonalForm.antidiagonalPerp_antidiagonalPerp] at this)
  have s1 := sup_inf_fr W (antidiagonalPerp l)
  have f1 := le_fr (W ⊔ antidiagonalPerp l)
  have hm : finrank E ↥(W ⊓ antidiagonalPerp l) = 1 := by
    have : finrank E ↥(W ⊓ antidiagonalPerp l) ≠ 2 := fun e => nW (by
      have := eq_of (W ⊓ antidiagonalPerp l) W inf_le_left (by omega)
      exact this ▸ inf_le_right)
    have := Submodule.finrank_mono (inf_le_left : W ⊓ antidiagonalPerp l ≤ W)
    omega
  obtain ⟨m, hmd⟩ : ∃ m, m = W ⊓ antidiagonalPerp l := ⟨_, rfl⟩
  rw [← hmd] at hm
  have mW : m ≤ W := hmd ▸ inf_le_left
  have d1 := b.2 m mW hm
  have d2 : D (W ⊔ l) = D m := by
    rw [← h.dual (W ⊔ l), perp_sup, q, hmd]
  have i : l ⊓ m = ⊥ := by
    by_contra hb
    exact ne ((le_of_finrank_eq_one_of_inf_ne_bot r hb).trans mW)
  have s2 := sup_inf_fr l m
  rw [i, finrank_bot, r, hm] at s2
  have c1 := h.sub l m
  rw [i, h.bot] at c1
  have c2 := h.sub W (l ⊔ m)
  have e1 : W ⊔ (l ⊔ m) = W ⊔ l := by
    rw [sup_comm l m, ← sup_assoc, sup_eq_left.2 mW]
  have e2 : W ⊓ (l ⊔ m) = m := by
    symm
    have h2 : finrank E ↥(W ⊓ (l ⊔ m)) ≠ 2 := fun e => ne (by
      have := eq_of (W ⊓ (l ⊔ m)) (l ⊔ m) inf_le_right (by omega)
      exact (le_sup_left.trans this.ge).trans inf_le_left)
    have := Submodule.finrank_mono (inf_le_right : W ⊓ (l ⊔ m) ≤ l ⊔ m)
    exact eq_of _ _ (le_inf mW le_sup_right) (by omega)
  rw [e1, e2, d2] at c2
  linarith [a.1]
end LinePlaneHeights
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DiagonalDegreeBounds
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N k : ℕ}
theorem det_submatrix_diagonal_mul (A : Matrix (Fin N) (Fin k) ℂ) (σ : Fin N → ℝ) (s : Fin k → Fin N) :
    (((diagonal fun i => (σ i : ℂ)) * A).submatrix s id).det = ((∏ j, σ (s j) : ℝ) : ℂ) * (A.submatrix s id).det := by
  have e : ((diagonal fun i => (σ i : ℂ)) * A).submatrix s id = (diagonal fun j => (σ (s j) : ℂ)) * A.submatrix s id := by
    ext i j; simp [diagonal_mul]
  rw [e, det_mul, det_diagonal]; simp
theorem norm_sq_det_submatrix_diagonal_mul (A : Matrix (Fin N) (Fin k) ℂ) (σ : Fin N → ℝ) (s : Fin k → Fin N) :
    ‖(((diagonal fun i => (σ i : ℂ)) * A).submatrix s id).det‖ ^ 2 = (∏ j, σ (s j)) ^ 2 * ‖(A.submatrix s id).det‖ ^ 2 := by
  rw [det_submatrix_diagonal_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem mul_gramDet_le_gramDet_diagonal_mul (A : Matrix (Fin N) (Fin k) ℂ) (σ : Fin N → ℝ) (c : ℝ)
    (h : ∀ s, (A.submatrix s id).det ≠ 0 → c ≤ (∏ j, σ (s j)) ^ 2) :
    c * auxiliaryConstruction₅ A ≤ auxiliaryConstruction₅ ((diagonal fun i => (σ i : ℂ)) * A) := by
  unfold auxiliaryConstruction₅
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [norm_sq_det_submatrix_diagonal_mul]
  by_cases z : (A.submatrix s id).det = 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_right (h s z) (by positivity)
theorem gramDet_diagonal_mul_le (A : Matrix (Fin N) (Fin k) ℂ) (σ : Fin N → ℝ) (c : ℝ)
    (h : ∀ s, (A.submatrix s id).det ≠ 0 → (∏ j, σ (s j)) ^ 2 ≤ c) :
    auxiliaryConstruction₅ ((diagonal fun i => (σ i : ℂ)) * A) ≤ c * auxiliaryConstruction₅ A := by
  unfold auxiliaryConstruction₅
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [norm_sq_det_submatrix_diagonal_mul]
  by_cases z : (A.submatrix s id).det = 0
  · simp [z]
  · exact mul_le_mul_of_nonneg_right (h s z) (by positivity)
theorem prod_exp (τ : Fin N → ℝ) (s : Fin k → Fin N) :
    (∏ j, Real.exp (-τ (s j))) ^ 2 = Real.exp (-2 * ∑ j, τ (s j)) := by
  rw [← Real.exp_sum, ← Real.exp_nat_mul]
  congr 1; simp [Finset.sum_neg_distrib]
structure IsArchimedeanTorusElement (a : AutomorphicRepresentationsGL.GA E (Fin N)) (τ : Fin N → ℝ) : Prop where
  fin : a.2 = 1
  inf : ∀ w, ((a.1.2 w)⁻¹).val = diagonal fun i => ((Real.exp (-τ i) : ℝ) : ℂ)
theorem degB_eq (x : AutomorphicRepresentationsGL.GA E (Fin N)) (B : Matrix (Fin N) (Fin k) E) :
    degB x B = -(∑ w : AutomorphicRepresentationsGL.CP E, Real.log (auxiliaryConstruction₅ (((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w)))) -
      ∑ᶠ v : AdelicSymplecticBasics.Pl E, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) B) := by
  have : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨FundamentalDomainFolding.no_real⟩
  simp [degB, nuC_eq_gramDet]
theorem mul_w (x a : AutomorphicRepresentationsGL.GA E (Fin N)) (w) (B : Matrix (Fin N) (Fin N) ℂ) {C : Matrix (Fin N) (Fin k) ℂ} :
    (((x * a).1.2 w)⁻¹).val * C = ((a.1.2 w)⁻¹).val * (((x.1.2 w)⁻¹).val * C) := by
  show ((x.1.2 w * a.1.2 w)⁻¹).val * C = _
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
theorem degB_mul_torus_le {x a : AutomorphicRepresentationsGL.GA E (Fin N)} {τ : Fin N → ℝ} (h : IsArchimedeanTorusElement a τ) {B : Matrix (Fin N) (Fin k) E} (hB : HasNonzeroMaximalMinor B) (m : ℝ)
    (hm : ∀ s : Fin k → Fin N, Function.Injective s → ∑ j, τ (s j) ≤ m) :
    degB (x * a) B ≤ degB x B + 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) * m := by
  rw [degB_eq, degB_eq]
  have f : (x * a).2 = x.2 := by show x.2 * a.2 = _; rw [h.fin, mul_one]
  rw [f]
  have key : ∀ w : AutomorphicRepresentationsGL.CP E, Real.log (auxiliaryConstruction₅ (((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w))) - 2 * m ≤
      Real.log (auxiliaryConstruction₅ ((((x * a).1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w))) := fun w => by
    have p := MinorNorms.gramDet_inv_mul_pos (x.1.2 w) (B.map (AutomorphicRepresentationsGL.coE w)) (nz_map _ hB)
    rw [mul_w x a w 1, h.inf]
    have l := mul_gramDet_le_gramDet_diagonal_mul (((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w)) (fun i => Real.exp (-τ i)) (Real.exp (-2 * m)) (fun s hs => by
      rw [prod_exp]
      refine Real.exp_le_exp.2 ?_
      have : Function.Injective s := fun i j e => by
        by_contra ne
        exact hs (det_zero_of_row_eq ne (by ext; simp [e]))
      linarith [hm s this])
    have := Real.log_le_log (by positivity) l
    rw [Real.log_mul (Real.exp_pos _).ne' p.ne', Real.log_exp] at this
    linarith
  have := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => key w
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith
theorem le_degB_mul_torus {x a : AutomorphicRepresentationsGL.GA E (Fin N)} {τ : Fin N → ℝ} (h : IsArchimedeanTorusElement a τ) {B : Matrix (Fin N) (Fin k) E} (hB : HasNonzeroMaximalMinor B) (m : ℝ)
    (hm : ∀ w s, ((((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w)).submatrix s id).det ≠ 0 → m ≤ ∑ j, τ (s j)) :
    degB x B + 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) * m ≤ degB (x * a) B := by
  rw [degB_eq, degB_eq]
  have f : (x * a).2 = x.2 := by show x.2 * a.2 = _; rw [h.fin, mul_one]
  rw [f]
  have key : ∀ w : AutomorphicRepresentationsGL.CP E, Real.log (auxiliaryConstruction₅ ((((x * a).1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w))) ≤
      Real.log (auxiliaryConstruction₅ (((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w))) - 2 * m := fun w => by
    have p := MinorNorms.gramDet_inv_mul_pos (x.1.2 w) (B.map (AutomorphicRepresentationsGL.coE w)) (nz_map _ hB)
    have p' := MinorNorms.gramDet_inv_mul_pos ((x * a).1.2 w) (B.map (AutomorphicRepresentationsGL.coE w)) (nz_map _ hB)
    rw [mul_w x a w 1, h.inf] at p' ⊢
    have l := gramDet_diagonal_mul_le (((x.1.2 w)⁻¹).val * B.map (AutomorphicRepresentationsGL.coE w)) (fun i => Real.exp (-τ i)) (Real.exp (-2 * m)) (fun s hs => by
      rw [prod_exp]
      refine Real.exp_le_exp.2 ?_
      linarith [hm w s hs])
    have := Real.log_le_log p' l
    rw [Real.log_mul (Real.exp_pos _).ne' p.ne', Real.log_exp] at this
    linarith
  have := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => key w
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith
end DiagonalDegreeBounds
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TorusDirectionDiagonal
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
abbrev ix : Fin 4 ≃ UnitaryLift.EvenUnitaryIndex 2 := ArithmeticGroupCohomology.ix4.symm
def UnitaryToAdelicGL4 : AdelicUnitaryGroupTwoTwo E →* TwistedTraceFormula.C.AdelicGeneralLinear E 4 where
  toFun x := tG (ArithmeticGroupCohomology.reindexGLFour x.1)
  map_one' := by
    refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_ <;> simp [tG]
  map_mul' x y := by
    refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_ <;> simp [tG]
theorem X_w (x : AdelicUnitaryGroupTwoTwo E) (w i j) : ((UnitaryToAdelicGL4 x).1.2 w).val i j = eC w (x.1.val (ix i) (ix j)) := rfl
theorem X_f (x : AdelicUnitaryGroupTwoTwo E) (i j) : ((UnitaryToAdelicGL4 x).2).val i j = (x.1.val (ix i) (ix j)).2 := rfl
theorem Xi_w (x : AdelicUnitaryGroupTwoTwo E) (w i j) : (((UnitaryToAdelicGL4 x).1.2 w)⁻¹).val i j = eC w ((x⁻¹).1.val (ix i) (ix j)) := by
  have : ((UnitaryToAdelicGL4 x).1.2 w)⁻¹ = (UnitaryToAdelicGL4 x⁻¹).1.2 w := by rw [map_inv]; rfl
  rw [this]; rfl
theorem S_conj (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AdeleRingProduct E)) (a b) :
    (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) * M * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E)) a b = M a.swap b.swap := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [mul_apply, UnitaryLift.EvenFormMatrix, Fintype.sum_sum_type, one_apply, fromBlocks]
theorem inv_ent (p : AdelicUnitaryGroupTwoTwo E) (a b) : (p⁻¹).1.val a b = star (p.1.val b.swap a.swap) := by
  have h : p.1.val * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) * p.1.valᴴ = UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) := p.2
  have e : p.1.val * (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) * p.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  have i1 : (p⁻¹).1.val * p.1.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul]; simp
  have e2 : (p⁻¹).1.val = UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) * p.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) := by
    calc (p⁻¹).1.val = (p⁻¹).1.val * (p.1.val * (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E) * p.1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E))) := by rw [e, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, i1, Matrix.one_mul]
  rw [e2, S_conj]; rfl
theorem ix_rev_eq_swap (i : Fin 4) : ix (Fin.rev i) = (ix i).swap := by
  fin_cases i <;> rfl
theorem st_gen {R : Type} [CommRing R] [StarRing R] (f : AdeleRingProduct E →+* R) (hf : ∀ z, f (star z) = star (f z)) (p : AdelicUnitaryGroupTwoTwo E) :
    UnitaryLift.stU (GeneralLinearGroup.map f (ArithmeticGroupCohomology.reindexGLFour p.1)) = GeneralLinearGroup.map f (ArithmeticGroupCohomology.reindexGLFour p.1) := by
  refine Units.ext ?_
  ext i j
  rw [UnitaryLift.outerInvolution_apply, ← map_inv, ← map_inv]
  have e1 : ((GeneralLinearGroup.map f (ArithmeticGroupCohomology.reindexGLFour (p⁻¹).1)).val j.rev i.rev) = f ((p⁻¹).1.val (ix j.rev) (ix i.rev)) := rfl
  have e2 : (GeneralLinearGroup.map f (ArithmeticGroupCohomology.reindexGLFour p.1)).val i j = f (p.1.val (ix i) (ix j)) := rfl
  show star ((GeneralLinearGroup.map f (ArithmeticGroupCohomology.reindexGLFour (p⁻¹).1)).val j.rev i.rev) = _
  rw [e1, e2, inv_ent, hf, star_star, ix_rev_eq_swap, ix_rev_eq_swap]
  simp
theorem involution_unitaryToAdelicGL4 (x : AdelicUnitaryGroupTwoTwo E) : thJ (UnitaryToAdelicGL4 x) = UnitaryToAdelicGL4 x := by
  rw [FundamentalDomainFolding.adelicInvolution_eq_revStarInv]
  refine Prod.ext (Prod.ext (funext fun w => (FundamentalDomainFolding.no_real w).elim) (funext fun w => ?_)) ?_
  · exact st_gen (eC w) (fun z => rfl) x
  · exact st_gen (RingHom.snd _ _) (fun z => rfl) x
theorem perp_bot : antidiagonalPerp (⊥ : SubspaceOfFourSpace E) = ⊤ := by
  ext v; simp [antidiagonalPerp]
theorem ok (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) (x : AdelicUnitaryGroupTwoTwo E) : Ok (deg (UnitaryToAdelicGL4 x)) := by
  have t : deg (UnitaryToAdelicGL4 x) ⊤ = 0 := by
    have := hd E 4 (UnitaryToAdelicGL4 x) ⊥
    rw [involution_unitaryToAdelicGL4, perp_bot, (h2 E 4 (UnitaryToAdelicGL4 x)).1] at this
    linarith
  refine ⟨(h2 E 4 (UnitaryToAdelicGL4 x)).1, (h2 E 4 (UnitaryToAdelicGL4 x)).2.1, (h2 E 4 (UnitaryToAdelicGL4 x)).2.2, fun W => ?_⟩
  have := hd E 4 (UnitaryToAdelicGL4 x) W
  rw [involution_unitaryToAdelicGL4, t, sub_zero] at this
  exact this
theorem rat_X {γ : AdelicUnitaryGroupTwoTwo E} {g : GL (UnitaryLift.EvenUnitaryIndex 2) E} (h : GeneralLinearGroup.map (φK E) g = γ.1) :
    UnitaryToAdelicGL4 γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (ArithmeticGroupCohomology.reindexGLFour g) := by
  show tG (ArithmeticGroupCohomology.reindexGLFour γ.1) = _
  rw [← h, ← LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (ArithmeticGroupCohomology.reindexGLFour g)), LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  congr 1
theorem dinv {N : ℕ} (g : GL (Fin N) ℂ) (f : Fin N → ℝ) (h : g.val = diagonal fun i => ((Real.exp (f i) : ℝ) : ℂ)) :
    (g⁻¹).val = diagonal fun i => ((Real.exp (-f i) : ℝ) : ℂ) := by
  have e : g.val * (diagonal fun i => ((Real.exp (-f i) : ℝ) : ℂ)) = 1 := by
    rw [h, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  calc (g⁻¹).val = (g⁻¹).val * (g.val * (diagonal fun i => ((Real.exp (-f i) : ℝ) : ℂ))) := by rw [e, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul]; simp
theorem eC_eA_eq_exp₃ (w : AutomorphicRepresentationsGL.CP E) (t : ℝ) : eC w (eA t) = ((Real.exp t : ℝ) : ℂ) := rfl
theorem isD (a : AdelicUnitaryGroupTwoTwo E) (τ : UnitaryLift.EvenUnitaryIndex 2 → ℝ) (h : a.1.val = diagonal fun i => eA (τ i)) : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) (τ ∘ ix) := by
  refine ⟨Units.ext ?_, fun w => dinv _ _ ?_⟩
  · ext i j
    rw [X_f, h]
    by_cases e : i = j
    · subst e; simp [eA]
    · have : ix i ≠ ix j := fun q => e (ix.injective q)
      simp [e]
  · ext i j
    rw [X_w, h]
    by_cases e : i = j
    · subst e; simp [eC_eA_eq_exp₃]
    · have : ix i ≠ ix j := fun q => e (ix.injective q)
      simp [e]
end TorusDirectionDiagonal
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace HeightInvariance₂
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds TorusDirectionDiagonal
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem nonempty_complexPlaces₂ : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
abbrev dC (E : CharactersWithLocalConditions.Fld) [NumberField E] : ℕ := Fintype.card (AutomorphicRepresentationsGL.CP E)
theorem zero_lt_dC : 0 < (dC E : ℝ) := by
  have := nonempty_complexPlaces₂ (E := E)
  exact_mod_cast Fintype.card_pos
abbrev l0 (E : CharactersWithLocalConditions.Fld) [NumberField E] : SubspaceOfFourSpace E := standardFlagSubspace E 4 1
abbrev W0 (E : CharactersWithLocalConditions.Fld) [NumberField E] : SubspaceOfFourSpace E := standardFlagSubspace E 4 2
theorem r0 : finrank E (l0 E) = 1 := Ch.rk_std (by norm_num)
theorem r1 : finrank E (W0 E) = 2 := Ch.rk_std (by norm_num)
theorem perp_standardPlane_eq_self : antidiagonalPerp (W0 E) = W0 E := WeightedUnfolding.perp_std (j := 2) (N := 4) (by norm_num)
def FlagHeight (j : Fin 2) (D : SubspaceOfFourSpace E → ℝ) : ℝ := if j = 0 then F0 D (l0 E) else F1 D (W0 E)
def bH (j : Fin 2) (x : AdelicUnitaryGroupTwoTwo E) : ℝ := 1 / (2 * dC E) * FlagHeight j (deg (UnitaryToAdelicGL4 x))
theorem heightFunction_pos {j x} : 0 < bH (E := E) j x ↔ 0 < FlagHeight j (deg (UnitaryToAdelicGL4 x)) := by
  have := zero_lt_dC (E := E)
  unfold bH
  exact mul_pos_iff_of_pos_left (by positivity)
def eg (g : GL (Fin 4) E) : (Fin 4 → E) ≃ₗ[E] (Fin 4 → E) :=
  LinearEquiv.ofLinearMap (toLin' g.val) (toLin' (g⁻¹).val) (by rw [← toLin'_mul]; simp) (by rw [← toLin'_mul]; simp)
theorem toLinearMap_eg_eq_toLin (g : GL (Fin 4) E) : (eg g).toLinearMap = toLin' g.val := rfl
theorem toLinearMap_eg_symm_eq_toLin_inv (g : GL (Fin 4) E) : (eg g).symm.toLinearMap = toLin' (g⁻¹).val := rfl
structure IsRationalPointU22 (γ : AdelicUnitaryGroupTwoTwo E) (g : GL (Fin 4) E) : Prop where
  x : UnitaryToAdelicGL4 γ = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g
  st : UnitaryLift.stU g = g
  ent : ∀ i j, γ.1.val (ix i) (ix j) = φK E (g.val i j)
theorem rat_inj {g g' : GL (Fin 4) E} (h : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ g') : g = g' := by
  obtain ⟨w⟩ := nonempty_complexPlaces₂ (E := E)
  have := congrFun (congrArg (fun y => y.1.2) h) w
  refine Units.ext (Matrix.ext fun i j => ?_)
  have e := congrArg (fun y : GL (Fin 4) ℂ => y.val i j) this
  exact (AutomorphicRepresentationsGL.coE w).injective e
theorem exists_isRationalPointU22 {γ : AdelicUnitaryGroupTwoTwo E} (h : γ ∈ UnitaryWhittaker.ΓU _) : ∃ g, IsRationalPointU22 γ g := by
  obtain ⟨g0, h0⟩ := Subgroup.mem_subgroupOf.1 h
  have hx := rat_X h0
  refine ⟨ArithmeticGroupCohomology.reindexGLFour g0, hx, rat_inj ?_, fun i j => ?_⟩
  · rw [← FundamentalDomainFolding.adelicInvolution_rational, ← hx, involution_unitaryToAdelicGL4]
  · rw [← h0]; rfl
theorem phi_zero {z : E} (h : (φK E z).1 = 0) : z = 0 := by
  obtain ⟨w⟩ := nonempty_complexPlaces₂ (E := E)
  have := congrFun (congrArg Prod.snd h) w
  exact (map_eq_zero (AutomorphicRepresentationsGL.coE w)).1 this
theorem trans (h1 : DegreeInvariance) {γ : AdelicUnitaryGroupTwoTwo E} {g} (hg : IsRationalPointU22 γ g) (x : AdelicUnitaryGroupTwoTwo E) :
    deg (UnitaryToAdelicGL4 (γ * x)) = fun U => deg (UnitaryToAdelicGL4 x) (U.map (eg g).symm.toLinearMap) := by
  funext U
  have := (h1 E 4 (UnitaryToAdelicGL4 x)).2.1 g (U.map (eg g).symm.toLinearMap)
  rw [map_mul, hg.x]
  rw [← this]
  congr 1
  rw [← toLinearMap_eg_eq_toLin, ← Submodule.map_comp]
  simp
theorem wq1 (i : Fin 4) : (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ 1 (ix i) = (![1, 0, 0, -1] : Fin 4 → ℤ) i := by
  fin_cases i <;> simp [UnitaryWhittaker.UnitaryBorelDatum.maximalParabolicCocharacter₂, UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, ix, ArithmeticGroupCohomology.ix4]
theorem wq2 (i : Fin 4) : (UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ 2 (ix i) = (![1, 1, -1, -1] : Fin 4 → ℤ) i := by
  fin_cases i <;> simp [UnitaryWhittaker.UnitaryBorelDatum.maximalParabolicCocharacter₂, UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, ix, ArithmeticGroupCohomology.ix4]
theorem infP_one_iff {p : AdelicUnitaryGroupTwoTwo E} : IsInfiniteParabolic 1 p ↔ ∀ i j, (![1, 0, 0, -1] : Fin 4 → ℤ) i < (![1, 0, 0, -1] : Fin 4 → ℤ) j →
    (p.1.val (ix i) (ix j)).1 = 0 := by
  unfold IsInfiniteParabolic
  refine ⟨fun h i j e => h _ _ (by rw [wq1, wq1]; exact e), fun h a b e => ?_⟩
  obtain ⟨i, rfl⟩ := ix.surjective a
  obtain ⟨j, rfl⟩ := ix.surjective b
  rw [wq1, wq1] at e
  exact h i j e
theorem infP_two_iff {p : AdelicUnitaryGroupTwoTwo E} : IsInfiniteParabolic 2 p ↔ ∀ i j, (![1, 1, -1, -1] : Fin 4 → ℤ) i < (![1, 1, -1, -1] : Fin 4 → ℤ) j →
    (p.1.val (ix i) (ix j)).1 = 0 := by
  unfold IsInfiniteParabolic
  refine ⟨fun h i j e => h _ _ (by rw [wq2, wq2]; exact e), fun h a b e => ?_⟩
  obtain ⟨i, rfl⟩ := ix.surjective a
  obtain ⟨j, rfl⟩ := ix.surjective b
  rw [wq2, wq2] at e
  exact h i j e
theorem stab_of {g : GL (Fin 4) E} {k : ℕ} (hk : k ≤ 4) (hz : ∀ i j : Fin 4, k ≤ (i : ℕ) → (j : ℕ) < k → g.val i j = 0) :
    (standardFlagSubspace E 4 k).map (eg g).symm.toLinearMap = standardFlagSubspace E 4 k := by
  have le : (standardFlagSubspace E 4 k).map (eg g).toLinearMap ≤ standardFlagSubspace E 4 k := by
    rintro _ ⟨v, hv, rfl⟩
    refine WeightedUnfolding.mem_std'.2 fun a ha => ?_
    show (toLin' g.val v) a = 0
    rw [toLin'_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.lt_or_ge (j : ℕ) k with c | c
    · rw [hz a j ha c, zero_mul]
    · rw [WeightedUnfolding.mem_std'.1 hv j c, mul_zero]
  have e := eq_of _ _ le (by rw [LinearEquiv.finrank_map_eq])
  conv_lhs => rw [← e]
  rw [← Submodule.map_comp]
  simp
theorem ent_of {γ : AdelicUnitaryGroupTwoTwo E} {g} (hg : IsRationalPointU22 γ g) {i j} (h : (γ.1.val (ix i) (ix j)).1 = 0) : g.val i j = 0 := by
  rw [hg.ent] at h; exact phi_zero h
theorem height_zero_mul_left_of_infP_one (h1 : DegreeInvariance) {γ : AdelicUnitaryGroupTwoTwo E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) (hp : IsInfiniteParabolic 1 γ) (x : AdelicUnitaryGroupTwoTwo E) : bH 0 (γ * x) = bH 0 x := by
  obtain ⟨g, hg⟩ := exists_isRationalPointU22 hγ
  have s := stab_of (g := g) (k := 1) (by norm_num) fun i j a b => by
    refine ent_of hg (infP_one_iff.1 hp i j ?_)
    have : j = 0 := Fin.ext (by simpa using b)
    subst this
    revert i a; decide
  simp only [bH, FlagHeight, if_true]
  rw [trans h1 hg, F0_map, s]
theorem inv1 (h1 : DegreeInvariance) {γ : AdelicUnitaryGroupTwoTwo E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) (hp : IsInfiniteParabolic 2 γ) (x : AdelicUnitaryGroupTwoTwo E) : bH 1 (γ * x) = bH 1 x := by
  obtain ⟨g, hg⟩ := exists_isRationalPointU22 hγ
  have s := stab_of (g := g) (k := 2) (by norm_num) fun i j a b => by
    refine ent_of hg (infP_two_iff.1 hp i j ?_)
    revert i j; decide
  simp only [bH, FlagHeight, one_ne_zero, if_false]
  rw [trans h1 hg, F1_map, s]
end HeightInvariance₂
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix Topology Filter
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace PairingPreservedHeightRightInvariance
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds TorusDirectionDiagonal HeightInvariance₂
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem inner_rev {g : GL (Fin 4) E} (hg : UnitaryLift.stU g = g) (a b : Fin 4) :
    ∑ i, star (g.val i a) * g.val i.rev b = if b = a.rev then 1 else 0 := by
  have e1 : ∀ i, star (g.val i a) = (g⁻¹).val a.rev i.rev := fun i => by
    have := UnitaryLift.outerInvolution_inv_apply g a.rev i.rev
    rw [hg] at this
    rw [this]; simp
  simp only [e1]
  have := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 4)) fun i => (g⁻¹).val a.rev i * g.val i b
  simp only [Fin.revPerm_apply] at this
  rw [this, ← mul_apply, ← Units.val_mul]
  simp [one_apply, eq_comm]
theorem pair_pres {g : GL (Fin 4) E} (hg : UnitaryLift.stU g = g) (v w : Fin 4 → E) :
    ∑ i, star ((toLin' g.val v) i) * (toLin' g.val w) i.rev = ∑ i, star (v i) * w i.rev := by
  simp only [toLin'_apply, mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have : ∀ b, ∑ i, star (g.val i a) * star (v a) * (g.val i.rev b * w b) =
      star (v a) * w b * ∑ i, star (g.val i a) * g.val i.rev b := fun b => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [this, inner_rev hg]
  simp
theorem lag {g : GL (Fin 4) E} (hg : UnitaryLift.stU g = g) {W : SubspaceOfFourSpace E} (r : finrank E W = 2) (q : antidiagonalPerp W = W) :
    antidiagonalPerp (W.map (eg g).symm.toLinearMap) = W.map (eg g).symm.toLinearMap := by
  have st : UnitaryLift.stU g⁻¹ = g⁻¹ := by rw [UnitaryLift.outerInvolution_inv, hg]
  have r' : finrank E ↥(W.map (eg g).symm.toLinearMap) = 2 := (LinearEquiv.finrank_map_eq _ _).trans r
  have le : W.map (eg g).symm.toLinearMap ≤ antidiagonalPerp (W.map (eg g).symm.toLinearMap) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have := pair_pres st a b
    rw [toLinearMap_eg_symm_eq_toLin_inv]
    refine this.trans ?_
    exact (q.symm ▸ ha : a ∈ antidiagonalPerp W) b hb
  have P := AntidiagonalForm.finrank_antidiagonalPerp_add_finrank (W.map (eg g).symm.toLinearMap)
  rw [fr4, r'] at P
  exact (eq_of _ _ le (by omega)).symm
theorem map_stab {g : GL (Fin 4) E} {L : SubspaceOfFourSpace E} (h : L = L.map (eg g).symm.toLinearMap) :
    L.map (toLin' g.val) = L ∧ L.map (toLin' (g⁻¹).val) = L := by
  refine ⟨?_, h.symm⟩
  rw [← toLinearMap_eg_eq_toLin]
  conv_lhs => rw [h]
  rw [← Submodule.map_comp]
  simp
theorem infP_one_of_height_zero_pos (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {γ : AdelicUnitaryGroupTwoTwo E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) {x : AdelicUnitaryGroupTwoTwo E}
    (p : 0 < bH 0 x) (p' : 0 < bH 0 (γ * x)) : IsInfiniteParabolic 1 γ := by
  obtain ⟨g, hg⟩ := exists_isRationalPointU22 hγ
  rw [heightFunction_pos] at p p'
  simp only [FlagHeight, if_true] at p p'
  rw [trans h1 hg, F0_map] at p'
  have e := u0 (ok h2 hd x) r0 ((LinearEquiv.finrank_map_eq _ _).trans r0) p p'
  obtain ⟨s, s'⟩ := map_stab e
  have a1 : ∀ i : Fin 4, i ≠ 0 → g.val i 0 = 0 := fun i hi => WeightedUnfolding.stab_entry s (by simp) (by
    have : (i : ℕ) ≠ 0 := fun q => hi (Fin.ext q)
    omega)
  have a2 : ∀ i : Fin 4, i ≠ 0 → (g⁻¹).val i 0 = 0 := fun i hi => WeightedUnfolding.stab_entry (δ := g⁻¹) s' (by simp) (by
    have : (i : ℕ) ≠ 0 := fun q => hi (Fin.ext q)
    omega)
  have st : ∀ i j, (g⁻¹).val i j = star (g.val j.rev i.rev) := fun i j => by
    have := UnitaryLift.outerInvolution_inv_apply g i j
    rwa [hg.st] at this
  have b1 : g.val 3 1 = 0 := by
    have := st 2 0
    rw [a2 2 (by decide)] at this
    exact star_eq_zero.1 this.symm
  have b2 : g.val 3 2 = 0 := by
    have := st 1 0
    rw [a2 1 (by decide)] at this
    exact star_eq_zero.1 this.symm
  refine infP_one_iff.2 fun i j h => ?_
  have c : (j = 0 ∧ i ≠ 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by revert i j; decide
  have z : g.val i j = 0 := by
    rcases c with ⟨rfl, c⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [a1 i c, b1, b2]
  rw [hg.ent, z, map_zero]; rfl
theorem infP_two_of_height_one_pos (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {γ : AdelicUnitaryGroupTwoTwo E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) {x : AdelicUnitaryGroupTwoTwo E}
    (p : 0 < bH 1 x) (p' : 0 < bH 1 (γ * x)) : IsInfiniteParabolic 2 γ := by
  obtain ⟨g, hg⟩ := exists_isRationalPointU22 hγ
  rw [heightFunction_pos] at p p'
  simp only [FlagHeight, one_ne_zero, if_false] at p p'
  rw [trans h1 hg, F1_map] at p'
  have e := u1 (ok h2 hd x) r1 ((LinearEquiv.finrank_map_eq _ _).trans r1) perp_standardPlane_eq_self (lag hg.st r1 perp_standardPlane_eq_self) p p'
  obtain ⟨s, s'⟩ := map_stab e
  refine infP_two_iff.2 fun i j h => ?_
  have c : 2 ≤ (i : ℕ) ∧ (j : ℕ) < 2 := by revert i j; decide
  rw [hg.ent, WeightedUnfolding.stab_entry s c.2 c.1, map_zero]; rfl
theorem K_X {k : AdelicUnitaryGroupTwoTwo E} (hk : k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact _) : UnitaryToAdelicGL4 k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E 4 := by
  have hk' : k.1 ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ E (UnitaryLift.EvenUnitaryIndex 2) := Subgroup.mem_subgroupOf.1 hk
  have hki : (k⁻¹).1 ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ E (UnitaryLift.EvenUnitaryIndex 2) := Subgroup.mem_subgroupOf.1 (inv_mem hk)
  refine Subgroup.subset_closure ⟨fun w => (FundamentalDomainFolding.no_real w).elim, fun w => ?_, fun v => ?_⟩
  · refine Subgroup.subset_closure ?_
    have hM : (GeneralLinearGroup.map (eC w) k.1).val * (GeneralLinearGroup.map (eC w) k.1).valᴴ = 1 :=
      (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk').1.2 w
    have hM' := mul_eq_one_comm.1 hM
    have e : ((UnitaryToAdelicGL4 k).1.2 w).val = ((GeneralLinearGroup.map (eC w) k.1).val).submatrix ix ix := by ext i j; rfl
    show ((UnitaryToAdelicGL4 k).1.2 w).valᴴ * ((UnitaryToAdelicGL4 k).1.2 w).val = 1
    rw [e, conjTranspose_submatrix, submatrix_mul_equiv, hM', submatrix_one_equiv]
  · refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (SymplecticTransfer.mem_integralGLSubgroup.1 ((LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk').2 v)).1 (ix i) (ix j), fun i j => ?_⟩
    have : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToAdelicGL4 k).2)⁻¹ = GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToAdelicGL4 k⁻¹).2 := by
      rw [← map_inv, map_inv UnitaryToAdelicGL4]; rfl
    rw [this]
    exact (SymplecticTransfer.mem_integralGLSubgroup.1 ((LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hki).2 v)).1 (ix i) (ix j)
theorem right (h1 : DegreeInvariance) (j : Fin 2) {k : AdelicUnitaryGroupTwoTwo E} (hk : k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact _) (x : AdelicUnitaryGroupTwoTwo E) : bH j (x * k) = bH j x := by
  have : deg (UnitaryToAdelicGL4 (x * k)) = deg (UnitaryToAdelicGL4 x) := by
    funext W; rw [map_mul]; exact (h1 E 4 (UnitaryToAdelicGL4 x)).2.2.1 _ (K_X hk) W
  simp only [bH, this]
end PairingPreservedHeightRightInvariance
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace HeightGrowthAlongTorus
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds TorusDirectionDiagonal HeightInvariance₂ PairingPreservedHeightRightInvariance
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def EmbeddedMulVec (P : Matrix (Fin 4) (Fin 4) ℂ) (w : AutomorphicRepresentationsGL.CP E) (v : Fin 4 → E) (i : Fin 4) : ℂ := ∑ l, P i l * AutomorphicRepresentationsGL.coE w (v l)
theorem col_Y {k : ℕ} (P : Matrix (Fin 4) (Fin 4) ℂ) (w : AutomorphicRepresentationsGL.CP E) (b : Fin k → Fin 4 → E) (i c) :
    (P * (columnMatrix₄ b).map (AutomorphicRepresentationsGL.coE w)) i c = EmbeddedMulVec P w (b c) i := by
  simp [mul_apply, columnMatrix₄, EmbeddedMulVec]
theorem Y_single (P : Matrix (Fin 4) (Fin 4) ℂ) (w : AutomorphicRepresentationsGL.CP E) (c i) : EmbeddedMulVec P w (Pi.single c 1) i = P i c := by
  simp [EmbeddedMulVec, Pi.single_apply]
theorem dle {x a : AdelicGeneralLinear E 4} {τ} (h : IsArchimedeanTorusElement a τ) (U : SubspaceOfFourSpace E) (m : ℝ)
    (hm : ∀ s : Fin (finrank E U) → Fin 4, Function.Injective s → ∑ j, τ (s j) ≤ m) :
    deg (x * a) U ≤ deg x U + 2 * dC E * m :=
  degB_mul_torus_le h (AntidiagonalForm.nz_columnMatrix_of_linearIndependent ((finBasis E U).linearIndependent.map' U.subtype (Submodule.ker_subtype U))) m hm
theorem deg_mul_le_of_finrank_one {x a : AdelicGeneralLinear E 4} {τ} (h : IsArchimedeanTorusElement a τ) {U : SubspaceOfFourSpace E} {m : ℝ} (hU : finrank E U = 1) (hm : ∀ i, τ i ≤ m) :
    deg (x * a) U ≤ deg x U + 2 * dC E * m :=
  dle h U m (by rw [hU]; intro s _; simpa using hm (s 0))
theorem deg_mul_le_of_finrank_two {x a : AdelicGeneralLinear E 4} {τ} (h : IsArchimedeanTorusElement a τ) {U : SubspaceOfFourSpace E} {m : ℝ} (hU : finrank E U = 2)
    (hm : ∀ i j, i ≠ j → τ i + τ j ≤ m) : deg (x * a) U ≤ deg x U + 2 * dC E * m :=
  dle h U m (by
    rw [hU]; intro s hs
    rw [Fin.sum_univ_two]
    exact hm _ _ fun e => by have := hs e; simp at this)
theorem le_deg_mul_of_finrank_one (h1 : DegreeInvariance) {x a : AdelicGeneralLinear E 4} {τ} (h : IsArchimedeanTorusElement a τ) {U : SubspaceOfFourSpace E} {b : Fin 1 → Fin 4 → E} (li : LinearIndependent E b)
    (sp : Submodule.span E (Set.range b) = U) (m : ℝ) (I : Fin 4 → Prop)
    (hI : ∀ w i, ¬ I i → EmbeddedMulVec ((x.1.2 w)⁻¹).val w (b 0) i = 0) (ht : ∀ i, I i → m ≤ τ i) :
    deg x U + 2 * dC E * m ≤ deg (x * a) U := by
  rw [← (h1 E 4 x).1 U 1 b li sp, ← (h1 E 4 (x * a)).1 U 1 b li sp]
  refine le_degB_mul_torus h (AntidiagonalForm.nz_columnMatrix_of_linearIndependent li) m fun w s hs => ?_
  have : I (s 0) := by
    by_contra c
    apply hs
    rw [det_fin_one, submatrix_apply, id, col_Y, hI w _ c]
  simpa using ht _ this
theorem le_deg_mul_of_finrank_two (h1 : DegreeInvariance) {x a : AdelicGeneralLinear E 4} {τ} (h : IsArchimedeanTorusElement a τ) {U : SubspaceOfFourSpace E} {b : Fin 2 → Fin 4 → E} (li : LinearIndependent E b)
    (sp : Submodule.span E (Set.range b) = U) (m : ℝ) (I0 I1 : Fin 4 → Prop)
    (hI0 : ∀ w i, ¬ I0 i → EmbeddedMulVec ((x.1.2 w)⁻¹).val w (b 0) i = 0) (hI1 : ∀ w i, ¬ I1 i → EmbeddedMulVec ((x.1.2 w)⁻¹).val w (b 1) i = 0)
    (ht : ∀ i j, i ≠ j → I0 i → I1 j → m ≤ τ i + τ j) :
    deg x U + 2 * dC E * m ≤ deg (x * a) U := by
  rw [← (h1 E 4 x).1 U 2 b li sp, ← (h1 E 4 (x * a)).1 U 2 b li sp]
  refine le_degB_mul_torus h (AntidiagonalForm.nz_columnMatrix_of_linearIndependent li) m fun w s hs => ?_
  rw [det_fin_two] at hs
  simp only [submatrix_apply, id, col_Y] at hs
  rw [Fin.sum_univ_two]
  have ne : s 0 ≠ s 1 := fun e => hs (by rw [e]; ring)
  by_cases c : I0 (s 0) ∧ I1 (s 1)
  · exact ht _ _ ne c.1 c.2
  · have z : EmbeddedMulVec ((x.1.2 w)⁻¹).val w (b 0) (s 0) * EmbeddedMulVec ((x.1.2 w)⁻¹).val w (b 1) (s 1) = 0 := by
      by_cases d : I0 (s 0)
      · rw [hI1 w _ fun e => c ⟨d, e⟩, mul_zero]
      · rw [hI0 w _ d, zero_mul]
    rw [z, zero_sub, neg_ne_zero] at hs
    have a1 : I1 (s 0) := by
      by_contra e
      exact hs (by rw [hI1 w _ e, zero_mul])
    have a2 : I0 (s 1) := by
      by_contra e
      exact hs (by rw [hI0 w _ e, mul_zero])
    rw [add_comm]
    exact ht _ _ ne.symm a2 a1
abbrev q1 : Fin 4 → ℤ := ![1, 0, 0, -1]
abbrev q2 : Fin 4 → ℤ := ![1, 1, -1, -1]
theorem inv_entry_eq_zero_of_parabolic_one {p : AdelicUnitaryGroupTwoTwo E} (hp : IsInfiniteParabolic 1 p) (w) (i j : Fin 4) (h : q1 i < q1 j) : (((UnitaryToAdelicGL4 p).1.2 w)⁻¹).val i j = 0 := by
  have z := infP_one_iff.1 hp j.rev i.rev (by revert i j; decide)
  rw [Xi_w, inv_ent, ← ix_rev_eq_swap, ← ix_rev_eq_swap]
  exact (show eC w (star (p.1.val (ix j.rev) (ix i.rev))) = star ((p.1.val (ix j.rev) (ix i.rev)).1.2 w) from rfl).trans
    (by rw [z]; simp)
theorem inv_entry_eq_zero_of_parabolic_two {p : AdelicUnitaryGroupTwoTwo E} (hp : IsInfiniteParabolic 2 p) (w) (i j : Fin 4) (h : q2 i < q2 j) : (((UnitaryToAdelicGL4 p).1.2 w)⁻¹).val i j = 0 := by
  have z := infP_two_iff.1 hp j.rev i.rev (by revert i j; decide)
  rw [Xi_w, inv_ent, ← ix_rev_eq_swap, ← ix_rev_eq_swap]
  exact (show eC w (star (p.1.val (ix j.rev) (ix i.rev))) = star ((p.1.val (ix j.rev) (ix i.rev)).1.2 w) from rfl).trans
    (by rw [z]; simp)
theorem isD_of_isSplitTorusElement_one {a : AdelicUnitaryGroupTwoTwo E} {t : ℝ} (h : IsSplitTorusElement₂ 1 t a) : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) fun i => t * (q1 i : ℝ) := by
  have := isD a _ h
  convert this using 1
  funext i
  simp only [Function.comp, wq1]
theorem isD_of_isSplitTorusElement_two {a : AdelicUnitaryGroupTwoTwo E} {t : ℝ} (h : IsSplitTorusElement₂ 2 t a) : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) fun i => t * (q2 i : ℝ) := by
  have := isD a _ h
  convert this using 1
  funext i
  simp only [Function.comp, wq2]
theorem q1_le {t : ℝ} (t0 : 0 ≤ t) (i) : t * (q1 i : ℝ) ≤ t := by
  have c : q1 i ≤ 1 := by revert i; decide
  have : (q1 i : ℝ) ≤ 1 := by exact_mod_cast c
  nlinarith
theorem q2_le {t : ℝ} (t0 : 0 ≤ t) (i) : t * (q2 i : ℝ) ≤ t := by
  have c : q2 i ≤ 1 := by revert i; decide
  have : (q2 i : ℝ) ≤ 1 := by exact_mod_cast c
  nlinarith
theorem q1_le2 {t : ℝ} (t0 : 0 ≤ t) (i j) (ne : i ≠ j) : t * (q1 i : ℝ) + t * (q1 j : ℝ) ≤ t := by
  have c : q1 i + q1 j ≤ 1 := by revert i j; decide
  have : (q1 i : ℝ) + q1 j ≤ 1 := by exact_mod_cast c
  nlinarith
theorem q2_top {i} (h : (i : Fin 4).val < 2) : (q2 i : ℝ) = 1 := by
  have c : q2 i = 1 := by revert i; decide
  rw [c]; simp
theorem fin_step (F F' s : ℝ) (h : F + 2 * dC E * s ≤ F') : 1 / (2 * dC E) * F + s ≤ 1 / (2 * dC E) * F' := by
  have k := zero_lt_dC (E := E)
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (2 * (dC E : ℝ)))
  have e : 1 / (2 * (dC E : ℝ)) * (F + 2 * dC E * s) = 1 / (2 * dC E) * F + s := by field_simp
  linarith
theorem l0W : l0 E ≤ W0 E := fun v h => WeightedUnfolding.mem_std'.2 fun a ha => WeightedUnfolding.mem_std'.1 h a (by omega)
theorem sb1 : Ch.sb E (k := 1) (N := 4) (by norm_num) 0 = Pi.single 0 1 := rfl
theorem sb_two_zero : Ch.sb E (k := 2) (N := 4) (by norm_num) 0 = Pi.single 0 1 := rfl
theorem sb_two_one : Ch.sb E (k := 2) (N := 4) (by norm_num) 1 = Pi.single 1 1 := rfl
theorem gA {p a : AdelicUnitaryGroupTwoTwo E} {t : ℝ} (h1 : DegreeInvariance) (hp : IsInfiniteParabolic 1 p) (D : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) fun i => t * (q1 i : ℝ)) :
    deg (UnitaryToAdelicGL4 p) (l0 E) + 2 * dC E * t ≤ deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a) (l0 E) :=
  le_deg_mul_of_finrank_one h1 D (Ch.linearIndependent_sb _) (Ch.span_range_sb_eq_stdW _) t (· = 0) (fun w i hi => by
    rw [sb1, Y_single]; exact inv_entry_eq_zero_of_parabolic_one hp w i 0 (by revert i; decide)) (fun i hi => by subst hi; simp)
theorem gB {p a : AdelicUnitaryGroupTwoTwo E} {t : ℝ} (h1 : DegreeInvariance) (hp : IsInfiniteParabolic 2 p) (D : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) fun i => t * (q2 i : ℝ)) :
    deg (UnitaryToAdelicGL4 p) (W0 E) + 2 * dC E * (2 * t) ≤ deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a) (W0 E) :=
  le_deg_mul_of_finrank_two h1 D (Ch.linearIndependent_sb _) (Ch.span_range_sb_eq_stdW _) (2 * t) (fun i => i.val < 2) (fun i => i.val < 2)
    (fun w i hi => by rw [sb_two_zero, Y_single]; exact inv_entry_eq_zero_of_parabolic_two hp w i 0 (by revert i; decide))
    (fun w i hi => by rw [sb_two_one, Y_single]; exact inv_entry_eq_zero_of_parabolic_two hp w i 1 (by revert i; decide))
    (fun i j _ a b => by rw [q2_top a, q2_top b]; linarith)
theorem up0 (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {p a : AdelicUnitaryGroupTwoTwo E} {t : ℝ} (hp : IsInfiniteParabolic 1 p) (ha : IsSplitTorusElement₂ 1 t a) (t0 : 0 ≤ t) :
    bH 0 p + t ≤ bH 0 (p * a) := by
  have D := isD_of_isSplitTorusElement_one ha
  have f := F0_mono (D' := deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a)) (ok h2 hd p) _ (2 * dC E * t) (gA h1 hp D) ⟨W0 E, l0W, r1⟩
    fun U _ hU => deg_mul_le_of_finrank_two D hU fun i j ne => q1_le2 t0 i j ne
  rw [show 2 * (2 * (dC E : ℝ) * t) - 2 * dC E * t = 2 * dC E * t by ring, min_self] at f
  simp only [bH, FlagHeight, if_true, map_mul]
  exact fin_step _ _ _ f
theorem up1 (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {p a : AdelicUnitaryGroupTwoTwo E} {t : ℝ} (hp : IsInfiniteParabolic 2 p) (ha : IsSplitTorusElement₂ 2 t a) (t0 : 0 ≤ t) :
    bH 1 p + t ≤ bH 1 (p * a) := by
  have D := isD_of_isSplitTorusElement_two ha
  have f := F1_mono (D' := deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a)) (ok h2 hd p) _ (2 * dC E * t) (gB h1 hp D) ⟨l0 E, l0W, r0⟩
    fun U _ hU => deg_mul_le_of_finrank_one D hU fun i => q2_le t0 i
  rw [show 2 * (dC E : ℝ) * (2 * t) / 2 = 2 * dC E * t by ring,
    show 2 * (dC E : ℝ) * (2 * t) - 2 * dC E * t = 2 * dC E * t by ring, min_self] at f
  simp only [bH, FlagHeight, one_ne_zero, if_false, map_mul]
  exact fin_step _ _ _ f
end HeightGrowthAlongTorus
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace HeightComparison
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds TorusDirectionDiagonal HeightInvariance₂ PairingPreservedHeightRightInvariance HeightGrowthAlongTorus
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem planeHeight_le_mul_torus (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {W : SubspaceOfFourSpace E} (rW : finrank E W = 2) (pW : antidiagonalPerp W = W)
    {p a : AdelicUnitaryGroupTwoTwo E} {t : ℝ} (hp : IsInfiniteParabolic 1 p) (D : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) fun i => t * (q1 i : ℝ)) (t0 : 0 ≤ t)
    (b0 : 0 < F0 (deg (UnitaryToAdelicGL4 p)) (l0 E)) (b1 : 0 < F1 (deg (UnitaryToAdelicGL4 p)) W) :
    F1 (deg (UnitaryToAdelicGL4 p)) W ≤ F1 (deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a)) W := by
  have lW : l0 E ≤ W := cW (ok h2 hd p) r0 rW pW b0 b1
  have W3 : W ≤ standardFlagSubspace E 4 3 := by
    have := AntidiagonalForm.antidiagonalPerp_antitone lW
    rwa [pW, show antidiagonalPerp (l0 E) = standardFlagSubspace E 4 3 from WeightedUnfolding.perp_std (j := 3) (N := 4) (by norm_num)] at this
  obtain ⟨u, uW, ul⟩ : ∃ u ∈ W, u ∉ l0 E := SetLike.exists_of_lt (lt_of_le_of_ne lW fun e => by
    have := r0 (E := E)
    rw [e, rW] at this; omega)
  have e0 : (Pi.single 0 1 : Fin 4 → E) ∈ l0 E := WeightedUnfolding.mem_std'.2 fun a ha => by
    have : a ≠ 0 := fun e => by subst e; simp at ha
    simp [this]
  have li : LinearIndependent E ![(Pi.single 0 1 : Fin 4 → E), u] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    by_cases ht : t = 0
    · subst ht
      have := congrFun h 0
      simp at this
      exact ⟨this, rfl⟩
    · exfalso
      apply ul
      have : t • u ∈ l0 E := by
        rw [eq_neg_of_add_eq_zero_right h]
        exact neg_mem (Submodule.smul_mem _ _ e0)
      exact (Submodule.smul_mem_iff _ ht).1 this
  have sp : Submodule.span E (Set.range ![(Pi.single 0 1 : Fin 4 → E), u]) = W := by
    have le : Submodule.span E (Set.range ![(Pi.single 0 1 : Fin 4 → E), u]) ≤ W :=
      Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        fin_cases i
        exacts [lW e0, uW])
    have r : finrank E ↥(Submodule.span E (Set.range ![(Pi.single 0 1 : Fin 4 → E), u])) = 2 := by
      rw [finrank_span_eq_card li]; simp
    exact eq_of _ _ le (by omega)
  have u3 : u 3 = 0 := WeightedUnfolding.mem_std'.1 (W3 uW) 3 (by simp)
  have s := le_deg_mul_of_finrank_two h1 (x := UnitaryToAdelicGL4 p) D li sp t (· = 0) (· ≠ 3)
    (fun w i hi => by
      show EmbeddedMulVec _ w (Pi.single 0 1) i = 0
      rw [Y_single]; exact inv_entry_eq_zero_of_parabolic_one hp w i 0 (by revert i; decide))
    (fun w i hi => by
      obtain rfl : i = 3 := not_not.1 hi
      show EmbeddedMulVec _ w u 3 = 0
      simp only [EmbeddedMulVec, Fin.sum_univ_four]
      rw [inv_entry_eq_zero_of_parabolic_one hp w 3 0 (by decide), inv_entry_eq_zero_of_parabolic_one hp w 3 1 (by decide), inv_entry_eq_zero_of_parabolic_one hp w 3 2 (by decide), u3]
      simp)
    (fun i j ne a b => by
      subst a
      have c : q1 j = 0 := by revert j; decide
      rw [c]; simp)
  have f := F1_mono (D' := deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a)) (ok h2 hd p) _ (2 * dC E * t) s ⟨l0 E, lW, r0⟩
    fun U _ hU => deg_mul_le_of_finrank_one D hU fun i => q1_le t0 i
  have k := zero_lt_dC (E := E)
  rw [sub_self, min_eq_right (by positivity), add_zero] at f
  exact f
theorem lineHeight_le_mul_torus (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {l : SubspaceOfFourSpace E} (rl : finrank E l = 1)
    {p a : AdelicUnitaryGroupTwoTwo E} {t : ℝ} (hp : IsInfiniteParabolic 2 p) (D : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) fun i => t * (q2 i : ℝ)) (t0 : 0 ≤ t)
    (b0 : 0 < F1 (deg (UnitaryToAdelicGL4 p)) (W0 E)) (b1 : 0 < F0 (deg (UnitaryToAdelicGL4 p)) l) :
    F0 (deg (UnitaryToAdelicGL4 p)) l ≤ F0 (deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a)) l := by
  have lW : l ≤ W0 E := cW (ok h2 hd p) rl r1 perp_standardPlane_eq_self b1 b0
  let bb := Module.finBasisOfFinrankEq E l rl
  have li : LinearIndependent E fun j => (bb j : Fin 4 → E) := bb.linearIndependent.map' l.subtype (Submodule.ker_subtype l)
  have sp : Submodule.span E (Set.range fun j => (bb j : Fin 4 → E)) = l := by
    have : Submodule.span E (Set.range fun j => (bb j : Fin 4 → E)) = (Submodule.span E (Set.range bb)).map l.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [this, bb.span_eq, Submodule.map_top, Submodule.range_subtype]
  have v2 : (bb 0 : Fin 4 → E) 2 = 0 := WeightedUnfolding.mem_std'.1 (lW (bb 0).2) 2 (by simp)
  have v3 : (bb 0 : Fin 4 → E) 3 = 0 := WeightedUnfolding.mem_std'.1 (lW (bb 0).2) 3 (by simp)
  have s := le_deg_mul_of_finrank_one h1 (x := UnitaryToAdelicGL4 p) D li sp t (fun i => i.val < 2)
    (fun w i hi => by
      have c : q2 i < q2 0 ∧ q2 i < q2 1 := by revert i; decide
      simp only [EmbeddedMulVec, Fin.sum_univ_four]
      rw [inv_entry_eq_zero_of_parabolic_two hp w i 0 c.1, inv_entry_eq_zero_of_parabolic_two hp w i 1 c.2, v2, v3]
      simp)
    (fun i hi => by rw [q2_top hi]; linarith)
  have f := F0_mono (D' := deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a)) (ok h2 hd p) _ (2 * dC E * (2 * t)) s ⟨W0 E, lW, r1⟩
    fun U _ hU => deg_mul_le_of_finrank_two D hU fun i j ne => by linarith [q2_le t0 i, q2_le t0 j]
  have k := zero_lt_dC (E := E)
  rw [show 2 * (2 * (dC E : ℝ) * t) - 2 * dC E * (2 * t) = 0 by ring, min_eq_right (by positivity), add_zero] at f
  exact f
theorem height_one_le_mul_splitTorusElement (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {γ : AdelicUnitaryGroupTwoTwo E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) {p a : AdelicUnitaryGroupTwoTwo E} {t : ℝ}
    (hp : IsInfiniteParabolic 1 p) (ha : IsSplitTorusElement₂ 1 t a) (t0 : 0 ≤ t) (b0 : 0 < bH 0 p) (b1 : 0 < bH 1 (γ * p)) :
    bH 1 (γ * p) ≤ bH 1 (γ * (p * a)) := by
  obtain ⟨g, hg⟩ := exists_isRationalPointU22 hγ
  rw [heightFunction_pos] at b0 b1
  simp only [FlagHeight, one_ne_zero, if_false, if_true] at b0 b1
  rw [trans h1 hg, F1_map] at b1
  have f := planeHeight_le_mul_torus h1 h2 hd ((LinearEquiv.finrank_map_eq _ _).trans r1) (lag hg.st r1 perp_standardPlane_eq_self) hp (isD_of_isSplitTorusElement_one ha) t0 b0 b1
  have k := zero_lt_dC (E := E)
  simp only [bH, FlagHeight, one_ne_zero, if_false]
  rw [trans h1 hg, trans h1 hg, F1_map, F1_map, map_mul]
  exact mul_le_mul_of_nonneg_left f (by positivity)
theorem height_zero_le_mul_splitTorusElement (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {γ : AdelicUnitaryGroupTwoTwo E} (hγ : γ ∈ UnitaryWhittaker.ΓU _) {p a : AdelicUnitaryGroupTwoTwo E} {t : ℝ}
    (hp : IsInfiniteParabolic 2 p) (ha : IsSplitTorusElement₂ 2 t a) (t0 : 0 ≤ t) (b0 : 0 < bH 1 p) (b1 : 0 < bH 0 (γ * p)) :
    bH 0 (γ * p) ≤ bH 0 (γ * (p * a)) := by
  obtain ⟨g, hg⟩ := exists_isRationalPointU22 hγ
  rw [heightFunction_pos] at b0 b1
  simp only [FlagHeight, one_ne_zero, if_false, if_true] at b0 b1
  rw [trans h1 hg, F0_map] at b1
  have f := lineHeight_le_mul_torus h1 h2 hd ((LinearEquiv.finrank_map_eq _ _).trans r0) hp (isD_of_isSplitTorusElement_two ha) t0 b0 b1
  have k := zero_lt_dC (E := E)
  simp only [bH, FlagHeight, if_true]
  rw [trans h1 hg, trans h1 hg, F0_map, F0_map, map_mul]
  exact mul_le_mul_of_nonneg_left f (by positivity)
end HeightComparison
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix Topology Filter
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace HeightLipschitz
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds TorusDirectionDiagonal HeightInvariance₂ PairingPreservedHeightRightInvariance HeightGrowthAlongTorus
open UnitaryWhittaker.AdelicUnitaryHeight (lw PP RR fM Off)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem continuous_reindex_adelic : Continuous (ArithmeticGroupCohomology.reindexGLFour : GL (UnitaryLift.EvenUnitaryIndex 2) (AdeleRingProduct E) → GL (Fin 4) (AdeleRingProduct E)) :=
  Units.continuous_iff.2 ⟨Units.continuous_val.matrix_submatrix ix ix,
    (Units.continuous_val.comp continuous_inv).matrix_submatrix ix ix⟩
theorem continuous_tG₃ : Continuous (tG : GL (Fin 4) (AdeleRingProduct E) → TwistedTraceFormula.C.AdelicGeneralLinear E 4) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk
      (SymplecticTransfer.glMap_cont continuous_snd)
theorem X_cont : Continuous (UnitaryToAdelicGL4 (E := E)) := continuous_tG₃.comp (continuous_reindex_adelic.comp continuous_subtype_val)
theorem deg_c (h1 : DegreeInvariance) (U : SubspaceOfFourSpace E) : Continuous fun x : AdelicUnitaryGroupTwoTwo E => deg (UnitaryToAdelicGL4 x) U := (FundamentalDomainFolding.deg_cont h1 U).comp X_cont
theorem upperSemicontinuous_mul_min {X : Type} [TopologicalSpace X] {u v A : X → ℝ} (k : ℝ) (k0 : 0 < k) (hu : Continuous u) (hv : Continuous v)
    (hA : ∀ x y, y < A x → ∃ f : X → ℝ, Continuous f ∧ (∀ z, f z ≤ A z) ∧ y < f x) :
    UpperSemicontinuous fun x => k * min (u x) (v x - A x) := by
  intro x y hy
  have hy' : min (u x) (v x - A x) < y / k := by rwa [lt_div_iff₀' k0]
  have key : ∀ᶠ z in 𝓝 x, min (u z) (v z - A z) < y / k := by
    rcases min_lt_iff.1 hy' with c | c
    · exact (hu.continuousAt.eventually_lt continuousAt_const c).mono fun z hz => (min_le_left _ _).trans_lt hz
    · obtain ⟨f, fc, fA, hf⟩ := hA x (v x - y / k) (by linarith)
      have : v x - f x < y / k := by linarith
      exact ((hv.sub fc).continuousAt.eventually_lt continuousAt_const this).mono fun z hz =>
        (min_le_right _ _).trans_lt (by linarith [fA z, show v z - f z < y / k from hz])
  exact key.mono fun z hz => by rwa [lt_div_iff₀' k0] at hz
theorem usc (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) (j : Fin 2) : UpperSemicontinuous (bH (E := E) j) := by
  have k := zero_lt_dC (E := E)
  have k0 : 0 < 1 / (2 * (dC E : ℝ)) := by positivity
  have c0 := deg_c (E := E) h1 (l0 E)
  have c1 := deg_c (E := E) h1 (W0 E)
  fin_cases j
  · refine upperSemicontinuous_mul_min (A := fun x => A2 (deg (UnitaryToAdelicGL4 x)) (l0 E)) _ k0 c0 (continuous_const.mul c0) fun x y hy => ?_
    obtain ⟨_, ⟨U, ⟨a, b⟩, rfl⟩, hU⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image (deg (UnitaryToAdelicGL4 x)) (show ({U | l0 E ≤ U ∧ finrank E U = 2} : Set (SubspaceOfFourSpace E)).Nonempty from ⟨W0 E, l0W, r1⟩)) hy
    exact ⟨fun z => deg (UnitaryToAdelicGL4 z) U, deg_c h1 U, fun z => le_A2 (ok h2 hd z) a b, hU⟩
  · refine upperSemicontinuous_mul_min (A := fun x => A1 (deg (UnitaryToAdelicGL4 x)) (W0 E)) _ k0 (c1.div_const 2) c1 fun x y hy => ?_
    obtain ⟨_, ⟨U, ⟨a, b⟩, rfl⟩, hU⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image (deg (UnitaryToAdelicGL4 x)) (show ({U | U ≤ W0 E ∧ finrank E U = 1} : Set (SubspaceOfFourSpace E)).Nonempty from ⟨l0 E, l0W, r0⟩)) hy
    exact ⟨fun z => deg (UnitaryToAdelicGL4 z) U, deg_c h1 U, fun z => le_A1 (ok h2 hd z) a b, hU⟩
theorem ent_le (y : AdelicUnitaryGroupTwoTwo E) (w : AutomorphicRepresentationsGL.CP E) (a b) : ‖eC w (y.1.val a b)‖ ≤ RR y.1.val := by
  have e1 : ‖eC w (y.1.val a b)‖ ≤ ‖(y.1.val a b).1‖ :=
    (norm_le_pi_norm _ w).trans (norm_snd_le _)
  have e2 : ‖(y.1.val a b).1‖ ≤ ∑ i, ∑ j, ‖(y.1.val i j).1‖ :=
    (Finset.single_le_sum (f := fun j => ‖(y.1.val a j).1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(y.1.val i j).1‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  unfold RR; linarith
theorem log4 : Real.log 4 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / Real.exp 1 by positivity)
  rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
  have e := Real.add_one_le_exp (1 : ℝ)
  have : (4 : ℝ) / Real.exp 1 ≤ 2 := by rw [div_le_iff₀ (Real.exp_pos _)]; linarith
  linarith
theorem a1 {m r : ℝ} (R1 : 1 ≤ r) (m0 : 0 ≤ m) (m1 : m ≤ r) : 2 * max 0 (Real.log (((4 : ℕ) : ℝ) * m)) ≤ 4 + 2 * Real.log r := by
  have l0' := Real.log_nonneg R1
  have e : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have l4 := log4
  have : max 0 (Real.log (((4 : ℕ) : ℝ) * m)) ≤ 2 + Real.log r := by
    refine max_le (by linarith) ?_
    rw [e]
    rcases m0.lt_or_eq with p | p
    · calc _ ≤ Real.log (4 * r) := Real.log_le_log (by positivity) (by linarith)
        _ ≤ _ := by rw [Real.log_mul (by norm_num) (by positivity)]; linarith
    · rw [← p, mul_zero, Real.log_zero]; linarith
  linarith
theorem a2 {m r : ℝ} (R1 : 1 ≤ r) (m0 : 0 ≤ m) (m1 : m ≤ r) : max 0 (Real.log m) ≤ Real.log r := by
  refine max_le (Real.log_nonneg R1) ?_
  rcases m0.lt_or_eq with p | p
  · exact Real.log_le_log p m1
  · rw [← p, Real.log_zero]; exact Real.log_nonneg R1
theorem fin_part {f : AdelicSymplecticBasics.Pl E → ℝ} (g : GL (UnitaryLift.EvenUnitaryIndex 2) (AdeleRingProduct E)) (h : ∀ v, 0 ≤ f v) (h' : ∀ v, f v ≤ Real.log (lw v (fM g.val))) :
    ∑ᶠ v, f v ≤ Real.log (PP (fM g.val)) := by
  obtain ⟨T, hT⟩ := UnitaryWhittaker.AdelicUnitaryHeight.exists_Off (fM g.val)
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v hv => by
    by_contra c
    refine hv (le_antisymm ?_ (h v))
    have := h' v
    rwa [UnitaryWhittaker.AdelicUnitaryHeight.lw_eq_one_of_not_mem hT (by simpa using c), Real.log_one] at this]
  rw [UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_eq_prod_localHeight hT, Real.log_prod fun v _ => by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_localHeight v (fM g.val)]]
  exact Finset.sum_le_sum fun v _ => h' v
theorem lip_fin (z : AdelicUnitaryGroupTwoTwo E) : ∑ᶠ v, max 0 (Real.log (mxE (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToAdelicGL4 z).2)⁻¹.val)) ≤
    Real.log (PP (fM (z⁻¹).1.val)) := by
  refine fin_part (z⁻¹).1 (fun v => le_max_left _ _) fun v => ?_
  have one := UnitaryWhittaker.AdelicUnitaryHeight.one_le_localHeight v (fM (z⁻¹).1.val)
  refine a2 one (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.maxEntryNorm_le₃ (by linarith) fun i j => ?_)
  have : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToAdelicGL4 z).2)⁻¹ = GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToAdelicGL4 z⁻¹).2 := by
    rw [← map_inv, map_inv UnitaryToAdelicGL4]; rfl
  rw [this]
  have e : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToAdelicGL4 z⁻¹).2).val i j = AutomorphicRepresentationsGL.ev v (fM (z⁻¹).1.val (ix i) (ix j)) := rfl
  rw [e]
  exact UnitaryWhittaker.AdelicUnitaryHeight.norm_entry_le_localHeight v _ (ix i) (ix j)
theorem lip_eq (z : AdelicUnitaryGroupTwoTwo E) : lip (UnitaryToAdelicGL4 z) = (∑ w : AutomorphicRepresentationsGL.CP E, 2 * max 0 (Real.log (((4 : ℕ) : ℝ) * mxE ((UnitaryToAdelicGL4 z).1.2 w)⁻¹.val))) +
    ∑ᶠ v, max 0 (Real.log (mxE (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (UnitaryToAdelicGL4 z).2)⁻¹.val)) := by
  have hI : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨FundamentalDomainFolding.no_real⟩
  unfold lip
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
theorem lip_ht (z : AdelicUnitaryGroupTwoTwo E) : lip (UnitaryToAdelicGL4 z) ≤ (4 * dC E + 1) * (1 + Real.log (UnitaryWhittaker.ht z.1)) := by
  have R1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_archimedeanEntrySize (z⁻¹).1.val
  have P1 := UnitaryWhittaker.AdelicUnitaryHeight.one_le_finiteHeight (fM (z⁻¹).1.val)
  have hinv : UnitaryWhittaker.ht (z⁻¹).1 = UnitaryWhittaker.ht z.1 := by
    rw [Subgroup.coe_inv]; exact UnitaryWhittaker.LatticeUnimodularity.ht_inv (UnitaryWhittaker.unitaryDatumH E 2) z
  have lg : Real.log (UnitaryWhittaker.ht z.1) = Real.log (RR (z⁻¹).1.val) + Real.log (PP (fM (z⁻¹).1.val)) := by
    rw [← hinv, UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, Real.log_mul (by positivity) (by positivity)]
  have a4 := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (AutomorphicRepresentationsGL.CP E))) =>
    a1 (m := mxE ((UnitaryToAdelicGL4 z).1.2 w)⁻¹.val) R1 (MatrixEntryBounds₄.zero_le_maxEntryNorm _) (MatrixEntryBounds₄.maxEntryNorm_le₃ (by linarith) fun i j => by
      rw [Xi_w]; exact ent_le _ _ _ _)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a4
  have a3 := lip_fin z
  have l1 := Real.log_nonneg R1
  have l2 := Real.log_nonneg P1
  have k := zero_lt_dC (E := E)
  rw [lip_eq, lg]
  generalize Real.log (RR (z⁻¹).1.val) = u at *
  generalize Real.log (PP (fM (z⁻¹).1.val)) = v at *
  nlinarith [mul_nonneg k.le l1, mul_nonneg k.le l2]
end HeightLipschitz
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix Topology Filter
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DegreeLowerBound₂
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds TorusDirectionDiagonal HeightInvariance₂ PairingPreservedHeightRightInvariance HeightGrowthAlongTorus HeightLipschitz
open UnitaryWhittaker.AdelicUnitaryHeight (lw PP RR fM Off)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
abbrev C0 (E : CharactersWithLocalConditions.Fld) [NumberField E] : ℝ := 4 * dC E + 1
theorem C0_pos : 0 < C0 E := by have := zero_lt_dC (E := E); positivity
theorem log_ht (y : GL (UnitaryLift.EvenUnitaryIndex 2) (AdeleRingProduct E)) : 0 ≤ Real.log (UnitaryWhittaker.ht y) := Real.log_nonneg (UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht y)
theorem ht_i (z : AdelicUnitaryGroupTwoTwo E) : UnitaryWhittaker.ht (z⁻¹).1 = UnitaryWhittaker.ht z.1 := by
  rw [Subgroup.coe_inv]; exact UnitaryWhittaker.LatticeUnimodularity.ht_inv (UnitaryWhittaker.unitaryDatumH E 2) z
def DegreeChangeBound₂ (z : AdelicUnitaryGroupTwoTwo E) : ℝ := lip (UnitaryToAdelicGL4 z) + lip (UnitaryToAdelicGL4 z⁻¹)
theorem degreeChangeBound_nonneg₂ (h1 : DegreeInvariance) (z : AdelicUnitaryGroupTwoTwo E) : 0 ≤ DegreeChangeBound₂ z :=
  add_nonneg (h1 E 4 (UnitaryToAdelicGL4 z)).2.2.2.2.1 (h1 E 4 (UnitaryToAdelicGL4 z⁻¹)).2.2.2.2.1
theorem degreeChangeBound_le_log_height₂ (z : AdelicUnitaryGroupTwoTwo E) : DegreeChangeBound₂ z ≤ 2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht z.1)) := by
  have a := lip_ht z
  have b := lip_ht z⁻¹
  rw [ht_i] at b
  unfold DegreeChangeBound₂; linarith
theorem deg_st (h1 : DegreeInvariance) (x z : AdelicUnitaryGroupTwoTwo E) {U : SubspaceOfFourSpace E} {k : ℕ} (hk : k ≤ 2) (hU : finrank E U = k) :
    deg (UnitaryToAdelicGL4 x) U - 2 * DegreeChangeBound₂ z ≤ deg (UnitaryToAdelicGL4 (x * z)) U ∧ deg (UnitaryToAdelicGL4 (x * z)) U ≤ deg (UnitaryToAdelicGL4 x) U + 2 * DegreeChangeBound₂ z := by
  have p := (h1 E 4 (UnitaryToAdelicGL4 z)).2.2.2.2.1
  have q := (h1 E 4 (UnitaryToAdelicGL4 z⁻¹)).2.2.2.2.1
  have a := (h1 E 4 (UnitaryToAdelicGL4 x)).2.2.2.1 (UnitaryToAdelicGL4 z) U
  have b := (h1 E 4 (UnitaryToAdelicGL4 (x * z))).2.2.2.1 (UnitaryToAdelicGL4 z⁻¹) U
  rw [← map_mul, mul_inv_cancel_right] at b
  rw [← map_mul] at a
  have k2 : (finrank E U : ℝ) ≤ 2 := by rw [hU]; exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ finrank E U := by positivity
  have e1 : (finrank E U : ℝ) * lip (UnitaryToAdelicGL4 z) ≤ 2 * lip (UnitaryToAdelicGL4 z) := mul_le_mul_of_nonneg_right k2 p
  have e2 : (finrank E U : ℝ) * lip (UnitaryToAdelicGL4 z⁻¹) ≤ 2 * lip (UnitaryToAdelicGL4 z⁻¹) := mul_le_mul_of_nonneg_right k2 q
  unfold DegreeChangeBound₂
  constructor <;> linarith
theorem lipschitz_abs_Ft_mul_sub_le (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) (j : Fin 2) (x z : AdelicUnitaryGroupTwoTwo E) :
    |FlagHeight j (deg (UnitaryToAdelicGL4 (x * z))) - FlagHeight j (deg (UnitaryToAdelicGL4 x))| ≤ 6 * DegreeChangeBound₂ z := by
  have L0 := degreeChangeBound_nonneg₂ h1 z
  have A1 := fun {U : SubspaceOfFourSpace E} {k} (hk : k ≤ 2) (hU : finrank E U = k) => deg_st h1 x z hk hU
  fin_cases j
  · have a := F0_mono (D := deg (UnitaryToAdelicGL4 x)) (D' := deg (UnitaryToAdelicGL4 (x * z))) (ok h2 hd x) (L := l0 E) (-(2 * DegreeChangeBound₂ z)) (2 * DegreeChangeBound₂ z)
      (by linarith [(A1 (by norm_num) r0).1]) ⟨W0 E, l0W, r1⟩ fun U _ hU => (A1 le_rfl hU).2
    have b := F0_mono (D := deg (UnitaryToAdelicGL4 (x * z))) (D' := deg (UnitaryToAdelicGL4 x)) (ok h2 hd (x * z)) (L := l0 E) (-(2 * DegreeChangeBound₂ z)) (2 * DegreeChangeBound₂ z)
      (by linarith [(A1 (by norm_num) r0).2]) ⟨W0 E, l0W, r1⟩ fun U _ hU => by linarith [(A1 le_rfl hU).1]
    have m : min (-(2 * DegreeChangeBound₂ z)) (2 * -(2 * DegreeChangeBound₂ z) - 2 * DegreeChangeBound₂ z) = -(6 * DegreeChangeBound₂ z) := by
      rw [min_eq_right (by linarith)]; ring
    rw [m] at a b
    simp only [FlagHeight, Fin.zero_eta, if_true]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have a := F1_mono (D := deg (UnitaryToAdelicGL4 x)) (D' := deg (UnitaryToAdelicGL4 (x * z))) (ok h2 hd x) (W := W0 E) (-(2 * DegreeChangeBound₂ z)) (2 * DegreeChangeBound₂ z)
      (by linarith [(A1 le_rfl r1).1]) ⟨l0 E, l0W, r0⟩ fun U _ hU => (A1 (by norm_num) hU).2
    have b := F1_mono (D := deg (UnitaryToAdelicGL4 (x * z))) (D' := deg (UnitaryToAdelicGL4 x)) (ok h2 hd (x * z)) (W := W0 E) (-(2 * DegreeChangeBound₂ z)) (2 * DegreeChangeBound₂ z)
      (by linarith [(A1 le_rfl r1).2]) ⟨l0 E, l0W, r0⟩ fun U _ hU => by linarith [(A1 (by norm_num) hU).1]
    have m : min (-(2 * DegreeChangeBound₂ z) / 2) (-(2 * DegreeChangeBound₂ z) - 2 * DegreeChangeBound₂ z) = -(4 * DegreeChangeBound₂ z) := by
      rw [min_eq_right (by linarith)]; ring
    rw [m] at a b
    simp only [FlagHeight, Fin.mk_one, one_ne_zero, if_false]
    exact abs_le.2 ⟨by linarith, by linarith⟩
theorem one_div_two_mul_le_one₂ : 1 / (2 * (dC E : ℝ)) ≤ 1 := by
  have : (1 : ℝ) ≤ dC E := by
    have := nonempty_complexPlaces₂ (E := E)
    exact_mod_cast Fintype.card_pos
  rw [div_le_one (by positivity)]; linarith
theorem lipschitz_exists_abs_height_mul_sub_le (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) : ∃ C : ℝ, ∀ (j : Fin 2) (x z : AdelicUnitaryGroupTwoTwo E),
    |bH j (x * z) - bH j x| ≤ C * (1 + Real.log (UnitaryWhittaker.ht z.1) + Real.log (UnitaryWhittaker.ht z.1⁻¹)) := by
  refine ⟨12 * C0 E, fun j x z => ?_⟩
  have a := lipschitz_abs_Ft_mul_sub_le h1 h2 hd j x z
  have L0 := degreeChangeBound_nonneg₂ h1 z
  have b := degreeChangeBound_le_log_height₂ z
  have c := C0_pos (E := E)
  have d := one_div_two_mul_le_one₂ (E := E)
  have k := zero_lt_dC (E := E)
  have l1 := log_ht (E := E) z.1
  have l2 := log_ht (E := E) z.1⁻¹
  unfold bH
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < 1 / (2 * (dC E : ℝ)) by positivity)]
  calc _ ≤ 1 * |FlagHeight j (deg (UnitaryToAdelicGL4 (x * z))) - FlagHeight j (deg (UnitaryToAdelicGL4 x))| := mul_le_mul_of_nonneg_right d (abs_nonneg _)
    _ ≤ 6 * (2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht z.1))) := by linarith
    _ ≤ _ := by nlinarith
theorem deg_up (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : AdelicUnitaryGroupTwoTwo E) (U : SubspaceOfFourSpace E),
    (finrank E U = 1 ∨ finrank E U = 2) → deg (UnitaryToAdelicGL4 y) U ≤ M + 2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht y.1)) := by
  obtain ⟨M1, hM1⟩ := bdd (ok h2 hd (1 : AdelicUnitaryGroupTwoTwo E)) 1 {U | finrank E U = 1} fun _ x => x
  obtain ⟨M2, hM2⟩ := bdd (ok h2 hd (1 : AdelicUnitaryGroupTwoTwo E)) 2 {U | finrank E U = 2} fun _ x => x
  refine ⟨|M1| + |M2|, by positivity, fun y U hU => ?_⟩
  have b : deg (UnitaryToAdelicGL4 (1 : AdelicUnitaryGroupTwoTwo E)) U ≤ |M1| + |M2| := by
    rcases hU with e | e
    · linarith [hM1 ⟨U, e, rfl⟩, le_abs_self M1, abs_nonneg M2]
    · linarith [hM2 ⟨U, e, rfl⟩, le_abs_self M2, abs_nonneg M1]
  have a := (h1 E 4 (UnitaryToAdelicGL4 y)).2.2.2.1 (UnitaryToAdelicGL4 y⁻¹) U
  rw [← map_mul, mul_inv_cancel] at a
  have q := (h1 E 4 (UnitaryToAdelicGL4 y⁻¹)).2.2.2.2.1
  have l := lip_ht y⁻¹
  rw [ht_i] at l
  have k2 : (finrank E U : ℝ) ≤ 2 := by
    rcases hU with e | e <;> rw [e] <;> norm_num
  have e1 : (finrank E U : ℝ) * lip (UnitaryToAdelicGL4 y⁻¹) ≤ 2 * lip (UnitaryToAdelicGL4 y⁻¹) := mul_le_mul_of_nonneg_right k2 q
  linarith
theorem deg_lo (h1 : DegreeInvariance) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : AdelicUnitaryGroupTwoTwo E, -B - 4 * C0 E * (1 + Real.log (UnitaryWhittaker.ht y.1)) ≤ deg (UnitaryToAdelicGL4 y) (l0 E) ∧
    -B - 4 * C0 E * (1 + Real.log (UnitaryWhittaker.ht y.1)) ≤ deg (UnitaryToAdelicGL4 y) (W0 E) := by
  refine ⟨|deg (UnitaryToAdelicGL4 (1 : AdelicUnitaryGroupTwoTwo E)) (l0 E)| + |deg (UnitaryToAdelicGL4 (1 : AdelicUnitaryGroupTwoTwo E)) (W0 E)|, by positivity, fun y => ?_⟩
  have a := (deg_st h1 (1 : AdelicUnitaryGroupTwoTwo E) y (k := 1) (by norm_num) r0).1
  have b := (deg_st h1 (1 : AdelicUnitaryGroupTwoTwo E) y (k := 2) (by norm_num) r1).1
  rw [one_mul] at a b
  have c := degreeChangeBound_le_log_height₂ y
  have e1 := neg_abs_le (deg (UnitaryToAdelicGL4 (1 : AdelicUnitaryGroupTwoTwo E)) (l0 E))
  have e2 := neg_abs_le (deg (UnitaryToAdelicGL4 (1 : AdelicUnitaryGroupTwoTwo E)) (W0 E))
  have e3 := abs_nonneg (deg (UnitaryToAdelicGL4 (1 : AdelicUnitaryGroupTwoTwo E)) (l0 E))
  have e4 := abs_nonneg (deg (UnitaryToAdelicGL4 (1 : AdelicUnitaryGroupTwoTwo E)) (W0 E))
  constructor <;> linarith
theorem ht_a (a : AdelicUnitaryGroupTwoTwo E) (τ : UnitaryLift.EvenUnitaryIndex 2 → ℝ) (h : a.1.val = diagonal fun i => eA (τ i)) (B : ℝ) (hB : ∀ i, |τ i| ≤ B) :
    UnitaryWhittaker.ht a.1 ≤ 1 + 4 * Real.exp B := by
  have hf : fM a.1.val = 1 := by
    refine Matrix.ext fun i j => ?_
    by_cases e : i = j
    · subst e; simp [fM, h, eA]
    · simp [fM, h, e]
  have P : PP (fM a.1.val) = 1 := by
    have o : Off ∅ (fM a.1.val) := fun i j w _ => by
      rw [hf]
      by_cases e : i = j
      · subst e; simp
      · simp [e]
    rw [UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_eq_prod_localHeight o]; simp
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq, P, mul_one]
  have n : ∀ i, ‖(eA (τ i) : AdeleRingProduct E).1‖ ≤ Real.exp B := fun i => by
    have e : Real.exp (τ i) ≤ Real.exp B := Real.exp_le_exp.2 ((le_abs_self _).trans (hB i))
    refine max_le ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun w => ?_)
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun w => ?_)
    · exact (FundamentalDomainFolding.no_real w).elim
    · have : ((eA (τ i) : AdeleRingProduct E).1.2 w) = ((Real.exp (τ i) : ℝ) : ℂ) := rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact e
  have s : ∀ i, ∑ j, ‖(a.1.val i j).1‖ ≤ Real.exp B := fun i => by
    rw [Finset.sum_eq_single i (fun j _ ne => by rw [h, diagonal_apply_ne _ ne.symm]; simp) (by simp), h, diagonal_apply_eq]
    exact n i
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (UnitaryLift.EvenUnitaryIndex 2))) => s i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  unfold RR
  have c : ((Fintype.card (UnitaryLift.EvenUnitaryIndex 2) : ℕ) : ℝ) = 4 := by simp
  rw [c] at this
  linarith
end DegreeLowerBound₂
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix Topology Filter
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TorusBoundFromHeights
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds TorusDirectionDiagonal HeightInvariance₂ PairingPreservedHeightRightInvariance HeightGrowthAlongTorus HeightLipschitz DegreeLowerBound₂
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem exists_height_bound_of_isCompact₂ {Ω : Set (AdelicUnitaryGroupTwoTwo E)} (h : IsCompact Ω) : ∃ R : ℝ, 1 ≤ R ∧ ∀ ω ∈ Ω, UnitaryWhittaker.ht ω.1 ≤ R := by
  obtain ⟨R, hR⟩ := (h.image (UnitaryWhittaker.AdelicUnitaryHeight.ht_cont.comp continuous_subtype_val)).bddAbove
  exact ⟨max R 1, le_max_right _ _, fun ω hω => (hR ⟨ω, hω, rfl⟩).trans (le_max_left _ _)⟩
theorem height_bounded_on_compact_subgroup : ∃ R : ℝ, 1 ≤ R ∧ ∀ k ∈ UnitaryWhittaker.UnitaryAdelicMaximalCompact (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E)), UnitaryWhittaker.ht k.1 ≤ R := by
  obtain ⟨w⟩ := nonempty_complexPlaces₂ (E := E)
  have c := LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (K := E) (ι := UnitaryLift.EvenUnitaryIndex 2) ((Pi.evalAlgHom ℝ (fun _ : AutomorphicRepresentationsGL.CP E => ℂ) w).comp (AlgHom.snd ℝ _ _))
  obtain ⟨R, hR⟩ := (c.image UnitaryWhittaker.AdelicUnitaryHeight.ht_cont).bddAbove
  exact ⟨max R 1, le_max_right _ _, fun k hk => (hR ⟨k.1, Subgroup.mem_subgroupOf.1 hk, rfl⟩).trans (le_max_left _ _)⟩
theorem isCompact_height_le₂ (R : ℝ) : IsCompact {y : AdelicUnitaryGroupTwoTwo E | UnitaryWhittaker.ht y.1 ≤ R ∧ UnitaryWhittaker.ht y.1⁻¹ ≤ R} := by
  have c := UnitaryWhittaker.AdelicUnitaryHeight.ht_cpt (E := E) (ι := UnitaryLift.EvenUnitaryIndex 2) R
  have cl : IsClosed ((UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct E)) : Subgroup _) : Set (GL (UnitaryLift.EvenUnitaryIndex 2) (AdeleRingProduct E))) :=
    isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_val.matrix_conjTranspose)
      continuous_const
  exact cl.isClosedEmbedding_subtypeVal.isCompact_preimage c
theorem a_neg (a : AdelicUnitaryGroupTwoTwo E) (t : UnitaryLift.EvenUnitaryIndex 2 → ℝ) (h : a.1.val = diagonal fun i => eA (t i)) (i) : t i.swap + t i = 0 := by
  obtain ⟨w⟩ := nonempty_complexPlaces₂ (E := E)
  have i1 : (a⁻¹).1.val * a.1.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul]; simp
  have e := congrFun (congrFun i1 i) i
  rw [h, mul_diagonal, one_apply_eq, inv_ent, h, diagonal_apply_eq] at e
  have f := congrArg (eC w) e
  rw [map_mul, map_one, eC_eA_eq_exp₃] at f
  have g : eC w (star (eA (t i.swap) : AdeleRingProduct E)) = ((Real.exp (t i.swap) : ℝ) : ℂ) := by
    show star (eC w (eA (t i.swap))) = _
    rw [eC_eA_eq_exp₃]; exact Complex.conj_ofReal _
  rw [g, ← Complex.ofReal_mul, ← Real.exp_add] at f
  have : Real.exp (t i.swap + t i) = 1 := by exact_mod_cast f
  simpa using this
theorem unitaryDatum_weight_eq (i : Fin 4) : (UnitaryWhittaker.unitaryDatumH E 2).wt (ix i) = (![2, 1, -1, -2] : Fin 4 → ℤ) i := by
  fin_cases i <;> simp [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, ix, ArithmeticGroupCohomology.ix4]
theorem up_inf {ω : AdelicUnitaryGroupTwoTwo E} (h : UnitaryWhittaker.Up (UnitaryWhittaker.unitaryDatumH E 2).wt ω) : IsInfiniteParabolic 1 ω ∧ IsInfiniteParabolic 2 ω := by
  refine ⟨infP_one_iff.2 fun i j e => ?_, infP_two_iff.2 fun i j e => ?_⟩
  · have : ω.1.val (ix i) (ix j) = 0 := h _ _ (by rw [unitaryDatum_weight_eq, unitaryDatum_weight_eq]; revert i j; decide)
    rw [this]; rfl
  · have : ω.1.val (ix i) (ix j) = 0 := h _ _ (by rw [unitaryDatum_weight_eq, unitaryDatum_weight_eq]; revert i j; decide)
    rw [this]; rfl
theorem gl {p a : AdelicUnitaryGroupTwoTwo E} {τ : Fin 4 → ℝ} (h1 : DegreeInvariance) (hp : IsInfiniteParabolic 1 p) (D : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) τ) :
    deg (UnitaryToAdelicGL4 p) (l0 E) + 2 * dC E * τ 0 ≤ deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a) (l0 E) :=
  le_deg_mul_of_finrank_one h1 D (Ch.linearIndependent_sb _) (Ch.span_range_sb_eq_stdW _) (τ 0) (· = 0) (fun w i hi => by
    rw [sb1, Y_single]; exact inv_entry_eq_zero_of_parabolic_one hp w i 0 (by revert i; decide)) (fun i hi => by subst hi; exact le_rfl)
theorem gw {p a : AdelicUnitaryGroupTwoTwo E} {τ : Fin 4 → ℝ} (h1 : DegreeInvariance) (hp : IsInfiniteParabolic 2 p) (D : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) τ) :
    deg (UnitaryToAdelicGL4 p) (W0 E) + 2 * dC E * (τ 0 + τ 1) ≤ deg (UnitaryToAdelicGL4 p * UnitaryToAdelicGL4 a) (W0 E) :=
  le_deg_mul_of_finrank_two h1 D (Ch.linearIndependent_sb _) (Ch.span_range_sb_eq_stdW _) (τ 0 + τ 1) (fun i => i.val < 2) (fun i => i.val < 2)
    (fun w i hi => by rw [sb_two_zero, Y_single]; exact inv_entry_eq_zero_of_parabolic_two hp w i 0 (by revert i; decide))
    (fun w i hi => by rw [sb_two_one, Y_single]; exact inv_entry_eq_zero_of_parabolic_two hp w i 1 (by revert i; decide))
    (fun i j ne a b => by
      have c : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by revert i j; decide
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_rfl
      · rw [add_comm])
theorem dv {d z B : ℝ} (d1 : 1 ≤ d) (B0 : 0 ≤ B) (h : d * z ≤ B) : z ≤ B := by
  by_contra c
  have c' := not_le.1 c
  nlinarith
theorem num {d T B c s r : ℝ} (d1 : 1 ≤ d) (B0 : 0 ≤ B) (c0 : 0 ≤ c) (k1 : r - s ≤ c) (k2 : -2 * r ≤ c)
    (A : -B + d * s ≤ d * T ∨ 2 * (-B + d * s) - (B + d * (s + r + 4 * c)) ≤ d * T)
    (Q : (-B + d * (s + r)) / 2 ≤ d * T ∨ (-B + d * (s + r)) - (B + d * (s + 4 * c)) ≤ d * T) :
    r ≤ |T| + 4 * c + 3 * B ∧ s ≤ 2 * (|T| + 4 * c + 3 * B) := by
  have t := le_abs_self T
  have t0 := abs_nonneg T
  have hr : r ≤ |T| + 4 * c + 3 * B := by
    rcases Q with q | q
    · have : s + r - 2 * T ≤ B := dv d1 B0 (by nlinarith)
      linarith
    · have : r - 4 * c - T ≤ 2 * B := dv d1 (by linarith) (by nlinarith)
      linarith
  refine ⟨hr, ?_⟩
  rcases A with q | q
  · have : s - T ≤ B := dv d1 B0 (by nlinarith)
    linarith
  · have : s - r - 4 * c - T ≤ 3 * B := dv d1 (by linarith) (by nlinarith)
    linarith
theorem tb (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) {T B c : ℝ} (B0 : 0 ≤ B) (c0 : 0 ≤ c) {ω a : AdelicUnitaryGroupTwoTwo E} {τ : Fin 4 → ℝ}
    (D : IsArchimedeanTorusElement (UnitaryToAdelicGL4 a) τ) (p1 : IsInfiniteParabolic 1 ω) (p2 : IsInfiniteParabolic 2 ω) (n2 : τ 2 = -τ 1) (n3 : τ 3 = -τ 0)
    (k1 : τ 1 - τ 0 ≤ c) (k2 : τ 2 - τ 1 ≤ c) (bl : -B ≤ deg (UnitaryToAdelicGL4 ω) (l0 E)) (bw : -B ≤ deg (UnitaryToAdelicGL4 ω) (W0 E))
    (bu : ∀ U : SubspaceOfFourSpace E, (finrank E U = 1 ∨ finrank E U = 2) → deg (UnitaryToAdelicGL4 ω) U ≤ B)
    (t0 : bH 0 (ω * a) ≤ T) (t1 : bH 1 (ω * a) ≤ T) :
    τ 1 ≤ |T| + 4 * c + 3 * B ∧ τ 0 ≤ 2 * (|T| + 4 * c + 3 * B) := by
  have G0 := gl h1 p1 D
  have G1 := gw h1 p2 D
  have kd := zero_lt_dC (E := E)
  have d1 : (1 : ℝ) ≤ 2 * dC E := by
    have : (1 : ℝ) ≤ dC E := by
      have := nonempty_complexPlaces₂ (E := E)
      exact_mod_cast Fintype.card_pos
    linarith
  have P2 : ∀ i j : Fin 4, i ≠ j → τ i + τ j ≤ τ 0 + τ 1 + 4 * c := by
    intro i j ne
    have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by
      revert i j; decide
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have P1 : ∀ i : Fin 4, τ i ≤ τ 0 + 4 * c := by
    intro i
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases this with rfl | rfl | rfl | rfl <;> linarith
  have U2 : ∀ U : SubspaceOfFourSpace E, finrank E U = 2 → deg (UnitaryToAdelicGL4 ω * UnitaryToAdelicGL4 a) U ≤ B + 2 * dC E * (τ 0 + τ 1 + 4 * c) := fun U hU => by
    have := deg_mul_le_of_finrank_two (x := UnitaryToAdelicGL4 ω) D hU P2
    linarith [bu U (Or.inr hU)]
  have U1 : ∀ U : SubspaceOfFourSpace E, finrank E U = 1 → deg (UnitaryToAdelicGL4 ω * UnitaryToAdelicGL4 a) U ≤ B + 2 * dC E * (τ 0 + 4 * c) := fun U hU => by
    have := deg_mul_le_of_finrank_one (x := UnitaryToAdelicGL4 ω) D hU P1
    linarith [bu U (Or.inl hU)]
  have A2b : A2 (deg (UnitaryToAdelicGL4 ω * UnitaryToAdelicGL4 a)) (l0 E) ≤ B + 2 * dC E * (τ 0 + τ 1 + 4 * c) :=
    csSup_le (Set.Nonempty.image _ ⟨W0 E, l0W, r1⟩) (by rintro _ ⟨U, ⟨_, b⟩, rfl⟩; exact U2 U b)
  have A1b : A1 (deg (UnitaryToAdelicGL4 ω * UnitaryToAdelicGL4 a)) (W0 E) ≤ B + 2 * dC E * (τ 0 + 4 * c) :=
    csSup_le (Set.Nonempty.image _ ⟨l0 E, l0W, r0⟩) (by rintro _ ⟨U, ⟨_, b⟩, rfl⟩; exact U1 U b)
  have f0 : F0 (deg (UnitaryToAdelicGL4 ω * UnitaryToAdelicGL4 a)) (l0 E) ≤ 2 * dC E * T := by
    simp only [bH, FlagHeight, if_true, map_mul] at t0
    rwa [one_div, inv_mul_le_iff₀ (by positivity)] at t0
  have f1 : F1 (deg (UnitaryToAdelicGL4 ω * UnitaryToAdelicGL4 a)) (W0 E) ≤ 2 * dC E * T := by
    simp only [bH, FlagHeight, one_ne_zero, if_false, map_mul] at t1
    rwa [one_div, inv_mul_le_iff₀ (by positivity)] at t1
  refine num d1 B0 c0 k1 (by linarith) ?_ ?_
  · rcases min_le_iff.1 f0 with q | q
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rcases min_le_iff.1 f1 with q | q
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
end TorusBoundFromHeights
end LocallySymmetricDeRham
end
end
section
open NumberField Module Matrix Topology Filter
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC eA tG jG φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SiegelSetHeightCompactness
open TwistedTraceFormula.C LinePlaneHeights DiagonalDegreeBounds TorusDirectionDiagonal HeightInvariance₂ PairingPreservedHeightRightInvariance HeightGrowthAlongTorus HeightLipschitz DegreeLowerBound₂ TorusBoundFromHeights
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem bH_le_of_deg_le {X : ℝ} (X0 : 0 ≤ X) (j : Fin 2) {y : AdelicUnitaryGroupTwoTwo E} (a : deg (UnitaryToAdelicGL4 y) (l0 E) ≤ X) (b : deg (UnitaryToAdelicGL4 y) (W0 E) ≤ X) :
    bH j y ≤ X := by
  have k := zero_lt_dC (E := E)
  have d := one_div_two_mul_le_one₂ (E := E)
  have k0 : 0 ≤ 1 / (2 * (dC E : ℝ)) := by positivity
  have f : FlagHeight j (deg (UnitaryToAdelicGL4 y)) ≤ X := by
    fin_cases j
    · simp only [FlagHeight, Fin.zero_eta, if_true]
      exact F0_le.trans a
    · simp only [FlagHeight, Fin.mk_one, one_ne_zero, if_false]
      linarith [F1_le (D := deg (UnitaryToAdelicGL4 y)) (L := W0 E)]
  calc bH j y ≤ 1 / (2 * (dC E : ℝ)) * X := mul_le_mul_of_nonneg_left f k0
    _ ≤ 1 * X := mul_le_mul_of_nonneg_right d X0
    _ = X := one_mul _
theorem sieg (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) (Ω : Set (AdelicUnitaryGroupTwoTwo E)) (c : ℝ) (hΩ : (UnitaryWhittaker.unitaryDatumH E 2).IsΩ Ω) :
    ∃ C : ℝ, ∀ x t, (UnitaryWhittaker.unitaryDatumH E 2).Sieg Ω c x t → ∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, bH j (γ * x) ≤ C * (1 + ‖t‖) := by
  obtain ⟨R, R1, hR⟩ := exists_height_bound_of_isCompact₂ hΩ.1
  obtain ⟨M, M0, hM⟩ := deg_up (E := E) h1 h2 hd
  have c0 := C0_pos (E := E)
  have lR := Real.log_nonneg R1
  have l5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  refine ⟨M + 2 * C0 E * (2 + Real.log R + Real.log 5), fun x t hS j γ hγ => ?_⟩
  obtain ⟨ω, hω, a, k, hk, rfl, ha, _⟩ := hS
  obtain ⟨g, hg⟩ := exists_isRationalPointU22 hγ
  have e : γ * (ω * a * k) = (γ * (ω * a)) * k := by group
  rw [e, right h1 j hk]
  have n0 := norm_nonneg t
  have hA := ht_a a t ha ‖t‖ fun i => by
    have := norm_le_pi_norm t i
    rwa [Real.norm_eq_abs] at this
  have ex1 : (1 : ℝ) ≤ Real.exp ‖t‖ := Real.one_le_exp n0
  have hA' : UnitaryWhittaker.ht a.1 ≤ 5 * Real.exp ‖t‖ := by linarith
  have hy : UnitaryWhittaker.ht (ω * a).1 ≤ R * (5 * Real.exp ‖t‖) :=
    (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul ω.1 a.1).trans (mul_le_mul (hR ω hω) hA' (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht a.1]) (by linarith))
  have ly : Real.log (UnitaryWhittaker.ht (ω * a).1) ≤ Real.log R + (Real.log 5 + ‖t‖) := by
    have := Real.log_le_log (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht (ω * a).1]) hy
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp] at this
  have ly0 := log_ht (E := E) (ω * a).1
  have X : ∀ L : SubspaceOfFourSpace E, (finrank E L = 1 ∨ finrank E L = 2) → deg (UnitaryToAdelicGL4 (γ * (ω * a))) L ≤
      M + 2 * C0 E * (1 + (Real.log R + (Real.log 5 + ‖t‖))) := fun L hL => by
    rw [trans h1 hg]
    refine (hM _ _ ?_).trans ?_
    · rw [LinearEquiv.finrank_map_eq]; exact hL
    · have := mul_le_mul_of_nonneg_left ly c0.le
      nlinarith
  have fin : M + 2 * C0 E * (1 + (Real.log R + (Real.log 5 + ‖t‖))) ≤ (M + 2 * C0 E * (2 + Real.log R + Real.log 5)) * (1 + ‖t‖) := by
    have q : 2 * C0 E ≤ M + 2 * C0 E * (2 + Real.log R + Real.log 5) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right q n0]
  refine (bH_le_of_deg_le (by positivity) j (X _ (Or.inl r0)) (X _ (Or.inr r1))).trans fin
theorem cpt (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hd : DegreeDuality) (hs : UnitaryWhittaker.UnitarySiegelSetAll) (hU : UnitaryLift.Unr E) (T : ℝ) : ∃ Q, IsCompact Q ∧
    ∀ x : AdelicUnitaryGroupTwoTwo E, (∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU _, bH j (γ * x) ≤ T) → ∃ γ ∈ UnitaryWhittaker.ΓU _, ∃ y ∈ Q, x = γ * y := by
  obtain ⟨Ω, c, hΩ, hS⟩ := hs E _ _ (UnitaryWhittaker.unitaryDatumH E 2) hU
  obtain ⟨R, R1, hR⟩ := exists_height_bound_of_isCompact₂ hΩ.1
  obtain ⟨Rk, Rk1, hRk⟩ := height_bounded_on_compact_subgroup (E := E)
  obtain ⟨M, M0, hM⟩ := deg_up (E := E) h1 h2 hd
  obtain ⟨Bl, Bl0, hBl⟩ := deg_lo (E := E) h1
  have c0 := C0_pos (E := E)
  have lR := Real.log_nonneg R1
  obtain ⟨B, hB⟩ : ∃ B, B = M + Bl + 4 * C0 E * (1 + Real.log R) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (|T| + 4 * |c| + 3 * B) + 2 * |c| := ⟨_, rfl⟩
  have cn := abs_nonneg c
  have tn := abs_nonneg T
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨R3, hR3⟩ : ∃ R3, R3 = R * (1 + 4 * Real.exp K) * Rk := ⟨_, rfl⟩
  refine ⟨_, isCompact_height_le₂ R3, fun x hx => ?_⟩
  obtain ⟨γ, hγ, t, ω, hω, a, k, hk, e, ha, hc⟩ := hS x
  have D := isD a t ha
  have tT : ∀ j, bH j (ω * a) ≤ T := fun j => by
    have := hx j γ hγ
    rwa [e, right h1 j hk] at this
  obtain ⟨p1, p2⟩ := up_inf (hΩ.2 ω hω)
  have hlog : Real.log (UnitaryWhittaker.ht ω.1) ≤ Real.log R := Real.log_le_log (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht ω.1]) (hR ω hω)
  have c2 : 2 * C0 E * (1 + Real.log (UnitaryWhittaker.ht ω.1)) ≤ 2 * C0 E * (1 + Real.log R) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have n3 : t (ix 3) = -t (ix 0) := by
    have := a_neg a t ha (ix 0)
    rw [show (ix 0).swap = ix 3 from rfl] at this
    linarith
  have n2 : t (ix 2) = -t (ix 1) := by
    have := a_neg a t ha (ix 1)
    rw [show (ix 1).swap = ix 2 from rfl] at this
    linarith
  have k1 : t (ix 1) - t (ix 0) ≤ |c| :=
    (hc (ix 0) (ix 1) (by rw [unitaryDatum_weight_eq, unitaryDatum_weight_eq]; decide)).trans (le_abs_self c)
  have k2 : t (ix 2) - t (ix 1) ≤ |c| :=
    (hc (ix 1) (ix 2) (by rw [unitaryDatum_weight_eq, unitaryDatum_weight_eq]; decide)).trans (le_abs_self c)
  have bb := tb h1 h2 hd (T := T) (c := |c|) B0 cn D p1 p2 n2 n3 k1 k2
    (by have := (hBl ω).1; rw [hB]; nlinarith) (by have := (hBl ω).2; rw [hB]; nlinarith)
    (fun U hU => by have := hM ω U hU; rw [hB]; nlinarith) (tT 0) (tT 1)
  have tK : ∀ i, |t i| ≤ K := fun i => by
    obtain ⟨i', rfl⟩ := ix.surjective i
    have : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 := by revert i'; decide
    obtain ⟨u1, u0⟩ : (t ∘ ix) 1 ≤ _ ∧ (t ∘ ix) 0 ≤ _ := bb
    simp only [Function.comp] at u1 u0
    rcases this with rfl | rfl | rfl | rfl <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith
  have hA := ht_a a t ha K tK
  have hk' := hRk k hk
  have hy : UnitaryWhittaker.ht (γ * x : AdelicUnitaryGroupTwoTwo E).1 ≤ R3 := by
    rw [e, hR3]
    refine (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul (ω * a).1 k.1).trans (mul_le_mul ?_ hk' (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht k.1]) (by positivity))
    exact (UnitaryWhittaker.AdelicUnitaryHeight.ht_mul ω.1 a.1).trans (mul_le_mul (hR ω hω) hA (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht a.1]) (by linarith))
  exact ⟨γ⁻¹, inv_mem hγ, γ * x, ⟨hy, by rw [UnitaryWhittaker.LatticeUnimodularity.ht_inv (UnitaryWhittaker.unitaryDatumH E 2)]; exact hy⟩, by group⟩
end SiegelSetHeightCompactness
end LocallySymmetricDeRham
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
open HeightInvariance₂ PairingPreservedHeightRightInvariance HeightGrowthAlongTorus HeightComparison HeightLipschitz DegreeLowerBound₂ SiegelSetHeightCompactness
theorem unitaryTwoTwoHeights_holds : UnitaryTwoTwoHeights := fun h1 h2 hs _ E _ _ hU =>
  have hd := TwistedTraceFormula.C.dual
  ⟨bH, {
    inv := by
      intro j
      fin_cases j
      · exact fun γ hγ hp x => height_zero_mul_left_of_infP_one h1 hγ hp x
      · exact fun γ hγ hp x => inv1 h1 hγ hp x
    uniq := by
      intro j
      fin_cases j
      · exact fun γ hγ x p p' => infP_one_of_height_zero_pos h1 h2 hd hγ p p'
      · exact fun γ hγ x p p' => infP_two_of_height_one_pos h1 h2 hd hγ p p'
    right := fun j k hk x => right h1 j hk x
    usc := usc h1 h2 hd
    lip := lipschitz_exists_abs_height_mul_sub_le h1 h2 hd
    up := by
      intro j
      fin_cases j
      · exact fun p a t hp ha t0 => up0 h1 h2 hd hp ha t0
      · exact fun p a t hp ha t0 => up1 h1 h2 hd hp ha t0
    cmp := by
      intro j j' ne
      fin_cases j <;> fin_cases j'
      · exact absurd rfl ne
      · exact fun γ hγ p a t hp ha t0 b0 b1 => height_one_le_mul_splitTorusElement h1 h2 hd hγ hp ha t0 b0 b1
      · exact fun γ hγ p a t hp ha t0 b0 b1 => height_zero_le_mul_splitTorusElement h1 h2 hd hγ hp ha t0 b0 b1
      · exact absurd rfl ne
    cpt := cpt h1 h2 hd hs hU
    sieg := sieg h1 h2 hd }⟩
end LocallySymmetricDeRham
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E)
theorem adelicUnitaryGroup_structure : LG (AdelicUnitaryGroupTwoTwo E) := {}
attribute [local instance] adelicUnitaryGroup_structure
theorem unimodular_haar_map : IsTwoSidedHaarMeasure (u.g.μ.map u.eH) := UnitaryBaseChange.LatticeDatumSpectrum.unimodularHaar_map_equiv u.eH u.g.μ
def latE : UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ≃ u.g.Γ where
  toFun γ := ⟨u.eH.symm γ.1, (u.lat _).2 (by simpa using γ.2)⟩
  invFun x := ⟨u.eH x.1, (u.lat _).1 x.2⟩
  left_inv γ := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
theorem fd_tr : SymplecticTransfer.IsSubgroupFundamentalDomain (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) (u.eH '' u.g.D) (u.g.μ.map u.eH) := by
  refine u.g.hD.image_of_equiv u.eH.toHomeomorph.toEquiv ?_ (latE u) ?_
  · exact (MeasurePreserving.symm u.eH.toHomeomorph.toMeasurableEquiv ⟨u.eH.continuous.measurable, rfl⟩).quasiMeasurePreserving
  · intro γ x
    show u.eH ((latE u γ).1 * x) = γ.1 * u.eH x
    simp [latE]
theorem eH_symm_mem_comap (U : Subgroup (AdelicUnitaryGroupTwoTwo E)) (x : U) : u.eH.symm x.1 ∈ U.comap u.eH.toMulEquiv.toMonoidHom := by
  rw [Subgroup.mem_comap]
  show u.eH (u.eH.symm x.1) ∈ U
  simp
def eU (U : Subgroup (AdelicUnitaryGroupTwoTwo E)) : U ≃ₜ* (U.comap u.eH.toMulEquiv.toMonoidHom) where
  toFun x := ⟨u.eH.symm x.1, eH_symm_mem_comap u U x⟩
  invFun y := ⟨u.eH y.1, y.2⟩
  left_inv x := Subtype.ext (u.eH.apply_symm_apply _)
  right_inv y := Subtype.ext (u.eH.symm_apply_apply _)
  map_mul' x y := Subtype.ext (map_mul u.eH.symm x.1 y.1)
  continuous_toFun := Continuous.subtype_mk (u.eH.symm.continuous.comp continuous_subtype_val) (eH_symm_mem_comap u U)
  continuous_invFun := Continuous.subtype_mk (u.eH.continuous.comp continuous_subtype_val) fun y => y.2
def subgroupLatticeTransfer (U : Subgroup (AdelicUnitaryGroupTwoTwo E)) : u.g.Γ.subgroupOf (U.comap u.eH.toMulEquiv.toMonoidHom) ≃
    (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))).subgroupOf U where
  toFun x := ⟨(eU u U).symm x.1, (u.lat _).1 x.2⟩
  invFun y := ⟨eU u U y.1, (u.lat _).2 (by
    show u.eH (u.eH.symm y.1.1) ∈ _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact Subgroup.mem_subgroupOf.1 y.2)⟩
  left_inv x := Subtype.ext ((eU u U).apply_symm_apply _)
  right_inv y := Subtype.ext ((eU u U).symm_apply_apply _)
theorem cusp_tr {φ : u.g.H → ℂ} (h : SymplecticTransfer.Cuspidal u.g.Γ u.g.𝒩 φ) :
    SymplecticTransfer.Cuspidal (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) (UnitaryWhittaker.unitaryDatumH E 2).𝒩 (φ ∘ u.eH.symm) := by
  intro U hU ν Q q g
  have hU' := (u.rad _).2 ⟨U, hU, rfl⟩
  let e := eU u U
  let e' := e.toHomeomorph
  have me : MeasurableEmbedding e' := e'.measurableEmbedding
  obtain ⟨K, hK, hQ⟩ := q.2.2.2
  have q' : SymplecticTransfer.IsQ u.g.Γ (U.comap u.eH.toMulEquiv.toMonoidHom) (ν.map e') (e' '' Q) := by
    have := q.1
    refine ⟨e.isHaarMeasure_map ν, ?_, ?_, e' '' K, hK.image e'.continuous, Set.image_mono hQ⟩
    · refine q.2.1.image_of_equiv e'.toEquiv ?_ (subgroupLatticeTransfer u U) ?_
      · exact (MeasurePreserving.symm e'.toMeasurableEquiv ⟨e'.continuous.measurable, rfl⟩).quasiMeasurePreserving
      · intro γ x
        show e ((subgroupLatticeTransfer u U γ).1 * x) = γ.1 * e x
        rw [map_mul]
        congr 1
        exact e.apply_symm_apply γ.1
    · rw [me.map_apply, e'.injective.preimage_image, q.2.2.1]
  have h0 := h _ hU' _ _ q' (u.eH.symm g)
  rw [me.setIntegral_map, e'.injective.preimage_image] at h0
  have e2 : ∀ x : U, (φ ∘ u.eH.symm) (x.1 * g) = φ ((e' x).1 * u.eH.symm g) := fun x => by
    show φ (u.eH.symm (x.1 * g)) = φ (u.eH.symm x.1 * u.eH.symm g)
    rw [map_mul]
  simp only [e2]
  exact h0
theorem c2_tr {φ : u.g.H → ℂ} (h : φ ∈ SymplecticTransfer.C2 u.g.Γ u.g.𝒩 u.g.μ u.g.D) :
    φ ∘ u.eH.symm ∈ SymplecticTransfer.C2 (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) (UnitaryWhittaker.unitaryDatumH E 2).𝒩 (u.g.μ.map u.eH) (u.eH '' u.g.D) ∧
      eLpNorm (φ ∘ u.eH.symm) 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D)) = eLpNorm φ 2 (u.g.μ.restrict u.g.D) := by
  have me : MeasurableEmbedding u.eH := u.eH.toHomeomorph.measurableEmbedding
  have e0 : (u.g.μ.map u.eH).restrict (u.eH '' u.g.D) = (u.g.μ.restrict u.g.D).map u.eH := by
    rw [me.restrict_map, u.eH.injective.preimage_image]
  have nrm : eLpNorm (φ ∘ u.eH.symm) 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D)) = eLpNorm φ 2 (u.g.μ.restrict u.g.D) := by
    rw [e0, me.eLpNorm_map_measure]
    congr 1
    funext x
    simp
  have hc : Continuous (φ ∘ u.eH.symm) := h.1.comp u.eH.symm.continuous
  exact ⟨⟨hc, fun γ hγ z => by
    show φ (u.eH.symm (γ * z)) = φ (u.eH.symm z)
    rw [map_mul]
    exact h.2.1 _ ((u.lat _).2 (by simpa using hγ)) _, memLp_iff.2 (nrm.trans_lt (memLp_iff.1 h.2.2.1)), cusp_tr u h.2.2.2⟩, nrm⟩
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E)
attribute [local instance] adelicUnitaryGroup_structure
theorem val_reindex_symm_eq_submatrix {A : Type} [CommRing A] (g : GL (Fin 4) A) :
    (ArithmeticGroupCohomology.reindexGLFour.symm g).val = g.val.submatrix ArithmeticGroupCohomology.ix4 ArithmeticGroupCohomology.ix4 := by
  have h := reindex_eq_submatrix (ArithmeticGroupCohomology.reindexGLFour.symm g)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]
  ext a b
  simp
theorem continuous_reindex₃ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (ArithmeticGroupCohomology.reindexGLFour : GL (UnitaryLift.EvenUnitaryIndex 2) A → GL (Fin 4) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ (ArithmeticGroupCohomology.reindexGLFour : GL (UnitaryLift.EvenUnitaryIndex 2) A → GL (Fin 4) A)) = fun g => g.val.submatrix ArithmeticGroupCohomology.ix4.symm ArithmeticGroupCohomology.ix4.symm :=
      funext fun g => reindex_eq_submatrix g
    rw [this]
    exact Units.continuous_val.matrix_submatrix _ _
  · have : (fun g => (ArithmeticGroupCohomology.reindexGLFour g)⁻¹.val : GL (UnitaryLift.EvenUnitaryIndex 2) A → _) = fun g => (g⁻¹).val.submatrix ArithmeticGroupCohomology.ix4.symm ArithmeticGroupCohomology.ix4.symm :=
      funext fun g => by rw [← map_inv, reindex_eq_submatrix]
    show Continuous (fun g => ((ArithmeticGroupCohomology.reindexGLFour g)⁻¹).val)
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_submatrix _ _
theorem continuous_reindex_symm₂ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (ArithmeticGroupCohomology.reindexGLFour.symm : GL (Fin 4) A → GL (UnitaryLift.EvenUnitaryIndex 2) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ (ArithmeticGroupCohomology.reindexGLFour.symm : GL (Fin 4) A → GL (UnitaryLift.EvenUnitaryIndex 2) A)) = fun g => g.val.submatrix ArithmeticGroupCohomology.ix4 ArithmeticGroupCohomology.ix4 :=
      funext fun g => val_reindex_symm_eq_submatrix g
    rw [this]
    exact Units.continuous_val.matrix_submatrix _ _
  · have : (fun g => (ArithmeticGroupCohomology.reindexGLFour.symm g)⁻¹.val : GL (Fin 4) A → _) = fun g => (g⁻¹).val.submatrix ArithmeticGroupCohomology.ix4 ArithmeticGroupCohomology.ix4 :=
      funext fun g => by rw [← map_inv, val_reindex_symm_eq_submatrix]
    show Continuous (fun g => ((ArithmeticGroupCohomology.reindexGLFour.symm g)⁻¹).val)
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_submatrix _ _
def MatrixAtComplexPlace (M : UnitaryLift.EvenUnitaryIndex 2 → UnitaryLift.EvenUnitaryIndex 2 → LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (i : u.A.I) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun p q => (M (ArithmeticGroupCohomology.ix4.symm p) (ArithmeticGroupCohomology.ix4.symm q)).2 (u.pl i)
theorem placeMatrixMap_add (W W') : fc u (W + W') = fc u W + fc u W' := by simp only [fc, mul_add, add_mul]
theorem placeMatrixMap_smul (s : ℝ) (W) : fc u (s • W) = s • fc u W := by
  have e : ∀ X : Matrix (Fin 4) (Fin 4) ℂ, s • X = (s : ℂ) • X := fun X => by ext; simp
  simp only [fc]
  rw [e, e, Matrix.mul_smul, Matrix.smul_mul]
def RealComponentLinearMap : (UnitaryLift.EvenUnitaryIndex 2 → UnitaryLift.EvenUnitaryIndex 2 → LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) →ₗ[ℝ] AA u where
  toFun M i := fc u (MatrixAtComplexPlace u M i)
  map_add' M M' := by
    funext i
    rw [Pi.add_apply, ← placeMatrixMap_add]
    congr 1
  map_smul' s M := by
    funext i
    rw [Pi.smul_apply, RingHom.id_apply, ← placeMatrixMap_smul]
    congr 1
theorem r_Lm (g : AdelicUnitaryGroupTwoTwo E) : u.S.r ((hh u).symm g).1 = RealComponentLinearMap u (LocalHarmonicAnalysis.FlathNumberField.matL g.1) := by
  funext i
  rw [u.r, infinite_component_eq_conj_hh₂]
  simp only [ContinuousMulEquiv.apply_symm_apply]
  show fc u _ = fc u _
  congr 1
theorem tensor_mem_testFunctions {a : u.A.ArchimedeanUnitaryProduct → ℂ} {f : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 → ℂ} (hcs : HasCompactSupport a) (hsm : UnitaryBaseChange.IsLocallySmoothRestriction u.S.toLG a) (hf : IsLocallyConstantCompactSupport₂ f) :
    (fun z : AdelicUnitaryGroupTwoTwo E => u.g.tensorTestFunction₂ a f (u.eH.symm z)) ∈ UnitaryWhittaker.UnitaryTestFunctions (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) := by
  obtain ⟨F, hF, hF'⟩ := UnitaryBaseChange.LatticeDatumSpectrum.ext_smooth u.S.emb hcs hsm
  let rh : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ≃ₜ GL (Fin 4) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨ArithmeticGroupCohomology.reindexGLFour.toEquiv, continuous_reindex₃, continuous_reindex_symm₂⟩
  have hi : Topology.IsClosedEmbedding (fun y : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 => ArithmeticGroupCohomology.reindexGLFour (u.ef y).1) :=
    rh.isClosedEmbedding.comp (UnitaryLift.isClosedEmbedding_unitaryGroup_val.comp u.ef.toHomeomorph.isClosedEmbedding)
  obtain ⟨b, hb, hb'⟩ := UnitaryBaseChange.LatticeDatumSpectrum.ext_lc LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles hi hf.1 hf.2
  refine Submodule.subset_span ⟨?_, F ∘ (RealComponentLinearMap u).toContinuousLinearMap, b ∘ ArithmeticGroupCohomology.reindexGLFour, hF.comp (RealComponentLinearMap u).toContinuousLinearMap.contDiff,
    hb.comp_continuous continuous_reindex₃, fun g => ?_⟩
  · have h0 : HasCompactSupport fun p : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 => a p.1 * f p.2 :=
      HasCompactSupport.intro (hcs.isCompact.prod hf.2.isCompact) fun p hp => by
        by_cases h1 : p.1 ∈ tsupport a
        · have h2 : p.2 ∉ tsupport f := fun h2 => hp ⟨h1, h2⟩
          rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    exact h0.comp_homeomorph (hh u).symm.toHomeomorph
  · have e0 : u.g.e (u.eH.symm g) = (hh u).symm g := rfl
    have e1 : LocalHarmonicAnalysis.FlathNumberField.pF g.1 = (u.ef ((hh u).symm g).2).1 := by
      refine Units.ext ?_
      rw [finite_component_eq_hh]
      simp only [ContinuousMulEquiv.apply_symm_apply]
      rfl
    show a (u.g.e (u.eH.symm g)).1 * f (u.g.e (u.eH.symm g)).2 = F (RealComponentLinearMap u (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) * b (ArithmeticGroupCohomology.reindexGLFour (LocalHarmonicAnalysis.FlathNumberField.pF g.1))
    rw [e0, e1, hb', ← r_Lm, ← hF']
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.BlockTriangularGrading
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] (u : UnitaryTwoTwo E)
attribute [local instance] adelicUnitaryGroup_structure
theorem hh_e_eq_eH (y : u.g.H) : hh u (u.g.e y) = u.eH y := by simp [hh]
theorem convolution_tensor_eq_integral {a : u.A.ArchimedeanUnitaryProduct → ℂ} {f : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 → ℂ} {φ : u.g.H → ℂ} (y : u.g.H) :
    LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) (fun z => u.g.tensorTestFunction₂ a f (u.eH.symm z)) (φ ∘ u.eH.symm) (u.eH y) =
      ∫ x, u.g.tensorTestFunction₂ a f x * φ (y * x) ∂u.g.μ := by
  have me : MeasurableEmbedding u.eH := u.eH.toHomeomorph.measurableEmbedding
  rw [LocalHarmonicAnalysis.CuspFormDecay.cv, me.integral_map]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [← map_mul]
theorem nu_haar : (u.g.μ.map u.eH).IsHaarMeasure := (unimodular_haar_map u).toIsHaarMeasure
theorem num_bd {V L C C2 C' T x : ℝ} (hL : 0 ≤ L) (h2 : 0 ≤ C2) (hT : 0 ≤ T) (hv : V ≤ C * (C2 * L) * Real.exp (-1 * T)) :
    V ≤ |C| * C2 * Real.exp 1 * L ∧ (x ≤ C' * (1 + T) → V ≤ |C| * C2 * Real.exp 1 * L * Real.exp (-(1 / max C' 1) * x)) := by
  have p1 : 0 < max C' 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hv' : V ≤ |C| * C2 * L * Real.exp (-T) := by
    refine hv.trans ?_
    rw [neg_one_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hB : 0 ≤ |C| * C2 * L := by positivity
  refine ⟨hv'.trans ?_, fun h3 => hv'.trans ?_⟩
  · rw [mul_right_comm (|C| * C2) (Real.exp 1) L]
    refine mul_le_mul_of_nonneg_left ?_ hB
    exact Real.exp_le_exp.2 (by linarith)
  · have t0 : 0 ≤ 1 + T := by linarith
    have h5 : x ≤ max C' 1 * (1 + T) := h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t0)
    have h6 : 1 / max C' 1 * x ≤ 1 + T := by
      rw [one_div, inv_mul_le_iff₀ p1]; exact h5
    rw [mul_right_comm (|C| * C2) (Real.exp 1) L, mul_assoc (|C| * C2 * L)]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
theorem pt_bd {hSgΩ : Set (AdelicUnitaryGroupTwoTwo E)} {c C C' C2 r : ℝ} {K2 : Set (AdelicUnitaryGroupTwoTwo E)} {b : Fin 2 → AdelicUnitaryGroupTwoTwo E → ℝ} (α : AdelicUnitaryGroupTwoTwo E → ℂ)
    (hcov : ∀ g : AdelicUnitaryGroupTwoTwo E, ∃ γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)), ∃ t, (UnitaryWhittaker.unitaryDatumH E 2).Sieg hSgΩ c (γ * g) t)
    (C20 : 0 ≤ C2) (hl2 : ∀ φ, UnitaryWhittaker.Aut φ → MemLp φ 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D)) → UnitaryWhittaker.LocBd (u.g.μ.map u.eH) K2
      (C2 * (eLpNorm φ 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D))).toReal) r φ)
    (hC : ∀ φ B, 0 ≤ B → UnitaryWhittaker.Aut φ → UnitaryWhittaker.LocBd (u.g.μ.map u.eH) K2 B r φ → SymplecticTransfer.Cuspidal (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) (UnitaryWhittaker.unitaryDatumH E 2).𝒩 φ →
      ∀ g t, (UnitaryWhittaker.unitaryDatumH E 2).Sieg hSgΩ c g t → ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α φ g‖ ≤ C * B * Real.exp (-1 * ‖t‖))
    (hC' : ∀ x t, (UnitaryWhittaker.unitaryDatumH E 2).Sieg hSgΩ c x t → ∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)), b j (γ * x) ≤ C' * (1 + ‖t‖))
    (φ : u.g.H → ℂ) (hφ : φ ∈ SymplecticTransfer.C2 u.g.Γ u.g.𝒩 u.g.μ u.g.D) (z : AdelicUnitaryGroupTwoTwo E) :
    ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z‖ ≤ |C| * C2 * Real.exp 1 * (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal ∧
    ∀ j, ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z‖ ≤ |C| * C2 * Real.exp 1 * (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal *
      Real.exp (-(1 / max C' 1) * b j z) := by
  obtain ⟨h2, nrm⟩ := c2_tr u hφ
  have aut : UnitaryWhittaker.Aut (φ ∘ u.eH.symm) := ⟨h2.1, h2.2.1⟩
  obtain ⟨γ, hγ, t, ht⟩ := hcov z
  have hL : 0 ≤ (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal := ENNReal.toReal_nonneg
  have hv := hC _ (C2 * (eLpNorm (φ ∘ u.eH.symm) 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D))).toReal) (by positivity) aut
    (hl2 _ aut h2.2.2.1) h2.2.2.2 (γ * z) t ht
  have e1 : LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) (γ * z) = LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, aut.2 γ hγ]
  rw [e1, nrm] at hv
  have n := fun x => num_bd (C' := C') (x := x) hL C20 (norm_nonneg t) hv
  refine ⟨(n 0).1, fun j => (n (b j z)).2 ?_⟩
  have h3 := hC' _ t ht j _ (inv_mem hγ)
  rwa [inv_mul_cancel_left] at h3
theorem dec_core (hSg : UnitaryWhittaker.StSieg (UnitaryWhittaker.unitaryDatumH E 2)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumH E 2))
    {b : Fin 2 → AdelicUnitaryGroupTwoTwo E → ℝ} (hb : StandardHeights (E := E) b) (α : AdelicUnitaryGroupTwoTwo E → ℂ) (hT : α ∈ UnitaryWhittaker.UnitaryTestFunctions (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) :
    ∃ B ε : ℝ, 0 < ε ∧ ∀ φ : u.g.H → ℂ, φ ∈ SymplecticTransfer.C2 u.g.Γ u.g.𝒩 u.g.μ u.g.D → ∀ z,
      ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z‖ ≤ B * (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal ∧
      ∀ j, ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z‖ ≤ B * (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal * Real.exp (-ε * b j z) := by
  have hr := nu_haar u
  refine Exists.elim ((hDc (u.g.μ.map u.eH) hr).1 _ hT) fun K2 k1 => ?_
  refine Exists.elim hSg fun Ω k2 => Exists.elim k2 fun c k3 => ?_
  refine Exists.elim ((hDc (u.g.μ.map u.eH) hr).2.1 _ (fd_tr u) K2 k1.1) fun C2 k4 => Exists.elim k4 fun r k5 => ?_
  refine Exists.elim (k1.2 Ω c r 1 k3.1) fun C k6 => Exists.elim (hb.sieg Ω c k3.1) fun C' k7 => ?_
  have p1 : 0 < max C' 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  exact ⟨|C| * C2 * Real.exp 1, 1 / max C' 1, by positivity, fun φ hφ z => pt_bd u α k3.2 k5.1 k5.2 k6 k7 φ hφ z⟩
theorem decA (hSg : UnitaryWhittaker.StSieg (UnitaryWhittaker.unitaryDatumH E 2)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumH E 2))
    {b : Fin 2 → AdelicUnitaryGroupTwoTwo E → ℝ} (hb : StandardHeights (E := E) b) (C0 : Cusps u.S (latticeImage u.g) u.Kf 2) (hC0 : ∀ j x, C0.b j x = b j (hh u x)) :
    SmoothedCuspFormDecay u.g C0 := by
  intro a f hcs hsm hf
  refine Exists.elim (dec_core u hSg hDc hb _ (tensor_mem_testFunctions u hcs hsm hf)) fun B h => Exists.elim h fun ε k =>
    ⟨B, ε, k.1, fun φ y => ?_⟩
  have h1 := k.2 φ.1 φ.2 (u.eH y)
  have e0 := congrArg norm (convolution_tensor_eq_integral u (a := a) (f := f) (φ := φ.1) y)
  have e1 := EisensteinContinuation.N.norm_hilbertEmbedding (cuspidalL2Space_closed_invariant u.g.hD) φ
  have e2 := fun j => (hC0 j (u.g.e y)).trans (congrArg (b j) (hh_e_eq_eH u y))
  refine ⟨e0.symm.trans_le (h1.1.trans_eq (congrArg (B * ·) e1.symm)), fun j => e0.symm.trans_le ((h1.2 j).trans_eq ?_)⟩
  exact congrArg₂ (fun s s' => B * s * Real.exp (-ε * s')) e1.symm (e2 j).symm
end LocallySymmetricDeRham.BlockTriangularGrading
end
end
section
set_option linter.unusedVariables false
namespace LocallySymmetricDeRham
theorem cusp22_holds : Cusp22 := fun hI hS hH hD E _ _ hU u b hb =>
  ⟨BlockTriangularGrading.cusps u (hI E _ _ (UnitaryWhittaker.unitaryDatumH E 2) hU) (hH E _) hb,
    BlockTriangularGrading.decA u (hS E _ _ (UnitaryWhittaker.unitaryDatumH E 2) hU) (hD E _ _ (UnitaryWhittaker.unitaryDatumH E 2) hU) hb _ fun _ _ => rfl⟩
end LocallySymmetricDeRham
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InertSplitComponents
open IsotypicHarmonicDegree
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def NoOtherDegreeContribution : Prop := Hyps → UnitaryTraceFormula.AllK fun E _ _ => UnitaryTraceFormula.IsLargeCMField E 4 → ∀ (u : UnitaryTwoTwo E) (M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)) i I h, u.HarmonicModuleData M i I h →
  UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M → IsDeRhamModel₂ u h → ∀ (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T),
  ProductLevelTwoTwo L S → (∃ w ∈ S, TypeAt L w) → ∀ k θ y, Eig u a h k θ y → NoLow a S θ →
  ∀ (N : Submodule ℂ M.Y) (f : Module.End ℂ M.Y) (ρ : ∀ w : Pl E, Rp (GLv (Fin 4) w)), IsIrreducibleSubrepresentation M N → (∀ z ∈ N, HasDegree₂ k (h z)) →
    UnitaryBaseChange.UnitaryDescentAscent.Eqv M f → f y ≠ 0 → f y ∈ N → (∀ w, cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w (ρ w)) →
  ∀ v ∉ S, cP v ≠ v → ∀ N' k', IsIrreducibleSubrepresentation M N' → (∀ z ∈ N', HasDegree₂ k' (h z)) → k' ≠ 4 * Fintype.card (AutomorphicRepresentationsGL.CP E) → UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N' →
    (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → UnitaryTraceFormula.IsSplitLocalComponent u.q M N' w (ρ w)) →
    ∀ ρ', UnitaryTraceFormula.IsSplitLocalComponent u.q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v 4 1)
theorem comp {G : Type} [Group G] {M : Rp G} (hS : UnitaryBaseChange.UnitaryDescentAscent.IsSemisimpleRepresentation₂ M) {y : M.Y} (y0 : y ≠ 0) :
    ∃ (N : Submodule ℂ M.Y) (f : Module.End ℂ M.Y), IsIrreducibleSubrepresentation M N ∧ UnitaryBaseChange.UnitaryDescentAscent.Eqv M f ∧ f y ≠ 0 ∧ f y ∈ N ∧
      N ≤ Submodule.span ℂ (Set.range fun g => M.π g y) := by
  set V := Submodule.span ℂ (Set.range fun g => M.π g y) with hV
  have inv : UnitaryBaseChange.UnitaryDescentAscent.IsInvariantSubmodule M V := fun g z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g', rfl⟩ := hx
      exact Submodule.subset_span ⟨g * g', by simp [map_mul]⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c x _ h => rw [map_smul]; exact V.smul_mem c h
  have ne : V ≠ ⊥ := fun e => y0 ((Submodule.mem_bot ℂ).1 (e ▸ Submodule.subset_span ⟨1, by simp⟩))
  obtain ⟨N, hNV, hN⟩ := hS.2 V inv ne
  obtain ⟨p, a, b, c⟩ := hS.1 N hN.2.1
  refine ⟨N, p, hN, a, fun e => hN.1 ?_, b y, hNV⟩
  have k : ∀ z ∈ V, p z = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g', rfl⟩ := hx
      rw [a g', e, map_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c x _ h => rw [map_smul, h, smul_zero]
  exact (Submodule.eq_bot_iff _).2 fun z hz => (c z hz).symm.trans (k z (hNV hz))
theorem phiModuleDegree_span (u : UnitaryTwoTwo E) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {i I} {h : M.Y →ₗ[ℂ] Frm u.A.ArchimedeanUnitaryProduct (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) u.ι} (hm : u.HarmonicModuleData M i I h) {k : ℕ}
    {y : M.Y} (hy : HasDegree₂ k (h y)) : ∀ z ∈ Submodule.span ℂ (Set.range fun g => M.π g y), HasDegree₂ k (h z) := fun z hz => by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    intro x P hP
    rw [hm.rep.eqv g y x]
    exact hy _ P hP
  | zero => intro x P hP; simp
  | add a b _ _ ha hb => intro x P hP; simp [ha x P hP, hb x P hP]
  | smul c a _ h' => intro x P hP; simp [h' x P hP]
theorem piP_of_noOtherDegreeContribution (H : NoOtherDegreeContribution) : PiP := by
  intro hy' E _ _ hB u M i I h hm hHM hMdl L S T _ _ a hL hT θ y hy hNL
  have hyp := hy'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, obj580, unitaryTwoTwoSupertrace_holds₂, exists_lowerBlock_rep_of_frame_change, in1, upA, geo, epl, -, -, -, tm, -, -, -, luu⟩ := hy'
  have in1' := in1
  obtain ⟨i0, hl0, -, -, -, -, -, locr, -, -, -, gpk, -⟩ := in1'
  have os0 : UnitaryTraceFormula.LocalOrbitalIntegralBasics := i0.2.2.1
  have hSS : UnitaryBaseChange.UnitaryDescentAscent.IsSemisimpleRepresentation₂ M := UnitaryBaseChange.UnitaryDescentAscent.ss u.unitaryFiniteAdelicGroupProperty hHM
  obtain ⟨N, f, hN, hf, f0, fN, hNV⟩ := comp hSS hy.2.1
  have deg : ∀ z ∈ N, HasDegree₂ (4 * Fintype.card (AutomorphicRepresentationsGL.CP E)) (h z) := fun z hz => phiModuleDegree_span u hm hy.1.2 z (hNV hz)
  have iso : IsIsotypicVector (u.lev L) M (f y) := fun g => by rw [← hf g, hy.1.1 g, map_smul]
  have eig : ∀ t, M.π.asAlgebraHom (lift u (a.op t)) (f y) = θ t • f y := fun t => by
    rw [← alg_eq (ρ := M) (ρ' := M) f hf, hy.2.2 t, map_smul]
  obtain ⟨W⟩ := UnitaryTraceFormula.EvenRankSpectralSide.ex_half (E := E)
  obtain ⟨ι, c, Y, σ, gx⟩ := gpk i0 hl0 locr E 4 u.𝔅 u.A u.q (by norm_num) M hHM W
  have ex : ∀ w, ∃ ρ : Rp (GLv (Fin 4) w), cP w ≠ w → UnitaryTraceFormula.IsSplitLocalComponent u.q M N w ρ := fun w => by
    by_cases e : cP w = w
    · exact ⟨⟨ℂ, 1⟩, fun n => (n e).elim⟩
    · obtain ⟨ρ, hρ⟩ := (gx.uniq N hN w e).1
      exact ⟨ρ, fun _ => hρ⟩
  choose ρ hρ using ex
  have sch : ∀ w, cP w ≠ w → UnitaryBaseChange.UnitaryDescentAscent.IsSchurIrreducible (ρ w) := fun w hw =>
    UnitaryBaseChange.UnitaryDescentAscent.isSchurIrreducible_of_irred_of_admissible (hρ w hw).1.2 (locr os0 hl0 E 4 w (by norm_num) (ρ w) (hρ w hw).1).1
  obtain ⟨J, hJ, eK, hJS⟩ := hL.prod
  obtain ⟨J', hJ', hJS', hker⟩ := hL.ker
  have sph : UnitaryTraceFormula.IsSphericalAtInertPlaces u.q M N := ⟨f y, fN, f0, fun g hg => by
    have m : u.ef g ∈ L.K := eK ▸ mem_inert u hJS hL.split g hg
    have m' := mem_inert u hJS' hL.split g hg
    have := isoK iso (u.ef g) m
    rw [ContinuousMulEquiv.symm_apply_apply, hker ⟨_, m⟩ m'] at this
    simpa using this⟩
  have spw : ∀ w, cP w ≠ w → w ∉ S → (ρ w).Sph := fun w hw hS => by
    obtain ⟨j, hj, -⟩ := luu E w hw
    obtain ⟨v, v0, hv⟩ := locEig hj (hρ w hw) (sch w hw) hN fN f0
    have hc : cP w ∉ S := fun m => hS (by
      have := (hL.split _ m).2
      rwa [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w] at this)
    refine ⟨v, v0, fun k hk => ?_⟩
    have m : j k ∈ L.K := eK ▸ mem_loc hJS hj hS hc hk
    have m' := mem_loc hJS' hj hS hc hk
    have := isoK iso (j k) m
    rw [hker ⟨_, m⟩ m'] at this
    have := grp_eig hv (c := 1) (z := k) (by simpa using this)
    simpa using this
  obtain ⟨w₀, hw0, hty⟩ := hT
  have hs0 := (hL.split w₀ hw0).1
  have sc : AutomorphicRepresentationsGL.SC (ρ w₀) := by
    obtain ⟨j, hj, -⟩ := luu E w₀ hs0
    obtain ⟨v, v0, hv⟩ := locEig hj (hρ w₀ hs0) (sch w₀ hs0) hN fN f0
    exact ((obj580 i0 tm luu E hB.1.1 u).2 L S hL).2.2.2.2 w₀ hw0 hty |>.2 j hj (ρ w₀) (hρ w₀ hs0).1
      ⟨v, v0, fun x hx => grp_eig hv (isoK iso _ hx)⟩
  obtain ⟨Pi, c1, c2, c3⟩ := exists_lowerBlock_rep_of_frame_change in1 upA unitaryTwoTwoSupertrace_holds₂ geo epl obj580 tm luu E hB u M i I h hm N _ S ρ w₀ hN deg sph
    (fun w hw => ⟨hρ w hw, spw w hw⟩) hL.split hw0 sc
    (fun v hv hv' N' k' hN' hd' odd hsph hloc ρ' hρ' => H hyp E hB u M i I h hm hHM hMdl L S T a hL ⟨w₀, hw0, hty⟩ _ θ y hy hNL N f ρ
      hN deg hf f0 fN (fun w hw => hρ w hw) v hv hv' N' k' hN' hd'
      (fun e => by rw [e] at odd; exact (Nat.not_odd_iff_even.2 ⟨_, rfl⟩) odd) hsph hloc ρ' hρ')
  refine ⟨Pi, c1, c2, fun w j hw hj => ?_⟩
  obtain ⟨e, he⟩ := c3 w hw
  obtain ⟨v, v0, hv⟩ := locEig hj (hρ w hw) (sch w hw) hN fN f0
  refine ⟨e v, fun z => v0 (e.map_eq_zero_iff.1 z), fun z hz => ?_, fun t z hz => ?_⟩
  · rw [← he, grp_eig hv (isoK iso _ hz), map_smul]
  · have k := ideal_kill iso hz
    rw [lift_sub, map_sub, LinearMap.sub_apply, eig, sub_eq_zero] at k
    have := hv z _ k.symm
    have h2 := alg_eq (ρ := ρ w) (ρ' := Pi.loc w) e.toLinearMap (fun g x => he g x) z v
    rw [this] at h2
    exact (h2.symm.trans (map_smul e.toLinearMap _ _))
end InertSplitComponents
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham
theorem piP_of_noNP : InertSplitComponents.NoOtherDegreeContribution → IsotypicHarmonicDegree.PiP := InertSplitComponents.piP_of_noOtherDegreeContribution
end LocallySymmetricDeRham
end
section
namespace LocallySymmetricDeRham
theorem chrOf_holds : ChrOf := IsotypicHarmonicDegree.chrOf_of modelP_holds semisP_holds degP_holds (piP_of_noNP noN_holds)
theorem chr_of (h : UnitaryTraceFormula.SpectralInputs) (up : UnitaryTraceFormula.Up) : Chr :=
  chrOf_holds deRhamInputs_holds₂ deRhamIsomorphism_holds₂ poincareLemmaSymmetricSpace_holds res_holds retractAcyclic_holds injC_holds surjC_holds UnitaryBaseChange.aut unitaryTwoTwoExists_holds unitaryTwoTwoHeights_holds cusp22_holds
    unitaryTwoTwoCuspidality_holds unitaryTwoTwoSupertrace_holds unitaryTwoTwoBaseChange_holds h up UnitaryTraceFormula.geo UnitaryBaseChange.eulerPoincare_lefschetz_one UnitaryWhittaker.iwasawaDecompositionAll_holds UnitaryWhittaker.tSieg UnitaryWhittaker.tHt UnitaryWhittaker.tMeas' UnitaryWhittaker.tDec' TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 localUnitaryEmbedding_holds
end LocallySymmetricDeRham
end
section
namespace LocallySymmetricDeRham
theorem chr_holds : Chr := chr_of UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.Top.up
end LocallySymmetricDeRham
end
