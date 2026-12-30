import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.DeterminantBaseChange
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.GeneralLinearFiniteVolume
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.Lattices.FundamentalDomains.ShortVectorsLatticeDual
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.AwayFromFiniteSet
section
open Matrix Set
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.EllipticCentraliserCocompact
open LocalHarmonicAnalysis.FlathNumberField
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU continuous_dU chain)
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
  {D : AD F R B} {n : ℕ}
abbrev sT (τ : ℝ) : GL (Fin n) (R × B) := aT fun _ => τ
theorem aT_val (t : Fin n → ℝ) : (aT t : GL (Fin n) (R × B)).val = Matrix.diagonal fun i => eA (t i) := rfl
theorem sT_val (τ : ℝ) : (sT τ : GL (Fin n) (R × B)).val = (eA τ : R × B) • (1 : Matrix (Fin n) (Fin n) (R × B)) := by
  rw [smul_one_eq_diagonal]; rfl
theorem sT_comm (τ : ℝ) (h : GL (Fin n) (R × B)) : sT τ * h = h * sT τ := Units.ext (by
  rw [Units.val_mul, Units.val_mul, sT_val, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one])
theorem aT_neg (t : Fin n → ℝ) : (aT (-t) : GL (Fin n) (R × B)) = (aT t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← aT_add, neg_add_cancel]; exact Units.ext (by rw [aT_val]; simp [e_zero]))
theorem aT_single (t : Fin n → ℝ) (i : Fin n) :
    (aT t : GL (Fin n) (R × B)).val *ᵥ Pi.single i 1 = Pi.single i (eA (t i)) := by
  rw [aT_val, mulVec_single_one]; funext j; show (Matrix.diagonal fun i => (eA (t i) : R × B)) j i = _
  simp only [diagonal_apply, Pi.single_apply]; split_ifs with h <;> simp [h]
theorem aT_tr (t : Fin n → ℝ) : (aT t : GL (Fin n) (R × B)).valᵀ = (aT t).val := by
  rw [aT_val, diagonal_transpose]
theorem unitriangular_mulVec_single_first {u : GL (Fin n) (R × B)} (hu : IsUpperUnitriangularGL u) {i0 : Fin n} (h : ∀ j, i0 ≤ j) :
    u.val *ᵥ Pi.single i0 1 = Pi.single i0 1 := by
  rw [mulVec_single_one]; funext i
  show u.val i i0 = _
  rw [hu i i0 (h i), one_apply, Pi.single_apply]
theorem unitriangular_transpose_mulVec_single_last {u : GL (Fin n) (R × B)} (hu : IsUpperUnitriangularGL u) {l : Fin n} (h : ∀ j, j ≤ l) :
    u.valᵀ *ᵥ Pi.single l 1 = Pi.single l 1 := by
  rw [mulVec_single_one]; funext i
  show u.val l i = _
  rw [hu l i (h i), one_apply, Pi.single_apply]; simp [eq_comm]
theorem unitriangular_inv_mulVec_single_first {u : GL (Fin n) (R × B)} (hu : IsUpperUnitriangularGL u) {i0 : Fin n} (h : ∀ j, i0 ≤ j) :
    (u⁻¹).val *ᵥ Pi.single i0 1 = Pi.single i0 1 := by
  conv_lhs => rw [← unitriangular_mulVec_single_first hu h, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
theorem map_single {A : Type} [CommRing A] (φ : F →+* A) (i : Fin n) : φ ∘ (Pi.single i 1 : Fin n → F) = Pi.single i 1 := by
  funext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
theorem map_mv {A : Type} [CommRing A] (φ : F →+* A) (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    φ ∘ (M *ᵥ v) = M.map φ *ᵥ (φ ∘ v) := funext fun j => RingHom.map_mulVec φ M v j
end SimpleTraceFormula.EllipticCentraliserCocompact
end
end
section
open Matrix Set
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.EllipticCentraliserCocompact
open LocalHarmonicAnalysis.FlathNumberField
open LocalHarmonicAnalysis.Red (IsUpperUnitriangularGL dU continuous_dU chain)
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
  {D : AD F R B} {n : ℕ}
theorem sieg_col {β : GL (Fin n) F} {g u M : GL (Fin n) (R × B)} {t : Fin n → ℝ} (hu : IsUpperUnitriangularGL u) {i0 : Fin n}
    (h0 : ∀ j, i0 ≤ j) (e : D.rat β * g = u * aT t * M) (τ : ℝ) :
    (sT τ * g⁻¹).val *ᵥ (D.φ ∘ ((β⁻¹).val *ᵥ Pi.single i0 1)) = (M⁻¹).val *ᵥ Pi.single i0 (eA (τ - t i0)) := by
  have e2 : sT τ * g⁻¹ * (D.rat β)⁻¹ = M⁻¹ * aT ((fun _ => τ) + -t) * u⁻¹ := by
    rw [aT_add, aT_neg, mul_assoc, ← _root_.mul_inv_rev, e, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc,
      sT_comm τ M⁻¹]
    simp only [mul_assoc]
  rw [map_mv, map_single, show (β⁻¹).val.map D.φ = ((D.rat β)⁻¹).val by rw [← map_inv]; rfl, mulVec_mulVec,
    ← Units.val_mul, e2, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, unitriangular_inv_mulVec_single_first hu h0, aT_single]
  simp only [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
theorem sieg_row {β : GL (Fin n) F} {g u M : GL (Fin n) (R × B)} {t : Fin n → ℝ} (hu : IsUpperUnitriangularGL u) {l : Fin n}
    (hl : ∀ j, j ≤ l) (e : D.rat β * g = u * aT t * M) (τ : ℝ) :
    (sT (-τ) * g).valᵀ *ᵥ (D.φ ∘ (β.valᵀ *ᵥ Pi.single l 1)) = M.valᵀ *ᵥ Pi.single l (eA (t l - τ)) := by
  have e2 : D.rat β * (sT (-τ) * g) = u * aT ((fun _ => -τ) + t) * M := by
    rw [aT_add, ← mul_assoc, ← sT_comm (-τ) (D.rat β), mul_assoc, e, ← mul_assoc, ← mul_assoc, sT_comm (-τ) u]
    simp only [mul_assoc]
  rw [map_mv, map_single, transpose_map, show β.val.map D.φ = (D.rat β).val from rfl, mulVec_mulVec,
    ← transpose_mul, ← Units.val_mul, e2, Units.val_mul, Units.val_mul, transpose_mul, transpose_mul,
    ← mulVec_mulVec, ← mulVec_mulVec, unitriangular_transpose_mulVec_single_last hu hl, aT_tr, aT_single]
  congr 2; simp only [Pi.add_apply]; ring_nf
theorem unit_cpt' {A : Type} [Monoid A] [TopologicalSpace A] [T1Space A] [ContinuousMul A] {C C' : Set A}
    (h : IsCompact C) (h' : IsCompact C') : IsCompact {u : Aˣ | u.val ∈ C ∧ (u⁻¹).val ∈ C'} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (h.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 h'))
theorem sT_neg (τ : ℝ) : (sT (-τ) : GL (Fin n) (R × B)) = (sT τ)⁻¹ := aT_neg _
theorem cover (hn : 0 < n) (P : KD D (Fin n)) {γ : GL (Fin n) F} (hγ : Irreducible γ.val.charpoly) :
    ∃ Q : Set (GL (Fin n) (R × B)), IsCompact Q ∧ ∀ g : GL (Fin n) (R × B), g * D.rat γ = D.rat γ * g →
      ∃ x : GL (Fin n) F, x * γ = γ * x ∧ ∃ τ : ℝ, D.rat x * g * sT τ ∈ Q := by
  classical
  obtain ⟨ω, E, c, hω, hE, hU, h4⟩ := siegel P
  obtain ⟨c', hc'⟩ := chain (ι := Fin n) c
  have hγT : Irreducible γ.valᵀ.charpoly := by rwa [charpoly_transpose]
  obtain ⟨N2, hN2⟩ := col D.φ hn hγ
  obtain ⟨N1, hN1⟩ := col D.φ hn hγT
  set G := γ.val.map D.φ
  set i0 : Fin n := ⟨0, hn⟩
  set l : Fin n := ⟨n - 1, by omega⟩
  have h0 : ∀ j, i0 ≤ j := fun j => Fin.le_iff_val_le_val.2 (Nat.zero_le _)
  have hl : ∀ j, j ≤ l := fun j => Fin.le_iff_val_le_val.2 (by have := j.2; show j.1 ≤ n - 1; omega)
  set Y := dU '' E * (P.K : Set (GL (Fin n) (R × B)))
  have hY : IsCompact Y := (hE.image continuous_dU).mul P.cpt
  set W2 := (fun p : ℝ × GL (Fin n) (R × B) => (p.2⁻¹).val *ᵥ Pi.single i0 ((algebraMap ℝ R p.1, 1) : R × B)) ''
    (Icc 0 (Real.exp c') ×ˢ Y)
  have hW2 : IsCompact W2 := (isCompact_Icc.prod hY).image ((Units.continuous_val.comp
    (continuous_inv.comp continuous_snd)).matrix_mulVec ((continuous_single i0).comp
      (((continuous_algebraMap ℝ R).comp continuous_fst).prodMk continuous_const)))
  set C2 := (fun v => cA G v * N2) '' W2
  have hC2 : IsCompact C2 := hW2.image ((cyclicMatrix_continuous G).matrix_mul continuous_const)
  set W1 := (fun M : GL (Fin n) (R × B) => M.valᵀ *ᵥ Pi.single l 1) '' Y
  have hW1 : IsCompact W1 := hY.image (Units.continuous_val.matrix_transpose.matrix_mulVec continuous_const)
  set C1 := (fun v => (cA (γ.valᵀ.map D.φ) v * N1)ᵀ) '' W1
  have hC1 : IsCompact C1 := hW1.image (((cyclicMatrix_continuous _).matrix_mul continuous_const).matrix_transpose)
  have hZ := fin_mat D.φ D.disc (hC1.mul hC2)
  set C3 := C2 * (fun z => (z⁻¹).map D.φ) '' {z : Matrix (Fin n) (Fin n) F | z.map D.φ ∈ C1 * C2}
  have hC3 : IsCompact C3 := hC2.mul (hZ.image _).isCompact
  refine ⟨_, unit_cpt' hC1 hC3, fun g hg => ?_⟩
  obtain ⟨β, u, hu, t, d, hd, k, hk, hch, e⟩ := h4 g
  have hM : dU d * k ∈ Y := Set.mul_mem_mul ⟨d, hd, rfl⟩ hk
  set M := dU d * k
  have hs0 : (Pi.single i0 1 : Fin n → F) ≠ 0 := fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h i0)
  have hs1 : (Pi.single l 1 : Fin n → F) ≠ 0 := fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h l)
  have hξ : (β⁻¹).val *ᵥ Pi.single i0 1 ≠ 0 := fun h => hs0 (by
    rw [← one_mulVec (Pi.single i0 1), ← Units.val_one, ← mul_inv_cancel β, Units.val_mul, ← mulVec_mulVec, h,
      mulVec_zero])
  have hη : β.valᵀ *ᵥ Pi.single l 1 ≠ 0 := fun h => hs1 (by
    rw [← one_mulVec (Pi.single l 1), ← transpose_one, ← Units.val_one, ← mul_inv_cancel β, Units.val_mul,
      transpose_mul, ← mulVec_mulVec, h, mulVec_zero])
  obtain ⟨y, hy0, -, hy⟩ := hN2 _ hξ
  obtain ⟨y', hy0', hyγ', hy'⟩ := hN1 _ hη
  have cg : Commute g (D.rat γ) := hg
  have c2 : Commute (sT (t l) * g⁻¹) (D.rat γ) := Commute.mul_left (sT_comm _ _) cg.inv_left
  have c1 : Commute (sT (-t l) * g) (D.rat γ) := Commute.mul_left (sT_comm _ _) cg
  set S := (sT (-t l) * g).val
  set s2 := (sT (t l) * g⁻¹).val
  have m2 : s2 * y.map D.φ ∈ C2 := ⟨_, ⟨(Real.exp (t l - t i0), M), ⟨⟨(Real.exp_pos _).le,
    Real.exp_le_exp.2 (by linarith [hc' t hch i0 l (h0 l)])⟩, hM⟩, rfl⟩,
    by rw [hy s2 (congrArg Units.val c2.eq), sieg_col (hU u hu) h0 e]; rfl⟩
  have hT : Sᵀ * γ.valᵀ.map D.φ = γ.valᵀ.map D.φ * Sᵀ := by
    rw [transpose_map, ← transpose_mul, ← transpose_mul]; exact congrArg transpose (congrArg Units.val c1.eq).symm
  have m1 : y'ᵀ.map D.φ * S ∈ C1 := ⟨_, ⟨M, hM, rfl⟩, by
    have : y'ᵀ.map D.φ * S = (Sᵀ * y'.map D.φ)ᵀ := by rw [transpose_mul, transpose_transpose, transpose_map]
    show (cA (γ.valᵀ.map D.φ) (M.valᵀ *ᵥ Pi.single l 1) * N1)ᵀ = _
    rw [this, hy' _ hT, sieg_row (hU u hu) hl e, sub_self, e_zero]⟩
  have hSs : S * s2 = 1 := by
    rw [← Units.val_mul, ← Units.val_one]; congr 1
    rw [sT_neg, mul_assoc, ← mul_assoc g, ← sT_comm, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel]
  have hxy : (y'ᵀ * y).map D.φ = y'ᵀ.map D.φ * S * (s2 * y.map D.φ) := by
    rw [Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S, hSs, Matrix.one_mul]
  have mZ : y'ᵀ * y ∈ {z : Matrix (Fin n) (Fin n) F | z.map D.φ ∈ C1 * C2} := by
    show (y'ᵀ * y).map D.φ ∈ C1 * C2; rw [hxy]; exact Set.mul_mem_mul m1 m2
  have hx0 : (y'ᵀ).det ≠ 0 := by rwa [det_transpose]
  have hxy0 : IsUnit (y'ᵀ * y).det := by rw [det_mul]; exact (mul_ne_zero hx0 hy0).isUnit
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hx0, Units.ext ?_, -t l, ?_⟩
  · show y'ᵀ * γ.val = γ.val * y'ᵀ
    rw [← transpose_transpose γ.val, ← transpose_mul, ← transpose_mul, hyγ']
  set h := D.rat (GeneralLinearGroup.mkOfDetNeZero _ hx0) * g * sT (-t l)
  have hh : h.val = y'ᵀ.map D.φ * S := by
    show (D.rat _ * g * sT (-t l)).val = _
    rw [mul_assoc, ← sT_comm, Units.val_mul]; rfl
  set X := s2 * y.map D.φ * ((y'ᵀ * y)⁻¹).map D.φ
  have hX : h.val * X = 1 := by
    rw [hh, ← Matrix.mul_assoc, ← hxy, ← Matrix.map_mul, mul_nonsing_inv _ hxy0]; simp
  refine ⟨hh ▸ m1, ?_⟩
  have : (h⁻¹).val = X := by
    calc (h⁻¹).val = (h⁻¹).val * (h.val * X) := by rw [hX, Matrix.mul_one]
      _ = X := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [this]
  exact Set.mul_mem_mul m2 ⟨_, mZ, rfl⟩
end SimpleTraceFormula.EllipticCentraliserCocompact
end
end
section
open scoped NumberField Topology Classical
open Matrix Polynomial
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.EllipticCentraliserCocompact
open SimpleTraceFormula.SupercuspidalOrbitalVanishing (cm ex_cyc intertwiner_eq_aeval_mul_cyclicBasis comm_aeval mul_cm_comp irr_iff)
section fld
variable {K : Type} [Field K] {n : ℕ}
def un (x : Matrix (Fin n) (Fin n) K) (h : x.det ≠ 0) : GL (Fin n) K := ((isUnit_iff_isUnit_det _).2 h.isUnit).unit
theorem unitOfDetNeZero_val (x : Matrix (Fin n) (Fin n) K) (h : x.det ≠ 0) : (un x h).val = x := IsUnit.unit_spec _
theorem mem_adj (hn : 0 < n) {g : GL (Fin n) K} (h : g.val.charpoly.Separable) (a : GL (Fin n) K) :
    a * g = g * a ↔ a.val ∈ Algebra.adjoin K {g.val} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  constructor
  · intro e
    obtain ⟨w, hw⟩ := ex_cyc hn h
    obtain ⟨p, hp⟩ := intertwiner_eq_aeval_mul_cyclicBasis hn hw (congrArg Units.val e) w
    exact ⟨p, (((isUnit_iff_isUnit_det _).2 hw.isUnit).mul_right_cancel hp).symm⟩
  · rintro ⟨p, hp⟩
    exact Units.ext (by rw [Units.val_mul, Units.val_mul, ← hp]; exact comm_aeval p)
theorem isConj' (hn : 0 < n) {g g' : GL (Fin n) K} (h : g.val.charpoly.Separable)
    (e : g'.val.charpoly = g.val.charpoly) : IsConj g g' := by
  obtain ⟨w, hw⟩ := ex_cyc hn h
  obtain ⟨w', hw'⟩ := ex_cyc hn (e ▸ h)
  have h1 := mul_cm_comp (A := g.val) (w := w) hn
  have h2 := mul_cm_comp (A := g'.val) (w := w') hn
  rw [e] at h2
  refine isConj_iff.2 ⟨un _ hw' * (un _ hw)⁻¹, ?_⟩
  have : (un _ hw)⁻¹ * g * un _ hw = (un _ hw')⁻¹ * g' * un _ hw' := Units.ext (by
    simp only [Units.val_mul, mul_assoc]
    rw [unitOfDetNeZero_val, unitOfDetNeZero_val, h1, h2]
    nth_rw 2 [← unitOfDetNeZero_val _ hw]; nth_rw 2 [← unitOfDetNeZero_val _ hw']
    rw [Units.inv_mul_cancel_left, Units.inv_mul_cancel_left])
  calc _ = un _ hw' * ((un _ hw)⁻¹ * g * un _ hw) * (un _ hw')⁻¹ := by group
    _ = _ := by rw [this]; group
end fld
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open LocalHarmonicAnalysis.FlathNumberField in
theorem elementCentralizer_comm_of_irreducible_charpoly (hn : 0 < n) {γ : GL (Fin n) K} (hγ : Irreducible γ.val.charpoly) :
    ∀ a ∈ ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ), ∀ b ∈ ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ), a * b = b * a := by
  intro a ha b hb
  have hw := (irr_iff hn).1 hγ (fun _ => 1) fun e => (one_ne_zero : (1 : K) ≠ 0) (congrFun e ⟨0, hn⟩)
  rw [Subgroup.mem_centralizer_singleton_iff] at ha hb
  have c : ∀ x : GA K (Fin n), x * rationalToAdelicGL₄ K _ γ = rationalToAdelicGL₄ K _ γ * x →
      (jG x).val * γ.val.map (φK K) = γ.val.map (φK K) * (jG x).val := fun x e => by
    have := congrArg (fun y => (jG y).val) e
    simp only [map_mul, adelicEmbedding_rational_eq_map, Units.val_mul] at this
    exact this
  refine isClosedEmbedding_jG.injective (Units.ext ?_)
  simp only [map_mul, Units.val_mul]
  refine comm (φK K) hw (c a ?_) (c b ?_)
  · exact ha
  · exact hb
end SimpleTraceFormula.EllipticCentraliserCocompact
end
end
section
open scoped NumberField Topology Classical
open Matrix Polynomial
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.EllipticCentraliserCocompact
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem mem_GS_empty (g : GF K n) : g ∈ FiniteAdelicGLAwayFrom₂ n (∅ : Finset (Pl K)) := by simp [FiniteAdelicGLAwayFrom₂]
theorem proper_conj_elliptic_centraliser (h1 : AdelicProperAwayFromS) (h2 : AdelicProperArchimedean) (hn : 0 < n) {γ : GL (Fin n) K} (hγ : Irreducible γ.val.charpoly) :
    IsTwistedConjProperMod (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ)).subtype id (rationalToAdelicGL₄ K (Fin n) γ) := by
  set G := rationalToAdelicGL₄ K (Fin n) γ
  have hsep : γ.val.charpoly.Separable := hγ.separable
  have h0 : γ.val.charpoly.eval 0 ≠ 0 := by
    rw [eval_charpoly, map_zero, zero_sub, det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((isUnit_iff_isUnit_det _).1 γ.isUnit).ne_zero
  have A2 := (h2 K n hn G.1 (fun w => by
      rw [show (G.1.1 w).val = γ.val.map _ from rfl, charpoly_map]; exact hsep.map)
    (fun w => by rw [show (G.1.2 w).val = γ.val.map _ from rfl, charpoly_map]; exact hsep.map)).1
  set G2 : FiniteAdelicGLAwayFrom₂ n (∅ : Finset (Pl K)) := ⟨G.2, mem_GS_empty _⟩
  have A1 := (h1 K n hn ∅ γ.val.charpoly G2 hsep h0 (fun w _ => by
      rw [show (cp w G2.1).val = γ.val.map (algebraMap K (Fv K w)) from rfl, charpoly_map])).1
  have hcl : IsClosed (FiniteAdelicGLAwayFrom₂ n (∅ : Finset (Pl K)) : Set (GF K n)) := by
    convert isClosed_univ; ext g; simp [mem_GS_empty]
  intro Q hQ
  obtain ⟨Q1, hQ1, e1⟩ := A2 _ (hQ.image continuous_fst)
  obtain ⟨Q2, hQ2, e2⟩ := A1 _ (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage (hQ.image continuous_snd))
  refine ⟨Q1 ×ˢ (Subtype.val '' Q2), hQ1.prod (hQ2.image continuous_subtype_val), fun x hx => ?_⟩
  obtain ⟨t1, q1, hq1, r1⟩ := e1 x.1 ⟨_, hx, rfl⟩
  obtain ⟨t2, q2, hq2, r2⟩ := e2 ⟨x.2, mem_GS_empty _⟩ ⟨_, hx, rfl⟩
  have ht1 := Subgroup.mem_centralizer_singleton_iff.1 t1.2
  have ht2 := congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 t2.2)
  refine ⟨⟨(t1.1, t2.1.1), Subgroup.mem_centralizer_singleton_iff.2 (Prod.ext ht1 ht2)⟩, (q1, q2.1),
    ⟨hq1, q2, hq2, rfl⟩, Prod.ext r1 (congrArg Subtype.val r2)⟩
end SimpleTraceFormula.EllipticCentraliserCocompact
end
end
section
open scoped NumberField Topology Classical Pointwise
open Matrix Polynomial MeasureTheory Set
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.EllipticCentraliserCocompact
open LocalHarmonicAnalysis.FlathNumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem embedding_adelicScalar_val (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) : (jG (scA z : GA K (Fin n))).val = Matrix.diagonal fun _ => ideleToAdele z := by
  refine Matrix.ext fun a b => ?_
  by_cases h : a = b
  · subst h; simp [jG, adelicMatrixHom₂, scA, ideleToAdele]
  · simp [jG, adelicMatrixHom₂, scA, ideleToAdele, h]; exact ⟨rfl, rfl⟩
theorem embedding_real_scalar_eq (τ : ℝ) : jG (scA (aI τ) : GA K (Fin n)) = sT τ := Units.ext (by rw [embedding_adelicScalar_val, vI_aI_eq_eA]; rfl)
theorem aI_zpow (c : ℝ) (m : ℤ) : (aI c : AutomorphicRepresentationsGL.IdeleGroup₃ K) ^ m = aI (m * c) := by
  induction m using Int.induction_on with
  | zero => simp [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero]
  | succ k ih => rw [_root_.zpow_add_one, ih, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add]; congr 1; push_cast; ring
  | pred k ih => rw [_root_.zpow_sub_one, ih, ← AutomorphicRepresentationsGL.aI_neg_eq_inv, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add]; congr 1; push_cast; ring
theorem sc_zpow (c : ℝ) (m : ℤ) : (scA (aI c) : GA K (Fin n)) ^ m = scA (aI (m * c)) := by
  rw [← aI_zpow]; exact (map_zpow AutomorphicRepresentationsGL.scH (aI c) m).symm
theorem fd4 (s : Soft K n) (hn : 0 < n) {c : ℝ} (hc : 0 < c) {γ : GL (Fin n) K} (hγ : Irreducible γ.val.charpoly) :
    ∃ E : Set (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ)), (∃ Q, IsCompact Q ∧ E ⊆ Q) ∧ ∀ ν : Measure (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ)),
      IsFundamentalDomain ((Gam K n c).subgroupOf (ElementCentralizer (rationalToAdelicGL₄ K (Fin n) γ))) E ν := by
  have := s.lgA
  set G := rationalToAdelicGL₄ K (Fin n) γ
  set T := ElementCentralizer G
  set Γ' := (Gam K n c).subgroupOf T
  obtain ⟨χ, hχ⟩ := exists_chi (K := K) (ι := Fin n)
  let P : KD (adK χ) (Fin n) := ⟨AdelicMaximalCompact₂ K _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  obtain ⟨Q, hQ, hcov⟩ := cover hn P hγ
  have hQ1 := isClosedEmbedding_jG.isCompact_preimage hQ
  have hQ2 := hQ1.mul ((isCompact_Icc (a := -c) (b := 0)).image ((AutomorphicRepresentationsGL.continuous_adelicScalar (ι := Fin n)).comp AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele))
  have hTc : IsClosed (T : Set (GA K (Fin n))) := by
    have : (T : Set (GA K (Fin n))) = {x | x * G = G * x} := by
      ext x; exact Subgroup.mem_centralizer_singleton_iff
    rw [this]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have : LocallyCompactSpace T := hTc.locallyCompactSpace
  have : Countable Γ' := by
    have := s.cnt c
    exact Function.Injective.countable (f := fun y : Γ' => (⟨y.1.1, y.2⟩ : Gam K n c))
      fun a b e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
  have : DiscreteTopology Γ' := SymplecticTransfer.disc_of_inter (S := (Γ' : Set T)) fun C hC =>
    ((s.disc hn c hc _ (hC.image continuous_subtype_val)).preimage Subtype.val_injective.injOn).subset
      fun y hy => ⟨⟨y, hy.1, rfl⟩, hy.2⟩
  have cen : ∀ (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) (g : GA K (Fin n)), scA z * g = g * scA z := fun z g => AutomorphicRepresentationsGL.adelicScalar_comm z g
  obtain ⟨E, -, hE, hfd⟩ := UnitaryTraceComparison.AdelicTopologyLemmas.exists_fd Γ' (Q := Subtype.val ⁻¹' _)
    (hTc.isClosedEmbedding_subtypeVal.isCompact_preimage hQ2).isClosed.measurableSet fun u => by
    have cu : jG u.1 * (adK χ).rat γ = (adK χ).rat γ * jG u.1 := by
      rw [show (adK χ).rat γ = jG (rationalToAdelicGL₄ K (Fin n) γ) from (adelicEmbedding_rational_eq_map γ).symm, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 u.2]
    obtain ⟨x, hx, τ, hxq⟩ := hcov _ cu
    set m := ⌊τ / c⌋
    have m1 : (m : ℝ) * c ≤ τ := by have := Int.floor_le (τ / c); rwa [le_div_iff₀ hc] at this
    have m2 : τ < ((m : ℝ) + 1) * c := by have := Int.lt_floor_add_one (τ / c); rwa [div_lt_iff₀ hc] at this
    have gT : rationalToAdelicGL₄ K (Fin n) x * scA (aI c) ^ m ∈ T := Subgroup.mem_centralizer_singleton_iff.2 (by
      rw [sc_zpow, mul_assoc, cen _ G, ← mul_assoc, ← map_mul, hx, map_mul, mul_assoc])
    refine ⟨⟨_, gT⟩, Subgroup.mul_mem _ (Subgroup.mem_sup_left (MonoidHom.mem_range.2 ⟨x, rfl⟩))
      (Subgroup.mem_sup_right (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) m)), ?_⟩
    have h1 : rationalToAdelicGL₄ K (Fin n) x * u.1 * scA (aI τ) ∈ jG ⁻¹' Q := by
      show jG _ ∈ Q; rw [map_mul, map_mul, adelicEmbedding_rational_eq_map, embedding_real_scalar_eq]; exact hxq
    have eq : rationalToAdelicGL₄ K (Fin n) x * scA (aI c) ^ m * u.1 = rationalToAdelicGL₄ K (Fin n) x * u.1 * scA (aI τ) * scA (aI (m * c - τ)) := by
      rw [sc_zpow, mul_assoc (rationalToAdelicGL₄ K (Fin n) x * u.1), ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add,
        show τ + (↑m * c - τ) = ↑m * c by ring, mul_assoc (rationalToAdelicGL₄ K (Fin n) x), cen _ u.1, ← mul_assoc]
    change rationalToAdelicGL₄ K (Fin n) x * scA (aI c) ^ m * u.1 ∈ jG ⁻¹' Q * (scA ∘ aI) '' Icc (-c) 0
    rw [eq]
    exact Set.mul_mem_mul h1 ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  exact ⟨E, ⟨_, (hTc.isClosedEmbedding_subtypeVal.isCompact_preimage hQ2), hE⟩, hfd⟩
end SimpleTraceFormula.EllipticCentraliserCocompact
end
end
section
open scoped NumberField Topology Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula
theorem ap4 (hs : AdelicGroupProperties) (hp : ConjugationProperFinitePlace) (h1 : AdelicProperAwayFromS) (h2 : AdelicProperArchimedean) : AdelicProperElliptic := fun K _ _ n hn c hc γ hγ =>
  ⟨EllipticCentraliserCocompact.proper_conj_elliptic_centraliser h1 h2 hn hγ, EllipticCentraliserCocompact.elementCentralizer_comm_of_irreducible_charpoly hn hγ, fun _ e => EllipticCentraliserCocompact.isConj' hn hγ.separable e,
    fun b => EllipticCentraliserCocompact.mem_adj hn hγ.separable b, EllipticCentraliserCocompact.fd4 (hs K n) hn hc hγ⟩
end SimpleTraceFormula
end
end
section
open scoped NumberField Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
theorem ap : AdelicGroupProperties → ConjugationProperFinitePlace → AdelicToriProperties := fun hs hp K _ _ n hn =>
  ⟨ap1 hs hp K n hn, ap2 K n hn, ap3 K n hn, ap4 hs hp (adelicProperAwayFromS_of_conjugationProper hs hp) ap2 K n hn⟩
end SimpleTraceFormula
end
end
