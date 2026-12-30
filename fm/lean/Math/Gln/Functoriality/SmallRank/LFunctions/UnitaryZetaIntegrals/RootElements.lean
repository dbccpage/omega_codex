import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.SiegelSetsEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathHypotheses
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Cv
open SymplecticTransfer UnitaryLift EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR AdelicMaximalCompact₂ jG tG matL pF)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open Classical
def ιc (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : AdeleRingProduct E := ((0, Pi.single w z), 0)
abbrev ιw (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : AdeleRingProduct E := ιc w (s : ℂ)
theorem ιc_neg (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : ιc w (-z) = -ιc w z := by
  refine Prod.ext (Prod.ext (by simp [ιc]) ?_) (by simp [ιc])
  funext w'; simp only [ιc, Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, Pi.single_apply]; split_ifs <;> simp
theorem ιw_star (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : star (ιw w s) = ιw w s := by
  refine Prod.ext (Prod.ext (star_zero _) ?_) (star_zero _)
  funext w'; show star ((Pi.single w (s : ℂ) : AutomorphicRepresentationsGL.CP E → ℂ) w') = (Pi.single w (s : ℂ) : AutomorphicRepresentationsGL.CP E → ℂ) w'
  simp only [Pi.single_apply]; split_ifs <;> simp
theorem eK_mul_complexEmbedding_mul_eK (a b : AutomorphicRepresentationsGL.CP E → ℂ) (w) (z : ℂ) : eK a * ιc w z * eK b = ιc w (a w * z * b w) := by
  refine Prod.ext (Prod.ext (by simp [ιc, eK]) ?_) (by simp [ιc, eK])
  funext w'; simp only [ιc, eK, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, Pi.single_apply]
  split_ifs with h <;> simp [h]
theorem eC_complexEmbedding_eq_self (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : eC w (ιc w z) = z := by simp [ιc, eC]
def sE (g : AdelicOddUnitary E n) (i : Fin n) : AdeleRingProduct E :=
  if h : i.1 + 1 < n then UnitaryLift.mat g (.inl (.inl i)) (.inl (.inl ⟨i + 1, h⟩)) else UnitaryLift.mat g (.inl (.inl i)) (.inr ())
theorem whittakerArg_eq_sum (g : AdelicOddUnitary E n) : UnitaryLift.whittakerArgument g = ∑ i, sE g i := by
  rw [UnitaryLift.whittakerArgument, SymplecticTransfer.superdiagonalSum_fin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [SymplecticTransfer.eA, sE]
  by_cases h : i.1 + 1 < n
  · rw [dif_pos h, if_neg (by omega), zero_mul, add_zero,
      Finset.sum_eq_single ⟨i + 1, h⟩ (fun j _ hj => if_neg fun e => hj (Fin.ext e)) (by simp), if_pos rfl]
    rfl
  · rw [dif_neg h, if_pos (by omega), one_mul, Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega),
      zero_add]
theorem mat_diag_conj {g u g' : AdelicOddUnitary E n} {p q : OddUnitaryIndex n → AdeleRingProduct E} (hg : UnitaryLift.mat g = diagonal p)
    (hg' : UnitaryLift.mat g' = diagonal q) (a b) : UnitaryLift.mat (g * u * g') a b = p a * UnitaryLift.mat u a b * q b := by
  have : UnitaryLift.mat (g * u * g') = diagonal p * UnitaryLift.mat u * diagonal q := by rw [← hg, ← hg']; rfl
  rw [this, mul_diagonal, diagonal_mul]
def pT (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) : OddUnitaryIndex n → AdeleRingProduct E :=
  Sum.elim (Sum.elim (fun i => eK (ex (cs k) i)) fun i => star (eK (ex (cs k) i)⁻¹)) 1
theorem mat_emb_torus (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) : UnitaryLift.mat (emb (T k)) = diagonal (pT k) := by
  have e1 : UnitaryLift.mat (emb (T k)) = fromBlocks (UnitaryLift.mat (T k)) 0 0 1 := rfl
  rw [e1, T, τ, dK, mat_mH_diagonal, ← diagonal_one, fromBlocks_diagonal]
  rfl
theorem T_neg (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) : T (-k) = (T k)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← T_add, neg_add_cancel, T_zero]
theorem pT_mul (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) (a : OddUnitaryIndex n) : pT k a * pT (-k) a = 1 := by
  have hc : cs (-k) = -cs k := by rw [eq_neg_iff_add_eq_zero, ← cs_add, neg_add_cancel, cs_zero]
  have h1 : ∀ i, ex (cs k) i * ex (cs (-k)) i = 1 := fun i => by
    funext w
    simp only [Pi.mul_apply, ex, hc, Pi.neg_apply, Pi.one_apply, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rcases a with (a | a) | a
  · show eK (ex (cs k) a) * eK (ex (cs (-k)) a) = 1
    rw [← complexPlacesAdele_mul, h1, eK_map_one]
  · show star (eK (ex (cs k) a)⁻¹) * star (eK (ex (cs (-k)) a)⁻¹) = 1
    have h2 : (ex (cs k) a)⁻¹ * (ex (cs (-k)) a)⁻¹ = 1 := by rw [← mul_inv, h1, inv_one]
    calc star (eK (ex (cs k) a)⁻¹) * star (eK (ex (cs (-k)) a)⁻¹) =
          star (eK ((ex (cs k) a)⁻¹ * (ex (cs (-k)) a)⁻¹)) := by rw [complexPlacesAdele_mul, star_mul', mul_comm]
      _ = 1 := by rw [h2, eK_map_one, star_one]
  · exact mul_one 1
end Cv
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Cv
open SymplecticTransfer UnitaryLift EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR AdelicMaximalCompact₂ jG tG matL pF)
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem sq0 {i j : Fin n} (h : i ≠ j) (c : AdeleRingProduct E) : single i j c * single i j c = 0 := by
  refine Matrix.ext fun a b => ?_
  simp only [mul_apply, single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h1 h2 <;> first | simp | exact absurd (h1.2.trans h2.1.symm) (Ne.symm h)
def adelicTransvection {i j : Fin n} (h : i ≠ j) (c : AdeleRingProduct E) : GL (Fin n) (AdeleRingProduct E) :=
  ⟨1 + single i j c, 1 - single i j c, by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, sq0 h]; abel, by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, sq0 h]; abel⟩
theorem adelicTransvection_val {i j : Fin n} (h : i ≠ j) (c : AdeleRingProduct E) : (adelicTransvection h c).val = 1 + single i j c := rfl
theorem adelicTransvection_inv_val {i j : Fin n} (h : i ≠ j) (c : AdeleRingProduct E) : ((adelicTransvection h c)⁻¹).val = 1 - single i j c := rfl
theorem fin_ne_succ {j : Fin n} (h : j.1 + 1 < n) : j ≠ ⟨j.1 + 1, h⟩ := fun e => by
  have := congrArg Fin.val e; simp at this
def linearRootElement (j : Fin n) (h : j.1 + 1 < n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : AdelicOddUnitary E n := emb (mH (adelicTransvection (fin_ne_succ h) (ιw w s)))
def eMid (j : Fin n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : AdelicOddUnitary E n := uX (Pi.single j (ιw w s))
def simpleRootElement (j : Fin n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : AdelicOddUnitary E n := if h : j.1 + 1 < n then linearRootElement j h w s else eMid j w s
def sg (j : Fin n) : ℝ := if j.1 + 1 < n then 1 else -1
theorem mat_emb (x : AdelicUnitaryNN E n) : UnitaryLift.mat (emb x) = fromBlocks (UnitaryLift.mat x) 0 0 1 := rfl
theorem matrix_unipotentElement (x : Fin n → AdeleRingProduct E) : UnitaryLift.mat (uX x : AdelicOddUnitary E n) = fromBlocks (fromBlocks 1 (-(⅟(2 : AdeleRingProduct E) • vecMulVec (star x) x)) 0 1)
    (fromRows (replicateCol Unit (-star x)) 0) (fromCols 0 (replicateRow Unit x)) 1 := rfl
theorem sE_linearRootElement (j : Fin n) (h : j.1 + 1 < n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) (i : Fin n) :
    sE (linearRootElement j h w s) i = if i = j then ιw w s else 0 := by
  unfold sE linearRootElement
  split_ifs with h1 h2 h2
  · subst h2
    rw [mat_emb, fromBlocks_apply₁₁, mat_siegelLevi_adelic, fromBlocks_apply₁₁, adelicTransvection_val, Matrix.add_apply,
      one_apply_ne (fin_ne_succ h1), single_apply_same, zero_add]
  · rw [mat_emb, fromBlocks_apply₁₁, mat_siegelLevi_adelic, fromBlocks_apply₁₁, adelicTransvection_val, Matrix.add_apply,
      one_apply_ne (fin_ne_succ h1)]
    simp [single_apply, Ne.symm h2]
  · exact absurd (h2 ▸ h) h1
  · rfl
theorem sE_eMid_eq_ite (j : Fin n) (hj : ¬ j.1 + 1 < n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) (i : Fin n) :
    sE (eMid j w s) i = if i = j then -ιw w s else 0 := by
  unfold sE eMid
  split_ifs with h1 h2 h2
  · exact absurd (h2 ▸ h1) hj
  · rw [matrix_unipotentElement, fromBlocks_apply₁₁, fromBlocks_apply₁₁, one_apply_ne (fin_ne_succ h1)]
  · subst h2
    rw [matrix_unipotentElement, fromBlocks_apply₁₂, fromRows_apply_inl, replicateCol_apply, Pi.neg_apply, Pi.star_apply,
      Pi.single_eq_same, ιw_star]
  · exact absurd (Fin.ext (by have := i.2; have := j.2; omega)) h2
theorem sE_diagonal_mul_mul_diagonal {g u g' : AdelicOddUnitary E n} {p q : OddUnitaryIndex n → AdeleRingProduct E} (hg : UnitaryLift.mat g = diagonal p)
    (hg' : UnitaryLift.mat g' = diagonal q) (i : Fin n) : sE (g * u * g') i = p (.inl (.inl i)) * sE u i *
      (if h : i.1 + 1 < n then q (.inl (.inl ⟨i + 1, h⟩)) else q (.inr ())) := by
  unfold sE; split_ifs <;> exact mat_diag_conj hg hg' _ _
theorem cs_succ (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) (i : Fin n) (h : i.1 + 1 < n) (w) :
    cs k i w = k (i, w) + cs k ⟨i + 1, h⟩ w := by
  have : Finset.Ici i = insert i (Finset.Ici ⟨i + 1, h⟩) := by
    ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def]
    constructor
    · intro h'; rcases Nat.lt_or_eq_of_le h' with h' | h'
      · right; omega
      · left; ext; exact h'.symm
    · rintro (rfl | h') <;> omega
  rw [cs, cs, this, Finset.sum_insert (by simp [Fin.le_def])]
theorem cs_last (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) (i : Fin n) (h : ¬ i.1 + 1 < n) (w) : cs k i w = k (i, w) := by
  have : Finset.Ici i = {i} := by
    ext j; simp only [Finset.mem_Ici, Finset.mem_singleton]
    constructor
    · intro h'; ext; have := j.2; rw [Fin.le_def] at h'; omega
    · rintro rfl; exact le_rfl
  rw [cs, this, Finset.sum_singleton]
theorem cs_neg (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) : cs (-k) = -cs k := by
  rw [eq_neg_iff_add_eq_zero, ← cs_add, neg_add_cancel, cs_zero]
theorem whittakerArg_conj_simpleRootElement (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) (j : Fin n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) :
    UnitaryLift.whittakerArgument (emb (T k) * simpleRootElement j w s * emb (T (-k))) = ιw w (sg j * Real.exp (k (j, w)) * s) := by
  rw [whittakerArg_eq_sum, Finset.sum_eq_single j]
  · rw [sE_diagonal_mul_mul_diagonal (mat_emb_torus k) (mat_emb_torus (-k))]
    unfold simpleRootElement sg
    by_cases h : j.1 + 1 < n
    · rw [dif_pos h, dif_pos h, sE_linearRootElement, if_pos rfl, if_pos h, one_mul]
      show eK (ex (cs k) j) * ιc w (s : ℂ) * eK (ex (cs (-k)) ⟨j + 1, h⟩) = _
      rw [eK_mul_complexEmbedding_mul_eK, cs_neg]
      congr 1
      have : Real.exp (cs k j w) * s * Real.exp (-cs k ⟨j + 1, h⟩ w) = Real.exp (k (j, w)) * s := by
        rw [cs_succ k j h w, Real.exp_add, Real.exp_neg]; field_simp
      simp only [ex, Pi.neg_apply]
      rw [← this]; push_cast; ring
    · rw [dif_neg h, dif_neg h, sE_eMid_eq_ite j h, if_pos rfl, if_neg h]
      show eK (ex (cs k) j) * -ιc w (s : ℂ) * 1 = _
      have := eK_mul_complexEmbedding_mul_eK (E := E) (ex (cs k) j) 1 w (s : ℂ)
      rw [eK_map_one, mul_one, Pi.one_apply, mul_one] at this
      rw [mul_one, mul_neg, this, ← ιc_neg]
      congr 1; simp only [ex, cs_last k j h]; push_cast; ring
  · intro i _ hi
    rw [sE_diagonal_mul_mul_diagonal (mat_emb_torus k) (mat_emb_torus (-k))]
    unfold simpleRootElement
    split_ifs with h <;> simp [sE_linearRootElement, sE_eMid_eq_ite, hi, h]
  · simp
end Cv
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Cv
open SymplecticTransfer UnitaryLift EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV eR AdelicMaximalCompact₂ jG tG matL pF)
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem emb_mem_unipotent {x : AdelicUnitaryNN E n} (hx : x ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E)) : emb x ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
  rw [EvenUnitaryBorelRadical, mem_unipotentRadical_iff] at hx
  rw [OddUnitaryBorelRadical, mem_unipotentRadical_iff, mat_emb]
  rintro (a | a) (b | b) hab
  · simp only [fromBlocks_apply₁₁, one_apply, Sum.inl.injEq]
    rw [hx a b (by simpa [wG] using hab), one_apply]
  · rcases a with a | a
    · have := a.2; simp [wG, wtB] at hab; omega
    · simp [fromBlocks]
  · simp [fromBlocks]
  · simp [fromBlocks]
theorem adelicTransvection_mem_radical (j : Fin n) (h : j.1 + 1 < n) (c : AdeleRingProduct E) : adelicTransvection (fin_ne_succ h) c ∈ unipotentRadicalGL (wn n) (AdeleRingProduct E) := by
  rw [mem_unipotentRadicalGL]
  intro a b hab
  simp only [wn, neg_le_neg_iff, Nat.cast_le] at hab
  rw [adelicTransvection_val, Matrix.add_apply, single_apply, if_neg (fun e => by
    rw [← e.1, ← e.2] at hab; simp at hab), add_zero]
theorem linearRootElement_mem_unipotent (j : Fin n) (h : j.1 + 1 < n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : linearRootElement j h w s ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) :=
  emb_mem_unipotent (mH_mem_NH_of_mem_radGL (adelicTransvection_mem_radical j h _))
theorem middleRootElement_mem_unipotent (j : Fin n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : eMid j w s ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
  rw [OddUnitaryBorelRadical, mem_unipotentRadical_iff, eMid, matrix_unipotentElement]
  rintro ((a | a) | a) ((b | b) | b) hab <;> simp only [wG, wtB, Sum.elim_inl, Sum.elim_inr] at hab
  · simp [one_apply]
  · have := a.2; have := b.2; omega
  · have := a.2; simp at hab; omega
  · simp
  · simp [one_apply]
  · simp
  · simp
  · have := b.2; simp at hab; omega
  · simp
theorem simpleRootElement_mem_unipotent (j : Fin n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : simpleRootElement j w s ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
  unfold simpleRootElement; split_ifs with h
  exacts [linearRootElement_mem_unipotent j h w s, middleRootElement_mem_unipotent j w s]
theorem conj_simpleRootElement_mem_unipotent (k : Fin n × AutomorphicRepresentationsGL.CP E → ℝ) (j : Fin n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) :
    emb (T k) * simpleRootElement j w s * emb (T (-k)) ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) :=
  rad_conj_diag (mat_emb_torus k) (mat_emb_torus (-k)) (pT_mul k) (simpleRootElement_mem_unipotent j w s)

theorem mem_Rr_of_finitePart_eq_one {g : AdelicOddUnitary E n} (h : ∀ a b, (UnitaryLift.mat g a b).2 = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) :
    g ∈ UnitaryCuspidalDecay.ArchimedeanSubgroup (OddFormMatrix n (AdeleRingProduct E)) := by
  let _ : LinearOrder (OddUnitaryIndex n) := LinearOrder.lift' (ixE n) (ixE n).injective
  exact UnitaryCuspidalDecay.mem_archimedeanSubgroup_iff.2 (Units.ext (Matrix.ext fun a b => h a b))
theorem emb_mem_Rr_of_mem_Hinf {x : AdelicUnitaryNN E n} (hx : x ∈ ArchimedeanPartUnitaryNN E n) : emb x ∈ UnitaryCuspidalDecay.ArchimedeanSubgroup (OddFormMatrix n (AdeleRingProduct E)) := by
  refine mem_Rr_of_finitePart_eq_one fun a b => ?_
  rw [mat_emb]
  rcases a with a | a <;> rcases b with b | b
  · rw [fromBlocks_apply₁₁, mem_archimedeanPartUnitaryNN₃.1 hx a b]; simp [one_apply]
  · simp [one_apply]
  · simp [one_apply]
  · simp [one_apply]
theorem ιc_snd (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : (ιc w z).2 = 0 := rfl
theorem mH_transvection_mem_Hinf (j : Fin n) (h : j.1 + 1 < n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : mH (adelicTransvection (fin_ne_succ h) (ιw w s)) ∈ ArchimedeanPartUnitaryNN E n := by
  refine mem_archimedeanPartUnitaryNN₃.2 fun a b => ?_
  rw [mat_siegelLevi_adelic, adelicTransvection_inv_val, adelicTransvection_val]
  rcases a with a | a <;> rcases b with b | b
  · simp only [fromBlocks_apply₁₁, Matrix.add_apply, Prod.snd_add, single_apply, one_apply]
    split_ifs <;> simp_all [ιc_snd]
  · simp [one_apply]
  · simp [one_apply]
  · simp only [fromBlocks_apply₂₂, conjTranspose_apply, Matrix.sub_apply, single_apply, one_apply, Prod.snd_star]
    split_ifs <;> simp_all [ιc_snd]
theorem simpleRootElement_mem (j : Fin n) (w : AutomorphicRepresentationsGL.CP E) (s : ℝ) : simpleRootElement j w s ∈ UnitaryCuspidalDecay.ArchimedeanSubgroup (OddFormMatrix n (AdeleRingProduct E)) := by
  unfold simpleRootElement; split_ifs with h
  · exact emb_mem_Rr_of_mem_Hinf (mH_transvection_mem_Hinf j h w s)
  · refine mem_Rr_of_finitePart_eq_one fun a b => ?_
    have hx : ∀ i, ((Pi.single j (ιw w s) : Fin n → AdeleRingProduct E) i).2 = 0 := fun i => by
      rw [Pi.single_apply]; split_ifs <;> rfl
    rw [eMid, matrix_unipotentElement]
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
      simp [one_apply, vecMulVec_apply, hx, Prod.snd_mul] <;>
      first | (split_ifs <;> rfl) | (rw [ιw_star]; exact hx _) | rfl
end Cv
end UnitaryWhittaker
end
end
