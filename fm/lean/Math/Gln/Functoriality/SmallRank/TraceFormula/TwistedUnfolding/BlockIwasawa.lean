import Mathlib
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviCovering
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace BlockIwasawa
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] (f : ι → C)
def dB {R : Type} [Zero R] (κ : ∀ c, Matrix {a // f a = c} {a // f a = c} R) : Matrix ι ι R :=
  (blockDiagonal' κ).submatrix (Equiv.sigmaFiberEquiv f).symm (Equiv.sigmaFiberEquiv f).symm
variable {f}
theorem cast_sub {c d : C} (e : {a // f a = c} = {a // f a = d}) (h : c = d) (x : {a // f a = c}) :
    cast e x = ⟨x.1, x.2.trans h⟩ := by subst h; rfl
theorem blockDiagonalAlong_apply {R : Type} [Zero R] (κ : ∀ c, Matrix {a // f a = c} {a // f a = c} R) (a b : ι) :
    dB f κ a b = if h : f a = f b then κ (f a) ⟨a, rfl⟩ ⟨b, h.symm⟩ else 0 := by
  simp only [dB, submatrix_apply, Equiv.sigmaFiberEquiv, Equiv.coe_fn_symm_mk, blockDiagonal'_apply]
  by_cases h : f a = f b
  · simp only [dif_pos h]
    rw [cast_sub _ h.symm]
  · simp only [dif_neg h]
theorem fiberBlockMatrix_mul {R : Type} [CommRing R] (κ κ' : ∀ c, Matrix {a // f a = c} {a // f a = c} R) :
    dB f κ * dB f κ' = dB f fun c => κ c * κ' c := by
  rw [dB, dB, submatrix_mul_equiv, ← blockDiagonal'_mul]; rfl
theorem fiberBlockMatrix_one {R : Type} [CommRing R] : dB f (fun _ => (1 : Matrix _ _ R)) = 1 := by
  change (blockDiagonal' 1).submatrix _ _ = 1
  rw [blockDiagonal'_one, submatrix_one_equiv]
theorem dB_conjTranspose {R : Type} [CommRing R] [StarRing R] (κ : ∀ c, Matrix {a // f a = c} {a // f a = c} R) :
    (dB f κ)ᴴ = dB f fun c => (κ c)ᴴ := by
  rw [dB, conjTranspose_submatrix, blockDiagonal'_conjTranspose]; rfl
theorem dB_toSquareBlock {R : Type} [Zero R] {g : Matrix ι ι R} (hg : ∀ a b, f a ≠ f b → g a b = 0) :
    dB f (fun c => g.toSquareBlock f c) = g := by
  ext a b
  rw [blockDiagonalAlong_apply]
  split_ifs with h
  · rfl
  · exact (hg a b h).symm
theorem toSquareBlock_fiberBlockMatrix {R : Type} [Zero R] (κ : ∀ c, Matrix {a // f a = c} {a // f a = c} R) (c : C) :
    (dB f κ).toSquareBlock f c = κ c := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  subst ha
  change dB f κ a b = _
  rw [blockDiagonalAlong_apply, dif_pos hb.symm]
theorem fiberBlockMatrix_apply_of_ne {R : Type} [Zero R] (κ : ∀ c, Matrix {a // f a = c} {a // f a = c} R) {a b : ι} (h : f a ≠ f b) :
    dB f κ a b = 0 := by rw [blockDiagonalAlong_apply, dif_neg h]
variable {R : Type} [CommRing R]
theorem sq_mul {x y : Matrix ι ι R} (hx : ∀ a b, f a ≠ f b → x a b = 0) (hy : ∀ a b, f a ≠ f b → y a b = 0) (c : C) :
    x.toSquareBlock f c * y.toSquareBlock f c = (x * y).toSquareBlock f c := by
  have e : x * y = dB f (fun c => x.toSquareBlock f c * y.toSquareBlock f c) := by
    rw [← fiberBlockMatrix_mul, dB_toSquareBlock hx, dB_toSquareBlock hy]
  rw [e, toSquareBlock_fiberBlockMatrix]
theorem sq_one (c : C) : (1 : Matrix ι ι R).toSquareBlock f c = 1 := by
  have := toSquareBlock_fiberBlockMatrix (f := f) (fun _ => (1 : Matrix _ _ R)) c
  rwa [fiberBlockMatrix_one] at this
def gB (g : GL ι R) (h1 : ∀ a b, f a ≠ f b → g.val a b = 0) (h2 : ∀ a b, f a ≠ f b → (g⁻¹).val a b = 0) (c : C) :
    GL {a // f a = c} R :=
  ⟨g.val.toSquareBlock f c, (g⁻¹).val.toSquareBlock f c,
    by rw [sq_mul h1 h2, Units.mul_inv_of_eq rfl, sq_one],
    by rw [sq_mul h2 h1, Units.inv_mul_of_eq rfl, sq_one]⟩
def kD (κ : ∀ c, GL {a // f a = c} R) : GL ι R :=
  ⟨dB f fun c => (κ c).val, dB f fun c => ((κ c)⁻¹).val,
    by rw [fiberBlockMatrix_mul]; simp only [Units.mul_inv]; exact fiberBlockMatrix_one,
    by rw [fiberBlockMatrix_mul]; simp only [Units.inv_mul]; exact fiberBlockMatrix_one⟩
theorem exists_block_iwasawa [LinearOrder ι] (g : GL ι R) (h1 : ∀ a b, f a ≠ f b → g.val a b = 0)
    (h2 : ∀ a b, f a ≠ f b → (g⁻¹).val a b = 0) (Pr : ∀ c, GL {a // f a = c} R → Prop)
    (h : ∀ c (x : GL {a // f a = c} R), ∃ k, Pr c k ∧ (x * k).val.IsUpperTriangular) :
    ∃ (κ : ∀ c, GL {a // f a = c} R) (k : GL ι R), (∀ c, Pr c (κ c)) ∧ k.val = dB f (fun c => (κ c).val) ∧
      (k⁻¹).val = dB f (fun c => ((κ c)⁻¹).val) ∧ (g * k).val.IsUpperTriangular := by
  choose κ hκ hu using fun c => h c (gB g h1 h2 c)
  refine ⟨κ, kD κ, hκ, rfl, rfl, fun a b hab => ?_⟩
  have e : (g * kD κ).val = dB f fun c => (gB g h1 h2 c * κ c).val := by
    rw [Units.val_mul]
    conv_lhs => rw [← dB_toSquareBlock h1]
    exact fiberBlockMatrix_mul _ _
  rw [e, blockDiagonalAlong_apply]
  split_ifs with hf
  · exact hu (f a) (show (⟨b, _⟩ : {x // f x = f a}) < ⟨a, rfl⟩ from hab)
  · rfl
end BlockIwasawa
end C
end TwistedTraceFormula
end
end
section
open Set MeasureTheory TopologicalSpace
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace BlockIwasawa
variable {H : Type} [TopologicalSpace H]
open Classical in
def ph (Cs : ℕ → Set H) (P : H → Set H) : ℕ → H → Set H
  | 0, m => P m
  | n + 1, m => if (ph Cs P n m ∩ Cs n).Nonempty then ph Cs P n m ∩ Cs n else ph Cs P n m
variable {Cs : ℕ → Set H} {P : H → Set H}
theorem nestedSet_succ_subset (n : ℕ) (m : H) : ph Cs P (n + 1) m ⊆ ph Cs P n m := by
  by_cases h : (ph Cs P n m ∩ Cs n).Nonempty
  · simp only [ph, if_pos h]; exact inter_subset_left
  · simp only [ph, if_neg h]; exact subset_rfl
theorem nestedSet_nonempty {m : H} (h : (P m).Nonempty) (n : ℕ) : (ph Cs P n m).Nonempty := by
  induction n with
  | zero => exact h
  | succ n ih =>
    by_cases h' : (ph Cs P n m ∩ Cs n).Nonempty
    · simpa only [ph, if_pos h'] using h'
    · simpa only [ph, if_neg h'] using ih
theorem isCompact_ph [T2Space H] (hc : ∀ m, IsCompact (P m)) (hC : ∀ n, IsClosed (Cs n)) (m : H) (n : ℕ) :
    IsCompact (ph Cs P n m) := by
  induction n with
  | zero => exact hc m
  | succ n ih =>
    by_cases h' : (ph Cs P n m ∩ Cs n).Nonempty
    · simpa only [ph, if_pos h'] using ih.inter_right (hC n)
    · simpa only [ph, if_neg h'] using ih
theorem measurableSet_nestedSet_inter_nonempty [MeasurableSpace H] (hm : ∀ C, IsClosed C → MeasurableSet {m | (P m ∩ C).Nonempty})
    (hC : ∀ n, IsClosed (Cs n)) (n : ℕ) :
    ∀ C, IsClosed C → MeasurableSet {m | (ph Cs P n m ∩ C).Nonempty} := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    intro C hCl
    have e : {m | (ph Cs P (n + 1) m ∩ C).Nonempty} = {m | (ph Cs P n m ∩ (Cs n ∩ C)).Nonempty} ∪
        ({m | (ph Cs P n m ∩ Cs n).Nonempty}ᶜ ∩ {m | (ph Cs P n m ∩ C).Nonempty}) := by
      ext m
      by_cases h' : (ph Cs P n m ∩ Cs n).Nonempty
      · simp only [ph, if_pos h', mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, not_true_eq_false,
          false_and, or_false, inter_assoc]
        tauto
      · have : ¬ (ph Cs P n m ∩ (Cs n ∩ C)).Nonempty := fun h =>
          h' (h.mono (inter_subset_inter_right _ inter_subset_left))
        simp only [ph, if_neg h', mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, not_false_eq_true,
          true_and, this, false_or]
        tauto
    rw [e]
    exact (ih _ ((hC n).inter hCl)).union ((ih _ (hC n)).compl.inter (ih _ hCl))
theorem exists_sep [T2Space H] [RegularSpace H] [SecondCountableTopology H] [Nonempty H] :
    ∃ Cs : ℕ → Set H, (∀ n, IsClosed (Cs n)) ∧ ∀ x y, x ≠ y → ∃ n, x ∈ Cs n ∧ y ∉ Cs n := by
  have hne : (countableBasis H).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty H›
    obtain ⟨U, hU, _⟩ := (isBasis_countableBasis H).mem_nhds_iff.1 (Filter.univ_mem (f := nhds x))
    exact ⟨U, hU⟩
  obtain ⟨f, hf⟩ := (countable_countableBasis H).exists_eq_range hne
  refine ⟨fun n => closure (f n), fun n => isClosed_closure, fun x y hxy => ?_⟩
  obtain ⟨V, hV, hVc, hVs⟩ := exists_mem_nhds_isClosed_subset (isOpen_compl_singleton.mem_nhds hxy)
  obtain ⟨U, hU, hxU, hUV⟩ := (isBasis_countableBasis H).mem_nhds_iff.1 hV
  rw [hf] at hU
  obtain ⟨n, rfl⟩ := hU
  exact ⟨n, subset_closure hxU, fun hy => hVs (closure_minimal hUV hVc hy) rfl⟩
theorem exists_measurable_selection [T2Space H] [RegularSpace H] [SecondCountableTopology H] [Nonempty H] [MeasurableSpace H] [BorelSpace H]
    (hc : ∀ m, IsCompact (P m)) (hm : ∀ C, IsClosed C → MeasurableSet {m | (P m ∩ C).Nonempty}) :
    ∃ β : H → H, Measurable β ∧ ∀ m, (P m).Nonempty → β m ∈ P m := by
  classical
  obtain ⟨Cs, hCs, hsep⟩ := exists_sep (H := H)
  have cl : ∀ m n, IsClosed (ph Cs P n m) := fun m n => (isCompact_ph hc hCs m n).isClosed
  have ex : ∀ m (C : Set H), IsClosed C → (∀ n, (ph Cs P n m ∩ C).Nonempty) → (⋂ n, (ph Cs P n m ∩ C)).Nonempty :=
    fun m C hC h => IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n => inter_subset_inter_left _ (nestedSet_succ_subset n m)) h ((isCompact_ph hc hCs m 0).inter_right hC)
      (fun n => (cl m n).inter hC)
  have one : ∀ m x y, (∀ n, x ∈ ph Cs P n m) → (∀ n, y ∈ ph Cs P n m) → x = y := fun m x y hx hy => by
    by_contra hxy
    obtain ⟨n, h1, h2⟩ := hsep x y hxy
    have h3 : (ph Cs P n m ∩ Cs n).Nonempty := ⟨x, hx n, h1⟩
    have := hy (n + 1)
    simp only [ph, if_pos h3] at this
    exact h2 this.2
  have key : ∀ m, (P m).Nonempty → ∃ x, ∀ n, x ∈ ph Cs P n m := fun m h => by
    obtain ⟨x, hx⟩ := ex m univ isClosed_univ fun n => by simpa using nestedSet_nonempty h n
    exact ⟨x, fun n => (mem_iInter.1 hx n).1⟩
  let β : H → H := fun m => if h : (P m).Nonempty then (key m h).choose else m
  have hβ : ∀ m (h : (P m).Nonempty) n, β m ∈ ph Cs P n m := fun m h n => by
    simp only [β, dif_pos h]; exact (key m h).choose_spec n
  refine ⟨β, measurable_of_isClosed fun C hC => ?_, fun m h => hβ m h 0⟩
  have e : β ⁻¹' C = ({m | (P m ∩ univ).Nonempty} ∩ ⋂ n, {m | (ph Cs P n m ∩ C).Nonempty}) ∪
      ({m | (P m ∩ univ).Nonempty}ᶜ ∩ C) := by
    ext m
    by_cases h : (P m).Nonempty
    · have h' : (P m ∩ univ).Nonempty := by simpa using h
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff, h', true_and,
        not_true_eq_false, false_and, or_false]
      refine ⟨fun hb n => ⟨β m, hβ m h n, hb⟩, fun hn => ?_⟩
      obtain ⟨y, hy⟩ := ex m C hC hn
      rw [one m (β m) y (hβ m h) fun n => (mem_iInter.1 hy n).1]
      exact (mem_iInter.1 hy 0).2
    · have h' : ¬ (P m ∩ univ).Nonempty := by simpa using h
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff, h', false_and, false_or,
        not_false_eq_true, true_and, β, dif_neg h]
  rw [e]
  exact ((hm _ isClosed_univ).inter (MeasurableSet.iInter fun n => measurableSet_nestedSet_inter_nonempty hm hCs n C hC)).union
    ((hm _ isClosed_univ).compl.inter hC.measurableSet)
theorem exists_measurable_iwasawa_part [Group H] [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {M B K : Set H} (hB : IsClosed B) (hK : IsCompact K) (h : ∀ m ∈ M, ∃ k ∈ K, m * k⁻¹ ∈ B) :
    ∃ β : H → H, Measurable β ∧ ∀ m ∈ M, ∃ k ∈ K, β m = m * k⁻¹ ∧ β m ∈ B := by
  let P : H → Set H := fun m => ((fun k => m * k⁻¹) '' K) ∩ B
  have hc : ∀ m, IsCompact (P m) := fun m =>
    (hK.image (continuous_const.mul continuous_inv)).inter_right hB
  have hm : ∀ C, IsClosed C → MeasurableSet {m | (P m ∩ C).Nonempty} := fun C hC => by
    have e : {m | (P m ∩ C).Nonempty} = (B ∩ C) * K := by
      ext m
      constructor
      · rintro ⟨x, ⟨⟨k, hk, rfl⟩, hx⟩, hxC⟩
        exact ⟨_, ⟨hx, hxC⟩, k, hk, by simp⟩
      · rintro ⟨x, ⟨hx, hxC⟩, k, hk, rfl⟩
        exact ⟨x, ⟨⟨k, hk, by simp⟩, hx⟩, hxC⟩
    rw [e]
    exact ((hB.inter hC).mul_right_of_isCompact hK).measurableSet
  obtain ⟨β, hβ, hs⟩ := exists_measurable_selection hc hm
  refine ⟨β, hβ, fun m hmM => ?_⟩
  obtain ⟨k, hk, hkB⟩ := h m hmM
  obtain ⟨⟨k', hk', e⟩, hb⟩ := hs m ⟨_, ⟨k, hk, rfl⟩, hkB⟩
  exact ⟨k', hk', e.symm, hb⟩
end BlockIwasawa
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace BlockIwasawa
open LocalHarmonicAnalysis.Red (rx rx_val_eq_submatrix transfer)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem iwasawa_rclike {𝕜 : Type} [RCLike 𝕜] (g : GL ι 𝕜) : ∃ k, k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 ι ∧ (g * k).val.IsUpperTriangular := by
  let e := monoEquivOfFin ι rfl
  set g' := rx e.toEquiv.symm g
  obtain ⟨U, T, h1, h2, h3⟩ := LocalHarmonicAnalysis.NumberFieldFlath.qr (g'⁻¹).val
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.1 h1
  let u : GL _ 𝕜 := ⟨U, Uᴴ, hU, h1⟩
  have hT : T * (g' * u).val = 1 := by
    have e1 : T = Uᴴ * (g'⁻¹).val := by rw [← h3, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    have e2 : (g'⁻¹).val * (g' * u).val = U := by
      rw [← Units.val_mul, inv_mul_cancel_left]
    rw [e1, Matrix.mul_assoc, e2, h1]
  have hup : (g' * u).val.IsUpperTriangular := by
    let _ : Invertible T := invertibleOfRightInverse _ _ hT
    rw [← inv_eq_right_inv hT]
    exact blockTriangular_inv_of_blockTriangular h2
  refine ⟨rx e.toEquiv u, AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 ?_, transfer g e hup⟩
  rw [rx_val_eq_submatrix, conjTranspose_submatrix, submatrix_mul_equiv]
  exact (congrArg (fun M => submatrix M _ _) h1).trans (submatrix_one_equiv _)
variable {F : Type} [Field F] [NumberField F]
theorem iwasawa_finitePlace {v : Pl F} (g : GL ι (Fv F v)) : ∃ k, k ∈ SymplecticTransfer.IntegralGLSubgroup v ι ∧ (g * k).val.IsUpperTriangular := by
  let e := monoEquivOfFin ι rfl
  obtain ⟨u, μ, k, hk, hu, h⟩ := SymplecticTransfer.iwasawa_GL (rx e.toEquiv.symm g)
  refine ⟨rx e.toEquiv k⁻¹, ?_, transfer g e ?_⟩
  · obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hk
    exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => b _ _, fun i j => a _ _⟩
  · rw [h, mul_inv_cancel_right]
    exact BlockTriangular.mul (fun a b (h : b < a) => (hu a b h.le).trans (one_apply_ne h.ne'))
      (blockTriangular_diagonal _)
end BlockIwasawa
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace BlockIwasawa
open AutomorphicRepresentationsGL.Loc (cp mem_Kf Kf)
variable {N : ℕ} {E : Type} [Field E] [NumberField E] (I : Finset ℕ)
def fI (a : Fin N) : Fin (I.card + 1) := ⟨bk I a, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
variable {I}
theorem bk_ne_of_fI_ne {a b : Fin N} (h : fI I a ≠ fI I b) : bk I a ≠ bk I b := fun e => h (Fin.ext e)
theorem ne_of_blockIndex_ne {a b : Fin N} (h : bk I a ≠ bk I b) : fI I a ≠ fI I b := fun e => h (congrArg Fin.val e)
theorem loc_rc {𝕜 : Type} [RCLike 𝕜] (g : GL (Fin N) 𝕜) (hg : isBlockDiagonalFor I g.val) :
    ∃ k, k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin N) ∧ isBlockDiagonalFor I k.val ∧ (g * k).val.IsUpperTriangular := by
  obtain ⟨κ, k, hP, e1, e2, hu⟩ := exists_block_iwasawa (f := fI I) g (fun a b h => hg a b (bk_ne_of_fI_ne h))
    (fun a b h => FundamentalDomainFolding.blockDiagonal_inv₂ hg a b (bk_ne_of_fI_ne h)) (fun c x => x ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 _) fun c x => iwasawa_rclike x
  refine ⟨k, AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 ?_, fun a b h => ?_, hu⟩
  · rw [e1, dB_conjTranspose, fiberBlockMatrix_mul]
    simp only [fun c => AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (hP c)]
    exact fiberBlockMatrix_one
  · rw [e1]; exact fiberBlockMatrix_apply_of_ne _ (ne_of_blockIndex_ne h)
theorem loc_f (v : Pl E) (g : GL (Fin N) (Fv E v)) (hg : isBlockDiagonalFor I g.val) :
    ∃ k, k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) ∧ isBlockDiagonalFor I k.val ∧ (g * k).val.IsUpperTriangular := by
  obtain ⟨κ, k, hP, e1, e2, hu⟩ := exists_block_iwasawa (f := fI I) g (fun a b h => hg a b (bk_ne_of_fI_ne h))
    (fun a b h => FundamentalDomainFolding.blockDiagonal_inv₂ hg a b (bk_ne_of_fI_ne h)) (fun c x => x ∈ SymplecticTransfer.IntegralGLSubgroup v _) fun c x => iwasawa_finitePlace x
  refine ⟨k, SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩, fun a b h => ?_, hu⟩
  · rw [e1, blockDiagonalAlong_apply]
    split_ifs
    · exact (SymplecticTransfer.mem_integralGLSubgroup.1 (hP _)).1 _ _
    · simp
  · rw [e2, blockDiagonalAlong_apply]
    split_ifs
    · exact (SymplecticTransfer.mem_integralGLSubgroup.1 (hP _)).2 _ _
    · simp
  · rw [e1]; exact fiberBlockMatrix_apply_of_ne _ (ne_of_blockIndex_ne h)
theorem glob_f (g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hg : isBlockDiagonalFor I g.val) :
    ∃ k, k ∈ Kf E (Fin N) ∧ isBlockDiagonalFor I k.val ∧ (g * k).val.IsUpperTriangular := by
  have hv : ∀ v : Pl E, isBlockDiagonalFor I (cp v g).val := fun v a b h => by
    change AutomorphicRepresentationsGL.ev v (g.val a b) = 0
    rw [hg a b h, map_zero]
  choose y y1 y2 y3 using fun v => loc_f v (cp v g) (hv v)
  let M : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fun a b =>
    AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => (y v).val a b) (.of_forall fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (y1 v)).1 a b)
  let M' : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fun a b =>
    AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => ((y v)⁻¹).val a b) (.of_forall fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (y1 v)).2 a b)
  have m1 : ∀ v, M.map (AutomorphicRepresentationsGL.ev v) = (y v).val := fun v => Matrix.ext fun _ _ => rfl
  have m2 : ∀ v, M'.map (AutomorphicRepresentationsGL.ev v) = ((y v)⁻¹).val := fun v => Matrix.ext fun _ _ => rfl
  have mext : ∀ A B : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), (∀ v, A.map (AutomorphicRepresentationsGL.ev v) = B.map (AutomorphicRepresentationsGL.ev v)) → A = B :=
    fun A B h => Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun v => congrFun (congrFun (h v) a) b
  have e : M * M' = 1 := mext _ _ fun v => by
    rw [Matrix.map_mul, m1, m2, Matrix.map_one _ (map_zero _) (map_one _), Units.mul_inv_of_eq rfl]
  let k : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨M, M', e, mul_eq_one_comm.1 e⟩
  have hk : ∀ v, cp v k = y v := fun v => Units.ext (m1 v)
  refine ⟨k, mem_Kf.2 fun v => by rw [hk]; exact y1 v, fun a b h => AutomorphicRepresentationsGL.ext_ev fun v => ?_, fun a b h => AutomorphicRepresentationsGL.ext_ev fun v => ?_⟩
  · rw [map_zero]; exact y2 v a b h
  · have := y3 v h
    rw [map_zero, ← this, ← hk, ← map_mul]
    rfl
theorem up_Q (I' : Finset ℕ) {R : Type} [Zero R] {x : Matrix (Fin N) (Fin N) R} (h : x.IsUpperTriangular) : isBlockUpperTriangularFor I' x :=
  fun a b hab => h (show b < a from not_le.1 fun hle => absurd (FundamentalDomainFolding.blockIndex_le_of_le a b hle) (not_le.2 hab))
theorem levi_iwasawa_decomposition (I' : Finset ℕ) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) : ∃ k ∈ LeviMaximalCompact₃ E (N := N) I, m * k⁻¹ ∈ AdelicParabolic₃ E (N := N) I' := by
  obtain ⟨a, b, c⟩ := FundamentalDomainFolding.mem_adelicLevi.1 hm
  choose x x1 x2 x3 using fun w => loc_rc (m.1.1 w) (a w)
  choose y y1 y2 y3 using fun w => loc_rc (m.1.2 w) (b w)
  obtain ⟨z, z1, z2, z3⟩ := glob_f m.2 c
  let k : AdelicGeneralLinear E N := ((x, y), z)
  have hk : k ∈ LeviMaximalCompact₃ E (N := N) I := Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨x1, y1, z1⟩, FundamentalDomainFolding.mem_adelicLevi.2 ⟨x2, y2, z2⟩⟩
  refine ⟨k⁻¹, inv_mem hk, ?_⟩
  rw [inv_inv]
  exact FundamentalDomainFolding.mem_adelicParabolic.2 ⟨fun w => up_Q I' (x3 w), fun w => up_Q I' (y3 w), up_Q I' z3⟩
theorem cl0 {X R : Type} [TopologicalSpace X] [TopologicalSpace R] [T2Space R] [Zero R] (S : Fin N → Fin N → Prop)
    {p : X → Matrix (Fin N) (Fin N) R} (hp : Continuous p) : IsClosed {x | ∀ a b, S a b → p x a b = 0} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply b |>.comp (continuous_apply a |>.comp hp)) continuous_const
theorem cl1 (S : Fin N → Fin N → Prop) : IsClosed {x : AdelicGeneralLinear E N | (∀ w, ∀ a b, S a b → (x.1.1 w).val a b = 0) ∧
    (∀ w, ∀ a b, S a b → (x.1.2 w).val a b = 0) ∧ ∀ a b, S a b → x.2.val a b = 0} := by
  have e : {x : AdelicGeneralLinear E N | (∀ w, ∀ a b, S a b → (x.1.1 w).val a b = 0) ∧
      (∀ w, ∀ a b, S a b → (x.1.2 w).val a b = 0) ∧ ∀ a b, S a b → x.2.val a b = 0} =
      (⋂ w, {x : AdelicGeneralLinear E N | ∀ a b, S a b → (x.1.1 w).val a b = 0}) ∩
      ((⋂ w, {x : AdelicGeneralLinear E N | ∀ a b, S a b → (x.1.2 w).val a b = 0}) ∩ {x : AdelicGeneralLinear E N | ∀ a b, S a b → x.2.val a b = 0}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun w => cl0 S ?_) (IsClosed.inter (isClosed_iInter fun w => cl0 S ?_) (cl0 S ?_))
  · have c : Continuous fun x : AdelicGeneralLinear E N => x.1.1 w := (continuous_apply w).comp (continuous_fst.comp continuous_fst)
    exact Units.continuous_val.comp c
  · have c : Continuous fun x : AdelicGeneralLinear E N => x.1.2 w := (continuous_apply w).comp (continuous_snd.comp continuous_fst)
    exact Units.continuous_val.comp c
  · exact Units.continuous_val.comp continuous_snd
theorem cl_M (I : Finset ℕ) : IsClosed (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  convert cl1 (E := E) (N := N) fun a b => bk I a ≠ bk I b using 1
  ext x
  exact FundamentalDomainFolding.mem_adelicLevi
theorem cl_Q (I : Finset ℕ) : IsClosed (AdelicParabolic₃ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  convert cl1 (E := E) (N := N) fun a b => bk I b < bk I a using 1
  ext x
  exact FundamentalDomainFolding.mem_adelicParabolic
theorem isCompact_leviMaximalCompact (I : Finset ℕ) : IsCompact (LeviMaximalCompact₃ E (N := N) I : Set (AdelicGeneralLinear E N)) :=
  AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄.inter_right (cl_M I)
end BlockIwasawa
theorem iwm : MeasurableIwasawaPartExists := fun E _ _ N _ _ I I' _ => by
  obtain ⟨β, hβ, h⟩ := BlockIwasawa.exists_measurable_iwasawa_part (M := (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N))) (BlockIwasawa.cl_Q I') (BlockIwasawa.isCompact_leviMaximalCompact I)
    fun m hm => BlockIwasawa.levi_iwasawa_decomposition I' hm
  exact ⟨β, hβ, h⟩
end C
end TwistedTraceFormula
end
end
