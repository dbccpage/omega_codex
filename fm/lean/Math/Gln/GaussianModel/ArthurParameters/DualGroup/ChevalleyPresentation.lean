import Gln.GaussianModel.ArthurParameters.DualGroup.Defs
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.RootSystem

set_option backward.isDefEq.respectTransparency false
namespace ArthurParameters.DualLieAlgebra
open Matrix LieAlgebra LieModule LieSubalgebra Set
variable {ι L M : Type} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H)

@[elab_as_elim] theorem gen_induction {P : L → Prop} (e : ∀ i, P (b.e i)) (f : ∀ i, P (b.f i)) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℂ) x, P x → P (c • x)) (lie : ∀ x y, P x → P y → P ⁅x, y⁆) (x) : P x := by
  have h : x ∈ lieSpan ℂ L (range b.e ∪ range b.f) := by simp [b.span_ef]
  induction h using lieSpan_induction with
  | mem x h => obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := h; exacts [e i, f i]
  | zero => exact zero
  | add _ _ _ _ p q => exact add _ _ p q
  | smul _ _ _ p => exact smul _ _ p
  | lie _ _ _ _ p q => exact lie _ _ p q

theorem mem_cartan {x : L} : x ∈ H ↔ ∃ c : ι → ℂ, ∑ i, c i • b.h i = x := by
  rw [← Submodule.mem_span_range_iff_exists_fun, ← b.coe_cartan_eq_span]; rfl

variable [FiniteDimensional ℂ L] (fin : b.A.IsFiniteCartan)
include fin

theorem positive_eq_zero (I : LieIdeal ℂ L) (z : ∀ x ∈ I, x ∈ H → x = 0) (c : ι → ℤ) (pos : 0 ≤ c) {x} (m : x ∈ I)
    (h : ∀ j, ⁅b.h j, x⁆ = (c ᵥ* b.A) j • x) : x = 0 := by
  induction e : (∑ i, c i).toNat using Nat.strong_induction_on generalizing c x with | _ n ih
  obtain rfl | ne := eq_or_ne c 0
  · have := b.isCartanSubalgebra
    refine z x m ?_
    rw [← IsCartanSubalgebra.self_normalizing (H := H), mem_normalizer_iff']
    intro y hy
    obtain ⟨c, rfl⟩ := (mem_cartan b).1 hy
    simp [sum_lie, h]
  obtain ⟨i, p, q⟩ := Cartan.exists_apply_pos (C := ⟨b.A, fin⟩) pos ne
  have low : ⁅b.f i, x⁆ = 0 := by
    refine ih _ ?_ (c - Pi.single i 1) (fun j => ?_) (I.lie_mem m) (fun j => ?_) rfl
    · have := Finset.single_le_sum (f := c) (fun j _ => pos j) (Finset.mem_univ i)
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
      omega
    · have := pos j
      obtain rfl | ne := eq_or_ne j i <;> simp_all; omega
    · rw [leibniz_lie, b.lie_h_f, h, sub_vecMul]
      simp [sub_smul, neg_add_eq_sub]
  by_contra x0
  obtain ⟨k, hk⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := (b.sl2 i).symm) (μ := ((-(c ᵥ* b.A) i : ℤ) : ℂ))
    ⟨x0, by rw [neg_lie, h, Int.cast_smul_eq_zsmul, neg_smul], low⟩
  have : -(c ᵥ* b.A) i = k := by exact_mod_cast hk
  dsimp only at q
  omega

theorem ideal_eq_bot (I : LieIdeal ℂ L) (z : ∀ x ∈ I, x ∈ H → x = 0) : I = ⊥ := by
  by_contra ne
  have := b.isLieAbelian_cartan
  have : Nontrivial I := (LieSubmodule.nontrivial_iff_ne_bot _ _ _).2 ne
  obtain ⟨χ⟩ : Nonempty (Weight ℂ H I) := by
    by_contra! e
    simpa using iSup_genWeightSpace_eq_top' ℂ H I
  obtain ⟨x, x0, hx⟩ := exists_forall_lie_eq_smul ℂ H I χ
  replace hx (y : H) : ⁅y, x.1⁆ = χ y • x.1 := congrArg Subtype.val (hx y)
  replace x0 : x.1 ≠ 0 := by simpa
  have no (n : ι → ℕ) : ⇑(∑ i, n i • b.baseSupp i) ≠ χ ∧ ⇑(∑ i, n i • (-b.baseSupp) i) ≠ χ := by
    refine ⟨fun e => x0 (positive_eq_zero b fin I z (n ·) (fun _ => by simp) x.2 fun j => (hx (b.h' j)).trans ?_),
      fun e => x0 (positive_eq_zero b.symm fin I z (n ·) (fun _ => by simp) x.2 fun j => (hx (-b.h' j)).trans ?_)⟩ <;>
    simp [← e, ← Int.cast_smul_eq_zsmul ℂ, vecMul, dotProduct]
  have zero : (0 : H → ℂ) ≠ χ := by simpa using! (no 0).1
  have top : ⊤ ≤ ⨆ ψ ≠ ⇑χ, rootSpace H ψ := by
    rw [← b.iSup_cartan_borelLower_borelUpper_eq_top]
    refine iSup_le fun i => ?_
    fin_cases i
    · exact le_iSup₂_of_le 0 zero (toLieSubmodule_le_rootSpace_zero ℂ L H)
    · exact b.borelLower_le_biSup.trans (iSup₂_le fun n _ => le_iSup₂_of_le _ (by simpa using (no n).2) le_rfl)
    · exact b.borelUpper_le_biSup.trans (iSup₂_le fun n _ => le_iSup₂_of_le _ (by simpa using (no n).1) le_rfl)
  have bot := disjoint_top.1 ((iSupIndep_genWeightSpace ℂ H L χ).mono_right top)
  exact x0 (by simpa [bot] using weightSpace_le_genWeightSpace L ⇑χ ((mem_weightSpace _ _).2 hx))

omit [FiniteDimensional ℂ L] fin

structure Relations (A : Matrix ι ι ℤ) (h e f : ι → M) : Prop where
  hh (i j) : ⁅h i, h j⁆ = 0
  he (i j) : ⁅h j, e i⁆ = A i j • e i
  hf (i j) : ⁅h j, f i⁆ = -A i j • f i
  ef (i j) : ⁅e i, f j⁆ = if i = j then h i else 0

def Relations.cartan {A} {h e f : ι → M} (R : Relations A h e f) (i : ι) : lieSpan ℂ M (range e ∪ range f) :=
  ⟨h i, by simpa [R.ef] using lie_mem _ (subset_lieSpan (R := ℂ) (s := range e ∪ range f) (.inl ⟨i, rfl⟩)) (subset_lieSpan (.inr ⟨i, rfl⟩))⟩

noncomputable def Relations.basis {A} {h e f : ι → M} (R : Relations A h e f) (fin : A.IsFiniteCartan) (lin : LinearIndependent ℂ h) :
    LieAlgebra.Basis ι (lieSpan ℂ _ (range R.cartan)) where
  A := A
  h := R.cartan
  e i := ⟨e i, subset_lieSpan (.inl ⟨i, rfl⟩)⟩
  f i := ⟨f i, subset_lieSpan (.inr ⟨i, rfl⟩)⟩
  cartan_eq_lieSpan := rfl
  linInd := .of_comp (incl _).toLinearMap lin
  nondegen := nondegenerate_of_det_ne_zero fin.det_pos.ne'
  lie_h_e i j := Subtype.ext (R.he i j)
  lie_h_f i j := Subtype.ext (R.hf i j)
  span_ef := by
    refine top_le_iff.1 (lieSpan_lieSpan_coe_preimage.ge.trans (lieSpan_mono ?_))
    rintro x (⟨i, e⟩ | ⟨i, e⟩)
    exacts [.inl ⟨i, Subtype.ext e⟩, .inr ⟨i, Subtype.ext e⟩]
  sl2 i := ⟨fun z => lin.ne_zero i congr($z.1), Subtype.ext (by simpa using! R.ef i i),
    Subtype.ext (by simpa [fin.diag, two_smul] using! R.he i i), Subtype.ext (by simpa [fin.diag, two_smul] using! R.hf i i)⟩
  lie_h_h i j := Subtype.ext (R.hh i j)
  lie_e_f_ne i j ne := Subtype.ext (by simpa [ne] using! R.ef i j)

include fin in
theorem exists_hom [FiniteDimensional ℂ L] [FiniteDimensional ℂ M] (h e f : ι → M) (hh : ∀ i j, ⁅h i, h j⁆ = 0)
    (he : ∀ i j, ⁅h j, e i⁆ = b.A i j • e i) (hf : ∀ i j, ⁅h j, f i⁆ = -b.A i j • f i) (ef : ∀ i j, ⁅e i, f j⁆ = if i = j then h i else 0) :
    ∃ φ : L →ₗ⁅ℂ⁆ M, ∀ i, φ (b.e i) = e i ∧ φ (b.f i) = f i := by
  let S := lieSpan ℂ (L × M) (range (fun i => (b.e i, e i)) ∪ range fun i => (b.f i, f i))
  have R : Relations b.A (fun i => (b.h i, h i)) (fun i => (b.e i, e i)) fun i => (b.f i, f i) :=
    ⟨fun i j => Prod.ext (b.lie_h_h i j) (hh i j), fun i j => Prod.ext (b.lie_h_e i j) (he i j), fun i j => Prod.ext (b.lie_h_f i j) (hf i j),
      fun i j => by split_ifs with e <;> simp [e, ef, b.lie_e_f_ne, (b.sl2 _).lie_e_f]⟩
  let B := R.basis fin (.of_comp (LinearMap.fst ..) b.linInd)
  let E := B.e
  let F := B.f
  let π : S →ₗ⁅ℂ⁆ L := (LieHom.fst ℂ L M).comp S.incl
  have inj : Function.Injective π := π.ker_eq_bot.1 <| ideal_eq_bot B fin _ fun x k m => by
    obtain ⟨c, rfl⟩ := (mem_cartan B).1 m
    simp only [LieHom.mem_ker, map_sum, map_smul] at k
    simp [Fintype.linearIndependent_iff.1 b.linInd c k]
  have surj (x) : x ∈ π.range := gen_induction b (fun i => ⟨E i, rfl⟩) (fun i => ⟨F i, rfl⟩) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => π.range.smul_mem c) (fun _ _ => π.range.lie_mem) x
  let ε := LieEquiv.ofBijective π ⟨inj, surj⟩
  exact ⟨((LieHom.snd ℂ L M).comp S.incl).comp ε.symm, fun i => ⟨congr($(ε.symm_apply_apply (E i)).1.2), congr($(ε.symm_apply_apply (F i)).1.2)⟩⟩

end ArthurParameters.DualLieAlgebra
