import Gln.Functoriality.Statements.ArchimedeanExactness.Statement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ParameterAlgebra
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.WeakBaseChangeArchExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open SymmetricPowerDeduction (RI)
open ArchimedeanWeilGroup.ParameterAlgebra

theorem filt_sum {ι β : Type} (p : β → Prop) (s : Finset ι) (f : ι → Multiset β) :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

theorem multiset_map_finset_sum₁₀ {ι β γ : Type} (g : β → γ) (T : Finset ι) (f : ι → Multiset β) :
    (∑ i ∈ T, f i).map g = ∑ i ∈ T, (f i).map g :=
  map_sum (Multiset.mapAddMonoidHom g) f T

theorem bound {ι α : Type} [Fintype ι] (X Y : ι → Multiset (α × ℝ)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ i, (∀ a ∈ X i, |a.2| ≤ S) ∧ ∀ a ∈ Y i, |a.2| ≤ S := by
  have nn : ∀ Z : Multiset (α × ℝ), ∀ x ∈ Z.map (fun a => |a.2|), 0 ≤ x := fun Z x hx => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg _
  have sn : ∀ Z : Multiset (α × ℝ), 0 ≤ (Z.map fun a => |a.2|).sum := fun Z =>
    Multiset.sum_nonneg (nn Z)
  have le : ∀ i, ∀ a ∈ X i + Y i, |a.2| ≤ ∑ i, ((X i + Y i).map fun a => |a.2|).sum := fun i a ha =>
    (Multiset.single_le_sum (nn _) _ (Multiset.mem_map_of_mem _ ha)).trans
      (Finset.single_le_sum (f := fun i => ((X i + Y i).map fun a => |a.2|).sum) (fun j _ => sn _) (Finset.mem_univ i))
  exact ⟨_, Finset.sum_nonneg fun j _ => sn _, fun i =>
    ⟨fun a ha => le i a (Multiset.mem_add.2 (.inl ha)), fun a ha => le i a (Multiset.mem_add.2 (.inr ha))⟩⟩

theorem window {ι α : Type} [Fintype ι] (Z : ι → Multiset (α × ℝ)) (t : ι → ℝ) (S : ℝ)
    (hZ : ∀ i, ∀ a ∈ Z i, |a.2| ≤ S) (ht : ∀ i j, i ≠ j → 2 * S < |t i - t j|) (i : ι) :
    (∑ j, (Z j).map fun a => (a.1, a.2 + t j)).filter (fun b => |b.2 - t i| ≤ S) =
      (Z i).map fun a => (a.1, a.2 + t i) := by
  rw [filt_sum, Finset.sum_eq_single i]
  · refine Multiset.filter_eq_self.2 fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    simpa using hZ i a ha
  · intro j _ hj
    refine Multiset.filter_eq_nil.2 fun b hb hc => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    have h1 := ht i j (Ne.symm hj)
    have h2 := hZ j a ha
    simp only at hc
    have e : t i - t j = a.2 - (a.2 + t j - t i) := by ring
    have h3 := abs_sub (a.2) (a.2 + t j - t i)
    rw [← e] at h3
    linarith
  · simp

theorem sep_core {ι : Type} [Fintype ι] (D : Set (ι → ℝ)) (hD : Dense D) (S : ℝ) (hS : 0 ≤ S) :
    ∃ t ∈ D, ∀ i j, i ≠ j → 2 * S < |t i - t j| := by
  let e := Fintype.equivFin ι
  let c : ι → ℝ := fun i => ((e i : ℕ) : ℝ) * (2 * S + 3)
  obtain ⟨t, ht, hd⟩ := hD.exists_dist_lt c one_pos
  refine ⟨t, ht, fun i j hij => ?_⟩
  have hd' := (dist_pi_lt_iff one_pos).1 hd
  have a1 := hd' i
  have a2 := hd' j
  rw [Real.dist_eq] at a1 a2
  have ne : ((e i : ℕ) : ℤ) - ((e j : ℕ) : ℤ) ≠ 0 := fun h0 => hij (e.injective (Fin.ext (by omega)))
  have one : (1 : ℝ) ≤ |((e i : ℕ) : ℝ) - ((e j : ℕ) : ℝ)| := by
    have := Int.one_le_abs ne
    exact_mod_cast this
  have cc : 2 * S + 3 ≤ |c i - c j| := by
    have : c i - c j = (((e i : ℕ) : ℝ) - ((e j : ℕ) : ℝ)) * (2 * S + 3) := by simp only [c]; ring
    rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * S + 3)]
    nlinarith
  have e2 : c i - c j = (c i - t i) + (t i - t j) + (t j - c j) := by ring
  have h1 := abs_add_three (c i - t i) (t i - t j) (t j - c j)
  rw [← e2, abs_sub_comm (t j) (c j)] at h1
  linarith

end ArchimedeanWeilGroup.WeakBaseChangeArchExactness
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.WeakBaseChangeArchExactness
theorem separation_by_imaginary_parts : SeparationByImaginaryParts := by
  intro ι α _ X Y D hD H
  obtain ⟨S, hS, hb⟩ := bound X Y
  obtain ⟨t, ht, hs⟩ := sep_core D hD S hS
  funext i
  have e := congrArg (Multiset.filter fun b : α × ℝ => |b.2 - t i| ≤ S) (H t ht)
  rw [window X t S (fun i => (hb i).1) hs i, window Y t S (fun i => (hb i).2) hs i] at e
  refine Multiset.map_injective (fun a b hab => ?_) e
  simp only [Prod.mk.injEq, add_left_inj] at hab
  exact Prod.ext hab.1 hab.2
end ArchimedeanWeilGroup
namespace ArchimedeanWeilGroup.WeakBaseChangeArchExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open SymmetricPowerDeduction (RI)
open ArchimedeanWeilGroup.ParameterAlgebra

def enR (a : RI × ℝ) : ((Bool ⊕ ℕ+) × ℝ) × ℝ := match a with
  | (.inl c, x) => ((.inl c.1, x), c.2)
  | (.inr c, x) => ((.inr c.1, x), c.2)

theorem realSplitImaginary_injective : Function.Injective enR := by
  rintro ⟨c | c, x⟩ ⟨d | d, y⟩ e <;> simp only [enR, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
  · exact Prod.ext (congrArg Sum.inl (Prod.ext e.1.1 e.2)) e.1.2
  · exact Prod.ext (congrArg Sum.inr (Prod.ext e.1.1 e.2)) e.1.2

def shI (t : ℝ) (a : RI × ℝ) : RI × ℝ :=
  (Sum.map (fun c => (c.1, c.2 + t)) (fun c => (c.1, c.2 + t)) a.1, a.2)

theorem realSplitImaginary_shift (t : ℝ) (a : RI × ℝ) : ((enR a).1, (enR a).2 + t) = enR (shI t a) := by
  obtain ⟨c | c, x⟩ := a <;> rfl

theorem map_realSplitImaginary_shift (t : ℝ) (Z : Multiset (RI × ℝ)) :
    (Z.map enR).map (fun a => (a.1, a.2 + t)) = (Z.map (shI t)).map enR := by
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => realSplitImaginary_shift t a

theorem one_eq (t : ℝ) : realCharacterParameter 0 ((t : ℂ) * I) = {(.inl (false, t), 0)} := by
  simp [realCharacterParameter]

theorem tensorRealParameter_imaginary_twist (φ : RealParameter₃) (t : ℝ) : tensorRealParameter₂ φ (realCharacterParameter 0 ((t : ℂ) * I)) = φ.map (shI t) := by
  rw [one_eq]
  induction φ using Multiset.induction_on with
  | empty => simp [tR_zero_l]
  | cons a φ ih =>
    rw [← Multiset.singleton_add, tR_add_l, ih, tensorRealParameter_singleton_singleton, Multiset.map_add, Multiset.map_singleton]
    congr 1
    obtain ⟨c | c, x⟩ := a <;> simp [RI.realWeilTensorDecomposition, shI]

theorem ind_tw (ψ : ComplexParameter₄) (L : ℤ) (t : ℝ) :
    weilInductionComplexReal (tensorComplexParameter₂ ψ {(L, (t : ℂ) * I)}) = (weilInductionComplexReal (TotallyRealFunctoriality.RealPlaceInduction.shL L ψ)).map (shI t) := by
  have e : tensorComplexParameter₂ ψ {(L, (t : ℂ) * I)} = ψ.map fun a => (a.1 + L, a.2 + (t : ℂ) * I) := by
    simp [tensorComplexParameter₂, Multiset.bind_singleton]
    rfl
  rw [e, weilInductionComplexReal, weilInductionComplexReal, TotallyRealFunctoriality.RealPlaceInduction.shL, Multiset.bind_map, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rw [Multiset.map_map]
  by_cases p : 0 < (a.1 + L).natAbs
  · simp [RI.D, p, shI]
  · simp [RI.D, p, shI]

def enC (a : ℤ × ℂ) : (ℤ × ℝ) × ℝ := ((a.1, a.2.re), a.2.im)

theorem complexSplitImaginary_injective : Function.Injective enC := fun a b e => by
  simp only [enC, Prod.mk.injEq] at e
  exact Prod.ext e.1.1 (Complex.ext e.1.2 e.2)

def shZ (t : ℝ) (a : ℤ × ℂ) : ℤ × ℂ := (a.1, a.2 + (t : ℂ) * I)

theorem map_complexSplitImaginary_shift (t : ℝ) (Z : ComplexParameter₄) : (Z.map enC).map (fun a => (a.1, a.2 + t)) = (Z.map (shZ t)).map enC := by
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [enC, shZ]

theorem tensorComplexParameter_imaginary_twist (ψ : ComplexParameter₄) (t : ℝ) : tensorComplexParameter₂ ψ {(0, (t : ℂ) * I)} = ψ.map (shZ t) := by
  simp only [tensorComplexParameter₂, Multiset.map_singleton, Multiset.bind_singleton]
  exact Multiset.map_congr rfl fun a _ => Prod.ext (add_zero _) (by simp [shZ])

theorem dense_img {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {T : Set A} (hT : Dense T) {P : A → B}
    (hc : Continuous P) (hs : Function.Surjective P) : Dense (P '' T) :=
  hs.denseRange.dense_image hc hT

section
variable {F K : Fld} [NumberField F] [NumberField K] (hl : F ≤ K)

theorem re_core (hR : ResId) (hW : ∀ χ : Hecke K, UH χ → ∃ M : AutomorphicTensorProduct.Isob F, AutomorphicTensorProduct.Unit M ∧ IsWeakAutomorphicInduction hl (CMBaseChange.heckeCharIsobaric χ) M)
    {A : AutomorphicTensorProduct.Isob F} {A' : AutomorphicTensorProduct.Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC hl A A') (v : RP F) :
    (∀ w : RP K, w.1.comap (incl hl) = v.1 → realParameterOfSum A' w = realParameterOfSum A v) ∧
    ∀ w : CP K, w.1.comap (incl hl) = v.1 → coI A' w = restrictRealParameterToComplex (realParameterOfSum A v) := by
  obtain ⟨L, hL⟩ := TotallyRealFunctoriality.RealPlaceInduction.exL ((∑ w : CP K, coI A' w) + restrictRealParameterToComplex (realParameterOfSum A v))
  have pL : ∀ w : CP K, ∀ a ∈ coI A' w, 0 < a.1 + L := fun w a m => hL a (Multiset.mem_add.2 (.inl
    (Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, m⟩)))
  have pR : ∀ a ∈ restrictRealParameterToComplex (realParameterOfSum A v), 0 < a.1 + L := fun a m => hL a (Multiset.mem_add.2 (.inr m))
  let sR : Finset (RP K) := Finset.univ.filter fun w => w.1.comap (incl hl) = v.1
  let sC : Finset (CP K) := Finset.univ.filter fun w => w.1.comap (incl hl) = v.1
  let X : (sR ⊕ sC) → Multiset (((Bool ⊕ ℕ+) × ℝ) × ℝ) :=
    Sum.elim (fun w => (realParameterOfSum A' w.1).map enR) fun w => (weilInductionComplexReal (TotallyRealFunctoriality.RealPlaceInduction.shL L (coI A' w.1))).map enR
  let Y : (sR ⊕ sC) → Multiset (((Bool ⊕ ℕ+) × ℝ) × ℝ) :=
    Sum.elim (fun w => (realParameterOfSum A v).map enR) fun w => (weilInductionComplexReal (TotallyRealFunctoriality.RealPlaceInduction.shL L (restrictRealParameterToComplex (realParameterOfSum A v)))).map enR
  let P : (RP K → ℝ) × (CP K → ℝ) → (sR ⊕ sC → ℝ) := fun t => Sum.elim (fun w => t.1 w.1) fun w => t.2 w.1
  have hc : Continuous P := continuous_pi fun i => by
    rcases i with w | w
    · exact (continuous_apply w.1).comp continuous_fst
    · exact (continuous_apply w.1).comp continuous_snd
  have hs : Function.Surjective P := fun f => by
    refine ⟨(fun w => if m : w ∈ sR then f (.inl ⟨w, m⟩) else 0, fun w => if m : w ∈ sC then f (.inr ⟨w, m⟩) else 0), ?_⟩
    funext i
    rcases i with w | w <;> simp [P]
  have key := separation_by_imaginary_parts (sR ⊕ sC) _ X Y _ (dense_img (ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds K 0 fun _ => L) hc hs) (by
    rintro _ ⟨t, ⟨μ, uμ, iμ⟩, rfl⟩
    have e := (hR F K hl hW A A' uA uA' W μ 0 t.1 (fun _ => L) t.2 uμ iμ).1 v
    simp only [Pi.zero_apply, tensorRealParameter_imaginary_twist, ind_tw] at e
    have e' := congrArg (Multiset.map enR) e
    simp only [Multiset.map_add, multiset_map_finset_sum₁₀] at e'
    simp only [Fintype.sum_sum_type, X, Y, P, Sum.elim_inl, Sum.elim_inr, map_realSplitImaginary_shift]
    rw [Finset.sum_coe_sort sR (fun w => ((realParameterOfSum A' w).map (shI (t.1 w))).map enR),
      Finset.sum_coe_sort sC (fun w => ((weilInductionComplexReal (TotallyRealFunctoriality.RealPlaceInduction.shL L (coI A' w))).map (shI (t.2 w))).map enR),
      Finset.sum_coe_sort sR (fun w => ((realParameterOfSum A v).map (shI (t.1 w))).map enR),
      Finset.sum_coe_sort sC (fun w => ((weilInductionComplexReal (TotallyRealFunctoriality.RealPlaceInduction.shL L (restrictRealParameterToComplex (realParameterOfSum A v)))).map (shI (t.2 w))).map enR)]
    exact e')
  refine ⟨fun w m => ?_, fun w m => ?_⟩
  · have := congrFun key (.inl ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, m⟩⟩)
    exact Multiset.map_injective realSplitImaginary_injective this
  · have := congrFun key (.inr ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, m⟩⟩)
    have e := Multiset.map_injective realSplitImaginary_injective this
    rw [← TotallyRealFunctoriality.RealPlaceInduction.map_unI_weilInductionComplexReal_shift (coI A' w) L (pL w), ← TotallyRealFunctoriality.RealPlaceInduction.map_unI_weilInductionComplexReal_shift (restrictRealParameterToComplex (realParameterOfSum A v)) L pR, e]

theorem co_core (hR : ResId) (hW : ∀ χ : Hecke K, UH χ → ∃ M : AutomorphicTensorProduct.Isob F, AutomorphicTensorProduct.Unit M ∧ IsWeakAutomorphicInduction hl (CMBaseChange.heckeCharIsobaric χ) M)
    {A : AutomorphicTensorProduct.Isob F} {A' : AutomorphicTensorProduct.Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC hl A A') (v : CP F)
    (w : CP K) (m : w.1.comap (incl hl) = v.1) :
    (if w.1.embedding.comp (incl hl) = v.1.embedding then coI A' w else cjC (coI A' w)) = coI A v := by
  let sC : Finset (CP K) := Finset.univ.filter fun w => w.1.comap (incl hl) = v.1
  let Zw : CP K → ComplexParameter₄ := fun w => if w.1.embedding.comp (incl hl) = v.1.embedding then coI A' w else cjC (coI A' w)
  let X : sC → Multiset ((ℤ × ℝ) × ℝ) := fun w => (Zw w.1).map enC
  let Y : sC → Multiset ((ℤ × ℝ) × ℝ) := fun w => (coI A v).map enC
  let P : (RP K → ℝ) × (CP K → ℝ) → (sC → ℝ) := fun t w => t.2 w.1
  have hc : Continuous P := continuous_pi fun w => (continuous_apply w.1).comp continuous_snd
  have hs : Function.Surjective P := fun f => by
    refine ⟨(0, fun w => if m : w ∈ sC then f ⟨w, m⟩ else 0), ?_⟩
    funext i
    simp [P]
  have key := separation_by_imaginary_parts sC _ X Y _ (dense_img (ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds K 0 0) hc hs) (by
    rintro _ ⟨t, ⟨μ, uμ, iμ⟩, rfl⟩
    have e := (hR F K hl hW A A' uA uA' W μ 0 t.1 0 t.2 uμ iμ).2 v
    have l1 : ∀ w : CP K, (if w.1.embedding.comp (incl hl) = v.1.embedding then tensorComplexParameter₂ (coI A' w) {((0 : CP K → ℤ) w, (t.2 w : ℂ) * I)}
        else tensorComplexParameter₂ (cjC (coI A' w)) {(-(0 : CP K → ℤ) w, (t.2 w : ℂ) * I)}) = (Zw w).map (shZ (t.2 w)) := fun w => by
      simp only [Zw, Pi.zero_apply, neg_zero, tensorComplexParameter_imaginary_twist]
      split_ifs <;> rfl
    have l2 : ∀ w : CP K, tensorComplexParameter₂ (coI A v) {(if w.1.embedding.comp (incl hl) = v.1.embedding then (0 : CP K → ℤ) w else -(0 : CP K → ℤ) w, (t.2 w : ℂ) * I)} =
        (coI A v).map (shZ (t.2 w)) := fun w => by
      simp only [Pi.zero_apply, neg_zero, ite_self, tensorComplexParameter_imaginary_twist]
    simp only [l1, l2] at e
    have e' := congrArg (Multiset.map enC) e
    simp only [multiset_map_finset_sum₁₀] at e'
    simp only [X, Y, P, map_complexSplitImaginary_shift]
    rw [Finset.sum_coe_sort sC (fun w => ((Zw w).map (shZ (t.2 w))).map enC),
      Finset.sum_coe_sort sC (fun w => ((coI A v).map (shZ (t.2 w))).map enC)]
    exact e')
  exact Multiset.map_injective complexSplitImaginary_injective (congrFun key ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, m⟩⟩)
end
end ArchimedeanWeilGroup.WeakBaseChangeArchExactness
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.WeakBaseChangeArchExactness
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
theorem infRes (h : ResId) (h5 : W5) : AdmissibleField.In.InfRes := by
  intro F K _ _ hl hW A A' uA uA' W
  refine ⟨fun v w e => (re_core hl h hW uA uA' W v).1 w e, fun w => ?_⟩
  show coI A' w = AdmissibleField.In.atEm (AdmissibleField.In.isobaricFamily A) (w.1.embedding.comp (incl hl))
  have hm : InfinitePlace.mk (w.1.embedding.comp (incl hl)) = w.1.comap (incl hl) := by
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  have cc : ∀ φ : ComplexParameter₄, cjC (cjC φ) = φ := fun φ => by simp [cjC, Multiset.map_map]
  unfold AdmissibleField.In.atEm
  split_ifs with a b
  · exact (re_core hl h hW uA uA' W ⟨_, a⟩).2 w hm.symm
  · have := co_core hl h hW uA uA' W ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 a⟩ w hm.symm
    rw [if_pos b] at this
    exact this
  · have := co_core hl h hW uA uA' W ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 a⟩ w hm.symm
    rw [if_neg b] at this
    show coI A' w = cjC (coI A _)
    rw [← this, cc]
end ArchimedeanWeilGroup
end
