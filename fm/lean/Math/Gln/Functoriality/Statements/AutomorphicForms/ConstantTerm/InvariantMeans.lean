import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.ConstantTermMeasure
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicRepComparison.V
namespace Cb
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK adK)
variable {K : Type} [Field K] [NumberField K]
theorem avg_ex (ι : Type) [Finite ι] : Nonempty (Avg K ι) := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin 1)
  haveI : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.symm.toEquiv
  obtain ⟨Z, ms, ν, p, Q, a1, a2, a3, a4, a5⟩ := IsobaricSumTheory.ConstantTermAveraging.exists_additive_average_lattice (ι := ι) (φK K) (adK χ).cocpt (adK χ).disc
  exact ⟨@Avg.mk K _ _ ι Z ms ν a1 p a2 Q a3 a4 fun F hF b => (a5 F hF.2).1 b⟩
theorem mean_comp_add_right {ι : Type} (M : Avg K ι) {F : (ι → AdeleRingProduct K) → ℂ} (hF : Per F) (b : ι → AdeleRingProduct K) :
    M.av (fun x => F (x + b)) = M.av F := M.inv F hF b
theorem mean_unique_of_periodic {ι : Type} [Finite ι] (M M' : Avg K ι) {F : (ι → AdeleRingProduct K) → ℂ} (hF : Per F) : M.av F = M'.av F := by
  letI := M.ms
  letI := M'.ms
  letI : MeasurableSpace (ι → AdeleRingProduct K) := borel _
  haveI : BorelSpace (ι → AdeleRingProduct K) := ⟨rfl⟩
  haveI := M.prob
  haveI := M'.prob
  have mp : Measurable M.p := M.mp
  have mp' : Measurable M'.p := M'.mp
  obtain ⟨C, hC⟩ := (M.cpt.add M'.cpt).exists_bound_of_continuousOn hF.1.continuousOn
  have hm : Measurable fun w : M.Z × M'.Z => F (M.p w.1 + M'.p w.2) :=
    hF.1.measurable.comp ((mp.comp measurable_fst).add (mp'.comp measurable_snd))
  have hi : Integrable (Function.uncurry fun z z' => F (M.p z + M'.p z')) (M.ν.prod M'.ν) :=
    Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun w => hC _ (Set.add_mem_add (M.mem w.1) (M'.mem w.2)))
  have h := integral_integral_swap hi
  have e1 : ∀ z, ∫ z', F (M.p z + M'.p z') ∂M'.ν = ∫ z', F (M'.p z') ∂M'.ν := fun z => by
    rw [← M'.inv F hF (M.p z)]
    simp only [add_comm]
  have e2 : ∀ z', ∫ z, F (M.p z + M'.p z') ∂M.ν = ∫ z, F (M.p z) ∂M.ν := fun z' => M.inv F hF (M'.p z')
  simp only [e1, e2, integral_const, probReal_univ, one_smul] at h
  exact h.symm
theorem exists_mean_comp_rational {ι : Type} (M : Avg K ι) (T S : (ι → AdeleRingProduct K) → ι → AdeleRingProduct K) (hc : Continuous T)
    (ha : ∀ x y, T (x + y) = T x + T y) (hs : ∀ x, T (S x) = x)
    (hr : ∀ a : ι → K, ∃ a' : ι → K, T (fun i => φK K (a i)) = fun i => φK K (a' i)) :
    ∃ M' : Avg K ι, ∀ F, M'.av F = M.av fun x => F (T x) := by
  letI := M.ms
  letI : MeasurableSpace (ι → AdeleRingProduct K) := borel _
  haveI : BorelSpace (ι → AdeleRingProduct K) := ⟨rfl⟩
  refine ⟨{ Z := M.Z, ms := M.ms, ν := M.ν, prob := M.prob, p := fun z => T (M.p z)
            mp := hc.measurable.comp M.mp, Q := T '' M.Q, cpt := M.cpt.image hc
            mem := fun z => ⟨_, M.mem z, rfl⟩, inv := fun F hF b => ?_ }, fun F => rfl⟩
  have hP : Per fun x => F (T x) := ⟨hF.1.comp hc, fun a u => by
    obtain ⟨a', e⟩ := hr a
    show F (T ((fun i => φK K (a i)) + u)) = F (T u)
    rw [ha, e]
    exact hF.2 a' _⟩
  have h := M.inv _ hP (S b)
  simp only [ha, hs] at h
  exact h
end Cb
end AutomorphicRepComparison.V
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace AutomorphicRepComparison.V
namespace Cb
open RamanujanSelberg (Blk blk uni)
open RamanujanSelberg.UnipotentRadicalParametrization (blk_pos blk_neg)
section alg
variable {A B : Type} [CommRing A] [CommRing B] {n j i : ℕ}
def Cut (j : ℕ) (P : Matrix (Fin n) (Fin n) A) : Prop := ∀ a b : Fin n, b.val < j → j ≤ a.val → P a b = 0
def blockTwoSidedProduct (P Q : Matrix (Fin n) (Fin n) A) (x : Blk n j → A) : Blk n j → A := fun p => (P * blk x * Q) p.1.1 p.1.2
theorem block_blockTransform {P Q : Matrix (Fin n) (Fin n) A} (hP : Cut j P) (hQ : Cut j Q) (x : Blk n j → A) :
    blk (blockTwoSidedProduct P Q x) = P * blk x * Q := by
  refine Matrix.ext fun a b => ?_
  by_cases h : a.val < j ∧ j ≤ b.val
  · rw [blk_pos _ h]
    rfl
  · rw [blk_neg _ h, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hb : c.val < j ∧ j ≤ d.val
    · by_cases ha : a.val < j
      · have hb' : b.val < j := by
          by_contra q
          exact h ⟨ha, not_lt.1 q⟩
        rw [hQ d b hb' hb.2, mul_zero]
      · rw [hP a c hb.1 (not_lt.1 ha), zero_mul, zero_mul]
    · rw [blk_neg _ hb, mul_zero, zero_mul]
theorem blockTransform_add (P Q : Matrix (Fin n) (Fin n) A) (x y : Blk n j → A) : blockTwoSidedProduct P Q (x + y) = blockTwoSidedProduct P Q x + blockTwoSidedProduct P Q y := by
  have e : blk (x + y) = blk x + blk y := by
    refine Matrix.ext fun a b => ?_
    simp only [blk, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  funext p
  simp only [blockTwoSidedProduct, e, mul_add, add_mul, Matrix.add_apply, Pi.add_apply]
theorem blockTransform_map (f : A →+* B) (P Q : Matrix (Fin n) (Fin n) A) (x : Blk n j → A) :
    blockTwoSidedProduct (P.map f) (Q.map f) (fun p => f (x p)) = fun p => f (blockTwoSidedProduct P Q x p) := by
  have e : blk (fun p => f (x p)) = (blk x).map f := by
    refine Matrix.ext fun a b => ?_
    simp only [blk, Matrix.of_apply, Matrix.map_apply]
    split_ifs <;> simp
  funext p
  simp only [blockTwoSidedProduct, e]
  rw [← Matrix.map_mul, ← Matrix.map_mul]
  rfl
theorem cut_blk (x : Blk n i → A) (j : ℕ) : Cut j (blk x) := fun a b hb ha =>
  blk_neg _ fun h => by omega
theorem cut_one (j : ℕ) : Cut j (1 : Matrix (Fin n) (Fin n) A) := fun a b hb ha =>
  Matrix.one_apply_ne fun e => by
    subst e
    omega
theorem cut_uni (x : Blk n i → A) (j : ℕ) : Cut j (uni x).val := fun a b hb ha => by
  show (1 + blk x : Matrix _ _ _) a b = 0
  rw [Matrix.add_apply, cut_one j a b hb ha, cut_blk x j a b hb ha, add_zero]
theorem cut_uni_inv (x : Blk n i → A) (j : ℕ) : Cut j (uni x)⁻¹.val := fun a b hb ha => by
  show (1 - blk x : Matrix _ _ _) a b = 0
  rw [Matrix.sub_apply, cut_one j a b hb ha, cut_blk x j a b hb ha, sub_zero]
theorem cut_inv {γ : GL (Fin n) A} (h : Cut j γ.val) : Cut j (γ⁻¹).val := fun a b hb ha => by
  have t : Matrix.BlockTriangular γ.val (fun a : Fin n => if a.val < j then 0 else 1 : Fin n → ℕ) := fun a b l => by
    have l' : (if b.val < j then 0 else 1 : ℕ) < (if a.val < j then 0 else 1 : ℕ) := l
    by_cases h1 : b.val < j
    · by_cases h2 : a.val < j
      · rw [if_pos h1, if_pos h2] at l'
        exact absurd l' (lt_irrefl _)
      · exact h a b h1 (not_lt.1 h2)
    · rw [if_neg h1] at l'
      have : (if a.val < j then 0 else 1 : ℕ) ≤ 1 := by split_ifs <;> omega
      omega
  letI : Invertible γ.val := γ.invertible
  have t' := Matrix.blockTriangular_inv_of_blockTriangular t
  rw [Matrix.coe_units_inv]
  refine t' ?_
  simp only [if_pos hb, if_neg (not_lt.2 ha)]
  omega
theorem cut_map (f : A →+* B) {P : Matrix (Fin n) (Fin n) A} (h : Cut j P) : Cut j (P.map f) := fun a b hb ha => by
  rw [Matrix.map_apply, h a b hb ha, map_zero]
theorem uni_conj (G : GL (Fin n) A) (h1 : Cut j G.val) (h2 : Cut j (G⁻¹).val) (x : Blk n j → A) :
    G * uni x = uni (blockTwoSidedProduct G.val (G⁻¹).val x) * G := Units.ext (by
  show G.val * (1 + blk x) = (1 + blk (blockTwoSidedProduct G.val (G⁻¹).val x)) * G.val
  have a1 : (G⁻¹).val * G.val = 1 := Units.inv_mul G
  rw [block_blockTransform h1 h2, mul_add, add_mul, mul_one, one_mul, Matrix.mul_assoc (G.val * blk x), a1, Matrix.mul_one])
theorem blockTransform_blockTransform_inv (G : GL (Fin n) A) (h1 : Cut j G.val) (h2 : Cut j (G⁻¹).val) (x : Blk n j → A) :
    blockTwoSidedProduct G.val (G⁻¹).val (blockTwoSidedProduct (G⁻¹).val G.val x) = x := by
  funext p
  show (G.val * blk (blockTwoSidedProduct (G⁻¹).val G.val x) * (G⁻¹).val) p.1.1 p.1.2 = x p
  have e : G.val * ((G⁻¹).val * blk x * G.val) * (G⁻¹).val = blk x := by
    have a1 : G.val * (G⁻¹).val = 1 := Units.mul_inv G
    have a2 : G.val * (G⁻¹).val = 1 := a1
    calc G.val * ((G⁻¹).val * blk x * G.val) * (G⁻¹).val
        = (G.val * (G⁻¹).val) * blk x * (G.val * (G⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = blk x := by rw [a1, Matrix.one_mul, Matrix.mul_one]
  rw [block_blockTransform h2 h1, e]
  exact blk_pos _ p.2
end alg
end Cb
end AutomorphicRepComparison.V
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V
namespace Cb
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Blk blk uni)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK jG tG)
open IsobaricSumTheory (adelicUnipotent)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem toGL_adelicUnipotent {j : ℕ} (x : Blk n j → AdeleRingProduct K) : jG (adelicUnipotent x : GK K n) = uni x := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
theorem per_f {c : Finset ℕ} {f : Fa K n} (hf : Continuous f) (hc : InC c f) (j : ℕ) (g : GK K n) :
    Per fun x : Blk n j → AdeleRingProduct K => f (adelicUnipotent x * g) :=
  ⟨hf.comp ((IsobaricSumTheory.Bas.continuous_adelicUnipotent j).mul continuous_const), fun a u => by
    show f (adelicUnipotent ((fun p => φK K (a p)) + u) * g) = f (adelicUnipotent u * g)
    rw [IsobaricSumTheory.Bas.adelicUnipotent_add, IsobaricSumTheory.ConstantTermAveraging.adelicUnipotent_rational, mul_assoc]
    exact hc.1 _ (fun j' _ => cut_uni a j') _⟩
theorem continuous_blockTransform {j : ℕ} (P Q : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) : Continuous (blockTwoSidedProduct (j := j) P Q) := by
  have cb : Continuous fun x : Blk n j → AdeleRingProduct K => blk x := continuous_matrix fun a b => by
    simp only [blk, Matrix.of_apply]
    split_ifs
    exacts [continuous_apply _, continuous_const]
  refine continuous_pi fun p => ?_
  exact (continuous_apply_apply p.1.1 p.1.2).comp ((continuous_const.matrix_mul cb).matrix_mul continuous_const)
theorem mean_rational_parabolic_invariant {c : Finset ℕ} {j : ℕ} (hA : Avs) (M : Avg K (Blk n j)) {f : Fa K n} (hf : Continuous f) (hc : InC c f)
    (γ : GL (Fin n) K) (h : Cut j γ.val) (h' : ∀ j' ∈ c, Cut j' γ.val) (g : GK K n) :
    M.av (fun y => f (adelicUnipotent y * (rationalToAdelicGL₄ K _ γ * g))) = M.av fun y => f (adelicUnipotent y * g) := by
  let Γ : GL (Fin n) (AdeleRingProduct K) := GeneralLinearGroup.map (φK K) γ
  let G : GL (Fin n) (AdeleRingProduct K) := Γ⁻¹
  have eG : G.val = ((γ⁻¹).val).map (φK K) := by
    show (Γ⁻¹).val = _
    have : Γ⁻¹ = GeneralLinearGroup.map (φK K) γ⁻¹ := (map_inv _ _).symm
    rw [this]
    rfl
  have eG' : (G⁻¹).val = (γ.val).map (φK K) := by
    show ((Γ⁻¹)⁻¹).val = _
    rw [inv_inv]
    rfl
  have h1 : Cut j G.val := eG ▸ cut_map _ (cut_inv h)
  have h2 : Cut j (G⁻¹).val := eG' ▸ cut_map _ h
  let T : (Blk n j → AdeleRingProduct K) → Blk n j → AdeleRingProduct K := blockTwoSidedProduct G.val (G⁻¹).val
  have key : ∀ y, (adelicUnipotent y * rationalToAdelicGL₄ K _ γ : GK K n) = rationalToAdelicGL₄ K _ γ * adelicUnipotent (T y) := fun y => IsobaricSumTheory.ConstantTermAveraging.adelicGLEmbedding_injective (by
    rw [map_mul, map_mul, toGL_adelicUnipotent, toGL_adelicUnipotent, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
    have e := uni_conj G h1 h2 y
    show uni y * Γ = Γ * uni (T y)
    have e' : Γ⁻¹ * uni y = uni (T y) * Γ⁻¹ := e
    calc uni y * Γ = Γ * (Γ⁻¹ * uni y) * Γ := by group
      _ = Γ * (uni (T y) * Γ⁻¹) * Γ := by rw [e']
      _ = Γ * uni (T y) := by group)
  obtain ⟨M', hM'⟩ := exists_mean_comp_rational M T (blockTwoSidedProduct (G⁻¹).val G.val) (continuous_blockTransform _ _) (blockTransform_add _ _) (blockTransform_blockTransform_inv G h1 h2) fun a =>
    ⟨blockTwoSidedProduct (γ⁻¹).val γ.val a, by
      show blockTwoSidedProduct G.val (G⁻¹).val _ = _
      rw [eG, eG']
      exact blockTransform_map _ _ _ _⟩
  calc M.av (fun y => f (adelicUnipotent y * (rationalToAdelicGL₄ K _ γ * g))) = M.av fun y => f (adelicUnipotent (T y) * g) :=
        congrArg M.av (funext fun y => by
          rw [← mul_assoc, key, mul_assoc]
          exact hc.1 γ h' _)
    _ = M'.av fun y => f (adelicUnipotent y * g) := (hM' fun y => f (adelicUnipotent y * g)).symm
    _ = _ := (hA K _).2 M' M _ (per_f hf hc j g)
theorem exists_adelicUnipotent_swap {j j' : ℕ} (y : Blk n j → AdeleRingProduct K) (x : Blk n j' → AdeleRingProduct K) :
    ∃ x' : Blk n j' → AdeleRingProduct K, (adelicUnipotent y * adelicUnipotent x : GK K n) = adelicUnipotent x' * adelicUnipotent y :=
  ⟨blockTwoSidedProduct (uni y).val (uni y)⁻¹.val x, IsobaricSumTheory.ConstantTermAveraging.adelicGLEmbedding_injective (by
    rw [map_mul, map_mul, toGL_adelicUnipotent, toGL_adelicUnipotent, toGL_adelicUnipotent]
    exact uni_conj _ (cut_uni y j') (cut_uni_inv y j') x)⟩
end Cb
open Cb
theorem avs : Avs := fun K _ _ ι _ => ⟨avg_ex ι, fun M M' F hF => mean_unique_of_periodic M M' hF⟩
theorem ctB : CtB := fun hA K _ _ n c j M f hf hc => by
  refine ⟨fun γ hγ g => ?_, fun j' hj' x g => ?_⟩
  · exact mean_rational_parabolic_invariant hA M hf hc γ (hγ j (Finset.mem_insert_self _ _)) (fun j' h => hγ j' (Finset.mem_insert_of_mem h)) g
  · rcases Finset.mem_insert.1 hj' with rfl | h
    · refine (congrArg M.av (funext fun y => ?_)).trans (mean_comp_add_right M (per_f hf hc j' g) x)
      show f (IsobaricSumTheory.adelicUnipotent y * (IsobaricSumTheory.adelicUnipotent x * g)) = f (IsobaricSumTheory.adelicUnipotent (y + x) * g)
      rw [IsobaricSumTheory.Bas.adelicUnipotent_add, mul_assoc]
    · refine congrArg M.av (funext fun y => ?_)
      obtain ⟨x', key⟩ := exists_adelicUnipotent_swap y x
      rw [← mul_assoc, key, mul_assoc]
      exact hc.2 j' h _ _
end AutomorphicRepComparison.V
end
end
