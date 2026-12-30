import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.SeparationOfPoints

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem riemannRochSpace_le_span_sup_sub_point (hc : C.HasLaurentCoefficients) (hun : ∀ U : C.CurvePlace₂, B.IsUnif U (un C U)) (X : C.Dv)
    (V : C.CurvePlace₂) (a : C.F) (ha : a ∈ B.LSp X) (ha' : a ∉ B.LSp (X - Finsupp.single V 1)) :
    B.LSp X ≤ Submodule.span Ω {a} ⊔ B.LSp (X - Finsupp.single V 1) := by
  intro f hf
  have ht := hun V
  set t := un C V with htd
  have hcl := (hc V t ht).2.2.1
  have hlin := (hc V t ht).2.1
  have hV : ∀ g : C.F, g ∈ B.LSp X → C.cf V t (X V) g = 0 → g ∈ B.LSp (X - Finsupp.single V 1) := by
    intro g hg h0
    refine Submodule.subset_span (fun U τ hτ => ?_)
    by_cases hU : U = V
    · rw [hU] at hτ ⊢
      have hve := PadicSections.G.DerivationRegularUniformizer.unif_val_eq V ht hτ
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, ← hve]
      have hgV := PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hg V t ht
      have hz := (hcl g (X V)).1 hgV
      refine (hcl g (X V - 1)).2 (fun j hj => ?_)
      rcases eq_or_lt_of_le (show X V ≤ j by omega) with e | e
      · rw [← e]; exact h0
      · exact hz j e
    · have hsU : (Finsupp.single V (1 : ℤ)) U = 0 := by simp [Finsupp.single_apply, Ne.symm hU]
      rw [Finsupp.sub_apply, hsU, sub_zero]
      exact PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hg U τ hτ
  have hca : C.cf V t (X V) a ≠ 0 := fun h0 => ha' (hV a ha h0)
  set l : Ω := C.cf V t (X V) f / C.cf V t (X V) a with hl
  have hmem : f - l • a ∈ B.LSp (X - Finsupp.single V 1) := by
    refine hV _ ?_ ?_
    · exact Submodule.sub_mem _ hf (Submodule.smul_mem _ _ ha)
    · have e : f - l • a = (-l) • a + f := by rw [neg_smul]; abel
      rw [e, hlin, hl]
      field_simp
      ring
  rw [Submodule.mem_sup]
  exact ⟨l • a, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a), f - l • a, hmem,
    by abel⟩

theorem isDivOf_mul_add₃ {f g : C.F} {Df Dg : C.Dv} (hf : B.IsDivOf Ω C.F f Df)
    (hg : B.IsDivOf Ω C.F g Dg) : B.IsDivOf Ω C.F (f * g) (Df + Dg) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem isDivOf_pow₇ {f : C.F} {Df : C.Dv} (hf : B.IsDivOf Ω C.F f Df) (n : ℕ) :
    B.IsDivOf Ω C.F (f ^ n) (n • Df) := by
  induction n with
  | zero => intro V t ht; simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact isDivOf_mul_add₃ ih hf

theorem isDivOf_prod₂ {ι : Type} (S : Finset ι) (f : ι → C.F) (D : ι → C.Dv)
    (hf : ∀ i ∈ S, B.IsDivOf Ω C.F (f i) (D i)) :
    B.IsDivOf Ω C.F (∏ i ∈ S, f i) (∑ i ∈ S, D i) := by
  induction S using Finset.induction_on with
  | empty => intro V t ht; simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isDivOf_mul_add₃ (hf a (Finset.mem_insert_self a S))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem mul_mem_submodule_pow_add {M : Submodule Ω C.F} {x y : C.F} {a b : ℕ} (hx : x ∈ M ^ a)
    (hy : y ∈ M ^ b) : x * y ∈ M ^ (a + b) := by
  rw [pow_add]; exact Submodule.mul_mem_mul hx hy

theorem prod_pow_mem_submodule_pow_sum {ι : Type} {M : Submodule Ω C.F} (S : Finset ι) (f : ι → C.F) (e : ι → ℕ)
    (hf : ∀ i ∈ S, f i ∈ M) : ∏ i ∈ S, f i ^ e i ∈ M ^ (∑ i ∈ S, e i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]; exact Submodule.one_le.1 le_rfl
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_submodule_pow_add (Submodule.pow_mem_pow M (hf a (Finset.mem_insert_self a S)) _)
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end PadicSections.G.Mv
