import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.WeilCriterion
import Gln.GaussianModel.Foundations.Hecke.Characters
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.GenericPoints.SpecialPoints

open NumberField NumberField.InfinitePlace mixedEmbedding GaussianFoundations.Ideles Complex
open Maass.Legs.ReciprocityClassField.ClassField (ext_both arch_both)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Unique.WeilP
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

instance instIsEmptySubtypeInfinitePlaceIsReal : IsEmpty {w : InfinitePlace E // IsReal w} := ⟨fun w => not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩

def co (w : InfinitePlace E) : mixedSpace E →+* ℂ := (Pi.evalRingHom _ ⟨w, IsTotallyComplex.isComplex w⟩).comp (RingHom.snd _ _)

@[fun_prop] theorem continuous_co (w : InfinitePlace E) : Continuous (co w) := (continuous_apply _).comp continuous_snd
theorem co_ext {x y : mixedSpace E} (h : ∀ w, co w x = co w y) : x = y := Prod.ext (Subsingleton.elim _ _) (funext fun w => h w.1)
theorem co_emb (w : InfinitePlace E) (a : E) : co w (mixedEmbedding E a) = w.embedding a := mixedEmbedding_apply_isComplex ..
theorem co_ne (w : InfinitePlace E) (x : (mixedSpace E)ˣ) : co w x ≠ 0 := (x.isUnit.map (co w)).ne_zero

def ex (z : InfinitePlace E → ℂ) : (mixedSpace E)ˣ :=
  ⟨(1, fun w => exp (z w.1)), (1, fun w => exp (-z w.1)), co_ext fun w => by simp [co, ← exp_add], co_ext fun w => by simp [co, ← exp_add]⟩

theorem co_ex (w) (z : InfinitePlace E → ℂ) : co w (ex z) = exp (z w) := rfl
theorem ex_add (y z : InfinitePlace E → ℂ) : ex (y + z) = ex y * ex z := Units.ext (co_ext fun w => by simp [co_ex, exp_add])
theorem ex_zero : ex (E := E) 0 = 1 := Units.ext (co_ext fun w => by simp [co_ex])
theorem ex_surj (x : (mixedSpace E)ˣ) : ∃ z, ex z = x := ⟨fun w => log (co w x), Units.ext (co_ext fun w => by rw [co_ex, exp_log (co_ne w x)])⟩
theorem continuous_ex : Continuous (ex (E := E)) := Units.continuous_iff.2 ⟨by unfold ex; dsimp [Function.comp_def]; fun_prop, by unfold ex; dsimp; fun_prop⟩

def rd (χ : HCh E) (z : InfinitePlace E → ℂ) : Circle := χ (archIdele (ex z) : Class E)

theorem exists_lin (χ : HCh E) : ∃ l : (InfinitePlace E → ℂ) →L[ℝ] ℝ, ∀ z, rd χ z = Circle.exp (l z) :=
  GaussianFoundations.HeckeCharacters₂.exists_linear ⟨rd χ, by simp [rd, ex_zero], fun y z => by simp [rd, ex_add]⟩
    (χ.continuous.comp (QuotientGroup.continuous_mk.comp ((Units.continuous_map (continuous_withArch continuous_id continuous_const)).comp continuous_ex)))

theorem real_uniq {a b : ℝ} (h : ∀ s : ℝ, Circle.exp (s * a) = Circle.exp (s * b)) : a = b := by
  by_contra n
  have n := sub_ne_zero.2 n
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h (Real.pi / (a - b)))
  have : Real.pi * 1 = Real.pi * (2 * m) := by
    have : Real.pi / (a - b) * (a - b) = Real.pi := by field_simp
    linarith
  have : (1 : ℤ) = 2 * m := by exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero this
  omega

theorem single_smul (w : InfinitePlace E) (s : ℝ) : (Pi.single w (s * I) : InfinitePlace E → ℂ) = s • Pi.single w I := by
  rw [← Pi.single_smul']; simp

theorem exists_type (χ : HCh E) (w) : ∃ n : ℤ, ∀ s : ℝ, rd χ (Pi.single w (s * I)) = Circle.exp (s * n) := by
  obtain ⟨l, h⟩ := exists_lin χ
  have : rd χ (Pi.single w ((2 * Real.pi : ℝ) * I)) = 1 := by
    have : ex (Pi.single w ((2 * Real.pi : ℝ) * I)) = 1 := Units.ext (co_ext fun v => by
      rw [co_ex, Pi.single_apply]; split_ifs <;> simp)
    simp only [rd, this, map_one, QuotientGroup.mk_one]
  rw [h, single_smul, map_smul, Circle.exp_eq_one] at this
  obtain ⟨n, hn⟩ := this
  refine ⟨n, fun s => ?_⟩
  rw [h, single_smul, map_smul, mul_left_cancel₀ Real.two_pi_pos.ne' (hn.trans (mul_comm _ _)), smul_eq_mul]

def tp (w : InfinitePlace E) (χ : HCh E) : ℤ := (exists_type χ w).choose

theorem infinityType_spec (w) (χ : HCh E) (s : ℝ) : rd χ (Pi.single w (s * I)) = Circle.exp (s * tp w χ) := (exists_type χ w).choose_spec s

theorem infinityType_eq_of_forall {w} {χ : HCh E} {n : ℤ} (h : ∀ s : ℝ, rd χ (Pi.single w (s * I)) = Circle.exp (s * n)) : tp w χ = n := by
  exact_mod_cast real_uniq fun s => (infinityType_spec w χ s).symm.trans (h s)

theorem infinityType_mul (w) (χ ψ : HCh E) : tp w (χ * ψ) = tp w χ + tp w ψ := infinityType_eq_of_forall fun s => by
  rw [Int.cast_add, mul_add, Circle.exp_add, ← infinityType_spec, ← infinityType_spec]; rfl

def ka (δ : Gal(E/ℚ)) (w : InfinitePlace E) (z : ℂ) : ℂ := if (δ • w).embedding = w.embedding.comp δ.symm then z else conj z

theorem co_norm (δ : Gal(E/ℚ)) (w) : ∀ x : Adele E, co w (arch (SteinbergRankThree.adeleNorm (δ : E →+* E) x)) = ka δ w (co (δ • w) (arch x)) := by
  refine ext_both (fun a b => ?_) (by fun_prop) (by unfold ka; split_ifs <;> fun_prop)
  rw [SteinbergRankThree.adeleNorm_aut_both, arch_both, arch_both, co_emb, co_emb, ka]
  split_ifs with h
  · rw [h]; rfl
  · have := embedding_mk_eq (w.embedding.comp (δ.symm : E →+* E))
    rw [← smul_mk, mk_embedding] at this
    rw [this.resolve_left h]; simp

theorem archRestriction_galoisConj (δ : Gal(E/ℚ)) (χ : HCh E) (z) : rd (mv δ χ) z = rd χ fun w => ka δ w (z (δ • w)) := by
  refine congrArg χ ((SteinbergRankThree.classNorm_mk ..).trans (congrArg _ (Units.ext (Adele.ext (co_ext fun w => ?_) fun v => ?_))))
  · refine (co_norm δ w _).trans ?_
    rw [arch_archIdele, arch_archIdele, co_ex, co_ex, ka, ka]
    split_ifs <;> simp [exp_conj]
  · exact (SteinbergRankThree.ev_adeleNorm_congr _ (y := 1) fun _ _ => by simp).trans (by simp)

theorem tp_smul_mv_eq_ite (δ : Gal(E/ℚ)) (χ : HCh E) (w) :
    tp (δ • w) (mv δ χ) = if (δ • w).embedding = w.embedding.comp δ.symm then tp w χ else -tp w χ := infinityType_eq_of_forall fun s => by
  have : (fun v => ka δ v ((Pi.single (δ • w) (s * I) : InfinitePlace E → ℂ) (δ • v))) = Pi.single w (ka δ w (s * I)) := by
    funext v
    by_cases h : v = w
    · simp [h]
    · simp [h, ka]
  rw [archRestriction_galoisConj, this, ka]
  split_ifs
  · exact infinityType_spec ..
  · have := infinityType_spec w χ (-s)
    simpa using this

end GeneralLinearForms.Unique.WeilP
