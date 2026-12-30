import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.SimpleSystem
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Induction.InducedMatrices
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.InductionUnramifiedTrace
open HE DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner InducedMatrices
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
theorem in_conj (σ g : GK K) (w : ValuationSubring (Cl K)) (h : InertAt g w) : InertAt (σ * g * σ⁻¹) (act σ w) := by
  have := fr_conj (p := 1) (n := 1) σ g w ⟨le_rfl, h.1, by simpa using h.2⟩
  exact ⟨this.2.1, by simpa using this.2.2⟩
theorem unr (R : Sys C l S) (σ g : GK K) {s} (hs : s ≠ ⊤) (hb : below s ∉ S) (hg : InertAt g s) (m) : R.ρ ⟨σ * g * σ⁻¹, m⟩ = 1 :=
  R.unr _ (FrobeniusConjugation₂.act_ne_top σ s hs) (by rwa [FrobeniusConjugation₂.below_act]) _ (in_conj σ g s hg)
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem ev0 (R : Sys C l S) {n : ℕ} (hd : ¬ R.c ∣ n) (z) : R.ev n z = 0 :=
  dif_neg fun ⟨g, _, _, a⟩ => hd ((mem_constantExtensionGroup_iff_dvd h R.hc (hasDegreeOnConstants_of_frobenius h a)).1 g.2)
theorem ev_th (R : Sys C l S) {σ g : GK K} {b n z s} (hσ : HasDegreeOnConstants C σ b) (hz : z ∈ RationalChartPoints C S n) (hs : ValuationLiesOverPoint C s z) (hg : Fr C.p g s (C.f * n)) (m) :
    R.ev n (th C b z) = (R.ρ ⟨σ * g⁻¹ * σ⁻¹, m⟩).val.charpoly.roots := by
  rw [ev_eq h R (frobeniusTwist_mem_rationalChartPoints_of_degree hσ hz) (liesOver_act_of_hasDegreeOnConstants hσ hs) ⟨σ * g⁻¹ * σ⁻¹, m⟩⁻¹ (by convert fr_conj σ g s hg using 1; simp [mul_assoc]), inv_inv]
theorem one (R : Sys C l S) : ∃ R' : Sys C l S, R'.c = R.c ∧ R'.d = R.d ∧ (R.Simple → R'.Simple) ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R'.ev n z = R.ev n (th C 1 z) := by
  obtain ⟨F, hF⟩ := exF h
  let T : Sys C l S := ⟨R.c, R.d, R.hc, R.ρ.comp (MulAut.conjNormal F).toMonoidHom, fun i j => (R.cont i j).comp (continuous_conjNormal_galois F _),
    R.fin.imp fun E a => ⟨a.1, fun g => a.2 _⟩, fun s hs hb g hg => by exact unr R F g hs hb hg _⟩
  refine ⟨T, rfl, rfl, fun hR => ?_, fun n hn z hz => ?_⟩
  · rw [simple_iff h] at hR ⊢
    exact ⟨hR.1, (congrArg _ ((MulAut.conjNormal F).surjective.range_comp fun w => (pi h R w).val)).trans hR.2⟩
  · by_cases hd : R.c ∣ n
    · obtain ⟨s, g, hs, hg⟩ := ex_g h R.hc hn hd hz
      rw [ev_eq h T hz hs g hg, ev_th h R hF hz hs hg ((nG _).conj_mem _ (inv_mem g.2) _)]; rfl
    · rw [ev0 h T hd, ev0 h R hd]
theorem three (R : Sys C l S) (e : ℕ) (he : 1 ≤ e) : ∃ R' : Sys C l S, R'.c = R.c * e ∧ R'.GeoEq R ∧ ∀ n, 1 ≤ n → R.c * e ∣ n → ∀ z ∈ RationalChartPoints C S n, R'.ev n z = R.ev n z := by
  have hd := gc_le (C := C) (dvd_mul_right R.c e)
  let T : Sys C l S := ⟨R.c * e, R.d, Nat.mul_pos R.hc he, R.ρ.comp (Subgroup.inclusion hd), fun i j => (R.cont i j).comp (continuous_inclusion hd),
    R.fin.imp fun E a => ⟨a.1, fun g => a.2 _⟩, fun s hs hb g hg => R.unr s hs hb _ hg⟩
  refine ⟨T, rfl, (geoEq_iff_character_eq h _ _).2 rfl, fun n hn d z hz => ?_⟩
  obtain ⟨s, g, hs, hg⟩ := ex_g h T.hc hn d hz
  rw [ev_eq h T hz hs g hg, ev_eq h R hz hs ⟨g, hd g.2⟩ hg]; rfl
theorem tv {F : GK K} (hF : HasDegreeOnConstants C F 1) {c : ℕ} (hc : 1 ≤ c) : IsLeftTransversal (ConstantExtensionFixingSubgroup C c) fun a : Fin c => F ^ (a : ℕ) := fun g => by
  have pw : ∀ k, F ^ k ∈ ConstantExtensionFixingSubgroup C c ↔ c ∣ k := fun k => by rw [mem_constantExtensionGroup_iff_dvd h hc (hF.pow k), one_mul]
  refine existsUnique_of_exists_of_unique ?_ fun a b u v => ?_
  · obtain ⟨x, i, e⟩ := dec h le_rfl hc hF ⟨g, TestFunctionLocalConstancy.gc_one h g⟩
    refine ⟨⟨i % c, Nat.mod_lt _ hc⟩, (nG c).mem_comm ?_⟩
    rw [show g = _ from e, ← Nat.div_add_mod i c, pow_add, Nat.div_add_mod, mul_assoc, mul_inv_cancel_right]
    exact mul_mem x.2 ((pw _).2 (Dvd.intro _ rfl))
  · wlog w : a ≤ b generalizing a b
    · exact (this b a v u (le_of_not_ge w)).symm
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 w)
    have := mul_mem u (inv_mem v)
    dsimp only at this
    rw [hk, show (F ^ (a : ℕ))⁻¹ * g * ((F ^ (a + k : ℕ))⁻¹ * g)⁻¹ = F ^ k by group, pw] at this
    have := Nat.eq_zero_of_dvd_of_lt this (by omega)
    omega
theorem two (hl : l ≠ C.p) (R : Sys C l S) : ∃ R' : Sys C l S, R'.c = 1 ∧ R'.d = R.c * R.d ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R'.tr n z = ∑ i ∈ Finset.range R.c, R.tr n (th C i z) := by
  obtain ⟨F, hF⟩ := exF h
  let r := fun a : Fin R.c => (F ^ (a : ℕ))⁻¹
  have hr : IsLeftTransversal (ConstantExtensionFixingSubgroup C R.c) r := fun g => by
    refine (existsUnique_congr fun b => ?_).1 (tv h hF R.hc g⁻¹)
    rw [← inv_mem_iff, (nG _).mem_comm_iff.symm]; simp [r, (nG _).mem_comm_iff (a := g)]
  let f : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (PadicAlgCl l) R.d := fun g => if m : g ∈ ConstantExtensionFixingSubgroup C R.c then (R.ρ ⟨g, m⟩).val else 0
  have f1 : ∀ g m, f g = (R.ρ ⟨g, m⟩).val := fun g m => dif_pos m
  have f2 : ex (ConstantExtensionFixingSubgroup C R.c) f = f := funext fun g => by by_cases m : g ∈ ConstantExtensionFixingSubgroup C R.c <;> simp [ex, f, m]
  have hf : ProductFormulaTraceTheory.IsMultiplicativeOn₄ (ConstantExtensionFixingSubgroup C R.c) f := ⟨by rw [f1 1 (one_mem _)]; exact congrArg _ (map_one R.ρ), fun a u b v => by
    rw [f1 a u, f1 b v, f1 _ (mul_mem u v), ← Units.val_mul, ← map_mul]; rfl⟩
  have fc : Continuous f := by
    have o := gc_open h R.hc
    have c := (Subgroup.isClosed_of_isOpen _ o).isOpen_compl
    rw [← continuousOn_univ, ← Set.union_compl_self (ConstantExtensionFixingSubgroup C R.c : Set (GK K)), continuousOn_union_iff_of_isOpen o c]
    exact ⟨continuousOn_iff_continuous_domRestrict.2 ((ct R).congr fun g => (f1 g g.2).symm), continuousOn_const.congr fun g m => dif_neg m⟩
  let U : GK K →* Matrix (Fin R.c × Fin R.d) (Fin R.c × Fin R.d) (PadicAlgCl l) := ⟨⟨bm _ f r r, inducedBlockMatrix_eq_one hr 1 (by simp [hf.1])⟩, fun a b => (inducedBlockMatrix_mul₃ hf _ hr _ a b).symm⟩
  have hU : ∀ g a b, U g a b = f ((r a.1)⁻¹ * g * r b.1) a.2 b.2 := fun g a b => by rw [← f2]; rfl
  let e : Fin R.c × Fin R.d ≃ Fin (R.c * R.d) := finProdFinEquiv
  let τ := ((Matrix.reindexAlgEquiv (PadicAlgCl l) _ e).toRingEquiv.toMonoidHom.comp U).toHomUnits.comp (ConstantExtensionFixingSubgroup C 1).subtype
  have hτ : ∀ g i j, (τ g).val i j = _ := fun g i j => hU g (e.symm i) (e.symm j)
  let T : Sys C l S := ⟨1, R.c * R.d, le_rfl, τ, fun i j => by simp only [hτ]; exact (fc.comp (by fun_prop)).matrix_elem _ _,
    R.fin.imp fun E a => ⟨a.1, fun g i j => by rw [hτ]; simp only [f]; split_ifs; exacts [a.2 _ _ _, zero_mem _]⟩, fun s hs hb g hg => Units.ext (by
      change Matrix.reindexAlgEquiv (PadicAlgCl l) _ e (bm _ f _ _ g.1) = 1
      rw [inducedBlockMatrix_eq_one hr g.1 fun x => ?_, map_one]
      have m := (nG _).conj_mem _ (bar_gc h R.hc (inert_bar h hl hs hg)) x⁻¹
      have := (f1 _ m).trans (congrArg _ (unr R _ _ hs hb hg m))
      rw [inv_inv] at m this
      exact ⟨m, this⟩)⟩
  refine ⟨T, rfl, rfl, fun n hn z hz => ?_⟩
  obtain ⟨s, g, hs, hg⟩ := ex_g h le_rfl hn (one_dvd n) hz
  rw [Sys.tr, ev_eq h T hz hs g hg, ← Matrix.trace_eq_sum_roots_charpoly, Finset.sum_range]
  refine (e.symm.sum_comp fun a => U g.1⁻¹ a a).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hU, r, inv_inv]
  by_cases m : F ^ (a : ℕ) * g.1⁻¹ * (F ^ (a : ℕ))⁻¹ ∈ ConstantExtensionFixingSubgroup C R.c
  · rw [Sys.tr, ev_th h R (by simpa using hF.pow a) hz hs hg m, ← Matrix.trace_eq_sum_roots_charpoly, f1 _ m]; rfl
  · rw [Sys.tr, ev0 h R fun d => m ((nG _).conj_mem _ (inv_mem ((mem_constantExtensionGroup_iff_dvd h R.hc (hasDegreeOnConstants_of_frobenius h hg)).2 d)) _)]
    simp [f, m]
end PadicSections.G.FunctionFieldLanglands.InductionUnramifiedTrace
theorem PadicSections.G.FunctionFieldLanglands.xInd_holds : PadicSections.G.FunctionFieldLanglands.ConjugateInductionRestriction := fun _ _ _ _ _ _ _ _ _ h hl R =>
  have := Fact.mk h.1
  ⟨InductionUnramifiedTrace.one h R, InductionUnramifiedTrace.two h hl R, InductionUnramifiedTrace.three h R⟩
