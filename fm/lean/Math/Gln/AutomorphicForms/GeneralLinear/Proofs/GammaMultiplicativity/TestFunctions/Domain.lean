import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FactorOffPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

namespace GeneralLinearForms.Proofs₂.IwasawaSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem uni_one {R : Type} [CommRing R] {n : ℕ} : Uni (1 : GL (Fin n) R) := fun a b _ => by
  rw [Units.val_one, Matrix.one_apply]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → AdelicIwasawaSplitting := by
  intro bas cmp _ k _ _ m S' h hNK
  have C := cmp k m
  have B := bas k
  obtain ⟨yf, hyU, hyK, hyS, hy1⟩ : ∃ yf : ∀ u : Pl k, GL (Fin m) (u.adicCompletion k), (∀ u, Uni (yf u)) ∧
      (∀ u ∉ S', yf u * gv u h ∈ KO u m) ∧ (∀ u ∈ S', yf u = 1) ∧ ∀ u, gv u h ∈ KO u m → yf u = 1 := by
    refine ⟨fun u => if hu : u ∈ S' ∨ gv u h ∈ KO u m then 1 else (hNK u fun h' => hu (Or.inl h')).choose, fun u => ?_, fun u hu => ?_,
      fun u hu => dif_pos (Or.inl hu), fun u hu => dif_pos (Or.inr hu)⟩
    · beta_reduce
      split_ifs with hu
      · exact uni_one
      · exact (hNK u fun h' => hu (Or.inl h')).choose_spec.1
    · beta_reduce
      split_ifs with hu'
      · rw [one_mul]; exact hu'.resolve_left hu
      · exact (hNK u fun h' => hu' (Or.inl h')).choose_spec.2
  obtain ⟨y, y1, y2⟩ := C.ex 1 yf ((C.ae h).mono fun u hu => by rw [hy1 u hu]; exact one_mem _)
  obtain ⟨hS, s1, s2⟩ := C.ex 1 (fun u => if u ∈ S' then gv u h else 1)
    ((C.ae h).mono fun u hu => by beta_reduce; split_ifs; exacts [hu, one_mem _])
  have hk : ∀ u, (if u ∈ S' then 1 else yf u * gv u h) ∈ KO u m := fun u => by
    split_ifs with hu; exacts [one_mem _, hyK u hu]
  obtain ⟨k₀, k1, k2⟩ := C.ex 1 (fun u => if u ∈ S' then 1 else yf u * gv u h) (Eventually.of_forall hk)
  refine ⟨y, hS, k₀, fun a b hab => ?_, y1, fun u hu => by rw [y2, hyS u hu], ⟨s1, fun u hu => ?_⟩, k1,
    fun u hu => by rw [k2, if_pos hu], fun u => by rw [k2]; exact hk u, ?_⟩
  · refine B.ext _ _ ?_ fun u => ?_
    · have : pinf (y.val a b) = (glInfiniteComponent y).val a b := rfl
      rw [this, y1, Units.val_one, Matrix.one_apply]
      split_ifs <;> simp
    · have : pv u (y.val a b) = (gv u y).val a b := rfl
      rw [this, y2, hyU u a b hab]
      split_ifs <;> simp
  · rw [s2, if_neg (by simpa using hu)]
  · refine C.ext _ _ ?_ fun u => ?_
    · simp only [map_mul, y1, s1, k1, (C.jE _).1, one_mul, mul_one]
    · simp only [map_mul, y2, s2, k2, (C.jE _).2 u, one_mul]
      by_cases hu : u ∈ S'
      · rw [if_pos hu, if_pos hu, hyS u hu, one_mul, mul_one]
      · rw [if_neg hu, if_neg hu, one_mul]

end GeneralLinearForms.Proofs₂.IwasawaSplitting
