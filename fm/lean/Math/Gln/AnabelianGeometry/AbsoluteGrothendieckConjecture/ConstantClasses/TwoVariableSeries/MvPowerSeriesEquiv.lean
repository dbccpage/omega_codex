import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.Coefficients

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section Formal
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem finsupp_cons_single_eq_single_add_single (i j : ℕ) :
    (Finsupp.cons i (Finsupp.single (0 : Fin 1) j) : Fin 2 →₀ ℕ) = Finsupp.single 0 i + Finsupp.single 1 j := by
  ext k; fin_cases k
  · simp
  · simp only [Fin.mk_one, Finsupp.coe_add, Pi.add_apply]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Finsupp.cons_succ]
    simp

theorem finsupp_fin_two_single_add_single (n : Fin 2 →₀ ℕ) : Finsupp.single 0 (n 0) + Finsupp.single 1 (n 1) = n := by
  ext k; fin_cases k <;> simp

def finOneEquivUnit : Fin 1 ≃ Unit := Equiv.ofUnique (Fin 1) Unit

def twoVarSeriesHom : MvPowerSeries (Fin 2) K →+* IteratedPowerSeries K :=
  (PowerSeries.map (MvPowerSeries.renameEquiv K finOneEquivUnit).toRingEquiv.toRingHom).comp
    (MvPowerSeries.finSuccEquiv K 1).toRingEquiv.toRingHom

theorem doubleCoeff_toPl (f : MvPowerSeries (Fin 2) K) (i j : ℕ) :
    co (toPlaneSeries f) i j = MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) f := by
  simp [co, toPlaneSeries]

theorem coeff_rename1 (g : MvPowerSeries (Fin 1) K) (j : ℕ) :
    PowerSeries.coeff j (MvPowerSeries.renameEquiv K finOneEquivUnit g) = MvPowerSeries.coeff (Finsupp.single 0 j) g := by
  rw [MvPowerSeries.renameEquiv_apply]
  change MvPowerSeries.coeff (Finsupp.single () j) (MvPowerSeries.rename finOneEquivUnit g) = _
  have : (Finsupp.single () j) = Finsupp.embDomain finOneEquivUnit.toEmbedding (Finsupp.single 0 j) := by
    simp [Finsupp.embDomain_single]
  rw [this, ← MvPowerSeries.coeff_embDomain_rename finOneEquivUnit.toEmbedding g (Finsupp.single 0 j)]
  rfl

theorem twoVarSeriesHom_eq_toPlaneSeries (f : MvPowerSeries (Fin 2) K) : twoVarSeriesHom f = toPlaneSeries f := by
  refine co_ext fun i j => ?_
  rw [doubleCoeff_toPl, ← finsupp_cons_single_eq_single_add_single, ← MvPowerSeries.coeff_coeff_finSuccEquiv]
  show PowerSeries.coeff j (PowerSeries.coeff i (PowerSeries.map (MvPowerSeries.renameEquiv K finOneEquivUnit).toRingEquiv.toRingHom
    (MvPowerSeries.finSuccEquiv K 1 f))) = _
  rw [PowerSeries.coeff_map]
  exact coeff_rename1 _ j

theorem toPl_injective : Function.Injective (toPlaneSeries (K := K)) := by
  intro f g h
  ext n
  have := congrArg (fun u => co u (n 0) (n 1)) h
  simpa [doubleCoeff_toPl, finsupp_fin_two_single_add_single] using this

theorem toPl_surjective : Function.Surjective (toPlaneSeries (K := K)) := by
  intro g
  let F : MvPowerSeries (Fin 2) K := fun n => co g (n 0) (n 1)
  refine ⟨F, co_ext fun i j => ?_⟩
  rw [doubleCoeff_toPl]
  show co g ((Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0)
    ((Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1) = _
  simp

theorem exists_equiv_eq_toPl : ∃ e : MvPowerSeries (Fin 2) K ≃+* IteratedPowerSeries K, (∀ f, e f = toPlaneSeries f) ∧
    (∀ a : K, e (MvPowerSeries.C a) = kC a) ∧ e (MvPowerSeries.X 0) = PowerSeries.X ∧
    e (MvPowerSeries.X 1) = PowerSeries.C PowerSeries.X := by
  have hb : Function.Bijective (twoVarSeriesHom (K := K)) := by
    have : (twoVarSeriesHom (K := K) : MvPowerSeries (Fin 2) K → IteratedPowerSeries K) = toPlaneSeries := funext twoVarSeriesHom_eq_toPlaneSeries
    rw [this]; exact ⟨toPl_injective, toPl_surjective⟩
  refine ⟨RingEquiv.ofBijective twoVarSeriesHom hb, fun f => twoVarSeriesHom_eq_toPlaneSeries f, fun a => ?_, ?_, ?_⟩
  · simp [twoVarSeriesHom, MvPowerSeries.finSuccEquiv_C, kC]
    rfl
  · simp [twoVarSeriesHom, MvPowerSeries.finSuccEquiv_X_zero]
  · have hx := MvPowerSeries.finSuccEquiv_X_succ (R := K) (n := 1) 0
    simp only [Fin.succ_zero_eq_one] at hx
    simp only [RingEquiv.ofBijective_apply, twoVarSeriesHom, RingHom.comp_apply]
    simp [hx]
    rfl

end Formal
end
end AbsoluteGrothendieck.ConstantClassPlane
