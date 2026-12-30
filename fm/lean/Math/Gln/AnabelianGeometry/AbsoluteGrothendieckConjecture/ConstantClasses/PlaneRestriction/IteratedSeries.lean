import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def opPsi : MvPowerSeries (Fin 2) K →+* IteratedPowerSeries K :=
  (PowerSeries.map (MvPowerSeries.renameEquiv K finOneEquiv).toRingHom).comp
    (MvPowerSeries.finSuccEquiv K 1).toRingHom

theorem op_cons (i j : ℕ) : Finsupp.cons i (Finsupp.single (0 : Fin 1) j) =
    Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j := by
  ext k
  fin_cases k
  · simp
  · show Finsupp.cons i (Finsupp.single (0 : Fin 1) j) (Fin.succ 0) = _
    rw [Finsupp.cons_succ]; simp

theorem op_co_psi (f : MvPowerSeries (Fin 2) K) (i j : ℕ) :
    co (opPsi f) i j = MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) f := by
  unfold co opPsi
  simp only [RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map]
  show MvPowerSeries.coeff (Finsupp.single () j) _ = _
  have he : Finsupp.single () j = Finsupp.embDomain finOneEquiv.toEmbedding (Finsupp.single (0 : Fin 1) j) := by
    rw [Finsupp.embDomain_single]
  rw [he]
  have h2 := MvPowerSeries.coeff_embDomain_rename (R := K) finOneEquiv.toEmbedding
    (PowerSeries.coeff i ((MvPowerSeries.finSuccEquiv K 1) f)) (Finsupp.single 0 j)
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · rw [MvPowerSeries.coeff_coeff_finSuccEquiv, op_cons]

theorem toPl_eq_opPsi (f : MvPowerSeries (Fin 2) K) : toPlaneSeries f = opPsi f := by
  ext i j
  rw [show PowerSeries.coeff j (PowerSeries.coeff i (opPsi f)) = co (opPsi f) i j from rfl, op_co_psi]
  simp [toPlaneSeries, PowerSeries.coeff_mk]

theorem op_psi_inj : Function.Injective (opPsi (K := K)) := by
  intro f g h
  ext e
  have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
    ext k; fin_cases k <;> simp
  rw [he, ← op_co_psi, ← op_co_psi, h]

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
