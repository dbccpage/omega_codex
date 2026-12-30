import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.Curve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.ChainRule

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

def latticeMonomialSubmonoid (S : W4Base p Cp G) (n : ℕ) : Submonoid S.Ainf where
  carrier := {x | ∃ a ∈ S.lat n, ∃ f ∈ S.PolydiscTateAlgebra ⊤, x = S.mono a f}
  one_mem' := ⟨0, zero_mem _, 1, one_mem _, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, f, hf, rfl⟩ ⟨b, hb, g, hg, rfl⟩
    refine ⟨a + b, add_mem ha hb, f * g, mul_mem hf hg, ?_⟩
    unfold W4Base.mono
    rw [← map_mul, AddMonoidAlgebra.single_mul_single]

theorem A_induction (n : ℕ) (P : S.Ainf → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hneg : ∀ x, P x → P (-x)) (hmono : ∀ a ∈ S.lat n, ∀ f ∈ S.PolydiscTateAlgebra ⊤, P (S.mono a f)) :
    ∀ x ∈ S.A n ⊤, P x := by
  intro x hx
  have hx' : x ∈ Subring.closure ((latticeMonomialSubmonoid S n : Submonoid S.Ainf) : Set S.Ainf) := hx
  rw [Subring.mem_closure_iff, Submonoid.closure_eq] at hx'
  clear hx
  induction hx' using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, f, hf, rfl⟩ := hy
    exact hmono a ha f hf
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | neg y _ hy => exact hneg y hy

theorem r0_deriv (f : S.PS) :
    PowerSeries.derivative (R := Cp) (firstAxisRestriction S f) = firstAxisRestriction S (MvPowerSeries.pderiv (R := Cp) 0 f) := by
  ext m
  rw [PowerSeries.coeff_derivative, coeff_r0, coeff_r0, MvPowerSeries.coeff_pderiv,
    ← Finsupp.single_add, Finsupp.single_eq_same]

variable (Y : leafFunctionData S L)

theorem curveRestriction_dA (n : ℕ) : ∀ x ∈ S.A n ⊤, exponentialCurveRestriction S n (Y.dA n x) = PowerSeries.derivative (R := Cp) (exponentialCurveRestriction S n x) := by
  refine A_induction n _ (by simp) (fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy, map_add])
    (fun x hx => by rw [map_neg, map_neg, hx, map_neg, Derivation.map_neg]) (fun a _ f _ => ?_)
  rw [Y.levelDeriv_monomial, exponentialCurveRestriction_mono_apply, exponentialCurveRestriction_mono_apply, Derivation.leibniz, AbsoluteGrothendieck.W71.Sn.chainRule_derivative_es, deriv_rescale, r0_deriv,
    map_mul, map_mul, map_add, map_mul, r0_C, r0_C, map_mul, map_add, map_mul, powerSeries_rescale_C₂,
    powerSeries_rescale_C₂, smul_eq_mul, smul_eq_mul]
  ring

theorem derivative_subst_curve (n : ℕ) (hn : L.n0 ≤ n) (f : S.PS) (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    PowerSeries.derivative (R := Cp) (MvPowerSeries.subst (levelCurve₂ Y n) f) = MvPowerSeries.subst (levelCurve₂ Y n) (Y.ds f) := by
  rw [← curveRestriction_jt_eq_subst Y n hn f hf, ← curveRestriction_dA Y n _ (Y.levelRestriction_mem₂ n hn f hf), ← Y.levelRestriction_leafDeriv n hn f hf,
    curveRestriction_jt_eq_subst Y n hn _ (ds_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) hf)]

end
end AbsoluteGrothendieck.W71.Ti
