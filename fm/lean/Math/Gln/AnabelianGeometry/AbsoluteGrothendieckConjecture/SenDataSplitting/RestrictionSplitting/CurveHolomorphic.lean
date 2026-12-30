import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.CurveConvergence

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.W71.Ch Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

theorem holomorphic_closure_properties_on_curve (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* Cp) (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hι : ∀ a, S.ι a = io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a)) : holomorphicClosureProperties (fun a : Fin S.h → ℤ_[p] => S.be (toV p a)) := by
  have hl := pointMap_padicInt_linear (be_toV_eq_sum_single io hι)
  exact ⟨hl.1, hl.2.1, hl.2.2.1, fun r hr f g hf hg =>
    let h := (hF Cp io S.h _ hio (be_toV_eq_sum_single io hι)).1 r hr f g hf hg
    ⟨h.1, h.2.1, h.2.2.1⟩⟩

theorem pow_mul_norm_vr_pos (n : ℕ) : 0 < (p : ℝ) ^ n * ‖S.vr‖ :=
  mul_pos (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n) (norm_pos_iff.2 S.baseElementNeZero)

theorem ex_holR (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* Cp) (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hι : ∀ a, S.ι a = io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a)) (n : ℕ) :
    ∀ x ∈ S.A n ⊤, IsHolomorphicOverRadius (fun a : Fin S.h → ℤ_[p] => S.be (toV p a)) ((p : ℝ) ^ n * ‖S.vr‖) (exponentialCurveRestriction S n x) := by
  have hc := holomorphic_closure_properties_on_curve hF io hio hι
  let O := holomorphicOnRadiusSubring hc _ (pow_mul_norm_vr_pos (S := S) n)
  refine A_induction n (fun x => exponentialCurveRestriction S n x ∈ O) (by rw [map_zero]; exact O.zero_mem)
    (fun x y hx hy => by rw [map_add]; exact O.add_mem hx hy) (fun x hx => by rw [map_neg]; exact O.neg_mem hx)
    (fun a ha f hf => ?_)
  refine ⟨{latticePointIntegralScaling n a ha}, fun _ => PowerSeries.rescale ((p : Cp) ^ n) (firstAxisRestriction S f), ?_, fun _ _ => conv_rescale_firstAxisRestriction n f hf⟩
  rw [Finset.sum_singleton]
  show _ = es (S.be (toV p (latticePointIntegralScaling n a ha))) * _
  rw [be_toV_integral_eq_pow_mul, exponentialCurveRestriction_mono_apply]

theorem hol_subst (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* Cp) (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hι : ∀ a, S.ι a = io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p a)) (Y : leafFunctionData S L) (f : S.PS)
    (hf : ∀ r ∈ admissibleNormRadii Cp p, f ∈ tateAlgebraEqualRadius Cp S.g r) :
    Hol (fun a : Fin S.h → ℤ_[p] => S.be (toV p a)) (MvPowerSeries.subst (levelCurve₂ Y L.n0) f) := by
  intro r0 hr0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (r0 / ‖S.vr‖) hp1
  set n := max N L.n0 with hn
  have hn0 : L.n0 ≤ n := le_max_right _ _
  have hvr : 0 < ‖S.vr‖ := norm_pos_iff.2 S.baseElementNeZero
  have hle : r0 ≤ (p : ℝ) ^ n * ‖S.vr‖ := by
    have h1 : (p : ℝ) ^ N ≤ (p : ℝ) ^ n := pow_le_pow_right₀ hp1.le (le_max_left _ _)
    rw [div_lt_iff₀ hvr] at hN
    nlinarith
  rw [← levelCurve_eq_levelCurve_n0 Y n hn0, ← curveRestriction_jt_eq_subst Y n hn0 f (hf _ (Y.rho_mem n))]
  have h := ex_holR hF io hio hι n _ (Y.levelRestriction_mem₂ n hn0 f (hf _ (Y.rho_mem n)))
  exact ((hF Cp io S.h _ hio (be_toV_eq_sum_single io hι)).1 _ (pow_mul_norm_vr_pos n) _ _ h h).2.2.2 r0 hr0 hle

end
end AbsoluteGrothendieck.W71.Ti
