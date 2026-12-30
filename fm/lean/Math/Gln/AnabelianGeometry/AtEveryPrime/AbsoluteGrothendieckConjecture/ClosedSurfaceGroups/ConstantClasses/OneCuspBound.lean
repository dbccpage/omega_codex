import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.OneCuspBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.OneCuspData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.KernelDimension

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd AbsoluteGrothendieck.ConstantClassPlane.Top

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem one_cusp_multiplicity_bounds_atEveryPrime (H : constantClassHypothesesAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hDu : ClassDualityAtEveryPrime p) (hDual : oneCuspPlaneFormAtEveryPrime p)
    (hPd : kernelHalfDimensionAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (hn : X.P.n = 1)
    (hat : ∀ c, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.P.ρ (X.P.x c)) (hV : M.V = ⊤)
    (hfull : ∀ v : M.V, M.ab (v : X.F) = 0 → ∀ φ ∈ HomsOfWeight₂ p X.ρ M.V 1, φ v = 0)
    (hx : z.Cl x) (hη : z.eta x = 0) (hne : ¬ Eqv z.β 0 x) :
    z.m x ≤ 2 * z.ky x ∧ ∃ k0 : ℕ, ∀ k, k0 ≤ k → 2 * z.jk k x < z.m x := by
  obtain ⟨D, φ, hφ, hβ, hT, hδ, hxx, hbot, cw, hcw, hcH, hc0, hCv⟩ :=
    exists_cusp_vector_data_atEveryPrime H hC hCu hDu hDual z x hn hat hV hfull hx hη hne
  have hF := H.2.2.2.2.2.1
  have hB := H.2.2.2.2.2.2.2.2.1
  obtain ⟨h1, h2⟩ := hPd _ _ D
  have hc := hC X M z
  have hf := hF z.G.CC z.G.io M.h z.β z.G.io_norm hc.2.2.1
  obtain ⟨xs, ws, i0, he, -⟩ := hc.1
  have hbc := (hB z.G.CC D.K z.G.io φ M.h M.FreeModuleRank z.β z.T xs ws z.G.io_norm hφ hc.2.2.1 he).2
    M.δ x
  have hβ' : D.β = fun a => φ (z.β a) := funext hβ
  have hKx : D.Kx = KK (fun a => φ (z.β a)) (z.T.map (PowerSeries.map φ)) M.δ (φ x) := by
    rw [PDcAtEveryPrime.Kx, hT, hβ', hxx, funext hδ]
  have hm : D.m = z.m x := by
    rw [PDcAtEveryPrime.m, hKx, PtAtEveryPrime.m, hbot, finrank_bot, Nat.sub_zero]; exact hbc.2
  have hsp : D.Kx = Submodule.span D.K (mapSeriesVector φ '' (z.K x : Set (Fin M.FreeModuleRank → PowerSeries z.G.CC))) := hKx.trans hbc.1
  have := (hc.2.2.2.2.2.2.1 x).1
  have hYK : z.ConstantCoeffKernelModCusps x ≤ z.K x := Submodule.span_le.mpr fun _ h => h.1
  have : FiniteDimensional z.G.CC (z.ConstantCoeffKernelModCusps x) := Submodule.finiteDimensional_of_le hYK
  have hCv1 : ∀ u ∈ z.Cv 1, u = 0 := fun u hu => by
    rw [hCv 1 ⟨⟨0, fun _ => by simp⟩, fun _ _ => rfl⟩, Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    funext r
    rw [Pi.smul_apply, hf.2.2.2.2.1 _ (hcH r), hc0, smul_zero, Pi.zero_apply]
  have hY0 : ∀ w ∈ z.ConstantCoeffKernelModCusps x, ∀ r, PowerSeries.constantCoeff (w r) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem x hx => exact congrFun (hCv1 _ hx.2)
    | zero => simp
    | add a b _ _ ha hb => exact fun r => by simp [ha r, hb r]
    | smul c a _ ha => exact fun r => by simp [ha r]
  have hKY : D.OneCuspConstantCoeffKernel = Submodule.span D.K (mapSeriesVector φ '' (z.ConstantCoeffKernelModCusps x : Set (Fin M.FreeModuleRank → PowerSeries z.G.CC))) := by
    refine le_antisymm (fun w hw => ?_) (Submodule.span_le.mpr ?_)
    · obtain ⟨a, b⟩ := (ce_memKerY_atEveryPrime D w).mp hw
      refine Submodule.span_mono (Set.image_mono fun v hv => ?_) (mem_span_mapSeriesVector_of_constantCoeff φ (z.K x) w (hsp ▸ a) b)
      refine Submodule.subset_span ⟨hv.1, ?_⟩
      rw [funext hv.2]
      exact zero_mem _
    · rintro _ ⟨v, hv, rfl⟩
      refine (ce_memKerY_atEveryPrime D _).mpr ⟨hsp ▸ Submodule.subset_span ⟨v, hYK hv, rfl⟩, fun r => ?_⟩
      rw [mapSeriesVector, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0 v hv r, map_zero]
  have hr : Module.finrank D.K D.OneCuspConstantCoeffKernel = Module.finrank z.G.CC (z.ConstantCoeffKernelModCusps x) := by rw [hKY]; exact (finrank_span_mapSeriesVector φ _).2
  rw [hm, hr] at h1
  have hb0 : Module.finrank z.G.CC (z.CuspSectionSpace x) = 0 := by rw [hbot, finrank_bot]
  simp only [PtAtEveryPrime.ky, PtAtEveryPrime.jk, hb0, Nat.sub_zero]
  refine ⟨h1.le, ?_⟩
  by_contra hne
  push Not at hne
  have hJY : ∀ k, z.TorsionCuspidalSections k x ≤ z.ConstantCoeffKernelModCusps x := fun k w hw => by
    obtain ⟨a, b⟩ := mem_K_and_values_of_mem_JK_atEveryPrime hF hC z x k hw
    refine Submodule.subset_span ⟨a, ?_⟩
    simp only [fun r => (hf.2.2.2.2.1 _ ((((hc.2.2.2.2.2.2.1 x).2.1 w).mp a).1.1 r)).symm]
    exact b 1 (fun _ => by simp)
  have hall : ∀ k, z.ConstantCoeffKernelModCusps x ≤ z.TorsionCuspidalSections k x := fun k => by
    obtain ⟨l, hl, hl'⟩ := hne k
    have : z.TorsionCuspidalSections l x = z.ConstantCoeffKernelModCusps x := Submodule.eq_of_le_of_finrank_le (hJY l) (by omega)
    exact this ▸ antitone_JK_atEveryPrime z x hl
  have hf' := D.hFun D.K D.io M.h D.β D.io_norm D.β_lin
  have hCc : ∀ c : D.K, Hol D.β (PowerSeries.C c) := fun c r _ =>
    ⟨{0}, fun _ => PowerSeries.C c, by simp [hβ, PtAtEveryPrime.β, form, AbsoluteGrothendieck.L0.expSeries_zero₅], fun _ _ => convergent_C r c⟩
  have hH : ∀ v ∈ D.OneCuspConstantCoeffKernel, ∀ r, Hol D.β (v r) := fun v hv r => by
    rw [hKY] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      exact hβ' ▸ hol_map_of_isometry φ hφ z.β ((((hc.2.2.2.2.2.2.1 x).2.1 v).mp (hYK hv)).1.1 r)
    | zero => simpa using hCc 0
    | add a b _ _ ha hb => exact fun t ht => (hf'.1 t ht _ _ (ha t ht) (hb t ht)).1
    | smul c a _ ha =>
      rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul]
      exact fun t ht => (hf'.1 t ht _ _ (hCc c t ht) (ha t ht)).2.1
  have h0 := h2 fun w hw ψ' hψ' => by
    obtain ⟨ψ, hψ, hψψ⟩ := exists_torsion_char_descent φ z.β ψ' (hβ' ▸ hψ')
    have hv : ∀ f, Hol z.β f → val D.β ψ' (PowerSeries.map φ f) = φ (val z.β ψ f) := fun f h =>
      valAt_map_eq φ z.β hφ hψψ h ((hf.2.1 ψ hψ).2.1 f h)
        (hβ' ▸ (hf'.2.1 ψ' hψ').2.1 _ (hβ' ▸ hol_map_of_isometry φ hφ z.β h))
    have hm2 := (hf'.2.1 ψ' hψ').2.2
    rw [hKY] at hw
    rw [hKY] at hH
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv', rfl⟩ := hy
      obtain ⟨k, hk⟩ := hψ.1
      have h3 := (mem_K_and_values_of_mem_JK_atEveryPrime hF hC z x k (hall k hv')).2 ψ hk
      rw [hCv ψ hψ, Submodule.mem_span_singleton] at h3
      obtain ⟨c, h3⟩ := h3
      refine ⟨φ c, fun r => ?_⟩
      rw [hcw, hv _ (hcH r), mapSeriesVector, hv _ ((((hc.2.2.2.2.2.2.1 x).2.1 v).mp (hYK hv')).1.1 r), ← map_mul]
      exact congrArg φ (congrFun h3 r).symm
    | zero => exact ⟨0, fun r => by simpa using hm2.2.1 0⟩
    | add a b ha' hb' ha hb =>
      obtain ⟨u, a1⟩ := ha
      obtain ⟨u', b1⟩ := hb
      exact ⟨u + u', fun r => by rw [Pi.add_apply, (hm2.1 _ _ (hH a ha' r) (hH b hb' r)).1, a1, b1, add_mul]⟩
    | smul c a ha' ha =>
      obtain ⟨u, a1⟩ := ha
      exact ⟨c * u, fun r => by
        rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul, (hm2.1 _ _ (hCc c) (hH a ha' r)).2, hm2.2.1, a1, mul_assoc]⟩
  rw [hm] at h0
  exact absurd hx (by rw [PtAtEveryPrime.Cl, h0]; exact lt_irrefl 0)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
